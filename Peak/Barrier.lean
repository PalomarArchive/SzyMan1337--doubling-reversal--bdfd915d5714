module

public import Std

@[expose] public section

/- A385194. The peak needed to enter a repeated decimal block.
   Standalone formalization with fixed-width reversal; no Mathlib dependencies. -/
namespace Barrier

def rev : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, n => n%10 * 10^w + rev w (n/10)

theorem bound (w n : Nat) : rev w n < 10^w := by
  induction w generalizing n with
  | zero => simp [rev]
  | succ w ih =>
    have h := Nat.mul_le_mul_right (10^w) (show n%10 ≤ 9 by omega)
    rw [rev, Nat.pow_succ]
    have := ih (n/10)
    omega

theorem splitRev (k l a b : Nat) (hb : b < 10^k) :
    rev (k+l) (a * 10^k + b) = rev k b * 10^l + rev l a := by
  induction k generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    simp [this, rev]
  | succ k ih =>
    rw [Nat.pow_succ] at hb
    have h : b/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
    rw [Nat.succ_add, rev, rev, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_comm (_ * 10) b,
      Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by decide),
      Nat.add_comm (b/10), ih _ h, Nat.pow_add]
    grind

theorem invol (w n : Nat) (hn : n < 10^w) : rev w (rev w n) = n := by
  induction w generalizing n with
  | zero => simp [rev] at *; omega
  | succ w ih =>
    conv => lhs; arg 2; rw [rev]
    rw [splitRev w 1 _ _ (bound _ _), ih]
    · simp [rev]; omega
    · rw [Nat.pow_succ] at hn
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hn

theorem pad (w t n : Nat) (hn : n < 10^w) :
    rev (w+t) n = rev w n * 10^t := by
  have zero (u : Nat) : rev u 0 = 0 := by
    induction u <;> simp_all [rev]
  simpa [zero] using splitRev w t 0 n hn

-- With at most one overlapping column, the two copies add without carry.
def Good (B m : Nat) : Prop := m < 10*B ∧ m/B + m%10 < 10

theorem mirror (k m : Nat) (hm : Good (10^k) m) :
    rev (k+(k+1)) (m*(10^k+1)) = rev (k+1) m * (10^k+1) ∧
    Good (10^k) (rev (k+1) m) := by
  obtain ⟨hl,hd⟩ := hm
  have bp : 0 < 10^k := Nat.pow_pos (by decide)
  have he := Nat.mod_add_div m (10^k)
  have hlt := Nat.mod_lt m bp
  have hq : m / 10^k < 10 := by omega
  have mid : rev (k+1) m = rev k (m%10^k) * 10 + m/10^k := by
    have h := splitRev k 1 (m/10^k) (m%10^k) hlt
    rw [Nat.mul_comm, Nat.add_comm (10^k * _), he] at h
    simpa [rev, Nat.mod_eq_of_lt hq] using h
  have add : rev (k+1) (m+m/10^k) = rev (k+1) m + (m/10^k)*10^k := by
    generalize m/10^k = z at hd ⊢
    rw [rev,rev,show (m+z)%10=m%10+z by omega,
      show (m+z)/10 = m/10 by omega]
    grind
  constructor
  · have eq : m * (10^k + 1) = (m+m/10^k)*10^k + m%10^k := by grind
    rw [eq, splitRev _ _ _ _ hlt, add, Nat.pow_succ, mid]
    grind
  · have h1 : rev (k+1) m / 10^k = m%10 := by
      rw [rev,Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ bp,
        Nat.div_eq_of_lt (bound _ _), Nat.zero_add]
    have h2 : rev (k+1) m % 10 = m/10^k := by rw [mid, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    have h3 := bound (k+1) m
    rw [Nat.pow_succ] at h3
    unfold Good
    rw [h1,h2]
    exact ⟨by omega, Nat.add_comm .. ▸ hd⟩

def Safe (B x : Nat) : Prop := ∃ m, x = m*(B+1) ∧ Good B m

theorem half (B x : Nat) (hb : B%10 = 0) (hp : B>0)
    (h : Safe B (2*x)) : Safe B x := by
  obtain ⟨m,he,hl,hd⟩ := h
  have hm : m%2 = 0 := by
    have e := congrArg (· % 2) he
    simp [Nat.mul_mod, show (B+1)%2=1 by omega] at e
    omega
  let r := m/2
  have hr : m = 2*r := by unfold r; omega
  have hx : x=r*(B+1) := by rw [hr, Nat.mul_assoc] at he; omega
  have d : 2*(r/B) ≤ m/B := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_assoc,hr]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self r B)
  have carry (a b u : Nat) (ha : 2*a ≤ b) (hd' : b+(2*u)%10 < 10) :
      a + u%10 < 10 := by omega
  exact ⟨r,hx,by unfold Good; exact ⟨by omega, carry _ _ _ d (by rwa [←hr])⟩⟩

-- At the next width a reversed predecessor can be padded with zeroes.
def Padded (B x : Nat) : Prop := ∃ m, x = m*(B+1) ∧ m%10=0 ∧ 10*B ≤ m

-- Reversals preserve this class below the threshold; doubling cannot enter it.
def Fives (B x : Nat) : Prop := 5*(B*B) ≤ x ∧ x < 6*(B*B) ∧ x%10=5

def Closed (B x : Nat) : Prop := Safe B x ∨ Padded B x ∨ Fives B x

theorem flip (k x w : Nat) (hk : k ≥ 1)
    (hw : x < 10^w)
    (hy : Safe (10^k) (rev w x)) : Closed (10^k) x := by
  obtain ⟨m,he,hm⟩ := hy
  obtain ⟨eq,hg⟩ := mirror k m hm
  rw [← he] at eq
  have bp : 0 < 10^k := Nat.pow_pos (by decide)
  have ten : 10^k % 10 = 0 := by
    cases k with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  have gcd : Nat.Coprime (10^k+1) 10 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod,ten]
    decide
  rcases Nat.lt_trichotomy w (k+(k+1)) with h|h|h
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    rw [ht, pad _ _ _ (bound _ _), invol _ _ hw] at eq
    have dv : (10^k+1) ∣ x := (gcd.pow_right t).dvd_of_dvd_mul_right
      (eq.symm ▸ Nat.dvd_mul_left _ _)
    obtain ⟨q,hq⟩ := dv
    rw [Nat.mul_comm] at hq
    have small : q < 10^k := by
      have z := Nat.pow_le_pow_right (by decide : 0<10) (show w ≤ k+k by omega)
      rw [Nat.pow_add] at z
      apply Nat.lt_of_mul_lt_mul_right (a:=10^k+1)
      rw [← hq, Nat.mul_add]; omega
    left
    exact ⟨q,hq,by unfold Good; rw [Nat.div_eq_of_lt small]; omega⟩
  · rw [←h,invol _ _ hw] at eq
    exact .inl ⟨_,eq,hg⟩
  · have fit : rev w x < 10^(k+(k+1)) := by
      rw [he,Nat.pow_add,Nat.pow_succ]
      have hB : 10 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
      obtain ⟨hl,hd⟩ := hm
      have gap : m+10 ≤ 10*10^k := by
        by_cases small : m/10^k < 9
        · have := (Nat.div_lt_iff_lt_mul bp).mp small
          omega
        · have : m%10=0 := by omega
          omega
      have hmul := Nat.mul_le_mul_right (10^k) gap
      rw [Nat.add_mul, Nat.mul_assoc 10, Nat.mul_comm 10] at hmul
      rw [Nat.mul_add, Nat.mul_one, ←Nat.mul_assoc, Nat.mul_comm _ 10]
      omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show k+(k+1)+1 ≤ w by omega)
    have padded := pad (k+(k+1)) (1+t) _ fit
    rw [←Nat.add_assoc,←ht,invol _ _ hw,eq] at padded
    have hx : x = (rev (k+1) m * 10^(1+t))*(10^k+1) := by grind
    have last : rev (k+1) m * 10^(1+t) % 10 = 0 := by
      rw [Nat.add_comm 1 t,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_mod_left]
    by_cases small : rev (k+1) m * 10^(1+t) < 10*10^k
    · exact .inl ⟨_,hx,small,by rw [last,Nat.add_zero]; exact (Nat.div_lt_iff_lt_mul bp).mpr small⟩
    · exact .inr (.inl ⟨_,hx,last,by omega⟩)

theorem lastDigit (w x : Nat) (hx : x < 10^(w+1)) :
    rev (w+1) x % 10 = x/10^w := by
  have hp : 0 < 10^w := Nat.pow_pos (by decide)
  have h := splitRev w 1 (x/10^w) (x%10^w) (Nat.mod_lt x hp)
  rw [Nat.mul_comm, Nat.add_comm (10^w * _), Nat.mod_add_div] at h
  have hd : x/10^w < 10 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.pow_succ] at hx; omega)
  rw [h, Nat.pow_one, Nat.add_comm, Nat.add_mul_mod_self_right]
  simp [rev, Nat.mod_eq_of_lt hd]

theorem flipFives (k x w : Nat) (low : x < 20*(10^k*10^k)) (hx : 10^w ≤ x) (hw : x < 10^(w+1))
    (hy : Fives (10^k) (rev (w+1) x)) : Fives (10^k) x := by
  obtain ⟨hl,hu,hd⟩ := hy
  rw [lastDigit _ _ hw] at hd
  have hpow : 10^w = 10^k*10^k := by
    rw [←Nat.pow_add]
    rcases Nat.lt_trichotomy w (k+k) with h|h|h
    · have h1 := Nat.pow_le_pow_right (by decide : 0<10) (show w+1≤k+k by omega)
      rw [Nat.pow_add _ k k] at h1
      have := bound (w+1) x
      omega
    · rw [h]
    · have h1 := Nat.pow_le_pow_right (by decide : 0<10) (show k+k+1≤w by omega)
      rw [Nat.pow_succ,Nat.pow_add] at h1
      have := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<10) (n:=w))).mp (Nat.le_of_eq hd.symm)
      rw [Nat.pow_add _ k k]
      omega
  rw [←hpow] at hl hu
  have hp : 0 < 10^w := Nat.pow_pos (by decide)
  have hr := lastDigit w _ (bound (w+1) x)
  rw [invol _ _ hw] at hr
  unfold Fives
  rw [←hpow,hr]
  exact ⟨(Nat.le_div_iff_mul_le hp).mp (by omega), (Nat.div_lt_iff_lt_mul hp).mp (by omega),
    Nat.le_antisymm (by have := (Nat.div_lt_iff_lt_mul hp).mpr hu; omega)
      ((Nat.le_div_iff_mul_le hp).mpr hl)⟩

-- A gateway is only useful as the first endpoint of an actual doubling.
def Gate (B x : Nat) : Prop := 6*(B*B) ≤ x ∧ x%10=5 ∧ (B+1) ∣ x

def HasGate (B x : Nat) : List Nat → Prop
  | [] => False
  | y :: ys => (Gate B x ∧ y = 2*x) ∨ HasGate B y ys

theorem halfPadded (B x : Nat) (ten : B%10=0) (hp : B>0) (low : 2*x < 20*(B*B)) (blocked : ¬ Gate B x)
    (hy : Padded B (2*x)) : Closed B x := by
  obtain ⟨m,he,ht,hb⟩ := hy
  have hx : x = m/2*(B+1) := by
    have eq : 2*x = 2*(m/2)*(B+1) := by rw [←show m=2*(m/2) by omega,he]
    rw [Nat.mul_assoc] at eq
    omega
  have bottom := Nat.mul_le_mul_right (B+1) hb
  rw [Nat.mul_add, Nat.mul_one,Nat.mul_assoc,←he] at bottom
  by_cases z : m/2%10 = 0
  · have small : m/2 < 10*B := by
      apply Nat.lt_of_mul_lt_mul_right (a:=B+1)
      rw [←hx,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
      omega
    exact .inl ⟨_,hx,small,by rw [z,Nat.add_zero]; exact (Nat.div_lt_iff_lt_mul hp).mpr small⟩
  · have hb0 : (B+1)%10=1 := by omega
    have last : x%10=5 := by rw [hx,Nat.mul_mod,hb0]; omega
    have lt : x < 6*(B*B) := by
      apply Nat.lt_of_not_ge
      intro ge
      exact blocked ⟨ge,last,⟨m/2, by rw [Nat.mul_comm]; exact hx⟩⟩
    exact .inr (.inr ⟨by omega,lt,last⟩)

def Step (x y : Nat) : Prop :=
  y = 2*x ∨ ∃ w, 10^w ≤ x ∧ x < 10^(w+1) ∧ y = rev (w+1) x

def Walk (x : Nat) : List Nat → Nat → Prop
  | [], z => x = z
  | y :: ys, z => Step x y ∧ Walk y ys z

theorem backward (k : Nat) (hk : k ≥ 1) (xs : List Nat) (x z : Nat)
    (path : Walk x xs z) (hz : Safe (10^k) z)
    (low : ∀ u ∈ x::xs, u < 20*(10^k*10^k)) (blocked : ¬ HasGate (10^k) x xs) : Closed (10^k) x := by
  induction xs generalizing x with
  | nil => simp [Walk] at path; exact .inl (path.symm ▸ hz)
  | cons y ys ih =>
    obtain ⟨step,tail⟩ := path
    rw [HasGate] at blocked
    have hy := ih y tail (fun u hu => low u (List.mem_cons_of_mem _ hu)) (fun e => blocked (.inr e))
    have ten : 10^k % 10 = 0 := by
      cases k with
      | zero => omega
      | succ k => simp [Nat.pow_succ]
    rcases step with rfl | ⟨w,hx,hw,rfl⟩
    · rcases hy with h|h|h
      · exact .inl (half _ _ ten (Nat.pow_pos (by decide)) h)
      · exact halfPadded _ _ ten (Nat.pow_pos (by decide)) (low _ (by simp)) (fun g => blocked (.inl ⟨g,rfl⟩)) h
      · unfold Fives at h; omega
    · rcases hy with h|h|h
      · exact flip _ _ _ hk hw h
      · obtain ⟨q,hq,hzq,_⟩ := h
        have h1 := lastDigit _ _ hw
        rw [hq,Nat.mul_mod,hzq] at h1
        have h2 := (Nat.le_div_iff_mul_le (show 0<10^w from Nat.pow_pos (by decide))).mpr
          (show 1*10^w ≤ x by omega)
        omega
      · exact .inr (.inr (flipFives _ _ _ (low _ (by simp)) hx hw h))

/-- All low paths must pass through a specific family of doublings. -/
theorem gate_or_peak (k m : Nat) (hk : k ≥ 1) (hm : m < 10^k)
    (xs : List Nat) (path : Walk 1 xs (m*(10^k+1))) :
    HasGate (10^k) 1 xs ∨ ∃ u ∈ (1::xs), 20*(10^k*10^k) ≤ u := by
  apply Classical.or_iff_not_imp_left.mpr
  intro blocked
  apply Classical.byContradiction
  intro noPeak
  have hz : Safe (10^k) (m*(10^k+1)) :=
    ⟨m,rfl,by unfold Good; rw [Nat.div_eq_of_lt hm]; omega⟩
  have h := backward k hk xs _ _ path hz
    (fun u hu => Nat.lt_of_not_ge (fun ge => noPeak ⟨u,hu,ge⟩)) blocked
  have bp : 0 < 10^k := Nat.pow_pos (by decide)
  have no (q : Nat) (hq : 1=q*(10^k+1)) : False := by
    have := Nat.dvd_one.mp (show 10^k+1 ∣ 1 from ⟨q, by rw [Nat.mul_comm]; exact hq⟩)
    omega
  rcases h with ⟨q,hq,_⟩ | ⟨q,hq,_⟩ | h5
  · exact no q hq
  · exact no q hq
  · unfold Fives at h5; omega

theorem gate_height (B x : Nat) (xs : List Nat) (h : HasGate B x xs) :
    ∃ u ∈ (x::xs), 12*(B*B) ≤ u := by
  induction xs generalizing x with
  | nil => simp [HasGate] at h
  | cons y ys ih =>
    rw [HasGate] at h
    rcases h with ⟨⟨ge,_⟩,eq⟩ | rest
    · exact ⟨y,by simp, by omega⟩
    · obtain ⟨u,hu,ge⟩ := ih y rest
      exact ⟨u,List.mem_cons_of_mem _ hu,ge⟩

/-- A path to any repeated block must reach at least twelve times 10^(2k). -/
theorem peak_bound (k m : Nat) (hk : k ≥ 1) (hm : m < 10^k)
    (xs : List Nat) (path : Walk 1 xs (m*(10^k+1))) :
    ∃ u ∈ (1::xs), 12*(10^k*10^k) ≤ u := by
  rcases gate_or_peak k m hk hm xs path with gate|⟨u,hu,ge⟩
  · exact gate_height _ _ _ gate
  · exact ⟨u,hu,by omega⟩

end Barrier
