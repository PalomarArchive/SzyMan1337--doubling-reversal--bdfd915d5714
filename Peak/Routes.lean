module

public import Peak.Decimal

@[expose] public section

namespace Peak
open Barrier

-- Finite paths with an inclusive ceiling.
inductive Path (M : Nat) : Nat → Nat → Prop
  | stop {x} : x ≤ M → Path M x x
  | cons {x y z} : x ≤ M → Step x y → Path M y z → Path M x z

theorem Path.trans {M x y z} (h : Path M x y) (i : Path M y z) : Path M x z := by
  induction h with
  | stop => exact i
  | cons hx e _ ih => exact .cons hx e (ih i)
theorem Path.mono {M N x y} (h : Path M x y) (le : M ≤ N) : Path N x y := by
  induction h with
  | stop hx => exact .stop (Nat.le_trans hx le)
  | cons hx e _ ih => exact .cons (Nat.le_trans hx le) e ih
theorem Path.walk {M x y} (h : Path M x y) :
    ∃ xs, Walk x xs y ∧ ∀ u ∈ x::xs, u ≤ M := by
  induction h with
  | stop hx => exact ⟨[],rfl,by simpa⟩
  | @cons x y z hx e _ ih =>
    obtain ⟨xs,w,l⟩ := ih
    exact ⟨y::xs,⟨e,w⟩,by simp only [List.mem_cons] at *; grind⟩

theorem uniqueWidth {x a b : Nat} (l : 10^a ≤ x) (h : x < 10^(a+1))
    (l' : 10^b ≤ x) (h' : x < 10^(b+1)) : a = b := by
  rcases Nat.lt_trichotomy a b with lt|eq|lt
  · have := Nat.pow_le_pow_right (by decide : 0<10) (show a+1 ≤ b by omega); omega
  · exact eq
  · have := Nat.pow_le_pow_right (by decide : 0<10) (show b+1 ≤ a by omega); omega

theorem liftRev {k x w : Nat} (hk : 1 ≤ k) (good : Good (10^k) x)
    (lo : 10^w ≤ x) (hi : x < 10^(w+1)) :
    Step (x*(10^k+1)) (rev (w+1) x*(10^k+1)) := by
  have bp : 0 < 10^k := Nat.pow_pos (by decide)
  have wk : w ≤ k := by
    apply Nat.le_of_not_gt; intro h
    have := Nat.pow_le_pow_right (by decide : 0<10) (show k+1 ≤ w by omega)
    rw [Nat.pow_succ] at this; have := good.1; omega
  have fit : x*(10^k+1) < 10^(k+w+1) := by
    by_cases small : w < k
    · have h : 10^(w+1) ≤ 10^k := Nat.pow_le_pow_right (by decide) small
      have hh := Nat.mul_le_mul_right (10^k) hi
      rw [Nat.succ_mul] at hh
      rw [Nat.add_assoc,Nat.pow_add,Nat.mul_comm (10^k),Nat.mul_add,Nat.mul_one]
      omega
    · have e : w=k := by omega
      rw [e,Nat.pow_succ,Nat.pow_add,Nat.mul_add,Nat.mul_one]
      obtain ⟨s,g⟩ := good
      have room : x+10 ≤ 10*10^k := by
        by_cases low : x/10^k < 9
        · have := (Nat.div_lt_iff_lt_mul bp).mp low
          have h10 : 10 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
          omega
        · omega
      have h := Nat.mul_le_mul_right (10^k) room
      rw [Nat.add_mul,Nat.mul_assoc 10,Nat.mul_comm 10 (_*_)] at h
      omega
  right
  refine ⟨k+w,?_,fit,?_⟩
  · rw [Nat.pow_add,Nat.mul_comm (10^k)]
    exact Nat.mul_le_mul lo (by omega)
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le wk
    have h := (mirror k x good).1
    rw [show k+(k+1) = k+w+1+t by omega, pad _ _ _ fit,
        show k+1 = w+1+t by omega, pad _ _ _ hi, Nat.mul_right_comm _ (10^t)] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0<10)) h.symm


def Scale (B n : Nat) := n=1 ∨ ∃ k : Nat, 1 ≤ k ∧ 0 < B ∧ B ≤ 10^k ∧ n=10^k+1
def Tracks (B M x y : Nat) := ∀ n, Scale B n → Path (M*n) (x*n) (y*n)
theorem Tracks.trans {B M x y z} (h : Tracks B M x y) (i : Tracks B M y z) :
    Tracks B M x z := fun n hn => (h n hn).trans (i n hn)
theorem Tracks.plain {B M x y} (h : Tracks B M x y) : Path M x y := by
  simpa using h 1 (.inl rfl)

def allowed (B x : Q) := B.eq (num 0) || (x.last && x.lt (B.mul (10-x.a%10)))
theorem allowedStep {B : Q} {p : Pat} (hp : p.ok) (h : allowed B p.val)
    (t n) (hn : Scale (B.atN t) n) :
    Step (p.val.atN t*n) (p.back.atN t*n) := by
  obtain ⟨w,_,lo,hi,flip⟩ := Pat.correct hp t
  rw [←flip]
  rcases hn with rfl|⟨k,hk,hb,le,rfl⟩
  · simp only [Nat.mul_one]; exact .inr ⟨w,lo,hi,rfl⟩
  · apply liftRev hk _ lo hi
    simp only [allowed,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with z|⟨r,l⟩
    · rw [Q.same z,num_at] at hb; omega
    · have hlt := Q.less l t
      rw [Q.times,← Q.residue r t] at hlt
      have hh := Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ le)
      rw [Nat.mul_comm] at hh
      have hd := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<10))).mpr hh
      have := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<10))).mp
        (show p.val.atN t / 10^k < 10 by omega)
      exact ⟨this,by omega⟩

inductive Op where
  | d
  | r (p : Pat)

def within (x M : Q) := x.eq M || x.lt M
theorem within_le {x M : Q} (h : within x M) (t) : x.atN t ≤ M.atN t := by
  simp only [within,Bool.or_eq_true] at h
  rcases h with e|l
  · rw [Q.same e]; exact Nat.le_refl _
  · exact Nat.le_of_lt (Q.less l t)

def check (B M y : Q) : List Op → Q → Bool
  | [], x => within x M && x.eq y
  | .d :: tail, x => within x M && check B M y tail (x.mul 2)
  | .r p :: tail, x => within x M && p.ok && p.val.eq x &&
      allowed B p.val && check B M y tail p.back

theorem checked (B M x y : Q) (ops : List Op) (h : check B M y ops x) (t) :
    Tracks (B.atN t) (M.atN t) (x.atN t) (y.atN t) := by
  intro n hn
  induction ops generalizing x with
  | nil =>
    simp only [check,Bool.and_eq_true] at h
    rw [←Q.same h.2]
    exact .stop (Nat.mul_le_mul_right _ (within_le h.1 t))
  | cons op tail ih =>
    cases op with
    | d =>
      simp only [check,Bool.and_eq_true] at h
      exact .cons (Nat.mul_le_mul_right _ (within_le h.1 t))
        (.inl (by rw [Q.times]; grind)) (ih _ h.2)
    | r p =>
      simp only [check,Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨l,hp⟩,e⟩,a⟩,r⟩ := h
      rw [← Q.same e] at l ⊢
      exact .cons (Nat.mul_le_mul_right _ (within_le l t)) (allowedStep hp a t n hn) (ih _ r)

end Peak
