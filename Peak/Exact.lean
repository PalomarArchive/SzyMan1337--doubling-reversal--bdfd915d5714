module

public import Peak.Upper
public import Peak.Tables

@[expose] public section

open Barrier
namespace Peak

theorem below (B : Nat) (h : 1000 ≤ B) :
    (12*B+410)*(B+1) ≤ 20*(B*B) := by
  have hh := Nat.mul_le_mul_right B h
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one]
  grind

theorem obstruction (k N : Nat) (hk : 1 ≤ k)
    (bound : N ≤ 20*(10^k*10^k))
    (cuts : ∀ x, Gate (10^k) x → 2*x < N → Reject N (10^k+1) x)
    (xs : List Nat) (w : Walk 1 xs (10^k+1)) : ∃ u ∈ (1::xs), N ≤ u := by
  apply Classical.byContradiction
  intro small
  have l : Low N 1 xs := fun u hu => Nat.lt_of_not_ge (fun ge => small ⟨u,hu,ge⟩)
  have size : 10 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
  have gate := gate_or_peak k 1 hk (by omega) xs (by simpa using w)
  rcases gate with g|⟨u,hu,high⟩
  · exact noGate w l cuts (fun _ _ h => h) g
  · exact small ⟨u,hu,Nat.le_trans bound high⟩

theorem lower (k : Nat) (lo : 6 ≤ k) (even : k%2=0) (xs : List Nat)
    (w : Walk 1 xs (10^k+1)) : ∃ u ∈ (1::xs), peak k ≤ u := by
  have size : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) (show 3 ≤ k by omega)
  have ten : 10^k % 10=0 := by
    cases k with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  apply obstruction k _ (by omega) (below _ size) _ xs w
  have eq : peak k = capAt (10^k) 21 := by
    unfold peak capAt
    rw [show (6*10^k-5+10*21)*2=12*10^k+410 by omega]
  unfold peak at eq
  rw [eq]
  by_cases h : k=6
  · subst k; exact excluded table6 (by decide) 0 (by decide) ten
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 8≤k by omega)
    exact excluded table8 (by decide) t (by rw [Nat.pow_add,zp t]; grind) ten

/-- An inclusive cap permits reaching 10^k+1 exactly when it is at least
    the claimed minimum. The list records all values after the initial 1. -/
theorem exact_peak (k : Nat) (lo : 6 ≤ k) (even : k%2=0) (M : Nat) :
    (∃ xs : List Nat, Walk 1 xs (10^k+1) ∧ ∀ u ∈ (1::xs), u ≤ M) ↔
    (12*10^k+410)*(10^k+1) ≤ M := by
  constructor
  · rintro ⟨xs,w,l⟩
    obtain ⟨u,hu,ge⟩ := lower k lo even xs w
    exact Nat.le_trans ge (l u hu)
  · intro h
    exact ((upper k lo even).mono h).walk


-- Multiplication by 10 compensates for the alternating sign under reversal.
theorem revMod (w x : Nat) (fit : x < 10^w) :
    (rev w x * 10) % 11 = (x*10^w)%11 := by
  induction w generalizing x with
  | zero =>
    have : x=0 := by omega
    simp [rev,this]
  | succ w ih =>
    rw [Nat.pow_succ] at fit
    have ih' := ih (x/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr fit)
    have E : x*10^(w+1) = x%10 * 10^w * 10 + (x/10*10^w)*100 := by
      conv => lhs; lhs; rw [← Nat.mod_add_div x 10]
      rw [Nat.pow_succ]; grind
    rw [rev,Nat.add_mul,E,Nat.add_mod,ih',Nat.add_mod (x%10*10^w*10) (_*100),
      Nat.mul_mod _ 100,show 100%11=1 by decide,Nat.mul_one,Nat.mod_mod]

theorem preserve {x y : Nat} {xs : List Nat} (w : Walk x xs y) (hy : 11 ∣ y) : 11 ∣ x := by
  induction xs generalizing x with
  | nil => rw [show x=y from w]; exact hy
  | cons a xs ih =>
    obtain ⟨step,tail⟩ := w
    have ha := ih tail
    rcases step with rfl|⟨d,_,hi,rfl⟩
    · exact (show Nat.Coprime 11 2 by decide).dvd_of_dvd_mul_left ha
    · apply ((show Nat.Coprime 11 10 by decide).pow_right (d+1)).dvd_of_dvd_mul_right
      rw [Nat.dvd_iff_mod_eq_zero,←revMod _ _ hi]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd ha 10)

theorem oddImpossible (k : Nat) (odd : k%2=1) (xs : List Nat) :
    ¬ Walk 1 xs (10^k+1) := by
  intro w
  have e : ∀ i : Nat, 10^(2*i)%11=1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  have h : 11 ∣ 10^k+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,show k=2*(k/2)+1 by omega,Nat.pow_succ,
      Nat.add_mod,Nat.mul_mod,e]
  exact (by decide : ¬ 11 ∣ 1) (preserve w h)

def minimum (k : Nat) := if k=0 then 2 else if k=2 then 126250 else
  if k=4 then 1203220310 else peak k

/-- All natural exponents, including 0, the two small exceptions and odd k. -/
theorem classification (k M : Nat) :
    (∃ xs : List Nat, Walk 1 xs (10^k+1) ∧ ∀ u ∈ (1::xs), u ≤ M) ↔
    k%2=0 ∧ minimum k ≤ M := by
  by_cases even : k%2=0
  · rw [and_iff_right even]
    by_cases large : 6 ≤ k
    · simpa [minimum,show k≠0 by omega,show k≠2 by omega,show k≠4 by omega,peak]
        using exact_peak k large even M
    have cases : k=0 ∨ k=2 ∨ k=4 := by omega
    rcases cases with rfl|rfl|rfl
    · constructor
      · rintro ⟨xs,w,l⟩
        have last {x z : Nat} {ys : List Nat} (h : Walk x ys z) : z ∈ x::ys := by
          induction ys generalizing x with
          | nil => exact List.mem_cons.mpr (.inl (show x=z from h).symm)
          | cons a ys ih => exact List.mem_cons_of_mem _ (ih (x:=a) (by exact (show Step x a ∧ Walk a ys z from h).2))
        exact l _ (last w)
      · intro le
        exact ((show Path 2 1 2 from .cons (by decide) (.inl rfl) (.stop (by decide))).mono le).walk
    · constructor
      · rintro ⟨xs,w,l⟩
        obtain ⟨u,hu,ge⟩ := obstruction 2 126250 (by decide) (by decide)
          (excluded table2 (by decide) 0 (by decide) (by decide)) xs w
        exact Nat.le_trans ge (l u hu)
      · intro le; exact ((small2 0).plain.mono le).walk
    · constructor
      · rintro ⟨xs,w,l⟩
        obtain ⟨u,hu,ge⟩ := obstruction 4 1203220310 (by decide) (by decide)
          (excluded table4 (by decide) 0 (by decide) (by decide)) xs w
        exact Nat.le_trans ge (l u hu)
      · intro le; exact ((small4 0).plain.mono le).walk
  · constructor
    · rintro ⟨xs,w,_⟩
      exact False.elim (oddImpossible k (by omega) xs w)
    · exact fun h => False.elim (even h.1)

end Peak
