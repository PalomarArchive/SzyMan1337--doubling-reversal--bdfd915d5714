module

public import Peak.Routes

@[expose] public section

namespace Peak
open Barrier

-- A cut may exclude either the prefix or the suffix of a candidate doubling.
def Back (M : Nat) (S : Nat → Prop) :=
  ∀ x y, x < M → Step x y → S y → S x
def Fwd (M : Nat) (S : Nat → Prop) :=
  ∀ x y, y < M → Step x y → S x → S y
def Reject (M P x : Nat) := ∃ S : Nat → Prop,
    (S x ∧ ¬ S 1 ∧ Back M S) ∨ (S (2*x) ∧ ¬ S P ∧ Fwd M S)
def Low (M x : Nat) (xs : List Nat) := ∀ u ∈ x::xs, u < M
theorem propagate {M x z xs} {S : Nat → Prop} (f : Fwd M S) (path : Walk x xs z)
    (low : Low M x xs) (hx : S x) : S z := by
  induction xs generalizing x with
  | nil => exact (show x=z from path) ▸ hx
  | cons y ys ih =>
    obtain ⟨e,w⟩ := path
    exact ih w (fun u hu => low u (by simp [hu])) (f x y (low y (by simp)) e hx)

theorem noGate {M P B x xs} (path : Walk x xs P) (low : Low M x xs)
    (cuts : ∀ a, Gate B a → 2*a < M → Reject M P a)
    (clear : ∀ S, Back M S → ¬ S 1 → ¬ S x) : ¬ HasGate B x xs := by
  induction xs generalizing x with
  | nil => exact id
  | cons y ys ih =>
    obtain ⟨e,w⟩ := path
    have tail : Low M y ys := fun u hu => low u (List.mem_cons_of_mem _ hu)
    rw [HasGate]
    rintro (⟨gate,rfl⟩|later)
    · obtain ⟨S,⟨hx,h1,b⟩|⟨hy,hp,f⟩⟩ := cuts x gate (tail _ (by simp))
      · exact clear S b h1 hx
      · exact hp (propagate f w tail hy)
    · exact ih w tail (fun S b h1 hy => clear S b h1 (b x y (low x (by simp)) e hy)) later

abbrev Cut := List Pat
def inside (C : Cut) (t x : Nat) := ∃ p ∈ C, p.val.atN t = x
def find (C : Cut) (x : Q) (scale := 1) := C.any fun p => (p.val.mul scale).eq x

theorem found {C : Cut} {x : Q} {d : Nat} (h : find C x d) (t) :
    ∃ p ∈ C, p.val.atN t*d = x.atN t := by
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp h
  exact ⟨p,hp,by rw [←Q.times,Q.same e]⟩

theorem member {C : Cut} {x : Q} (h : find C x) (t) : inside C t (x.atN t) := by
  simpa [inside] using found h t

def safeOrIn (C : Cut) (M x : Q) := within M x || find C x
theorem safeMem {C : Cut} {M x : Q} (h : safeOrIn C M x) (t)
    (l : x.atN t < M.atN t) : inside C t (x.atN t) := by
  rcases Bool.or_eq_true _ _ |>.mp h with a|b
  · have := within_le a t; omega
  · exact member b t

def forwardTest (C : Cut) (M : Q) (p : Pat) :=
  p.ok && safeOrIn C M (p.val.mul 2) && safeOrIn C M p.back
def backwardTest (C : Cut) (M : Q) (p : Pat) :=
  p.ok && p.val.last && (decide (p.val.a % 2 = 1) || find C p.val 2) &&
    (decide (p.val.a % 10 = 0) || (safeOrIn C M p.back &&
      safeOrIn C M (p.back.mul 10) && within M (p.back.mul 100)))

theorem fwdValid {C : Cut} {M : Q} (h : ∀ p ∈ C, forwardTest C M p = true)
    (t) : Fwd (M.atN t) (inside C t) := by
  rintro x y ly e ⟨p,hp,rfl⟩
  have H := h p hp
  simp only [forwardTest,Bool.and_eq_true] at H
  obtain ⟨⟨ok,d⟩,r⟩ := H
  rcases e with rfl|⟨w,lo,hi,rfl⟩
  · rw [Nat.mul_comm,← Q.times] at ly ⊢
    exact safeMem d t ly
  · obtain ⟨u,_,l,f,b⟩ := Pat.correct ok t
    have := uniqueWidth lo hi l f
    subst w
    rw [b] at ly ⊢
    exact safeMem r t ly

theorem backValid {C : Cut} {M : Q} (h : ∀ p ∈ C, backwardTest C M p = true)
    (t) : Back (M.atN t) (inside C t) := by
  rintro x y lx e ⟨p,hp,rfl⟩
  have H := h p hp
  simp only [backwardTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨ok,last⟩,d⟩,r⟩ := H
  have res := Q.residue last t
  rcases e with eq|⟨w,lo,hi,eq⟩
  · rcases d with odd|d
    · omega
    · obtain ⟨a,ha,ha'⟩ := found d t
      exact ⟨a,ha,by omega⟩
  · rcases r with zero|⟨⟨r0,r1⟩,r2⟩
    · have hlast := lastDigit w x hi
      have pos := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<10))).mpr
        (show 1*10^w ≤ x by omega)
      omega
    · obtain ⟨u,_,l,f,b⟩ := Pat.correct ok t
      have uw : u ≤ w := by
        apply Nat.le_of_not_gt; intro g
        have := Nat.pow_le_pow_right (by decide : 0<10) (show w+1≤u by omega)
        have := bound (w+1) x
        omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le uw
      have hx : x = p.back.atN t * 10^j := by
        have e := pad (u+1) j _ f
        rw [show u+1+j = w+1 by omega,b,eq,invol _ _ hi] at e
        exact e
      rw [hx] at lx ⊢
      match j with
      | 0 => simp only [Nat.pow_zero,Nat.mul_one] at lx ⊢; exact safeMem r0 t lx
      | 1 => rw [Nat.pow_one,← Q.times] at lx ⊢; exact safeMem r1 t lx
      | j+2 =>
        have ge := within_le r2 t
        rw [Q.times] at ge
        have := Nat.mul_le_mul_left (p.back.atN t)
          (Nat.pow_le_pow_right (by decide : 0<10) (show 2 ≤ j+2 by omega))
        omega


def test (M P X : Q) (data : Bool × Cut) :=
  let (before,C) := data
  C.all (fun p => P.lt p.val) &&
    if before then find C X && C.all (backwardTest C M)
    else find C (X.mul 2) && C.all (forwardTest C M)

theorem valid {M P X : Q} {data : Bool × Cut} (h : test M P X data)
    (t) (hp : 1 ≤ P.atN t) : Reject (M.atN t) (P.atN t) (X.atN t) := by
  obtain ⟨before,C⟩ := data
  simp only [test,Bool.and_eq_true,List.all_eq_true] at h
  have above : ∀ x, inside C t x → P.atN t < x := by
    rintro x ⟨p,hp',rfl⟩
    exact Q.less (h.1 p hp') t
  refine ⟨inside C t,?_⟩
  cases before with
  | true =>
    simp only [ite_true,Bool.and_eq_true,List.all_eq_true] at h
    exact .inl ⟨member h.2.1 t,fun hx => by have := above 1 hx; omega,backValid h.2.2 t⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true,List.all_eq_true] at h
    have hx := member h.2.1 t
    rw [Q.times,Nat.mul_comm] at hx
    exact .inr ⟨hx,fun hy => Nat.lt_irrefl _ (above _ hy),fwdValid h.2.2 t⟩

-- B = a+b*z. Candidate i has multiplier 6*B-5+10*i. Index 21 is the claimed peak divided by two.
def candidate (a b i : Nat) : Q :=
  let v := 6*a-5+10*i
  ⟨v*(a+1),v*b + 6*b*(a+1),6*b*b⟩
def table (a b j : Nat) (cuts : Nat → Bool × Cut) :=
  (List.range j).all fun i =>
    test ((candidate a b j).mul 2) ⟨a+1,b,0⟩ (candidate a b i) (cuts i)

theorem candidate_eq {a b B : Nat} (ha : 1 ≤ a) (t i : Nat) (he : B=a+b*Z t) :
    (candidate a b i).atN t = (6*B-5+10*i)*(B+1) := by
  have e : 6*B-5 = (6*a-5)+6*b*Z t := by rw [he,Nat.mul_add,←Nat.mul_assoc]; omega
  rw [e,he]
  simp only [candidate,Q.atN]
  grind

def capAt (B j : Nat) := (6*B-5+10*j)*2*(B+1)

theorem excluded {a b B j : Nat} {cuts : Nat → Bool × Cut} (h : table a b j cuts)
    (ha : 1 ≤ a) (t) (he : B=a+b*Z t) (ten : B%10=0) :
    ∀ x, Gate B x → 2*x < capAt B j → Reject (capAt B j) (B+1) x := by
  rintro x ⟨low,last,⟨q,rfl⟩⟩ high
  have bp : B ≥ 1 := by omega
  have residue : q%10 = 5 := by rw [Nat.mul_mod,show (B+1)%10=1 by omega] at last; omega
  have lb : 6*B-5 ≤ q := by
    apply Nat.le_of_not_gt; intro l
    have le : q+6 ≤ 6*B := by omega
    have hmul := Nat.mul_le_mul_right (B+1) le
    rw [Nat.add_mul,Nat.mul_comm q,Nat.mul_add 6 B 1,Nat.mul_add (6*B),Nat.mul_assoc] at hmul
    omega
  have ub : q < 6*B-5+10*j := by
    unfold capAt at high
    rw [Nat.mul_comm (B+1),←Nat.mul_assoc] at high
    have := Nat.lt_of_mul_lt_mul_right high
    omega
  let i := (q-(6*B-5))/10
  have hi : i < j := by unfold i; omega
  have qi : 6*B-5+10*i=q := by unfold i; omega
  have ht := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have ep : Q.atN ⟨a+1,b,0⟩ t = B+1 := by simp [Q.atN,he]; omega
  have good := valid ht t (by rw [ep]; omega)
  rw [Q.times,ep,candidate_eq ha t i he,candidate_eq ha t j he,qi,
    Nat.mul_right_comm,Nat.mul_comm q] at good
  exact good

end Peak
