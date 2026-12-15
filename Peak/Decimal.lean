module

public import Peak.Barrier

@[expose] public section

open Barrier
namespace Peak

-- Nonnegative coefficients in z = 10^t - 1.
structure Q where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def Z (t : Nat) := 10^t - 1
theorem zp (t : Nat) : 10^t = Z t + 1 := by
  have : 0 < 10^t := Nat.pow_pos (by decide)
  unfold Z; omega

def Q.atN (p : Q) (t : Nat) := p.a + p.b * Z t + p.c * Z t * Z t
def Q.mul (p : Q) (d : Nat) : Q := ⟨p.a*d,p.b*d,p.c*d⟩
def Q.lt (p q : Q) := decide (p.a < q.a ∧ p.b ≤ q.b ∧ p.c ≤ q.c)
def Q.eq (p q : Q) := decide (p.a=q.a ∧ p.b=q.b ∧ p.c=q.c)
def Q.last (p : Q) := decide (p.b%10 = 0 ∧ p.c%10 = 0)
def num (n : Nat) : Q := ⟨n,0,0⟩
@[simp] theorem num_at (n t) : (num n).atN t = n := by simp [num,Q.atN]
theorem Q.same {p q : Q} (h : p.eq q) : p = q := by
  cases p; cases q; simp [eq] at h; simp [h]
theorem Q.less {p q : Q} (h : p.lt q) (t) : p.atN t < q.atN t := by
  simp [lt] at h
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2.1))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.2.2))
@[simp] theorem Q.times (p : Q) (d t) : (p.mul d).atN t = p.atN t*d := by
  unfold mul atN; dsimp; grind
theorem Q.residue {p : Q} (h : p.last) (t) : p.atN t % 10 = p.a%10 := by
  simp [last] at h
  simp [atN,Nat.add_mod,Nat.mul_mod,h.1,h.2]

-- Fixed width strings with leading zeroes, paired with their reversals.
structure Dig (w x y : Nat) : Prop where
  fit : x < 10^w
  flip : rev w x = y

theorem Dig.cat {u a b v c d : Nat} (l : Dig u a b) (r : Dig v c d) :
    Dig (u+v) (a*10^v+c) (d*10^u+b) := by
  constructor
  · rw [Nat.pow_add]
    have := Nat.mul_le_mul_right (10^v) l.fit
    rw [Nat.succ_mul] at this
    have := r.fit
    omega
  · rw [Nat.add_comm u v,splitRev _ _ _ _ r.fit,l.flip,r.flip]

theorem nines (t : Nat) : Dig t (Z t) (Z t) := by
  induction t with
  | zero => exact ⟨by decide,by rfl⟩
  | succ t ih =>
    have h := ih.cat (show Dig 1 9 9 from ⟨by decide,by rfl⟩)
    have e : Z (t+1) = Z t * 10^1 + 9 := by
      unfold Z; rw [Nat.pow_succ]; have := zp t; unfold Z at this; omega
    rw [e]; exact ⟨h.fit,h.flip.trans (by have := zp t; omega)⟩

-- Gap codes 0,1,2 denote empty, t zeros, t nines respectively.
def g (i : Nat) := if i=0 then 0 else 1
def f (i : Nat) := if i=2 then 1 else 0
def width (i t : Nat) := if i=0 then 0 else t
theorem gap (i t) : Dig (width i t) (f i*Z t) (f i*Z t) := by
  by_cases e : i=2
  · simpa [width,f,e] using nines t
  · simp [f,e]
    suffices ∀ w, Dig w 0 0 from this _
    intro w
    exact ⟨Nat.pow_pos (by decide), by simpa [rev] using pad 0 w 0 (by decide)⟩
theorem gapLen (i t) : 10^(width i t) = 1+g i*Z t := by
  unfold width g; split <;> simp [zp t,Nat.add_comm]

structure Pat where
  a : Nat
  u : Nat
  i : Nat
  b : Nat
  v : Nat
  j : Nat
  c : Nat
  w : Nat

def poly (a i b v j c w : Nat) : Q :=
  let d := a*10^v+b
  let e := (a*g i+f i)*10^v
  ⟨d*10^w+c, (d*g j+e+f j)*10^w, e*g j*10^w⟩

def Pat.val (p : Pat) := poly p.a p.i p.b p.v p.j p.c p.w
def Pat.back (p : Pat) :=
  poly (rev p.w p.c) p.j (rev p.v p.b) p.v p.i (rev p.u p.a) p.u
def Pat.len (p : Pat) (t : Nat) := p.u + width p.i t + p.v + width p.j t + p.w
def Pat.ok (p : Pat) := decide (0 < p.u ∧ 10^(p.u-1) ≤ p.a ∧
  p.a < 10^p.u ∧ p.b < 10^p.v ∧ p.c < 10^p.w)

theorem Pat.correct {p : Pat} (h : p.ok) (t : Nat) :
    ∃ d, p.len t = d+1 ∧ 10^d ≤ p.val.atN t ∧
      Dig (d+1) (p.val.atN t) (p.back.atN t) := by
  simp [ok] at h
  obtain ⟨hu,ha,h1,h2,h3⟩ := h
  have A : Dig p.u p.a (rev p.u p.a) := ⟨h1,rfl⟩
  have B : Dig p.v p.b (rev p.v p.b) := ⟨h2,rfl⟩
  have C : Dig p.w p.c (rev p.w p.c) := ⟨h3,rfl⟩
  have D := (((A.cat (gap p.i t)).cat B).cat (gap p.j t)).cat C
  have low {x y z u : Nat} (l : 10^u ≤ x) : 10^(u+z) ≤ x*10^z+y := by
    rw [Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ l) (Nat.le_add_right ..)
  let d := p.u-1 + width p.i t + p.v + width p.j t + p.w
  have E : p.len t = d+1 := by unfold len d; omega
  refine ⟨d,E,?_⟩
  rw [←E]
  have V : p.val.atN t = (((p.a*10^(width p.i t)+f p.i*Z t)*10^p.v+p.b)*
      10^(width p.j t)+f p.j*Z t)*10^p.w+p.c := by
    simp only [val,poly,Q.atN,gapLen]; grind
  rw [V]
  constructor
  · exact low (low (low (low ha)))
  · refine ⟨D.fit,D.flip.trans ?_⟩
    simp only [back,poly,Q.atN,Nat.pow_add,gapLen]; grind

end Peak
