module

public import Peak.Paths

@[expose] public section

namespace Peak

def peak (k : Nat) := (12*10^k + 410)*(10^k+1)
def m (r : Nat) := 14*10^(r-1)+21
def bridge (t : Nat) :=
  Q.atN ⟨60000000000460000000000000000004,120000000000460000000000000000000,60000000000000000000000000000000⟩ t

theorem Path.cast {M x y M' x' y'} (h : Path M x y) (a : M=M') (b : x=x') (c : y=y') :
    Path M' x' y' := by rw [←a,←b,←c]; exact h

theorem upStep (t) :
    Path (10*10^(18+(t+2))*10^(18+(t+2))) (bridge t) (bridge (t+2)) := by
  apply (grow t).plain.cast _ rfl
  · have e : Z (t+2) = Z t * 100 + 99 := by
      have h := zp (t+2)
      rw [Nat.pow_add, zp t] at h; omega
    simp only [bridge,Q.atN,e]; grind
  · simp only [Q.atN,Nat.pow_add,zp t]; grind

theorem ascend (t : Nat) (even : t%2=0) :
    Path (10*10^(18+t)*10^(18+t)) 1 (bridge t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => exact (seed 0).plain
    | 1 => omega
    | t+2 =>
      have le := Nat.pow_le_pow_right (by decide : 0<10) (show 18+t ≤ 18+(t+2) by omega)
      exact ((ih t (by omega) (by omega)).mono
        (Nat.mul_le_mul (Nat.mul_le_mul_left 10 le) le)).trans (upStep t)

theorem top (t) (even : t%2=0) :
    Path (peak (18+t)) 1 (m (18+t)*(10^(18+t)+1)) := by
  have cap : 10*10^(18+t)*10^(18+t) ≤ peak (18+t) := by
    unfold peak; rw [Nat.mul_add,Nat.add_mul, Nat.mul_assoc,Nat.mul_assoc]; omega
  have h := (ascend t even).trans ((enter t).plain.cast
    (by simp only [Q.atN,Nat.pow_add,zp t]; grind) rfl rfl)
  apply ((h.mono cap).trans ((cross t).plain.cast _ rfl rfl)).cast rfl rfl
  · rw [m, show 18+t-1=17+t by omega]
    simp only [Q.atN,Nat.pow_add,zp t]; grind
  · simp only [peak,Q.atN,Nat.pow_add,zp t]; grind

theorem dropEight (t : Nat) :
    Tracks (10^(14+t)) (10*10^(14+t)) (m (14+t)) (m (6+t)) := by
  have h := shrink t
  rw [m,m,show 14+t-1=13+t by omega,show 6+t-1=5+t by omega]
  simp only [Q.atN,Nat.pow_add,zp t] at h ⊢
  grind

theorem descend (r k : Nat) (lo : 6 ≤ r) (even : r%2=0) (le : r ≤ k) :
    Path (10*10^k*(10^k+1)) (m r*(10^k+1)) (10^k+1) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    have scale : Scale (10^r) (10^k+1) :=
      .inr ⟨k,by omega,Nat.pow_pos (by decide),Nat.pow_le_pow_right (by decide) le,rfl⟩
    have cap := Nat.mul_le_mul_right (10^k+1)
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide : 0<10) le))
    by_cases large : 14 ≤ r
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
      exact ((dropEight t _ scale).mono cap).trans (ih (6+t) (by omega) (by omega) (by omega) (by omega))
    · have h : Tracks (10^r) (10*10^r) (m r) 1 := by
        have h : r=6 ∨ r=8 ∨ r=10 ∨ r=12 := by omega
        rcases h with rfl|rfl|rfl|rfl
        · exact finish6 0
        · exact finish8 0
        · exact finish10 0
        · exact finish12 0
      simpa using (h _ scale).mono cap

theorem upper (k : Nat) (lo : 6 ≤ k) (even : k%2=0) :
    Path (peak k) 1 (10^k+1) := by
  by_cases large : 18 ≤ k
  · have cap : 10*10^k*(10^k+1) ≤ peak k := Nat.mul_le_mul_right _ (by omega)
    have h := (descend k k lo even (Nat.le_refl k)).mono cap
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
    exact (top t (by omega)).trans h
  · have h : k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14 ∨ k=16 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (small6 0).plain
    · exact (small8 0).plain
    · exact (small10 0).plain
    · exact (small12 0).plain
    · exact (small14 0).plain
    · exact (small16 0).plain

end Peak
