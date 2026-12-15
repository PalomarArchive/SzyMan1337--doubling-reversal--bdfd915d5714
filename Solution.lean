module

public import Peak.Exact

public section

/-- The complete threshold classification, with the three small cases expanded. -/
theorem Peak.minimum_peak (k M : Nat) :
    (∃ xs : List Nat, Barrier.Walk 1 xs (10^k+1) ∧ ∀ u ∈ (1::xs), u ≤ M) ↔
    k % 2 = 0 ∧
      (if k = 0 then 2 else if k = 2 then 126250 else if k = 4 then 1203220310
       else (12*10^k+410)*(10^k+1)) ≤ M := by
  exact Peak.classification k M
