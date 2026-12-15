module

public import Std

@[expose] public section

/-!
# Exact peaks for doubling and decimal reversal

Start at 1. At each step double the number or reverse its decimal digits,
dropping any leading zeroes of the result. How small can the largest visited
integer be on a path to 10^k + 1? The theorem characterizes every feasible
inclusive bound M. There is no restriction on the number of moves.
-/

namespace Barrier

/-- Reverse the low w decimal digits, including any padding within that width.
For instance, rev 3 120 = 21 and rev 3 12 = 210. -/
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, n => n%10 * 10^w + rev w (n/10)

/-- A legal move doubles x or reverses its ordinary decimal expansion.
The inequalities force the unique actual width w+1 for any positive input. -/
def Step (x y : Nat) : Prop :=
  y = 2*x ∨ ∃ w, 10^w ≤ x ∧ x < 10^(w+1) ∧ y = rev (w+1) x

/-- Walk x xs z records the successive values after x on a finite path ending
at z. The empty path ends at its starting point. -/
def Walk (x : Nat) : List Nat → Nat → Prop
  | [], z => x = z
  | y :: ys, z => Step x y ∧ Walk y ys z

end Barrier

/-- Odd exponents are impossible. For each even exponent the displayed
threshold is necessary and sufficient, counting both endpoints. -/
theorem Peak.minimum_peak (k M : Nat) :
    (∃ xs : List Nat, Barrier.Walk 1 xs (10^k+1) ∧ ∀ u ∈ (1::xs), u ≤ M) ↔
    k % 2 = 0 ∧
      (if k = 0 then 2 else if k = 2 then 126250 else if k = 4 then 1203220310
       else (12*10^k+410)*(10^k+1)) ≤ M := by
  sorry
