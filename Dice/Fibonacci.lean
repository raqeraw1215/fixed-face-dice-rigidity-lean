import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith

namespace Dice

/-- Two successive steps of the Fibonacci recurrence preserve the value
of the quadratic form giving the excess area. -/
theorem fib_identity (j : ℕ) :
    Nat.fib (2*j+1)^2 = Nat.fib (2*j+1)*Nat.fib (2*j) + Nat.fib (2*j)^2 + 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, show 2*j+2+1 = 2*j+1+2 by omega,
        Nat.fib_add_two (n := 2*j+1), show 2*j+1+1 = 2*j+2 by omega,
        Nat.fib_add_two (n := 2*j)]
    linarith only [ih]

/-- Every pair (F_{2j+1}, F_{2j}) with j at least three is admissible
with excess area one. -/
theorem fib_parameters {j : ℕ} (hj : 3 ≤ j) :
    Nat.fib (2*j+1) > Nat.fib (2*j) ∧ 8 ≤ Nat.fib (2*j) ∧
    Nat.fib (2*j+1)^2 = Nat.fib (2*j+1)*Nat.fib (2*j) + Nat.fib (2*j)^2 + 1 := by
  exact ⟨Nat.fib_lt_fib_succ (by omega),
    le_trans (show 8 ≤ Nat.fib 6 by decide) (Nat.fib_mono (by omega)), fib_identity j⟩

end Dice
