import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Dice

inductive Die | A | B | C deriving DecidableEq, Repr
open Die
abbrev Word := List Die

/-- Pairs of positions in increasing rank order, with letters X then Y. -/
def wins (X Y : Die) : Word → ℕ
  | [] => 0
  | z :: w => (if z = X then w.count Y else 0) + wins X Y w

theorem wins_append (X Y : Die) (u v : Word) :
    wins X Y (u ++ v) = wins X Y u + wins X Y v + u.count X * v.count Y := by
  induction u with
  | nil => simp [wins]
  | cons z u ih =>
    by_cases h : z = X
    · subst z
      simp [wins, ih, add_mul]
      omega
    · simp [wins, ih, h]

end Dice
