import Dice.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Coordinates at the occurrences of B

The horizontal coordinate counts earlier A's and the vertical coordinate
counts later C's. Two cuts of a word give nested prefixes. Counting the
pairs across the first cut and across the second cut with first letter
in the intervening segment bounds the area of the two rectangles.
-/

namespace Dice

open Die

/-- The list retains repeated points, one per occurrence of B. -/
def points : Word → List (ℤ × ℤ)
  | [] => []
  | A :: w => (points w).map (fun p => (p.1 + 1, p.2))
  | B :: w => (0, w.count C) :: points w
  | C :: w => points w

private theorem point_at (u v : Word) :
    ((u.count A : ℤ), (v.count C : ℤ)) ∈ points (u ++ B :: v) := by
  induction u with
  | nil => simp [points]
  | cons x u ih =>
    cases x with
    | A =>
      rw [List.cons_append, points, List.mem_map]
      exact ⟨_, ih, by simp⟩
    | B => simp [points, ih]
    | C => simpa [List.count_cons, points] using ih

theorem point_iff {p : ℤ × ℤ} {w : Word} :
    p ∈ points w ↔ ∃ u v : Word, w = u ++ B :: v ∧
      p = ((u.count A : ℤ), (v.count C : ℤ)) := by
  constructor
  · intro hp
    induction w generalizing p with
    | nil => simp [points] at hp
    | cons x w ih =>
      cases x with
      | A =>
        rw [points, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        obtain ⟨u, v, rfl, rfl⟩ := ih hq
        exact ⟨A :: u, v, rfl, by simp⟩
      | B =>
        rw [points, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨[], w, rfl, by simp⟩
        · obtain ⟨u, v, rfl, rfl⟩ := ih hp
          exact ⟨B :: u, v, rfl, by simp⟩
      | C =>
        rw [points] at hp
        obtain ⟨u, v, rfl, rfl⟩ := ih hp
        exact ⟨C :: u, v, rfl, by simp⟩
  · rintro ⟨u, v, rfl, rfl⟩
    exact point_at u v

theorem points_length (w : Word) : (points w).length = w.count B := by
  induction w with
  | nil => simp [points]
  | cons x w ih => cases x <;> simp [points, ih]

theorem points_x (w : Word) : ((points w).map Prod.fst).sum = (wins A B w : ℤ) := by
  induction w with
  | nil => simp [points, wins]
  | cons x w ih =>
    cases x with
    | A =>
      rw [points, List.map_map]
      change ((points w).map (fun p => p.1 + 1)).sum = _
      rw [List.sum_map_add (f := Prod.fst) (g := fun _ => 1)]
      simp [List.map_const', List.sum_replicate, points_length, ih, wins, add_comm]
    | B => simp [points, wins, ih]
    | C => simp [points, wins, ih]

theorem points_y (w : Word) : ((points w).map Prod.snd).sum = (wins B C w : ℤ) := by
  induction w with
  | nil => simp [points, wins]
  | cons x w ih =>
    cases x with
    | A =>
      rw [points, List.map_map]
      change ((points w).map Prod.snd).sum = _
      simp [wins, ih]
    | B => simp [points, wins, ih]
    | C => simp [points, wins, ih]

private theorem point_cut {w : Word} {p : ℤ × ℤ} (hp : p ∈ points w) :
    ∃ u v : Word, w = u ++ v ∧ p = ((u.count A : ℤ), (v.count C : ℤ)) := by
  obtain ⟨u, v, rfl, rfl⟩ := point_iff.mp hp
  exact ⟨u, B :: v, rfl, by simp⟩

private theorem area_ordered (u t v : Word) {p q : ℤ × ℤ}
    (hp : p = ((u.count A : ℤ), ((t ++ v).count C : ℤ)))
    (hq : q = (((u ++ t).count A : ℤ), (v.count C : ℤ))) :
    p.1*p.2 + q.1*q.2 - min p.1 q.1 * min p.2 q.2 ≤ (wins A C (u ++ (t ++ v)) : ℤ) := by
  subst p q
  simp only [List.count_append, wins_append, Nat.cast_add, Nat.cast_mul]
  rw [min_eq_left (by omega), min_eq_right (by omega)]
  linarith only [Int.natCast_nonneg (wins A C u), Int.natCast_nonneg (wins A C t),
    Int.natCast_nonneg (wins A C v)]

/-- The area covered by any two corner rectangles counts distinct AC pairs. -/
theorem points_area {w : Word} {p q : ℤ × ℤ} (hp : p ∈ points w) (hq : q ∈ points w) :
    p.1*p.2 + q.1*q.2 - min p.1 q.1 * min p.2 q.2 ≤ (wins A C w : ℤ) := by
  obtain ⟨u, v, hu, hp'⟩ := point_cut hp
  obtain ⟨u', v', hu', hq'⟩ := point_cut hq
  rcases List.append_eq_append_iff.mp (hu.symm.trans hu') with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · rw [hu]
    exact area_ordered u t v' hp' hq'
  · rw [hu', add_comm, min_comm p.1 q.1, min_comm p.2 q.2]
    exact area_ordered u' t v hq' hp'

end Dice
