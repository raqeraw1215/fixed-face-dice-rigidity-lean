import Dice.Words
import Dice.Coordinates
import Dice.Geometry
import Dice.Blocks

/-!
# Recovery of the block in the chosen orientation

The two forbidden corners would force B to be the first or last letter.
Thus the rectangle lemma applies directly when neither end is B.
-/

namespace Dice
open Die

private theorem starts_B {u v : Word} (ha : u.count A = 0) (hc : u.count C = 0) :
    (u ++ B :: v).head? = some B := by
  cases u with
  | nil => rfl
  | cons x u => cases x <;> simp_all

private theorem corners_in_box {n : ℕ} {w : Word} (hf : Faces n w) :
    ∀ p ∈ points w, 0 ≤ p.1 ∧ p.1 ≤ (n : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (n : ℤ) := by
  intro p hp
  obtain ⟨u, v, rfl, rfl⟩ := point_iff.mp hp
  obtain ⟨ha, _, hc⟩ := hf
  simp at ha hc
  dsimp
  omega

private theorem no_end_corner {n : ℕ} {w : Word} (hf : Faces n w) (hi : Interior w) :
    ∀ p ∈ points w, p ≠ (0, (n : ℤ)) ∧ p ≠ ((n : ℤ), 0) := by
  intro p hp
  obtain ⟨u, v, rfl, rfl⟩ := point_iff.mp hp
  obtain ⟨ha, _, hc⟩ := hf
  simp at ha hc
  constructor
  · intro h
    simp at h
    exact hi.1 (starts_B (by omega) (by omega))
  · intro h
    simp at h
    apply hi.2
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact starts_B (by rw [List.count_reverse]; omega) (by rw [List.count_reverse]; omega)

/-- If neither end letter is B, the score inequalities force one central
block of B's and at most s additional AC pairs outside the block. -/
theorem interior_form {n k s : ℕ} {w : Word} (h : Parameters n k s)
    (hf : Faces n w) (hi : Interior w) (hl : n*k ≤ L w) :
    ∃ t ≤ s, Form n k t w := by
  have ha := hf.1
  have hb := hf.2.1
  have hc := hf.2.2
  obtain ⟨hab, hbc, hca⟩ : n*k ≤ wins A B w ∧ n*k ≤ wins B C w ∧ n*k ≤ wins C A w := by
    simpa only [L, le_min_iff] using hl
  have hac : wins A C w ≤ k^2 + s := by
    have he := complement w
    rw [ha, hc, ← sq] at he
    have := h.eqn
    omega
  have hall : ∀ p ∈ points w, p = ((k : ℤ), (k : ℤ)) := by
    apply points_rigid (by exact_mod_cast h.nk) (by exact_mod_cast h.k8)
      h.eq_int (by exact_mod_cast h.pos) h.gap_int
      (by rw [points_length, hb]) (corners_in_box hf)
    · rw [points_x]
      exact_mod_cast hab
    · rw [points_y]
      exact_mod_cast hbc
    · intro p hp q hq
      exact le_trans (points_area hp hq) (by exact_mod_cast hac)
    · exact no_end_corner hf hi
  obtain ⟨u, v, hw, ua, uc, ub, va, vc, vb⟩ :=
    split_block (k := k) (lt_of_le_of_lt (Nat.zero_le k) h.nk) ha hb hc (by
      intro u v hw
      have he := hall _ (point_iff.mpr ⟨u, v, hw, rfl⟩)
      simpa using he)
  have hform : Form n k (wins A C u + wins A C v) w :=
    ⟨u, v, hw, ua, uc, ub, va, vc, vb, rfl⟩
  have he := (form_counts h.nk.le hform).2.2.2
  exact ⟨_, by omega, hform⟩

end Dice
