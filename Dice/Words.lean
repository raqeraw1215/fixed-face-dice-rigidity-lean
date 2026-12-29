import Dice.Basic
import Dice.Arithmetic
import Mathlib.Tactic.FinCases

namespace Dice
open Die

/-- Three equally large, labelled sets of ranks. -/
def Faces (n : ℕ) (w : Word) : Prop :=
  w.count A = n ∧ w.count B = n ∧ w.count C = n

def L (w : Word) : ℕ := min (wins A B w) (min (wins B C w) (wins C A w))

def Balanced (w : Word) : Prop :=
  wins A B w = wins B C w ∧ wins B C w = wins C A w

/-- The equation is written without truncated subtraction. -/
structure Parameters (n k s : ℕ) : Prop where
  nk : n > k
  k8 : 8 ≤ k
  eqn : n^2 = n*k + k^2 + s
  pos : 1 ≤ s
  gap : s + n < 2*k

variable {n k s t : ℕ} {w : Word}

theorem Parameters.eq_int (h : Parameters n k s) :
    (s : ℤ) = (n : ℤ)^2 - (n : ℤ)*k - (k : ℤ)^2 := by
  have he : (n : ℤ)^2 = (n : ℤ)*k + (k : ℤ)^2 + s := by exact_mod_cast h.eqn
  linarith

theorem Parameters.gap_int (h : Parameters n k s) :
    (s : ℤ) < (k : ℤ)-((n : ℤ)-k) := by
  have := h.gap
  omega

/-- A sufficient condition using only k and s. -/
theorem of_eight (hn : n > k) (hk : 8 ≤ k) (he : n^2 = n*k + k^2 + s)
    (hp : 1 ≤ s) (hb : 8*s ≤ k) : Parameters n k s := by
  refine ⟨hn,hk,he,hp,?_⟩
  have he' : (n : ℤ)^2 = (n : ℤ)*k + (k : ℤ)^2 + s := by exact_mod_cast he
  have hg := original_gap (n := n) (k := k) (s := s) (by omega) (by omega)
    (by linarith) (by omega) (by omega)
  omega

theorem Parameters.room (h : Parameters n k s) : s < k ∧ s < n-k := by
  obtain ⟨_, _, hr⟩ := rigidity_bounds (by exact_mod_cast h.nk) (by exact_mod_cast h.k8)
    h.eq_int (by exact_mod_cast h.pos) h.gap_int
  have := h.gap
  have := h.nk
  have := h.pos
  omega

/-- The three cyclic changes of labels never move a position. -/
def turn : Die → Die | A => B | B => C | C => A

def rot (w : Word) := w.map turn

def orient (i : Fin 3) (w : Word) : Word :=
  if i = 0 then w else if i = 1 then rot w else rot (rot w)

theorem rot_three (w : Word) : rot (rot (rot w)) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change turn (turn (turn a)) :: rot (rot (rot w)) = _
    rw [ih]
    cases a <;> rfl

theorem rot_count (X : Die) (w : Word) : (rot w).count (turn X) = w.count X := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (turn a :: rot w).count _ = _
    rw [List.count_cons, List.count_cons, ih]
    cases a <;> cases X <;> rfl

theorem rot_wins (X Y : Die) (w : Word) :
    wins (turn X) (turn Y) (rot w) = wins X Y w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change wins _ _ (turn a :: rot w) = _
    rw [wins, wins, ih, rot_count]
    cases a <;> cases X <;> rfl

theorem rot_spec (n : ℕ) (w : Word) : (Faces n (rot w) ↔ Faces n w) ∧
    L (rot w) = L w ∧ (Balanced (rot w) ↔ Balanced w) := by
  have hA : (rot w).count A = w.count C := rot_count C w
  have hB : (rot w).count B = w.count A := rot_count A w
  have hC : (rot w).count C = w.count B := rot_count B w
  have hab : wins A B (rot w) = wins C A w := rot_wins C A w
  have hbc : wins B C (rot w) = wins A B w := rot_wins A B w
  have hca : wins C A (rot w) = wins B C w := rot_wins B C w
  simp only [Faces, L, Balanced, hA, hB, hC, hab, hbc, hca]
  omega

theorem orient_spec (i : Fin 3) (n : ℕ) (w : Word) : (Faces n (orient i w) ↔ Faces n w) ∧
    L (orient i w) = L w ∧ (Balanced (orient i w) ↔ Balanced w) := by
  have h := rot_spec n w
  have g := rot_spec n (rot w)
  unfold orient
  split
  · exact ⟨Iff.rfl, rfl, Iff.rfl⟩
  split
  · exact h
  · exact ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩

def Interior (w : Word) : Prop := w.head? ≠ some B ∧ w.reverse.head? ≠ some B

private theorem avoid (x y : Option Die) :
    (x ≠ some B ∧ y ≠ some B) ∨
    (x.map turn ≠ some B ∧ y.map turn ≠ some B) ∨
    ((x.map turn).map turn ≠ some B ∧ (y.map turn).map turn ≠ some B) := by
  cases x with
  | none => cases y with
    | none => decide
    | some a => cases a <;> decide
  | some a =>
    cases y with
    | none => cases a <;> decide
    | some b => cases a <;> cases b <;> decide

theorem interior_orientation (w : Word) : ∃ i, Interior (orient i w) := by
  rcases avoid w.head? w.reverse.head? with h | h | h
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    change Interior (rot w)
    simpa only [Interior, rot, ← List.map_reverse, List.head?_map] using h
  · refine ⟨2, ?_⟩
    change Interior (rot (rot w))
    simpa only [Interior, rot, ← List.map_reverse, List.head?_map] using h

theorem complement (w : Word) : wins A C w + wins C A w = w.count A * w.count C := by
  induction w with
  | nil => simp [wins]
  | cons a w ih =>
    cases a <;> simp [wins, add_mul, mul_add] <;> omega

/-- A block decomposition with exact internal inversion count t. -/
def Form (n k t : ℕ) (w : Word) : Prop :=
  ∃ u v : Word, w = u ++ List.replicate n B ++ v ∧
    u.count A = k ∧ u.count C = n-k ∧ u.count B = 0 ∧
    v.count A = n-k ∧ v.count C = k ∧ v.count B = 0 ∧
    wins A C u + wins A C v = t

private theorem wins_zero (X Y : Die) (w : Word) (h : w.count X = 0 ∨ w.count Y = 0) :
    wins X Y w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hh : w.count X = 0 ∨ w.count Y = 0 := by
      rcases h with h | h
      · left
        simp only [List.count_cons] at h
        omega
      · right
        simp only [List.count_cons] at h
        omega
    rw [wins, ih hh, add_zero]
    split
    · subst a
      have hh : (X :: w).count Y = 0 := by simpa using h
      rw [List.count_cons] at hh
      omega
    · rfl

theorem form_counts (hk : k ≤ n) (hf : Form n k t w) :
    Faces n w ∧ wins A B w = n*k ∧ wins B C w = n*k ∧ wins A C w = k^2+t := by
  obtain ⟨u,v,rfl,ua,uc,ub,va,vc,vb,ht⟩ := hf
  have ra : (List.replicate n B).count A = 0 := by simp [List.count_replicate]
  have rc : (List.replicate n B).count C = 0 := by simp [List.count_replicate]
  have rb : (List.replicate n B).count B = n := by simp
  simp only [Faces, wins_append, List.count_append, ra, rb, rc, ua, uc, ub, va, vc, vb,
    wins_zero A B u (.inr ub), wins_zero B C u (.inl ub), wins_zero A B v (.inr vb),
    wins_zero B C v (.inl vb), wins_zero A B _ (.inl ra), wins_zero B C _ (.inr rc),
    wins_zero A C _ (.inl ra)]
  refine ⟨⟨by omega, by omega, by omega⟩, by ring, by ring, ?_⟩
  rw [← ht]
  ring

end Dice
