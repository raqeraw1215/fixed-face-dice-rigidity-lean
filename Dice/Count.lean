import Dice.Words
import Dice.Partitions

/-!
The middle n ranks determine the orientation. With that orientation
fixed, the two outside words can be recovered by splitting at rank n.
-/
namespace Dice
open Die

variable {n k s t t' : ℕ} {w : Word} {i j : Fin 3}

private theorem middle (h : Parameters n k s) (hf : Form n k t w) :
    (w.drop n).head? = some B := by
  obtain ⟨u,v,rfl,ua,uc,ub,_⟩ := hf
  have nk := h.nk
  have hu : u.length = n := by rw [word_length, ua, uc, ub]; omega
  rw [List.append_assoc, show List.drop n (u ++ (List.replicate n B ++ v)) =
    List.replicate n B ++ v by rw [← hu]; exact List.drop_left]
  cases n with
  | zero => omega
  | succ m => rw [List.replicate_succ]; rfl

private def twist (i : Fin 3) (x : Option Die) :=
  if i = 0 then x else if i = 1 then x.map turn else (x.map turn).map turn

private theorem mid_orient (i : Fin 3) (w : Word) (n : ℕ) :
    ((orient i w).drop n).head? = twist i (w.drop n).head? := by
  simp only [orient, twist, rot]
  split
  · rfl
  split <;> simp only [← List.map_drop, List.head?_map]

private theorem twist_unique (x : Option Die) (i j : Fin 3)
    (hi : twist i x = some B) (hj : twist j x = some B) : i = j := by
  have h : ∀ (a b : Fin 3) (z : Die), twist a (some z) = some B →
      twist b (some z) = some B → a = b := by
    intro a b z
    fin_cases a <;> fin_cases b <;> cases z <;> decide
  cases x with
  | none => fin_cases i <;> simp [twist] at hi
  | some z => exact h i j z hi hj

/-- Two normal descriptions must use the same cyclic change and the same area. -/
theorem unique_form (h : Parameters n k s) (_ht : t ≤ s) (_ht' : t' ≤ s)
    (hi : Form n k t (orient i w)) (hj : Form n k t' (orient j w)) :
    i = j ∧ t = t' := by
  have ai := middle h hi
  have aj := middle h hj
  rw [mid_orient] at ai aj
  have hij := twist_unique _ _ _ ai aj
  subst j
  have ci := (form_counts h.nk.le hi).2.2.2
  have cj := (form_counts h.nk.le hj).2.2.2
  exact ⟨rfl, by omega⟩

private def undo (i : Fin 3) (w : Word) : Word :=
  if i = 0 then w else if i = 1 then rot (rot w) else rot w

private theorem orient_undo (i : Fin 3) (w : Word) : orient i (undo i w) = w := by
  fin_cases i
  · rfl
  · exact rot_three w
  · exact rot_three w

private theorem undo_orient (i : Fin 3) (w : Word) : undo i (orient i w) = w := by
  fin_cases i
  · rfl
  · exact rot_three w
  · exact rot_three w

private def assemble (n : ℕ) (q : Word × Word) := q.1 ++ List.replicate n B ++ q.2

theorem form_assemble (b : BlockPair k (n-k) t) : Form n k t (assemble n b.val) :=
  ⟨b.val.1, b.val.2, rfl, b.property⟩

private theorem assemble_inj (a b : BlockPair k (n-k) t)
    (he : assemble n a.val = assemble n b.val) : a = b := by
  have ll : a.val.1.length = b.val.1.length := by
    rw [word_length, word_length, a.property.1, a.property.2.1, a.property.2.2.1,
      b.property.1, b.property.2.1, b.property.2.2.1]
  simp only [assemble, List.append_assoc] at he
  obtain ⟨e,f⟩ := List.append_inj he ll
  exact Subtype.ext (Prod.ext e (List.append_cancel_left f))

private abbrev Oriented (n k t : ℕ) :=
  {w : Word // ∃ i : Fin 3, Form n k t (orient i w)}

private def encode (n k t : ℕ) (x : Fin 3 × BlockPair k (n-k) t) : Oriented n k t :=
  ⟨undo x.1 (assemble n x.2.val), x.1, by rw [orient_undo]; exact form_assemble x.2⟩

private theorem encode_bijective (h : Parameters n k s) (ht : t ≤ s) :
    Function.Bijective (encode n k t) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    have eq : undo i (assemble n a.val) = undo j (assemble n b.val) := congrArg Subtype.val e
    have ha : Form n k t (orient i (undo i (assemble n a.val))) := by
      rw [orient_undo]; exact form_assemble a
    have hb : Form n k t (orient j (undo i (assemble n a.val))) := by
      rw [eq, orient_undo]; exact form_assemble b
    obtain ⟨rfl,_⟩ := unique_form h ht ht ha hb
    have e' := congrArg (orient i) eq
    rw [orient_undo, orient_undo] at e'
    rw [assemble_inj a b e']
  · rintro ⟨w,i,u,v,he,hp⟩
    refine ⟨⟨i, ⟨(u,v),hp⟩⟩, Subtype.ext ?_⟩
    change undo i (u ++ List.replicate n B ++ v) = w
    rw [← he, undo_orient]

theorem finite_form (h : Parameters n k s) (ht : t ≤ s) :
    Finite {w : Word // ∃ i : Fin 3, Form n k t (orient i w)} :=
  Finite.of_surjective _ (encode_bijective h ht).2

/-- The count at each fixed internal area, with labels retained. -/
theorem card_form (h : Parameters n k s) (ht : t ≤ s) :
    Nat.card {w : Word // ∃ i : Fin 3, Form n k t (orient i w)} =
      3 * ∑ j ∈ Finset.range (t+1), p j * p (t-j) := by
  have e := Equiv.ofBijective _ (encode_bijective h ht)
  change Nat.card (Oriented n k t) = _
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin,
    card_blockPair (ht.trans h.room.1.le) (ht.trans h.room.2.le)]

end Dice
