import Mathlib.Tactic.Linarith

/-!
The integer rigidity argument for the two rectangles. All products are
formed in the integers, including the signed expression for excess area.
-/

namespace Dice

/-- The original bound on the excess implies the larger permitted range. -/
theorem original_gap {n k s : ℤ} (hn : n > k) (hk : k ≥ 8)
    (hs : s = n^2 - n*k - k^2) (hs1 : 1 ≤ s) (hs8 : 8*s ≤ k) :
    s < k-(n-k) := by
  by_contra! h
  linarith only [hs, hs8, hk, mul_nonneg (show 0 ≤ 4*n-7*k by omega)
    (show 0 ≤ 4*n+3*k by omega), mul_nonneg (show 0 ≤ k by omega)
    (show 0 ≤ k-1 by omega)]

/-- Size bounds for the short side and the allowed excess area. -/
theorem rigidity_bounds {n k s : ℤ} (hn : n > k) (hk : k ≥ 8)
    (hs : s = n^2 - n*k - k^2) (hs1 : 1 ≤ s) (hsGap : s < k-(n-k)) :
    k + 1 ≤ 2*(n-k) ∧ n-k < k ∧ s+1 < n-k := by
  have h₁ : k + 1 ≤ 2*(n-k) := by
    by_contra! h
    have hh : 0 ≤ k - 2*(n-k) := by omega
    linarith only [hs, hs1, mul_nonneg hh (show 0 ≤ k+(n-k) by omega),
      mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ n-k by omega), sq_nonneg (n-k)]
  exact ⟨h₁, by omega, by omega⟩

/-- Order the protruding sides so that c is smaller. If c falls short of r,
two lower bounds for the sum of the deficits give first c ≤ s and then
k − r ≤ s. -/
private theorem short_side {k r s a b c d : ℤ} (hk : k ≥ 8)
    (hs : s = r^2 + k*r - k^2) (hsGap : s < k-r)
    (hr : s+1 < r) (hrk : r < k) (hak : a ≤ k) (hdk : d ≤ k)
    (hc : 1 ≤ c) (hcb : c ≤ b) (hbr : b ≤ r)
    (hprod : a*d ≤ b*c) (harea : k*(b+c) - a*b - a*d - c*d ≤ s) :
    c = r := by
  by_contra h
  have hk₀ : 0 ≤ k := by omega
  have hc₀ : 0 ≤ c := by omega
  have hl : k^2 - k*((k-a)+(k-d)) ≤ a*d := by
    linarith only [mul_nonneg (sub_nonneg.mpr hak) (sub_nonneg.mpr hdk)]
  have hu : c*((k-a)+(k-d)-b) ≤ s := by
    linarith only [harea, hprod, mul_nonneg (sub_nonneg.mpr hcb) (sub_nonneg.mpr hak)]
  have ht : r+1 ≤ (k-a)+(k-d) := by
    by_contra! hlt
    have hbc := mul_le_mul hbr (show c ≤ r-1 by omega) hc₀ (show 0 ≤ r by omega)
    linarith only [hl, hprod, hbc, hs, hr,
      mul_le_mul_of_nonneg_left (show (k-a)+(k-d) ≤ r by omega) hk₀]
  have hcs : c ≤ s := by
    linarith only [hu, mul_nonneg hc₀ (show 0 ≤ (k-a)+(k-d)-b-1 by omega)]
  have ht' : k-c+1 ≤ (k-a)+(k-d) := by
    by_contra! hlt
    linarith only [hl, hprod, mul_lt_mul_of_pos_right (hbr.trans_lt hrk) (show 0 < c by omega),
      mul_le_mul_of_nonneg_left (show (k-a)+(k-d) ≤ k-c by omega) hk₀]
  linarith only [hu, hsGap, mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ k-r-c by omega),
    mul_le_mul_of_nonneg_left (show k-r-c+1 ≤ (k-a)+(k-d)-b by omega) hc₀]

/-- Once both protruding sides are maximal, the two deficits sum to r.
Their product is too small for both of them to be positive. -/
private theorem endpoints {k r s a d : ℤ} (hk : k ≥ 8)
    (hs : s = r^2 + k*r - k^2) (hs1 : 1 ≤ s) (hr : s+1 < r) (hrk : r < k)
    (hak : a ≤ k) (hdk : d ≤ k) (hprod : a*d ≤ r*r)
    (harea : k*(r+r) - a*r - a*d - r*d ≤ s) :
    (a = k ∧ d = k-r) ∨ (a = k-r ∧ d = k) := by
  have hlow : r ≤ (k-a)+(k-d) := by
    by_contra! h
    have hh : (k-a)+(k-d) ≤ r-1 := by omega
    linarith only [hprod, hs, hr, hrk,
      mul_nonneg (sub_nonneg.mpr hak) (sub_nonneg.mpr hdk),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ k by omega)]
  have hhigh : (k-a)+(k-d) ≤ r := by
    by_contra! h
    have hh : r+1 ≤ (k-a)+(k-d) := by omega
    linarith only [hprod, harea, hr, mul_le_mul_of_nonneg_left hh (show 0 ≤ r by omega)]
  have hsum := le_antisymm hhigh hlow
  have hsmall : (k-a)*(k-d) ≤ s := by
    linarith only [hprod, hs, congrArg (fun t : ℤ => k*t) hsum]
  by_cases ha : a = k
  · exact Or.inl ⟨ha, by omega⟩
  by_cases hd : d = k
  · exact Or.inr ⟨by omega, hd⟩
  linarith only [hsum, hsmall, hr,
    mul_nonneg (show 0 ≤ k-a-1 by omega) (show 0 ≤ k-d-1 by omega)]

/-- Rigidity of the two crossing rectangles under the integer area bound. -/
theorem rigidity_arith {n k s a b c d : ℤ} (hn : n > k) (hk : k ≥ 8)
    (hs : s = n^2 - n*k - k^2) (hs1 : 1 ≤ s) (hsGap : s < k-(n-k))
    (_ha : 1 ≤ a) (hak : a ≤ k) (hb : 1 ≤ b) (hbr : b ≤ n-k)
    (hc : 1 ≤ c) (hcr : c ≤ n-k) (_hd : 1 ≤ d) (hdk : d ≤ k)
    (hprod : a*d ≤ b*c) (harea : k*(b+c) - a*b - a*d - c*d ≤ s) :
    b = n-k ∧ c = n-k ∧ ((a = k ∧ d = k-(n-k)) ∨ (a = k-(n-k) ∧ d = k)) := by
  obtain ⟨_, hrk, hsr⟩ := rigidity_bounds hn hk hs hs1 hsGap
  have hs' : s = (n-k)^2 + k*(n-k) - k^2 := by linarith only [hs]
  have hbc : b = n-k ∧ c = n-k := by
    rcases le_total c b with h | h
    · have hh := short_side hk hs' hsGap hsr hrk hak hdk hc h hbr hprod harea
      omega
    · have hh := short_side hk hs' hsGap hsr hrk hdk hak hb h hcr
        (by linarith only [hprod]) (by linarith only [harea])
      omega
  obtain ⟨rflb, rflc⟩ := hbc
  subst b c
  exact ⟨rfl, rfl, endpoints hk hs' hs1 hsr hrk hak hdk hprod harea⟩

end Dice
