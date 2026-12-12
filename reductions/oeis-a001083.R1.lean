import OMAStatements.S_oeis_a001083

-- Reduction oeis-a001083.R1 of A001083: Length of one version of Kolakoski sequence {A000002(i)} at n-th growth stage.
-- Credit: @para1lel
-- Bound successive normalized increments by the prefix discrepancy.

namespace OMA.R_oeis_a001083_R1

open Filter Topology
open OMA.S_oeis_a001083 (IsKolakoski S a)

/-- A subgeometric discrepancy bound at the successive growth-stage prefixes. -/
def H1 : Prop := ∀ K : ℕ → ℕ, IsKolakoski K → ∀ n : ℕ,
  |(S K (a K (n + 3)) : ℝ) - (3 / 2 : ℝ) * a K (n + 3)| ≤ (5 / 4 : ℝ) ^ n

/-- The single finite-stage value published in the OEIS table. -/
def H2 : Prop := ∀ K : ℕ → ℕ, IsKolakoski K → a K 102 = 532329637135234862

theorem growth_increment (K : ℕ → ℕ) (n : ℕ) :
    (a K (n + 4) : ℝ) / (3 / 2 : ℝ) ^ (n + 4) -
      (a K (n + 3) : ℝ) / (3 / 2 : ℝ) ^ (n + 3) =
    ((S K (a K (n + 3)) : ℝ) - (3 / 2 : ℝ) * a K (n + 3)) /
      (3 / 2 : ℝ) ^ (n + 4) := by
  rw [show a K (n + 4) = S K (a K (n + 3)) by rfl]
  rw [show (3 / 2 : ℝ) ^ (n + 4) = (3 / 2 : ℝ) ^ (n + 3) * (3 / 2) from pow_succ _ _]
  have hp : (3 / 2 : ℝ) ^ (n + 3) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001083.main := by
  intro hbound hanchor K hK
  let f (n : ℕ) : ℝ := (a K (n + 3) : ℝ) / (3 / 2 : ℝ) ^ (n + 3)
  have hstep (n : ℕ) : dist (f n) (f (n + 1)) ≤ (2 / 3 : ℝ) ^ 4 * (5 / 6 : ℝ) ^ n := by
    rw [Real.dist_eq, abs_sub_comm]
    change |(a K (n + 4) : ℝ) / (3 / 2 : ℝ) ^ (n + 4) -
      (a K (n + 3) : ℝ) / (3 / 2 : ℝ) ^ (n + 3)| ≤ _
    rw [growth_increment, abs_div, abs_of_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) ^ (n + 4))]
    calc
      _ ≤ (5 / 4 : ℝ) ^ n / (3 / 2 : ℝ) ^ (n + 4) :=
        div_le_div_of_nonneg_right (hbound K hK n) (by positivity)
      _ = (2 / 3 : ℝ) ^ 4 * (5 / 6 : ℝ) ^ n := by
        rw [pow_add, div_mul_eq_div_div, ← div_pow, div_eq_mul_inv, mul_comm, ← inv_pow]
        norm_num
  have hr : (5 / 6 : ℝ) < 1 := by norm_num
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (5 / 6) ((2 / 3) ^ 4) hr hstep)
  have htail := dist_le_of_le_geometric_of_tendsto (5 / 6) ((2 / 3) ^ 4) hr hstep hc 99
  have hf : f 99 = (532329637135234862 : ℝ) / (3 / 2 : ℝ) ^ 102 := by
    change (a K 102 : ℝ) / (3 / 2 : ℝ) ^ 102 = _
    rw [hanchor K hK]
    norm_num
  rw [hf, Real.dist_eq, abs_le] at htail
  have hlo : (0.5819 : ℝ) ≤ 532329637135234862 / (3 / 2 : ℝ) ^ 102 -
      (2 / 3 : ℝ) ^ 4 * (5 / 6 : ℝ) ^ (99 : ℕ) / (1 - 5 / 6) := by norm_num
  have hhi : (532329637135234862 : ℝ) / (3 / 2 : ℝ) ^ 102 +
      (2 / 3 : ℝ) ^ 4 * (5 / 6 : ℝ) ^ (99 : ℕ) / (1 - 5 / 6) ≤ 0.5820 := by norm_num
  exact ⟨c, by linarith only [hlo, htail.2], by linarith only [hhi, htail.1],
    (tendsto_add_atTop_iff_nat 3).1 hc⟩

end OMA.R_oeis_a001083_R1
