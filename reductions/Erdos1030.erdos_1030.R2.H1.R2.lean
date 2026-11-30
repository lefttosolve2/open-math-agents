import OMAReductions.R_Erdos1030_erdos_1030_R2

namespace OMA.R_Erdos1030_erdos_1030_R2_H1_R2

open Filter SimpleGraph
open scoped Topology Classical

def H1 : Prop :=
  ∀ width : ℕ, ∀ error : ℝ, 0 < error → ∀ᶠ row : ℕ in atTop,
    let growth := fun column : ℕ => Real.log
      ((classicalRamsey (row + 1) column : ℝ) / (classicalRamsey row column : ℝ))
    ∀ column : ℕ, row ≤ column + width → column < row →
      growth (column + 2) - 2 * growth (column + 1) + growth column ≤ error

def H2 : Prop :=
  ∀ width : ℕ, ∀ error : ℝ, 0 < error → ∀ᶠ row : ℕ in atTop,
    let growth := fun column : ℕ => Real.log
      ((classicalRamsey (row + 1) column : ℝ) / (classicalRamsey row column : ℝ))
    ∀ column : ℕ, row ≤ column → column < row + width →
      growth (column + 2) - 2 * growth (column + 1) + growth column ≤ error

theorem threshold_eq (red blue : ℕ) :
    classicalRamsey red blue = sInf {size | ∀ graph : SimpleGraph (Fin size),
      ¬ (graph.CliqueFree red ∧ graphᶜ.CliqueFree blue)} := by
  simp only [classicalRamsey, graphRamsey, not_and_or, not_cliqueFree_iff_top_isContained]

theorem forces_at (red blue : ℕ) : ∀ graph : SimpleGraph (Fin (classicalRamsey red blue)),
    ¬ (graph.CliqueFree red ∧ graphᶜ.CliqueFree blue) := by
  rw [threshold_eq]
  let sizes : Set ℕ := {size | ∀ graph : SimpleGraph (Fin size),
    ¬ (graph.CliqueFree red ∧ graphᶜ.CliqueFree blue)}
  have existsSize : sizes.Nonempty :=
    ⟨_, OMA.R_Erdos1030_erdos_1030_R2.forcesClique_choose_offdiag red blue⟩
  exact (Nat.sInf_mem existsSize : sInf sizes ∈ sizes)

theorem threshold_upper {red blue size : ℕ}
    (bound : ∀ graph : SimpleGraph (Fin size), ¬ (graph.CliqueFree red ∧ graphᶜ.CliqueFree blue)) :
    classicalRamsey red blue ≤ size := by
  rw [threshold_eq]
  exact Nat.sInf_le bound

theorem threshold_symmetry (red blue : ℕ) : classicalRamsey red blue = classicalRamsey blue red := by
  apply le_antisymm <;> apply threshold_upper <;> intro graph bad
  · exact forces_at blue red graphᶜ ⟨bad.2, by simpa using bad.1⟩
  · exact forces_at red blue graphᶜ ⟨bad.2, by simpa using bad.1⟩

theorem threshold_mono {small large : ℕ} (ordered : small ≤ large) (blue : ℕ) :
    classicalRamsey small blue ≤ classicalRamsey large blue := by
  apply threshold_upper
  intro graph bad
  exact forces_at large blue graph ⟨CliqueFree.mono ordered bad.1, bad.2⟩

theorem threshold_pos {red blue : ℕ} (redPos : 0 < red) (bluePos : 0 < blue) :
    0 < classicalRamsey red blue := by
  apply OMA.R_Erdos1030_erdos_1030_R2.lt_classicalRamsey_of_cliqueFree
  exact ⟨(⊥ : SimpleGraph (Fin 0)), cliqueFree_of_card_lt (by simpa using redPos),
    cliqueFree_of_card_lt (by simpa using bluePos)⟩

theorem degree_bound {size red blue : ℕ} (graph : SimpleGraph (Fin size)) (vertex : Fin size)
    [Fintype (graph.neighborSet vertex)]
    (redFree : graph.CliqueFree (red + 1)) (blueFree : graphᶜ.CliqueFree blue) :
    graph.degree vertex < classicalRamsey red blue := by
  classical
  let neighborhood := graph.neighborSet vertex
  let induced := graph.induce neighborhood
  have redLocal : induced.CliqueFree red := by
    apply (graph.cliqueFree_induce_iff neighborhood red).2
    have whole : graph.CliqueFreeOn Set.univ (red + 1) := redFree.cliqueFreeOn
    simpa [neighborhood] using
      CliqueFreeOn.of_succ (G := graph) (a := vertex) whole (Set.mem_univ vertex)
  let inclusion : induced ↪g graph := Embedding.comap (.subtype _) graph
  have blueLocal : inducedᶜ.CliqueFree blue := blueFree.comap inclusion.complEquiv.isContained
  let numbering := (Fintype.equivFin neighborhood).symm.toEmbedding
  let reindexed := induced.comap numbering
  let embedding : reindexed ↪g induced := Embedding.comap numbering induced
  rw [← graph.card_neighborSet_eq_degree vertex]
  exact OMA.R_Erdos1030_erdos_1030_R2.lt_classicalRamsey_of_cliqueFree
    ⟨reindexed, redLocal.comap embedding.isContained, blueLocal.comap embedding.complEquiv.isContained⟩

theorem diagonal_upper {row : ℕ} (rowPos : 0 < row) :
    classicalRamsey (row + 1) (row + 1) ≤ 2 * classicalRamsey row (row + 1) := by
  classical
  apply threshold_upper
  intro graph bad
  have offPos : 0 < classicalRamsey row (row + 1) := threshold_pos rowPos (Nat.zero_lt_succ row)
  let vertex : Fin (2 * classicalRamsey row (row + 1)) := ⟨0, Nat.mul_pos (by decide) offPos⟩
  have redSmall := degree_bound graph vertex bad.1 bad.2
  have blueSmall := degree_bound graphᶜ vertex bad.2 (by simpa using bad.1)
  rw [graph.degree_compl vertex, Fintype.card_fin] at blueSmall
  omega

theorem growth_nonneg {row column : ℕ} (rowPos : 0 < row) (columnPos : 0 < column) :
    0 ≤ Real.log ((classicalRamsey (row + 1) column : ℝ) / (classicalRamsey row column : ℝ)) := by
  apply Real.log_nonneg
  apply (one_le_div (by exact_mod_cast threshold_pos rowPos columnPos)).2
  exact_mod_cast threshold_mono (Nat.le_succ row) column

theorem growth_ceiling {row : ℕ} (rowPos : 0 < row) :
    Real.log ((classicalRamsey (row + 1) (row + 1) : ℝ) /
      (classicalRamsey row (row + 1) : ℝ)) ≤ Real.log 2 := by
  have denominator : 0 < (classicalRamsey row (row + 1) : ℝ) := by
    exact_mod_cast threshold_pos rowPos (Nat.zero_lt_succ row)
  have numerator : 0 < (classicalRamsey (row + 1) (row + 1) : ℝ) := by
    exact_mod_cast threshold_pos (Nat.zero_lt_succ row) (Nat.zero_lt_succ row)
  apply Real.log_le_log (div_pos numerator denominator)
  apply (div_le_iff₀ denominator).2
  exact_mod_cast diagonal_upper rowPos

theorem discrete_taylor (values : ℕ → ℝ) (width : ℕ) (error : ℝ)
    (curvature : ∀ index < width,
      values (index + 2) - 2 * values (index + 1) + values index ≤ error) :
    values (width + 1) - values width ≤ values 1 - values 0 + width * error ∧
    values (width + 1) - values 1 ≤ width * (values 1 - values 0) +
      (width : ℝ) * (width + 1) / 2 * error := by
  induction width with
  | zero => simp
  | succ width previous =>
    obtain ⟨slope, total⟩ := previous (fun index bound => curvature index (by omega))
    have increment := curvature width (by omega)
    push_cast
    constructor <;> nlinarith

theorem window_bound (values : ℕ → ℝ) (row width : ℕ) (error ceiling : ℝ)
    (fits : width ≤ row) (center : values (row + 1) ≤ ceiling)
    (leftEnd : 0 ≤ values (row - width)) (rightEnd : 0 ≤ values (row + width + 1))
    (left : ∀ column, row ≤ column + width → column < row →
      values (column + 2) - 2 * values (column + 1) + values column ≤ error)
    (right : ∀ column, row ≤ column → column < row + width →
      values (column + 2) - 2 * values (column + 1) + values column ≤ error) :
    (width : ℝ) * |values (row + 1) - values row| ≤
      ceiling + (width : ℝ) * (width + 1) / 2 * error := by
  have forward := (discrete_taylor (fun index => values (row + index)) width error (by
    intro index bound
    simpa only [Nat.add_assoc] using right (row + index) (by omega) (by omega))).2
  have backward := (discrete_taylor (fun index => values (row + 1 - index)) width error (by
    intro index bound
    have curvature := left (row - (index + 1)) (by omega) (by omega)
    change values (row + 1 - (index + 2)) - 2 * values (row + 1 - (index + 1)) +
      values (row + 1 - index) ≤ error
    rw [show row + 1 - (index + 2) = row - (index + 1) by omega,
      show row + 1 - (index + 1) = row - (index + 1) + 1 by omega,
      show row + 1 - index = row - (index + 1) + 2 by omega]
    linarith)).2
  change values (row + (width + 1)) - values (row + 1) ≤
    (width : ℝ) * (values (row + 1) - values (row + 0)) + _ at forward
  rw [← Nat.add_assoc row width 1] at forward
  simp only [Nat.add_zero] at forward
  change values (row + 1 - (width + 1)) - values (row + 1 - 1) ≤
    (width : ℝ) * (values (row + 1 - 1) - values (row + 1 - 0)) + _ at backward
  rw [show row + 1 - (width + 1) = row - width by omega, Nat.add_sub_cancel,
    Nat.sub_zero] at backward
  by_cases sign : 0 ≤ values (row + 1) - values row
  · rw [abs_of_nonneg sign]
    nlinarith only [backward, center, leftEnd, sign]
  · rw [abs_of_nonpos (le_of_not_ge sign)]
    nlinarith only [forward, center, rightEnd]

theorem curvature_witness {row width : ℕ} (fits : width < row) (error : ℝ) :
    let growth := fun column : ℕ => Real.log
      ((classicalRamsey (row + 1) column : ℝ) / (classicalRamsey row column : ℝ))
    Real.log 2 + (width : ℝ) * (width + 1) / 2 * error <
      (width : ℝ) * |growth (row + 1) - growth row| →
    ∃ column : ℕ, row ≤ column + width ∧ column < row + width ∧
      error < growth (column + 2) - 2 * growth (column + 1) + growth column := by
  intro growth imbalance
  by_contra! noWitness
  have rowPos : 0 < row := by omega
  have certified := window_bound growth row width error (Real.log 2) fits.le
    (growth_ceiling rowPos) (growth_nonneg rowPos (by omega)) (growth_nonneg rowPos (by omega))
    (fun column near before => noWitness column near (by omega))
    (fun column after near => noWitness column (by omega) near)
  exact imbalance.not_ge certified

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R2.H1 := by
  intro left right
  let growth := fun (row column : ℕ) => Real.log
    ((classicalRamsey (row + 1) column : ℝ) / (classicalRamsey row column : ℝ))
  have vanishes : Tendsto (fun row => growth row (row + 1) - growth row row) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro tolerance positive
    obtain ⟨width, large⟩ := exists_nat_gt (max 1 (2 * Real.log 2 / tolerance))
    have widthPos : (0 : ℝ) < width := lt_trans (by norm_num) ((le_max_left _ _).trans_lt large)
    have enough : 2 * Real.log 2 < (width : ℝ) * tolerance :=
      (div_lt_iff₀ positive).1 ((le_max_right _ _).trans_lt large)
    let error := tolerance / ((width : ℝ) + 1)
    have errorPos : 0 < error := div_pos positive (by positivity)
    filter_upwards [left width error errorPos, right width error errorPos,
      eventually_ge_atTop (width + 1)] with row leftCurvature rightCurvature fits
    have rowPos : 0 < row := by omega
    have estimate := window_bound (growth row) row width error (Real.log 2) (by omega)
      (growth_ceiling rowPos) (growth_nonneg rowPos (by omega))
      (growth_nonneg rowPos (by omega)) leftCurvature rightCurvature
    have scaled : (width : ℝ) * (width + 1) / 2 * error = (width : ℝ) * tolerance / 2 := by
      dsimp [error]
      field_simp
    rw [scaled] at estimate
    rw [Real.dist_eq, sub_zero]
    by_contra! fails
    have opposite := mul_le_mul_of_nonneg_left fails widthPos.le
    linarith
  have exponentiated : Tendsto (fun row => Real.exp (growth row (row + 1) - growth row row))
      atTop (𝓝 1) := by simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp vanishes
  apply exponentiated.congr'
  filter_upwards [eventually_ge_atTop 1] with row rowPos
  have base : 0 < (classicalRamsey row row : ℝ) := by exact_mod_cast threshold_pos rowPos rowPos
  have step : 0 < (classicalRamsey (row + 1) row : ℝ) := by
    exact_mod_cast threshold_pos (Nat.zero_lt_succ row) rowPos
  have top : 0 < (classicalRamsey (row + 1) (row + 1) : ℝ) := by
    exact_mod_cast threshold_pos (Nat.zero_lt_succ row) (Nat.zero_lt_succ row)
  dsimp [growth]
  rw [threshold_symmetry row (row + 1), Real.exp_sub, Real.exp_log (div_pos top step),
    Real.exp_log (div_pos step base)]
  field_simp

end OMA.R_Erdos1030_erdos_1030_R2_H1_R2
