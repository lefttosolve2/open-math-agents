import OMAStatements.S_mo_45135
import Mathlib.Analysis.Polynomial.Order

namespace OMA.P_mo_45135

open Polynomial Filter Topology

private lemma eval_surjective_of_conj {F : ℝ ≃ ℝ} {p : ℝ[X]}
    (hconj : ∀ x : ℝ, p.eval x = F (1 + F.symm x)) : Function.Surjective p.eval := by
  intro y
  refine ⟨F (F.symm y - 1), ?_⟩
  dsimp only
  rw [hconj, F.symm_apply_apply]
  ring_nf
  exact F.apply_symm_apply y

private lemma even_natDegree_not_surjective {p : ℝ[X]} (hdeg : 2 ≤ p.natDegree)
    (heven : Even p.natDegree) : ¬ Function.Surjective p.eval := by
  have hp_pos : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos]
    omega
  have hcomp_deg : 0 < (p.comp (-X)).degree := by
    rwa [degree_comp_neg_X]
  have hcomp_lc : (p.comp (-X)).leadingCoeff = p.leadingCoeff := by
    rw [comp_neg_X_leadingCoeff_eq]
    obtain ⟨k, hk⟩ := heven
    rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  intro hsurj
  rcases le_total 0 p.leadingCoeff with hlc | hlc
  · have ht_top : Tendsto p.eval atTop atTop :=
      p.tendsto_atTop_of_leadingCoeff_nonneg hp_pos hlc
    have ht_bot : Tendsto p.eval atBot atTop := by
      have h := (p.comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg hcomp_deg (hcomp_lc ▸ hlc)
      convert h.comp tendsto_neg_atBot_atTop using 1
      ext x
      simp
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((tendsto_atTop.mp ht_top) (p.eval 0))
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp ((tendsto_atTop.mp ht_bot) (p.eval 0))
    let R : ℝ := max 1 (max R₁ (-R₂))
    have hR_nonneg : -R ≤ R := by
      have : 1 ≤ R := le_max_left _ _
      linarith
    obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hR_nonneg)
      p.continuous.continuousOn
    let M : ℝ := min (p.eval 0) (p.eval x₀)
    obtain ⟨x, hx⟩ := hsurj (M - 1)
    have hle : M ≤ p.eval x := by
      by_cases hx_lo : x < -R
      · have : x ≤ R₂ := by
          have : -R₂ ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        exact le_trans (min_le_left _ _) (hR₂ x this)
      · by_cases hx_hi : R < x
        · have : R₁ ≤ x := by
            have : R₁ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
            linarith
          exact le_trans (min_le_left _ _) (hR₁ x this)
        · have hx_mem : x ∈ Set.Icc (-R) R := ⟨not_lt.mp hx_lo, not_lt.mp hx_hi⟩
          exact le_trans (min_le_right _ _) (hx₀ hx_mem)
    linarith
  · have ht_top : Tendsto p.eval atTop atBot :=
      p.tendsto_atBot_of_leadingCoeff_nonpos hp_pos hlc
    have ht_bot : Tendsto p.eval atBot atBot := by
      have h := (p.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos hcomp_deg (hcomp_lc ▸ hlc)
      convert h.comp tendsto_neg_atBot_atTop using 1
      ext x
      simp
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((tendsto_atBot.mp ht_top) (p.eval 0))
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp ((tendsto_atBot.mp ht_bot) (p.eval 0))
    let R : ℝ := max 1 (max R₁ (-R₂))
    have hR_nonneg : -R ≤ R := by
      have : 1 ≤ R := le_max_left _ _
      linarith
    obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hR_nonneg)
      p.continuous.continuousOn
    let M : ℝ := max (p.eval 0) (p.eval x₀)
    obtain ⟨x, hx⟩ := hsurj (M + 1)
    have hle : p.eval x ≤ M := by
      by_cases hx_lo : x < -R
      · have : x ≤ R₂ := by
          have : -R₂ ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        exact le_trans (hR₂ x this) (le_max_left _ _)
      · by_cases hx_hi : R < x
        · have : R₁ ≤ x := by
            have : R₁ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
            linarith
          exact le_trans (hR₁ x this) (le_max_left _ _)
        · have hx_mem : x ∈ Set.Icc (-R) R := ⟨not_lt.mp hx_lo, not_lt.mp hx_hi⟩
          exact le_trans (hx₀ hx_mem) (le_max_right _ _)
    linarith

private lemma odd_natDegree_has_fixed_point {p : ℝ[X]} (hdeg : 2 ≤ p.natDegree)
    (hodd : Odd p.natDegree) : ∃ x : ℝ, p.eval x = x := by
  by_contra hnofix
  push Not at hnofix
  let q : ℝ[X] := p - X
  have hq_deg : q.natDegree = p.natDegree := by
    apply natDegree_sub_eq_left_of_natDegree_lt
    simp only [natDegree_X]
    omega
  have hq_odd : Odd q.natDegree := hq_deg ▸ hodd
  have hq_roots : ∀ y : ℝ, ¬ q.IsRoot y := by
    intro y hy
    simp only [IsRoot, eval_sub, eval_X, sub_eq_zero, q] at hy
    exact hnofix y hy
  have contra_nonneg : ∀ r : ℝ[X], Odd r.natDegree → (∀ y : ℝ, ¬ r.IsRoot y) →
      0 ≤ r.leadingCoeff → False := by
    intro r hr_odd hr_no hr_lc
    have hpos : 0 < r.eval 0 :=
      zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy => (hr_no y hy).elim) hr_lc
    have hneg : 0 < Int.negOnePow r.natDegree * r.eval 0 :=
      zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg (fun y hy => (hr_no y hy).elim)
        hr_lc
    rw [Int.negOnePow_odd _ (by exact_mod_cast hr_odd)] at hneg
    norm_num at hneg
    linarith
  rcases le_total 0 q.leadingCoeff with hlc | hlc
  · exact contra_nonneg q hq_odd hq_roots hlc
  · refine contra_nonneg (-q) (by simpa using hq_odd) (fun y hy => ?_) (by simpa using hlc)
    exact hq_roots y (by simpa [IsRoot] using hy)

/-- A real polynomial `p` of degree `≥ 2` cannot be conjugate to translation `x ↦ x + 1` on `ℝ`
without a real fixed point: if `p.natDegree` is even, `p.eval` is bounded on one side and hence
not surjective (whereas `F (1 + F.symm ·)` is surjective); if `p.natDegree` is odd, `p - X` has
odd degree and therefore must have a real root. -/
theorem solution_main : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F, p, hdeg, hconj, hnofix⟩
  rcases Nat.even_or_odd p.natDegree with heven | hodd
  · exact even_natDegree_not_surjective hdeg heven (eval_surjective_of_conj hconj)
  · obtain ⟨x, hx⟩ := odd_natDegree_has_fixed_point hdeg hodd
    exact hnofix x hx

end OMA.P_mo_45135

theorem OMA.solution : type_of% @OMA.S_mo_45135.main :=
  OMA.P_mo_45135.solution_main
