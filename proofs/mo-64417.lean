import OMAStatements.S_mo_64417
open OMA.S_mo_64417
open scoped InnerProductSpace
namespace OMAAux_S_mo_64417

theorem main_aux : ∀ (n : ℕ) (A : Space n →L[ℂ] Space n) (eigenvalue : ℂ),
    (∃ x : Space n, x ≠ 0 ∧ A x = eigenvalue • x) →
    Metric.infDist eigenvalue (frontier (numericalRange A)) ≤ ‖A‖ - ‖eigenvalue‖  := by
  intro n A ev ⟨x, hx0, hx⟩
  have hW : ∀ z ∈ numericalRange A, ‖z‖ ≤ ‖A‖ := by
    rintro z ⟨y, hy, rfl⟩
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hy, one_mul]
    exact (A.le_opNorm y).trans (by rw [hy, mul_one])
  have hmem : ev ∈ numericalRange A := by
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have h1 : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, h1, ?_⟩
    rw [map_smul, hx, smul_comm, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
    simp
  obtain ⟨u, hu, hev⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ev = (‖ev‖ : ℂ) * u :=
    ⟨Complex.exp (ev.arg * Complex.I), Complex.norm_exp_ofReal_mul_I _, (Complex.norm_mul_exp_arg_mul_I ev).symm⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {t : ℝ | 0 ≤ t ∧ ev + (t:ℂ) * u ∈ numericalRange A} := ⟨_, rfl⟩
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖ev + (t:ℂ) * u‖ = ‖ev‖ + t := by
    intro t ht
    have : ev + (t:ℂ) * u = ((‖ev‖ + t : ℝ) : ℂ) * u := by
      rw [Complex.ofReal_add, add_mul, ← hev]
    rw [this, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) ht)]
  have hS0 : (0:ℝ) ∈ S := by rw [hSdef]; exact ⟨le_rfl, by simpa using hmem⟩
  have hbd : ∀ t ∈ S, t ≤ ‖A‖ - ‖ev‖ := by
    intro t ht
    rw [hSdef] at ht
    have := hW _ ht.2
    rw [hnorm t ht.1] at this
    linarith
  have hSb : BddAbove S := ⟨_, hbd⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sSup S := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ le_csSup hSb hS0
  have hTR : T ≤ ‖A‖ - ‖ev‖ := hT ▸ csSup_le ⟨0, hS0⟩ hbd
  have hc : Continuous (fun t : ℝ => ev + (t:ℂ) * u) := by fun_prop
  have h1 : ev + (T:ℂ) * u ∈ closure (numericalRange A) := by
    have : T ∈ closure S := hT ▸ csSup_mem_closure ⟨0, hS0⟩ hSb
    refine map_mem_closure (f := fun t : ℝ => ev + (t:ℂ) * u) hc this (fun t ht => ?_)
    rw [hSdef] at ht
    exact ht.2
  have h2 : ev + (T:ℂ) * u ∈ closure (numericalRange A)ᶜ := by
    have : T ∈ closure (Set.Ioi T) := by rw [closure_Ioi]; exact Set.self_mem_Ici
    refine map_mem_closure (f := fun t : ℝ => ev + (t:ℂ) * u) hc this (fun t ht hmemt => ?_)
    have h3 : t ∈ S := by rw [hSdef]; exact ⟨hT0.trans (le_of_lt ht), hmemt⟩
    have h4 := le_csSup hSb h3
    rw [← hT] at h4
    exact absurd h4 (not_le.mpr ht)
  have h3 : ev + (T:ℂ) * u ∈ frontier (numericalRange A) := by
    rw [frontier_eq_closure_inter_closure]; exact ⟨h1, h2⟩
  refine (Metric.infDist_le_dist_of_mem h3).trans ?_
  rw [dist_self_add_right, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hT0]
  exact hTR
end OMAAux_S_mo_64417

theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by exact @OMAAux_S_mo_64417.main_aux
