import OMAStatements.S_mo_477061
import Mathlib

/-!
Use the continuous functional calculus of the C⋆-algebra of complex matrices. For selfadjoint
`x`, `exp (i x) = cfc (z ↦ exp (i z)) x`. Let `g z = toIcoMod 2π 0 (arg z)`, viewed in `ℂ`.
On real `t ∈ [0, 2π)` one has `g (exp (i t)) = t`, so `cfc g (exp (i x)) = x` when the spectrum of
`x` lies in `[0, 2π)`; this gives injectivity. For a unitary `u` the spectrum lies on the unit
circle, where `exp (i g z) = z`, so `x = cfc g u` is selfadjoint with spectrum in `[0, 2π)` and
`exp (i x) = u`. Spectra of matrices are finite, so every function is continuous on them.
-/

namespace OMA.P477061

open Complex

/-- `toIcoMod 2π 0 (arg z)`, viewed as a complex number. -/
noncomputable def g (z : ℂ) : ℂ := ((toIcoMod Real.two_pi_pos 0 (arg z) : ℝ) : ℂ)

lemma g_exp (t : ℝ) (ht : t ∈ Set.Ico 0 (2 * Real.pi)) : g (exp (I • (t : ℂ))) = t := by
  unfold g
  rw [smul_eq_mul, mul_comm I, arg_exp_mul_I, toIcoMod_toIocMod,
    (toIcoMod_eq_self Real.two_pi_pos).mpr (by simpa using ht)]

lemma exp_g (z : ℂ) (hz : ‖z‖ = 1) : exp (I • g z) = z := by
  unfold g
  rw [smul_eq_mul, mul_comm I, ← self_sub_toIcoDiv_zsmul]
  push_cast
  have := exp_mul_I_periodic.sub_zsmul_eq (x := (arg z : ℂ)) (toIcoDiv Real.two_pi_pos 0 (arg z))
  rw [this]
  have h2 := norm_mul_exp_arg_mul_I z
  rw [hz] at h2
  simpa using h2

section General

variable {A : Type*} [CStarAlgebra A]

lemma fin_cont {s : Set ℂ} (hs : s.Finite) (f : ℂ → ℂ) : ContinuousOn f s := by
  rw [continuousOn_iff_continuous_restrict]
  have := hs.to_subtype
  exact continuous_of_discreteTopology

lemma exp_eq_cfc {x : A} (hx : IsSelfAdjoint x) :
    NormedSpace.exp (I • x) = cfc (fun z : ℂ => exp (I • z)) x := by
  have hn : IsStarNormal (I • x) :=
    ⟨by rw [star_smul, hx.star_eq]; exact ((Commute.refl x).smul_left _).smul_right _⟩
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) (a := I • x), ← cfc_comp_smul I _ x, Complex.exp_eq_exp_ℂ]

lemma left_inv (hfin : ∀ a : A, (spectrum ℂ a).Finite) {x : A} (hx : IsSelfAdjoint x)
    (hsp : spectrum ℝ x ⊆ Set.Ico 0 (2 * Real.pi)) :
    cfc g (NormedSpace.exp (I • x)) = x := by
  rw [exp_eq_cfc hx, ← cfc_comp g (fun z : ℂ => exp (I • z)) x hx.isStarNormal
    (fin_cont ((hfin x).image _) _) (fin_cont (hfin x) _)]
  conv_rhs => rw [← cfc_id' ℂ x]
  refine cfc_congr fun y hy => ?_
  rw [← hx.spectrumRestricts.algebraMap_image] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  exact g_exp t (hsp ht)

lemma surj (hfin : ∀ a : A, (spectrum ℂ a).Finite) {u : A} (hu : u ∈ unitary A) :
    IsSelfAdjoint (cfc g u) ∧ spectrum ℝ (cfc g u) ⊆ Set.Ico 0 (2 * Real.pi) ∧
      NormedSpace.exp (I • cfc g u) = u := by
  have hn : IsStarNormal u := by
    rw [isStarNormal_iff]; exact ((Unitary.star_mul_self_of_mem hu).trans
      (Unitary.mul_star_self_of_mem hu).symm)
  have hsa : IsSelfAdjoint (cfc g u) := by
    rw [isSelfAdjoint_iff, ← cfc_star]
    refine cfc_congr fun z _ => ?_
    simp [g]
  refine ⟨hsa, ?_, ?_⟩
  · intro t ht
    have hmem : (algebraMap ℝ ℂ t) ∈ spectrum ℂ (cfc g u) := by
      rw [← hsa.spectrumRestricts.algebraMap_image]; exact ⟨t, ht, rfl⟩
    rw [cfc_map_spectrum (f := g) (a := u) hn (fin_cont (hfin u) _)] at hmem
    obtain ⟨z, _, hz⟩ := hmem
    unfold g at hz
    have : toIcoMod Real.two_pi_pos 0 (arg z) = t := by
      rw [Complex.coe_algebraMap] at hz
      exact_mod_cast hz
    rw [← this]
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (arg z)
  · rw [exp_eq_cfc hsa, ← cfc_comp (fun z : ℂ => exp (I • z)) g u hn
      (fin_cont ((hfin u).image _) _) (fin_cont (hfin u) _)]
    conv_rhs => rw [← cfc_id' ℂ u]
    refine cfc_congr fun z hz => ?_
    exact exp_g z (spectrum.norm_eq_one_of_unitary hu hz)

lemma bij (hfin : ∀ a : A, (spectrum ℂ a).Finite) :
    Set.BijOn (fun x : A => NormedSpace.exp (I • x))
      {x | IsSelfAdjoint x ∧ spectrum ℝ x ⊆ Set.Ico 0 (2 * Real.pi)} (unitary A : Set A) := by
  refine ⟨fun x hx => (selfAdjoint.expUnitary ⟨x, hx.1⟩).2, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only at hxy
    rw [← left_inv hfin hx.1 hx.2, ← left_inv hfin hy.1 hy.2, hxy]
  · intro u hu
    obtain ⟨h1, h2, h3⟩ := surj hfin hu
    exact ⟨cfc g u, ⟨h1, h2⟩, h3⟩

end General

end OMA.P477061

open OMA.P477061 in
open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_477061.main := by
  intro n
  have h := bij (A := Matrix (Fin n) (Fin n) ℂ) (fun a => Matrix.finite_spectrum a)
  simp only [← Matrix.isHermitian_iff_isSelfAdjoint] at h
  exact h
