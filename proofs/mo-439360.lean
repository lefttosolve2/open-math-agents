import OMAStatements.S_mo_439360
import Mathlib

namespace OMA.Sol439360

open Polynomial

lemma rel_zero {B : Type*} [CStarAlgebra B] {a b c : B}
    (h : OMA.S_mo_439360.relations a b c) : a = 0 ∧ b = 0 := by
  obtain ⟨ha, hsa, hb, hsb, h1, h2, _, _⟩ := h
  have hzaa : c * a * a = c * a := by rw [mul_assoc, ha]
  have haac : a * (a * c) = a * c := by rw [← mul_assoc, ha]
  have haba : a * b * a = 0 := by
    rw [← h1]
    simp only [mul_sub, sub_mul, ← mul_assoc, ha]
    simp only [mul_assoc, ha]
    abel
  have hsum : a * b + b * a = b := by
    rw [← h1]
    simp only [mul_sub, sub_mul]
    rw [haac, hzaa]
    simp only [mul_assoc]
    abel
  have hab : a * b = 0 := by
    rw [← CStarRing.mul_star_self_eq_zero_iff]
    rw [star_mul, hsa, hsb]
    calc a * b * (b * a) = a * (b * b) * a := by simp only [mul_assoc]
      _ = 0 := by rw [hb, haba]
  have hba : b * a = 0 := by
    have := congrArg star hab
    rwa [star_mul, hsa, hsb, star_zero] at this
  have hb0 : b = 0 := by rw [← hsum, hab, hba, add_zero]
  refine ⟨?_, hb0⟩
  rw [hb0, zero_mul, mul_zero, sub_zero, eq_comm, neg_eq_zero] at h2
  exact h2

def S : Set ℂ := {w | w.re = 0 ∧ ‖w‖ ≤ 1}

lemma S_compact : IsCompact S := by
  apply Metric.isCompact_of_isClosed_isBounded
  · apply IsClosed.inter
    · exact isClosed_eq Complex.continuous_re continuous_const
    · exact isClosed_le continuous_norm continuous_const
  · refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset ?_
    intro w hw
    simpa using hw.2

instance : CompactSpace S := isCompact_iff_compactSpace.mp S_compact

lemma hom_cont {B : Type*} [CStarAlgebra B] (g : C(S, ℂ) →⋆ₐ[ℂ] B) : Continuous g :=
  AddMonoidHomClass.continuous_of_bound g 1 (fun a => by
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le g a)

noncomputable def zz : C(S, ℂ) := toContinuousMapOnAlgHom S X

lemma zz_apply (w : S) : zz w = (w : ℂ) := by
  simp [zz]

lemma spec_sub {B : Type*} [CStarAlgebra B] {c : B} (hs : star c = -c) (hn : ‖c‖ ≤ 1)
    {w : ℂ} (hw : w ∈ spectrum ℂ c) : w ∈ S := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · rw [spectrum.of_subsingleton] at hw
    exact hw.elim
  refine ⟨?_, (spectrum.norm_le_norm_of_mem hw).trans hn⟩
  have hsa : IsSelfAdjoint (Complex.I • c) := by
    show star (Complex.I • c) = Complex.I • c
    rw [star_smul, hs]
    simp
  have hmem : (Units.mk0 Complex.I Complex.I_ne_zero) • w ∈
      spectrum ℂ ((Units.mk0 Complex.I Complex.I_ne_zero) • c) :=
    spectrum.smul_mem_smul_iff.mpr hw
  have h2 := hsa.im_eq_zero_of_mem_spectrum (z := Complex.I * w) (by simpa [Units.smul_def] using hmem)
  simpa using h2

theorem sol : type_of% @OMA.S_mo_439360.main := by
  refine ⟨C(S, ℂ), inferInstance, 0, 0, zz, ?_, ?_⟩
  · refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
    · ext w
      simp only [ContinuousMap.star_apply, ContinuousMap.neg_apply, zz_apply]
      apply Complex.ext <;> simp [w.2.1]
    · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun w => ?_
      rw [zz_apply]
      exact w.2.2
  · intro B _ a b c hr
    obtain ⟨ha0, hb0⟩ := rel_zero hr
    obtain ⟨_, _, _, _, _, _, hs, hn⟩ := hr
    have hc : IsStarNormal c := ⟨by rw [hs]; simp⟩
    let incl : C(spectrum ℂ c, S) :=
      ⟨fun w => ⟨w.1, spec_sub hs hn w.2⟩, by fun_prop⟩
    let f : C(S, ℂ) →⋆ₐ[ℂ] B := (cfcHom hc).comp (ContinuousMap.compStarAlgHom' ℂ ℂ incl)
    have hfz : f zz = c := by
      have : (ContinuousMap.compStarAlgHom' ℂ ℂ incl) zz =
          (ContinuousMap.id ℂ).restrict (spectrum ℂ c) := by
        ext w
        change zz (incl w) = (w : ℂ)
        rw [zz_apply]
        rfl
      simp only [f, StarAlgHom.comp_apply, this]
      exact cfcHom_id hc
    refine ⟨f, ⟨by rw [map_zero, ha0], by rw [map_zero, hb0], hfz⟩, ?_⟩
    rintro g ⟨-, -, hgz⟩
    exact ContinuousMap.starAlgHom_ext_map_X (hom_cont g) (hom_cont f)
      (by show g zz = f zz; rw [hgz, hfz])

end OMA.Sol439360

theorem OMA.solution : type_of% @OMA.S_mo_439360.main := OMA.Sol439360.sol
