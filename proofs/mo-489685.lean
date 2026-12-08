import OMAStatements.S_mo_489685
import Mathlib

open MeasureTheory Set

theorem eqc (h : ℝ → ℝ) (hc : Continuous h) (a b c : ℝ) (hab : a < b)
    (hae : h =ᵐ[volume.restrict (Ioo a b)] fun _ => c) : ∀ x ∈ Icc a b, h x = c := by
  have h2 := (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hc.continuousOn
    continuousOn_const).closure hc continuous_const
  rwa [closure_Ioo hab.ne] at h2

theorem OMA.solution : type_of% @OMA.S_mo_489685.main := by
  rintro ⟨K, hK, hrep⟩
  set S : Set ℝ := Ioc (1 / 4) (1 / 2) with hS
  set f : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ)) with hf
  have hfm : MemLp f 2 (volume.restrict OMA.S_mo_489685.domain) :=
    (memLp_const 1).indicator measurableSet_Ioc
  have hae := hrep f hfm
  set K' : ℝ → ℝ → ℝ := fun x y =>
    K (projIcc (1 / 8 : ℝ) (7 / 8) (by norm_num) x, projIcc (1 / 4 : ℝ) (1 / 2) (by norm_num) y)
    with hK'
  have hK'c : Continuous (Function.uncurry K') := by
    have hsub : ∀ p : ℝ × ℝ, ((projIcc (1 / 8 : ℝ) (7 / 8) (by norm_num) p.1 : ℝ),
        (projIcc (1 / 4 : ℝ) (1 / 2) (by norm_num) p.2 : ℝ)) ∈
        OMA.S_mo_489685.domain ×ˢ OMA.S_mo_489685.domain := by
      intro p
      have h1 := (projIcc (1 / 8 : ℝ) (7 / 8) (by norm_num) p.1).2
      have h2 := (projIcc (1 / 4 : ℝ) (1 / 2) (by norm_num) p.2).2
      refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    have hin : Continuous fun p : ℝ × ℝ =>
        ((projIcc (1 / 8 : ℝ) (7 / 8) (by norm_num) p.1 : ℝ),
          (projIcc (1 / 4 : ℝ) (1 / 2) (by norm_num) p.2 : ℝ)) := by
      fun_prop
    exact hK.comp_continuous hin hsub
  set h : ℝ → ℝ := fun x => ∫ y in (1 / 4 : ℝ)..(1 / 2), K' x y with hh
  have hcont : Continuous h :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK'c _ _
  have hgh : ∀ x ∈ Icc (1 / 8 : ℝ) (7 / 8),
      (∫ y in OMA.S_mo_489685.domain, K (x, y) * f y) = h x := by
    intro x hx
    have e1 : (fun y => K (x, y) * f y) = S.indicator (fun y => K (x, y)) := by
      ext y
      by_cases hy : y ∈ S <;> simp [hf, hy]
    rw [e1, setIntegral_indicator measurableSet_Ioc]
    have e2 : OMA.S_mo_489685.domain ∩ S = S := by
      apply inter_eq_right.2
      intro y hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [e2]
    show ∫ y in S, K (x, y) = ∫ y in (1 / 4 : ℝ)..(1 / 2), K' x y
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp only [hK']
    rw [projIcc_of_mem _ hx, projIcc_of_mem _ ⟨hy.1.le, hy.2⟩]
  have hI : ∀ a b : ℝ, 1 / 8 ≤ a → b ≤ 7 / 8 →
      ∀ᵐ x ∂(volume.restrict (Ioo a b)), h x = f x := by
    intro a b ha hb
    have h1 : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
        (∫ y in OMA.S_mo_489685.domain, K (x, y) * f y) = f x :=
      ae_restrict_of_ae_restrict_of_subset
        (show Ioo a b ⊆ OMA.S_mo_489685.domain from fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) hae
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    rw [← hx, hgh x ⟨by linarith [hxm.1], by linarith [hxm.2]⟩]
  have hl : h =ᵐ[volume.restrict (Ioo (1 / 4 : ℝ) (1 / 2))] fun _ => 1 := by
    filter_upwards [hI _ _ (by norm_num) (by norm_num), ae_restrict_mem measurableSet_Ioo] with
      x hx hxm
    rw [hx]
    simp [hf, show x ∈ S from ⟨hxm.1, hxm.2.le⟩]
  have hr : h =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) (3 / 4))] fun _ => 0 := by
    filter_upwards [hI _ _ (by norm_num) (by norm_num), ae_restrict_mem measurableSet_Ioo] with
      x hx hxm
    rw [hx]
    simp [hf, show x ∉ S from fun hxS => by linarith [hxS.2, hxm.1]]
  have a1 := eqc h hcont (1 / 4) (1 / 2) 1 (by norm_num) hl (1 / 2) ⟨by norm_num, le_rfl⟩
  have a2 := eqc h hcont (1 / 2) (3 / 4) 0 (by norm_num) hr (1 / 2) ⟨le_rfl, by norm_num⟩
  rw [a1] at a2
  norm_num at a2
