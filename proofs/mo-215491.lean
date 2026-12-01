import OMAStatements.S_mo_215491
import Mathlib
open OMA.S_mo_215491
private lemma pw {x t : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) : x ^ t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 ht⟩
private lemma cp {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 1-x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
theorem OMA.solution : type_of% @OMA.S_mo_215491.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp' x hx
    obtain ⟨hx0,hx1⟩ := hx
    have hd : 0 < 1-(1-p)*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hp'.le) (sub_nonneg.mpr hx1)]
    let y := A1 p x
    have hy : y*(1-(1-p)*x) = 1-x := (eq_div_iff hd.ne').1 rfl
    have hu : y ≤ 1 := by
      change (1-x)/(1-(1-p)*x) ≤ 1
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg hp.le hx0]
    refine ⟨⟨div_nonneg (sub_nonneg.mpr hx1) hd.le, hu⟩, ?_⟩
    have he : 0 < 1-(1-p)*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hp'.le) (sub_nonneg.mpr hu)]
    change (1-y)/(1-(1-p)*y) = x
    apply (div_eq_iff he.ne').2
    linear_combination -hy
  · intro n hn x hx
    have hi : 0 ≤ 1/n := by positivity
    have ha := cp (pw (cp hx) hi)
    refine ⟨cp (pw ha hn.le), ?_⟩
    unfold A2
    simp only [sub_sub_cancel]
    rw [← Real.rpow_mul ha.1, show n*(1/n) = 1 by field_simp, Real.rpow_one, sub_sub_cancel, ← Real.rpow_mul (cp hx).1, show (1/n)*n = 1 by field_simp, Real.rpow_one, sub_sub_cancel]
  · intro n hn x hx
    have hi : 0 ≤ 1/n := by positivity
    have ha := cp (pw hx hn.le)
    refine ⟨pw ha hi, ?_⟩
    unfold A3
    rw [← Real.rpow_mul ha.1, show (1/n)*n = 1 by field_simp, Real.rpow_one, sub_sub_cancel, ← Real.rpow_mul hx.1, show n*(1/n) = 1 by field_simp, Real.rpow_one]