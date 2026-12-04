import OMAStatements.S_mo_281713
import Mathlib
namespace OMA.X_mo_281713
open scoped MatrixOrder Matrix.Norms.L2Operator
open OMA.S_mo_281713

variable {n : ℕ}

theorem spec_bd {X : Mat n} (h0 : 0 ≤ X) : ∀ r ∈ spectrum ℝ X, 0 ≤ r ∧ r ≤ ‖X‖ := by
  intro r hr
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  exact ⟨spectrum_nonneg_of_nonneg h0 hr,
    (le_algebraMap_iff_spectrum_le hX).mp (IsSelfAdjoint.le_algebraMap_norm_self hX) r hr⟩

theorem real_geom (r : ℝ) (hr : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k = (1 - r ^ m) * (1 - r)⁻¹ := by
  have h := geom_sum_mul_neg r m
  have hne : (1 - r) ≠ 0 := by linarith
  rw [← h, mul_assoc, mul_inv_cancel₀ hne, mul_one]

theorem partial_eq (X : Mat n) (hX : IsSelfAdjoint X) (t : ℕ) :
    partialSum X t = cfc (fun r : ℝ => ∑ k ∈ Finset.range (t + 1), r ^ k) X := by
  have : (fun r : ℝ => ∑ k ∈ Finset.range (t + 1), r ^ k) =
      ∑ k ∈ Finset.range (t + 1), (fun r : ℝ => r ^ k) := by
    ext r; simp
  rw [this, cfc_sum _ X _ (fun k _ => by fun_prop)]
  unfold partialSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cfc_pow_id X k hX]

theorem total_eq (X : Mat n) (h0 : 0 ≤ X) (h1 : ‖X‖ < 1) :
    totalSum X = cfc (fun r : ℝ => (1 - r)⁻¹) X := by
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hne : ∀ r ∈ spectrum ℝ X, 1 - r ≠ 0 := by
    intro r hr; have := (spec_bd h0 r hr).2; intro h; linarith
  have hcont : ContinuousOn (fun r : ℝ => (1 - r)⁻¹) (spectrum ℝ X) :=
    ContinuousOn.inv₀ (by fun_prop) hne
  have hsub : cfc (fun r : ℝ => 1 - r) X = 1 - X := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) X, cfc_const_one ℝ X, cfc_id' ℝ X]
  have hg : (1 - X) * cfc (fun r : ℝ => (1 - r)⁻¹) X = 1 := by
    rw [← hsub, ← cfc_mul (fun r : ℝ => 1 - r) (fun r : ℝ => (1 - r)⁻¹) X]
    rw [cfc_congr (g := fun _ : ℝ => (1 : ℝ)) (fun r hr => mul_inv_cancel₀ (hne r hr))]
    exact cfc_const_one ℝ X
  calc totalSum X = totalSum X * ((1 - X) * cfc (fun r : ℝ => (1 - r)⁻¹) X) := by
        rw [hg, mul_one]
    _ = (totalSum X * (1 - X)) * cfc (fun r : ℝ => (1 - r)⁻¹) X := by rw [mul_assoc]
    _ = cfc (fun r : ℝ => (1 - r)⁻¹) X := by
        rw [totalSum, geom_series_mul_neg X h1, one_mul]

theorem partial_le_total (X : Mat n) (h0 : 0 ≤ X) (h1 : ‖X‖ < 1) (t : ℕ) :
    partialSum X t ≤ totalSum X := by
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  rw [partial_eq X hX, total_eq X h0 h1]
  have hne : ∀ r ∈ spectrum ℝ X, 1 - r ≠ 0 := by
    intro r hr; have := (spec_bd h0 r hr).2; intro h; linarith
  refine cfc_mono (fun r hr => ?_) (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) hne)
  obtain ⟨hr0, hr1⟩ := spec_bd h0 r hr
  rw [real_geom r (by linarith)]
  have hpos : 0 < (1 - r)⁻¹ := inv_pos.mpr (by linarith)
  have : 0 ≤ r ^ (t + 1) := pow_nonneg hr0 _
  nlinarith

theorem lower (X : Mat n) (h0 : 0 ≤ X) (h1 : ‖X‖ < 1) (t : ℕ) :
    (1 - ‖X‖ ^ (t + 1)) • totalSum X ≤ partialSum X t := by
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hne : ∀ r ∈ spectrum ℝ X, 1 - r ≠ 0 := by
    intro r hr; have := (spec_bd h0 r hr).2; intro h; linarith
  rw [partial_eq X hX, total_eq X h0 h1, ← cfc_smul (1 - ‖X‖ ^ (t + 1)) (fun r : ℝ => (1 - r)⁻¹) X
    (ContinuousOn.inv₀ (by fun_prop) hne)]
  have hc : ContinuousOn (fun r : ℝ => (1 - r)⁻¹) (spectrum ℝ X) :=
    ContinuousOn.inv₀ (by fun_prop) hne
  refine cfc_mono (fun r hr => ?_) (continuousOn_const.mul hc) (by fun_prop)
  obtain ⟨hr0, hr1⟩ := spec_bd h0 r hr
  rw [real_geom r (by linarith), smul_eq_mul]
  have hpos : 0 < (1 - r)⁻¹ := inv_pos.mpr (by linarith)
  have : r ^ (t + 1) ≤ ‖X‖ ^ (t + 1) := pow_le_pow_left₀ hr0 hr1 _
  nlinarith

theorem one_le_total (X : Mat n) (h0 : 0 ≤ X) (h1 : ‖X‖ < 1) : 1 ≤ totalSum X := by
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hne : ∀ r ∈ spectrum ℝ X, 1 - r ≠ 0 := by
    intro r hr; have := (spec_bd h0 r hr).2; intro h; linarith
  rw [total_eq X h0 h1, ← cfc_const_one ℝ X]
  refine cfc_mono (fun r hr => ?_) (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) hne)
  obtain ⟨hr0, hr1⟩ := spec_bd h0 r hr
  exact one_le_inv₀ (by linarith) |>.mpr (by linarith)

theorem total_le (X : Mat n) (h0 : 0 ≤ X) (h1 : ‖X‖ < 1) :
    totalSum X ≤ (1 - ‖X‖)⁻¹ • (1 : Mat n) := by
  have hX : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg h0
  have hne : ∀ r ∈ spectrum ℝ X, 1 - r ≠ 0 := by
    intro r hr; have := (spec_bd h0 r hr).2; intro h; linarith
  rw [total_eq X h0 h1, ← Algebra.algebraMap_eq_smul_one, ← cfc_const ((1 - ‖X‖)⁻¹) X]
  refine cfc_mono (fun r hr => ?_) (ContinuousOn.inv₀ (by fun_prop) hne) (by fun_prop)
  obtain ⟨hr0, hr1⟩ := spec_bd h0 r hr
  exact inv_anti₀ (by linarith) (by linarith)

theorem scales_closed (X Y : Mat n) : IsClosed (scales X Y) := by
  have h1 : IsClosed {c : ℝ | 1 ≤ c} := isClosed_le continuous_const continuous_id
  have h2 : IsClosed {c : ℝ | X ≤ c • Y} :=
    isClosed_le continuous_const (continuous_id.smul continuous_const)
  exact h1.inter h2

theorem isLeast_gamma (X Y : Mat n) (c : ℝ) (hc : c ∈ scales X Y) :
    IsLeast (scales X Y) (gamma X Y) := by
  have hbdd : BddBelow (scales X Y) := ⟨1, fun d hd => hd.1⟩
  exact ⟨(scales_closed X Y).csInf_mem ⟨c, hc⟩ hbdd, fun d hd => csInf_le hbdd hd⟩

theorem scale_mono {Y Z : Mat n} (s : ℝ) (hs : 0 ≤ s) (h : Y ≤ Z) : s • Y ≤ s • Z :=
  smul_le_smul_of_nonneg_left h hs

end OMA.X_mo_281713

open OMA.X_mo_281713 OMA.S_mo_281713 in
open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_281713.main := by
  intro n A B ε hA hB hAn hBn _ _ _ _ t g gTop
  have ha0 : 0 ≤ ‖A‖ := norm_nonneg A
  have hb0 : 0 ≤ ‖B‖ := norm_nonneg B
  have hda : 0 < 1 - ‖A‖ ^ (t + 1) := by
    have : ‖A‖ ^ (t + 1) < 1 := pow_lt_one₀ ha0 hAn (by omega)
    linarith
  have hdb : 0 < 1 - ‖B‖ ^ (t + 1) := by
    have : ‖B‖ ^ (t + 1) < 1 := pow_lt_one₀ hb0 hBn (by omega)
    linarith
  have hda1 : 1 - ‖A‖ ^ (t + 1) ≤ 1 := by have := pow_nonneg ha0 (t + 1); linarith
  have hdb1 : 1 - ‖B‖ ^ (t + 1) ≤ 1 := by have := pow_nonneg hb0 (t + 1); linarith
  -- the infinite comparison exists
  have hM1 : (1 - ‖A‖)⁻¹ ∈ scales (totalSum A) (totalSum B) := by
    refine ⟨one_le_inv₀ (by linarith) |>.mpr (by linarith), ?_⟩
    exact (total_le A hA hAn).trans
      (scale_mono _ (inv_nonneg.mpr (by linarith)) (one_le_total B hB hBn))
  have hTop := isLeast_gamma _ _ _ hM1
  obtain ⟨⟨hg1, hgA⟩, _⟩ := hTop
  -- the finite comparison exists
  have hBt : totalSum B ≤ (1 - ‖B‖ ^ (t + 1))⁻¹ • partialSum B t := by
    have := scale_mono (1 - ‖B‖ ^ (t + 1))⁻¹ (inv_nonneg.mpr hdb.le) (lower B hB hBn t)
    rwa [smul_smul, inv_mul_cancel₀ hdb.ne', one_smul] at this
  have hM2 : gTop / (1 - ‖B‖ ^ (t + 1)) ∈ scales (partialSum A t) (partialSum B t) := by
    refine ⟨(one_le_div hdb).mpr (hdb1.trans hg1), ?_⟩
    calc partialSum A t ≤ totalSum A := partial_le_total A hA hAn t
      _ ≤ gTop • totalSum B := hgA
      _ ≤ gTop • ((1 - ‖B‖ ^ (t + 1))⁻¹ • partialSum B t) :=
          scale_mono _ (by linarith) hBt
      _ = (gTop / (1 - ‖B‖ ^ (t + 1))) • partialSum B t := by
          rw [smul_smul, div_eq_mul_inv]
  have hLeast := isLeast_gamma _ _ _ hM2
  refine ⟨hLeast, isLeast_gamma _ _ _ hM1, ?_, hLeast.2 hM2⟩
  obtain ⟨⟨hgt1, hgtA⟩, _⟩ := hLeast
  have hM3 : g / (1 - ‖A‖ ^ (t + 1)) ∈ scales (totalSum A) (totalSum B) := by
    refine ⟨(one_le_div hda).mpr (hda1.trans hgt1), ?_⟩
    have h1 : (1 - ‖A‖ ^ (t + 1)) • totalSum A ≤ g • totalSum B :=
      (lower A hA hAn t).trans (hgtA.trans
        (scale_mono _ (by linarith) (partial_le_total B hB hBn t)))
    have := scale_mono (1 - ‖A‖ ^ (t + 1))⁻¹ (inv_nonneg.mpr hda.le) h1
    rwa [smul_smul, inv_mul_cancel₀ hda.ne', one_smul, smul_smul, inv_mul_eq_div] at this
  have := (isLeast_gamma _ _ _ hM1).2 hM3
  rw [le_div_iff₀ hda] at this
  linarith
