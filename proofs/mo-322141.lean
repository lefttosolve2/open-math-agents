import OMAStatements.S_mo_322141
open OMA.S_mo_322141
open Set
namespace OMAAux_S_mo_322141

theorem main_aux : ∀ (n m : ℕ), 0 < n → ∀ M : Fin m → Matrix (Fin n) (Fin n) ℝ,
  let sphere := {x : Space n | normSquare n x = 1}
  let q := quartic n m M
  ¬ Convex ℝ sphere ∧
  ∃ x ∈ sphere, IsGreatest (q '' sphere) (q x) ∧
    IsGreatest (q '' {y ∈ sphere | ∃ c : ℝ,
      fderiv ℝ q y = c • fderiv ℝ (normSquare n) y}) (q x)  := by
  intro n m hn M sphere q
  have hns : ∀ x : Space n, normSquare n x = ‖x‖^2 := fun x => rfl
  have hhom : ∀ (c : ℝ) (y : Space n), q (c • y) = c^4 * q y := by
    intro c y
    show quartic n m M (c • y) = c^4 * quartic n m M y
    unfold quartic
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : ∑ i, ∑ j, (c • y) i * M k i j * (c • y) j = c^2 * ∑ i, ∑ j, y i * M k i j * y j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; ring
  have hqd : Differentiable ℝ q := by
    show Differentiable ℝ (quartic n m M)
    unfold quartic
    have hp : ∀ i : Fin n, Differentiable ℝ (fun x : Space n => x i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable
    refine Differentiable.fun_sum (fun k _ => Differentiable.pow ?_ 2)
    refine Differentiable.fun_sum (fun i _ => Differentiable.fun_sum (fun j _ => ?_))
    exact ((hp i).mul_const _).mul (hp j)
  have hsph : ∀ x : Space n, x ∈ sphere ↔ ‖x‖ = 1 := fun x => by
    show ‖x‖^2 = 1 ↔ ‖x‖ = 1
    rw [sq_eq_one_iff]; constructor
    · rintro (h | h)
      · exact h
      · linarith [norm_nonneg x]
    · exact Or.inl
  have hS : sphere = Metric.sphere 0 1 := by
    ext x; rw [hsph]; simp
  obtain ⟨u, hu⟩ : ∃ u : Space n, ‖u‖ = 1 := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  have hc : IsCompact sphere := hS ▸ isCompact_sphere 0 1
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ⟨u, (hsph u).mpr hu⟩ hqd.continuous.continuousOn
  refine ⟨?_, x, hx, ?_, ?_⟩
  · intro h
    have h1 : u ∈ sphere := (hsph u).mpr hu
    have h2 : -u ∈ sphere := (hsph _).mpr (by rw [norm_neg, hu])
    have h3 := h h1 h2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    rw [smul_neg, add_neg_cancel, hsph, norm_zero] at h3
    exact zero_ne_one h3
  · exact ⟨Set.mem_image_of_mem _ hx, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  · refine ⟨Set.mem_image_of_mem _ ⟨hx, ?_⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy.1⟩
    have hx1 := (hsph x).mp hx
    have hle : ∀ y : Space n, q y ≤ q x * (‖y‖^2)^2 := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · have h0 := hhom 0 0
        rw [zero_smul] at h0
        rw [h0]; simp
      · have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
        have h1 : ‖y‖⁻¹ • y ∈ sphere := (hsph _).mpr (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny])
        have h2 : q (‖y‖⁻¹ • y) ≤ q x := hmax h1
        rw [hhom] at h2
        have := mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg y) 4)
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hny, one_pow, one_mul] at this
        calc q y ≤ ‖y‖^4 * q x := this
          _ = q x * (‖y‖^2)^2 := by ring
    have hN : HasFDerivAt (normSquare n) (2 • (innerSL ℝ x)) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hone : normSquare n x = 1 := by rw [hns, hx1]; norm_num
    have hmin : IsLocalMax (fun y => q y - q x * (normSquare n y)^2) x := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      show q y - q x * (‖y‖^2)^2 ≤ q x - q x * (‖x‖^2)^2
      have := hle y
      rw [hx1]; linarith
    have h1 := (hqd x).hasFDerivAt.fun_sub ((hN.pow 2).const_mul (q x))
    have h2 := hmin.hasFDerivAt_eq_zero h1
    refine ⟨q x * 2, ?_⟩
    rw [sub_eq_zero] at h2
    rw [h2, hN.fderiv]
    ext v
    simp [hone]
    ring
end OMAAux_S_mo_322141

theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by exact @OMAAux_S_mo_322141.main_aux
