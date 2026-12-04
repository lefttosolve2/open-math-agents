import OMAStatements.S_mo_481108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481108.main := by
  intro C hC
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  let d := n + 2
  have hd : 2 ≤ d := by
    dsimp [d]
    omega
  have hd_pos_nat : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hCd : C ^ 2 < (d : ℝ) := by
    have hd_cast : (d : ℝ) = (n : ℝ) + 2 := by simp [d]
    rw [hd_cast]
    linarith
  have hCs : C < Real.sqrt (d : ℝ) := by
    exact (Real.lt_sqrt hC.le).2 hCd
  refine ⟨d, hd, hCs, ?_, ?_⟩
  · intro N φ
    have hdim :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) <
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      exact Nat.sub_lt hd_pos_nat Nat.zero_lt_one
    have hker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ N u = 0 := by
      by_contra h
      rw [not_exists] at h
      have hinj : Function.Injective N := by
        intro x y hxy
        have hzero : N (x - y) = 0 := by
          rw [map_sub, hxy, sub_self]
        have hsub : x - y = 0 := by
          by_contra hne
          exact (h (x - y)) ⟨hne, hzero⟩
        exact sub_eq_zero.mp hsub
      have hle :
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤
            Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) :=
        LinearMap.finrank_le_finrank_of_injective (f := N) hinj
      exact (lt_irrefl _) (lt_of_lt_of_le hdim hle)
    obtain ⟨u, hu0, huN⟩ := hker
    let v : EuclideanSpace ℝ (Fin d) := (‖u‖⁻¹ : ℝ) • u
    have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    have hvnorm : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu0)),
        inv_mul_cancel₀ hu_norm]
    have hNv : N v = 0 := by
      simp [v, huN]
    by_cases h : 1 ≤ ‖v - φ (N v)‖
    · exact ⟨v, hvnorm.le, h⟩
    · have hvneg : N (-v) = 0 := by
        simp only [map_neg, hNv, neg_zero]
      have hlt : ‖v - φ 0‖ < 1 := by
        have h' : ‖v - φ (N v)‖ < 1 := lt_of_not_ge h
        rwa [hNv] at h'
      have htri : (2 : ℝ) ≤ ‖v - φ 0‖ + ‖-v - φ 0‖ := by
        calc
          (2 : ℝ) = ‖(2 : ℝ) • v‖ := by
            rw [norm_smul, Real.norm_eq_abs, hvnorm]
            norm_num
          _ = ‖(v - φ 0) - (-v - φ 0)‖ := by
            congr 1
            module
          _ ≤ ‖v - φ 0‖ + ‖-v - φ 0‖ := norm_sub_le _ _
      refine ⟨-v, ?_, ?_⟩
      · rw [norm_neg, hvnorm]
      · rw [hvneg]
        linarith
  · classical
    let N : Fin d → EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d - 1)) := fun i =>
      { toFun := fun x => WithLp.toLp 2 (fun j => x (i.succAbove j))
        map_add' := by
          intro x y
          rfl
        map_smul' := by
          intro c x
          rfl }
    let φ : Fin d → EuclideanSpace ℝ (Fin (d - 1)) →
        EuclideanSpace ℝ (Fin d) := fun i y =>
      WithLp.toLp 2 (fun j => Fin.succAboveCases i 0 (fun k => y k) j)
    refine ⟨N, φ, ?_⟩
    intro x hx
    have herr (i : Fin d) :
        x - φ i (N i x) = EuclideanSpace.single i (x i) := by
      ext j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j
      · simp [φ, EuclideanSpace.single]
      · simp [φ, N, EuclideanSpace.single]
        exact sub_self _
    have hnorm (i : Fin d) : ‖x - φ i (N i x)‖ = |x i| := by
      rw [herr i, EuclideanSpace.norm_single, Real.norm_eq_abs]
    have hx_norm : ‖x‖ = Real.sqrt (∑ i : Fin d, (x i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have hQ0 : 0 ≤ ∑ i : Fin d, (x i) ^ 2 := by positivity
    have hx' : Real.sqrt (∑ i : Fin d, (x i) ^ 2) ≤ 1 := by
      rw [← hx_norm]
      exact hx
    have hQ : (∑ i : Fin d, (x i) ^ 2) ≤ 1 := by
      nlinarith [Real.sq_sqrt hQ0,
        Real.sqrt_nonneg (∑ i : Fin d, (x i) ^ 2)]
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq
      (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => |x i|) (g := fun _ => (1 : ℝ))
    have hcs : (∑ i : Fin d, |x i|) ^ 2 ≤
        (∑ i : Fin d, (x i) ^ 2) * (d : ℝ) := by
      simpa [sq_abs] using hcs0
    have hS_sq : (∑ i : Fin d, |x i|) ^ 2 ≤ (d : ℝ) := by
      calc
        (∑ i : Fin d, |x i|) ^ 2 ≤
            (∑ i : Fin d, (x i) ^ 2) * (d : ℝ) := hcs
        _ ≤ 1 * (d : ℝ) := mul_le_mul_of_nonneg_right hQ hd_pos.le
        _ = (d : ℝ) := one_mul _
    have hSnonneg : 0 ≤ ∑ i : Fin d, |x i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsum : (∑ i : Fin d, |x i|) ≤ Real.sqrt (d : ℝ) := by
      calc
        (∑ i : Fin d, |x i|) = Real.sqrt ((∑ i : Fin d, |x i|) ^ 2) :=
          (Real.sqrt_sq hSnonneg).symm
        _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hS_sq
    have havg : (1 / (d : ℝ)) * Real.sqrt (d : ℝ) =
        1 / Real.sqrt (d : ℝ) := by
      have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hd_pos)
      calc
        (1 / (d : ℝ)) * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) / (d : ℝ) := by
          ring
        _ = 1 / Real.sqrt (d : ℝ) := by
          apply (div_eq_div_iff hd_ne hsqrt_ne).2
          nlinarith [Real.sq_sqrt hd_pos.le]
    simp_rw [hnorm]
    calc
      (1 / (d : ℝ)) * ∑ i : Fin d, |x i| ≤
          (1 / (d : ℝ)) * Real.sqrt (d : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / Real.sqrt (d : ℝ) := havg
