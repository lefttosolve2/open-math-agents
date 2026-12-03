import OMAStatements.S_mo_269970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269970.main := by
  intro n hn ε hε
  have hq0 : 0 < ε / (4 + 2 * ε) := by positivity
  have hq1 : ε / (4 + 2 * ε) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hqw : ε / (4 + 2 * ε) * (2 + ε) = ε / 2 := by
    field_simp; ring
  generalize ε / (4 + 2 * ε) = q at hq0 hq1 hqw
  let C : Set ℝ := insert 0 (Set.range fun k : ℕ => q ^ k)
  have hC0 : (0 : ℝ) ∈ C := Set.mem_insert _ _
  let ψ : ℝ → ℝ := fun s => (1 + ε) * Metric.infDist s C
  have hψ0 : ψ 0 = 0 := by simp [ψ, Metric.infDist_zero_of_mem hC0]
  have hψnn : ∀ s, 0 ≤ ψ s := fun s => mul_nonneg (by linarith) Metric.infDist_nonneg
  have hψlip : ∀ s t, |ψ s - ψ t| ≤ (1 + ε) * |s - t| := by
    intro s t
    have h1 : Metric.infDist s C ≤ Metric.infDist t C + dist s t :=
      Metric.infDist_le_infDist_add_dist
    have h2 : Metric.infDist t C ≤ Metric.infDist s C + dist t s :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm t s] at h2
    rw [Real.dist_eq] at h1 h2
    have h3 : |Metric.infDist s C - Metric.infDist t C| ≤ |s - t| := by
      rw [abs_sub_le_iff]; constructor <;> linarith
    simp only [ψ]
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have hψcont : Continuous ψ := continuous_const.mul (Metric.continuous_infDist_pt C)
  let D : ℝ → ℝ := fun s => max s (ψ s)
  have hDcont : Continuous D := continuous_id.max hψcont
  let d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y => max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖|
  have hd0 : ∀ x, d x 0 = D ‖x‖ := by
    intro x
    simp only [d, D, sub_zero, norm_zero, hψ0, abs_of_nonneg (hψnn _)]
  have hdnn : ∀ x y, 0 ≤ d x y := fun x y => le_trans (norm_nonneg _) (le_max_left _ _)
  have hdle : ∀ x y, d x y ≤ (1 + ε) * ‖x - y‖ := by
    intro x y
    apply max_le
    · nlinarith [norm_nonneg (x - y)]
    · exact (hψlip _ _).trans
        (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by linarith))
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [d]
  · intro x y h
    have h1 : ‖x - y‖ ≤ 0 := h ▸ le_max_left _ _
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  · intro x y; simp only [d]; rw [norm_sub_rev, abs_sub_comm]
  · intro x y z
    apply max_le
    · calc ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
        _ ≤ d x y + d y z := add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc |ψ ‖x‖ - ψ ‖z‖| ≤ |ψ ‖x‖ - ψ ‖y‖| + |ψ ‖y‖ - ψ ‖z‖| := abs_sub_le _ _ _
        _ ≤ d x y + d y z := add_le_add (le_max_right _ _) (le_max_right _ _)
  · intro x y
    constructor
    · rw [inv_mul_le_iff₀ (by linarith)]; exact hdle x y
    · have h1 : ‖x - y‖ ≤ d x y := le_max_left _ _
      nlinarith [hdnn x y]
  · intro r₀ hr₀
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hr₀ (by linarith : (0 : ℝ) < 1 + ε)) hq1
    rw [lt_div_iff₀ (by linarith)] at hk
    have hβ : 0 < q ^ k := pow_pos hq0 k
    have hαβ : q ^ (k + 1) = q * q ^ k := pow_succ' q k
    generalize hβdef : q ^ k = β at hk hβ hαβ
    -- the three levels
    have hL : β * (1 + ε) / (2 + ε) < (1 + ε) * (β - q * β) / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      have : (1 + ε) * (β - q * β) / 2 * (2 + ε) = (1 + ε) * β * (1 + ε / 4) := by
        linear_combination (-(1 + ε) * β / 2) * hqw
      rw [this]
      nlinarith [mul_pos hβ hε, mul_pos (mul_pos hβ hε) hε]
    have hm : (q * β + β) / 2 < β * (1 + ε) / (2 + ε) := by
      rw [lt_div_iff₀ (by linarith)]
      have : (q * β + β) / 2 * (2 + ε) = β * (1 + 3 * ε / 4) := by
        linear_combination (β / 2) * hqw
      rw [this]
      nlinarith [mul_pos hβ hε]
    have hxsβ : β * (1 + ε) / (2 + ε) < β := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    set xs : ℝ := β * (1 + ε) / (2 + ε) with hxs
    set L : ℝ := (1 + ε) * (β - q * β) / 2 with hLdef
    set m : ℝ := (q * β + β) / 2 with hmdef
    have hqβ : 0 < q * β := mul_pos hq0 hβ
    have hqβ' : q * β < β := by nlinarith
    have hm0 : 0 < m := by simp only [hmdef]; linarith
    -- D at xs
    have hDxs : D xs = xs := by
      have hβC : β ∈ C := Set.mem_insert_of_mem _ ⟨k, hβdef⟩
      have h1 : Metric.infDist xs C ≤ dist xs β := Metric.infDist_le_dist_of_mem hβC
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)] at h1
      have h2 : (1 + ε) * (β - xs) = xs := by
        simp only [hxs]; field_simp; ring
      have h3 : ψ xs ≤ xs := by
        calc ψ xs ≤ (1 + ε) * (β - xs) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = xs := h2
      exact max_eq_left h3
    -- D at m
    have hDm : L ≤ D m := by
      have h1 : (β - q * β) / 2 ≤ Metric.infDist m C := by
        rw [Metric.le_infDist ⟨0, hC0⟩]
        intro c hc
        rw [Real.dist_eq]
        rcases hc with rfl | ⟨j, rfl⟩
        · rw [sub_zero, abs_of_pos hm0]; simp only [hmdef]; linarith
        · rcases Nat.lt_or_ge k j with hj | hj
          · have : q ^ j ≤ q * β := by
              rw [← hαβ]
              exact pow_le_pow_of_le_one hq0.le hq1.le hj
            calc (β - q * β) / 2 ≤ m - q ^ j := by simp only [hmdef]; linarith
              _ ≤ |m - q ^ j| := le_abs_self _
          · have : β ≤ q ^ j := by
              rw [← hβdef]
              exact pow_le_pow_of_le_one hq0.le hq1.le hj
            calc (β - q * β) / 2 ≤ -(m - q ^ j) := by simp only [hmdef]; linarith
              _ ≤ |m - q ^ j| := neg_le_abs _
      calc L = (1 + ε) * ((β - q * β) / 2) := by simp only [hLdef]; ring
        _ ≤ ψ m := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ D m := le_max_right _ _
    have hxs0 : 0 < xs := lt_trans hm0 hm
    have hLlt : L < r₀ := by
      have : L ≤ (1 + ε) * β := by
        simp only [hLdef]; nlinarith
      linarith
    refine ⟨(xs + L) / 2, by linarith, by linarith, ?_⟩
    set r : ℝ := (xs + L) / 2 with hr
    have hr1 : xs < r := by linarith
    have hr2 : r < L := by linarith
    -- points
    have hD0 : D 0 = 0 := by simp [D, hψ0]
    obtain ⟨sa, ⟨hsa0, hsam⟩, hsa⟩ : r ∈ D '' Set.Ioo 0 m :=
      intermediate_value_Ioo hm0.le hDcont.continuousOn ⟨by rw [hD0]; linarith, by linarith⟩
    obtain ⟨sb, ⟨hsbm, hsbx⟩, hsb⟩ : r ∈ D '' Set.Ioo m xs :=
      intermediate_value_Ioo' hm.le hDcont.continuousOn ⟨by rw [hDxs]; linarith, by linarith⟩
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hna : ‖sa • e‖ = sa := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hsa0.le]
    have hnb : ‖sb • e‖ = sb := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
    have key : ∀ ρ : ℝ, 0 < ρ →
        IsEmpty (ContinuousMap.HomotopyEquiv {x : EuclideanSpace ℝ (Fin n) | d x 0 = r}
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ)) := by
      intro ρ hρ
      refine ⟨fun h => ?_⟩
      let a' : {x : EuclideanSpace ℝ (Fin n) | d x 0 = r} := ⟨sa • e, by
        show d (sa • e) 0 = r
        rw [hd0, hna]; exact hsa⟩
      let b' : {x : EuclideanSpace ℝ (Fin n) | d x 0 = r} := ⟨sb • e, by
        show d (sb • e) 0 = r
        rw [hd0, hnb]; exact hsb⟩
      have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
        apply Module.one_lt_rank_of_one_lt_finrank
        rw [finrank_euclideanSpace_fin]; omega
      have hB : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
        isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 hρ.le)
      have hH := h.left_inv
      obtain ⟨H⟩ := hH
      have j1 : Joined (h.invFun (h.toFun a')) a' := ⟨H.evalAt a'⟩
      have j2 : Joined (h.invFun (h.toFun b')) b' := ⟨H.evalAt b'⟩
      have j3 : Joined (h.invFun (h.toFun a')) (h.invFun (h.toFun b')) :=
        (hB.joined (h.toFun a') (h.toFun b')).map h.invFun.continuous
      obtain ⟨γ⟩ : Joined a' b' := j1.symm.trans (j3.trans j2)
      have hφ : Continuous (fun t : unitInterval => ‖((γ t : {x : EuclideanSpace ℝ (Fin n) | d x 0 = r}) : EuclideanSpace ℝ (Fin n))‖) :=
        continuous_norm.comp (continuous_subtype_val.comp γ.continuous)
      have hmem : m ∈ Set.Icc ‖((γ 0 : {x : EuclideanSpace ℝ (Fin n) | d x 0 = r}) : EuclideanSpace ℝ (Fin n))‖
          ‖((γ 1 : {x : EuclideanSpace ℝ (Fin n) | d x 0 = r}) : EuclideanSpace ℝ (Fin n))‖ := by
        rw [γ.source, γ.target]
        show m ∈ Set.Icc ‖sa • e‖ ‖sb • e‖
        rw [hna, hnb]
        exact ⟨hsam.le, hsbm.le⟩
      obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hφ hmem
      have hmem2 : d (γ t : EuclideanSpace ℝ (Fin n)) 0 = r := (γ t).2
      rw [hd0] at hmem2
      simp only at ht
      rw [ht] at hmem2
      linarith
    exact ⟨key _ (by positivity), key _ (by positivity)⟩
