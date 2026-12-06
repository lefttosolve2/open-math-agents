import OMAStatements.S_mo_47918
import Mathlib

theorem Yp4 {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ι → E) (r : ℝ) (u : ι → E) (c : E) :
    OMA.S_mo_47918.directionCost p u r c =
      OMA.S_mo_47918.directionCost p u r (OMA.S_mo_47918.centerFor p u r) +
        (Fintype.card ι : ℝ) * ‖c - OMA.S_mo_47918.centerFor p u r‖^2 := by
  set m := OMA.S_mo_47918.centerFor p u r with hm
  set w : ι → E := fun i => p i - r • u i with hw
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := ι); positivity
  have hsum : ∑ i, (w i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hm]
    unfold OMA.S_mo_47918.centerFor
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]
  have hd : ∀ x, OMA.S_mo_47918.directionCost p u r x = ∑ i, ‖w i - x‖ ^ 2 := by
    intro x
    unfold OMA.S_mo_47918.directionCost
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 2
    simp only [hw]; abel
  rw [hd, hd]
  have hexp : ∀ i, ‖w i - c‖ ^ 2 = ‖w i - m‖ ^ 2 + 2 * inner ℝ (w i - m) (m - c) + ‖m - c‖ ^ 2 := by
    intro i
    have : w i - c = (w i - m) + (m - c) := by abel
    rw [this, norm_add_sq_real]
  simp only [hexp, sub_self, norm_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum,
    inner_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_sub_rev m c]
  simp

theorem Yp3 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ι → E) (r : ℝ) (u₀ : E) (hr : 0 ≤ r) (hu₀ : ‖u₀‖ = 1) (c : E) :
    ∃ u : ι → E, (∀ i, ‖u i‖ = 1) ∧
      OMA.S_mo_47918.directionCost p u r c = OMA.S_mo_47918.radialCost p r c ∧
      ∀ v : ι → E, (∀ i, ‖v i‖ = 1) →
        OMA.S_mo_47918.radialCost p r c ≤ OMA.S_mo_47918.directionCost p v r c := by
  classical
  let u : ι → E := fun i => if p i = c then u₀ else ‖p i - c‖⁻¹ • (p i - c)
  have hu : ∀ i, ‖u i‖ = 1 := by
    intro i
    by_cases h : p i = c
    · simp [u, h, hu₀]
    · have : p i - c ≠ 0 := sub_ne_zero.2 h
      simp only [u, if_neg h, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 this)
  refine ⟨u, hu, ?_, ?_⟩
  · unfold OMA.S_mo_47918.directionCost OMA.S_mo_47918.radialCost
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dist_eq_norm]
    by_cases h : p i = c
    · simp [u, h, norm_smul, hu₀, abs_of_nonneg hr]
    · have hne : ‖p i - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
      have : p i - (c + r • u i) = (1 - r * ‖p i - c‖⁻¹) • (p i - c) := by
        simp only [u, if_neg h, smul_smul, sub_smul, one_smul]; abel
      rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have : (1 - r * ‖p i - c‖⁻¹) ^ 2 * ‖p i - c‖ ^ 2 = (‖p i - c‖ - r) ^ 2 := by
        field_simp
      rw [this]
  · intro v hv
    unfold OMA.S_mo_47918.directionCost OMA.S_mo_47918.radialCost
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [dist_eq_norm]
    have h1 : |‖p i - c‖ - r| ≤ ‖p i - (c + r • v i)‖ := by
      have : p i - (c + r • v i) = (p i - c) - r • v i := by abel
      rw [this]
      have h2 := abs_norm_sub_norm_le (p i - c) (r • v i)
      rwa [norm_smul, hv i, mul_one, Real.norm_eq_abs, abs_of_nonneg hr] at h2
    calc (‖p i - c‖ - r) ^ 2 = |‖p i - c‖ - r| ^ 2 := (sq_abs _).symm
      _ ≤ ‖p i - (c + r • v i)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem Yp2 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (p : ι → E) (r : ℝ) (x y : E) :
    |OMA.S_mo_47918.radialCost p r x - OMA.S_mo_47918.radialCost p r y| ≤
      dist x y * (∑ i, (|dist (p i) x - r| + |dist (p i) y - r|)) := by
  unfold OMA.S_mo_47918.radialCost
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  have h1 : |dist (p i) x - dist (p i) y| ≤ dist x y := by
    rw [dist_comm (p i) x, dist_comm (p i) y]; exact abs_dist_sub_le x y (p i)
  have : (dist (p i) x - r) ^ 2 - (dist (p i) y - r) ^ 2 =
      (dist (p i) x - dist (p i) y) * ((dist (p i) x - r) + (dist (p i) y - r)) := by ring
  rw [this, abs_mul]
  exact mul_le_mul h1 (abs_add_le _ _) (abs_nonneg _) dist_nonneg

theorem Yrad_ge {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (p : ι → E) (r : ℝ) (x : E) (i : ι) :
    (dist (p i) x - r) ^ 2 ≤ OMA.S_mo_47918.radialCost p r x := by
  unfold OMA.S_mo_47918.radialCost
  exact Finset.single_le_sum (f := fun j => (dist (p j) x - r) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem Ydist_bd {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (p : ι → E) (r : ℝ) (x c₀ : E) (i : ι)
    (h : OMA.S_mo_47918.radialCost p r x ≤ OMA.S_mo_47918.radialCost p r c₀) :
    dist x (p i) ≤ r + Real.sqrt (OMA.S_mo_47918.radialCost p r c₀) := by
  have h1 := (Yrad_ge p r x i).trans h
  have h2 : |dist (p i) x - r| ≤ Real.sqrt (OMA.S_mo_47918.radialCost p r c₀) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  rw [dist_comm]
  linarith [le_abs_self (dist (p i) x - r)]

theorem Ycont {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (p : ι → E) (r : ℝ) :
    Continuous (fun x => OMA.S_mo_47918.radialCost p r x) := by
  unfold OMA.S_mo_47918.radialCost
  fun_prop

theorem Yp1 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [ProperSpace E]
    (p : ι → E) (r : ℝ) (i₀ : ι) (c₀ : E) :
    ∃ c : E, dist c (p i₀) ≤ r + Real.sqrt (OMA.S_mo_47918.radialCost p r c₀) ∧
      ∀ x : E, OMA.S_mo_47918.radialCost p r c ≤ OMA.S_mo_47918.radialCost p r x := by
  set K := Metric.closedBall (p i₀) (r + Real.sqrt (OMA.S_mo_47918.radialCost p r c₀))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hc₀ : c₀ ∈ K := Ydist_bd p r c₀ c₀ i₀ le_rfl
  obtain ⟨c, hcK, hmin⟩ := hK.exists_isMinOn ⟨c₀, hc₀⟩ (Ycont p r).continuousOn
  refine ⟨c, hcK, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact hmin hx
  · have hc0 : OMA.S_mo_47918.radialCost p r c ≤ OMA.S_mo_47918.radialCost p r c₀ := hmin hc₀
    refine hc0.trans ?_
    by_contra hlt
    push Not at hlt
    exact hx (Ydist_bd p r x c₀ i₀ hlt.le)

theorem OMA.solution : type_of% @OMA.S_mo_47918.main := by
  intro ι E _ _ _ _ _ p r i₀ c₀ u₀ hr hu₀
  exact ⟨Yp1 p r i₀ c₀, Yp2 p r, Yp3 p r u₀ hr hu₀, Yp4 p r⟩
