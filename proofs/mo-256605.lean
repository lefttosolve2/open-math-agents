import OMAStatements.S_mo_256605

open MeasureTheory Filter Topology OMA.S_mo_256605
open scoped Classical OMA.S_mo_256605

namespace Mo256605Proof

noncomputable section

variable {p : ℕ} [Fact p.Prime]

private instance : Measure.IsAddHaarMeasure (padicHaar p) :=
  inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaarMeasure (padicUnitBall p)))

/-! ### Section 1: Basic `p`-adic norm, valuation, and Haar measure lemmas -/

private lemma p_pos : (0 : ℝ) < (p : ℝ) :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma p_gt_one : (1 : ℝ) < (p : ℝ) :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma p_ne_zero_real : (p : ℝ) ≠ 0 :=
  ne_of_gt (p_pos (p := p))

private lemma p_ne_zero_complex : (p : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma p_ne_zero_padic : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma padic_norm_lt_iff_le_pred {x : ℚ_[p]} {k : ℤ} :
    ‖x‖ < (p : ℝ) ^ k ↔ ‖x‖ ≤ (p : ℝ) ^ (k - 1) := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]
      exact le_of_lt (zpow_pos (p_pos (p := p)) _)
    · rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
      have hlt : -x.valuation < k :=
        (zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mp hx
      have hle : -x.valuation ≤ k - 1 := by omega
      exact (zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr hle
  · intro hx
    exact lt_of_le_of_lt hx
      ((zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega))

private lemma padic_norm_le_iff_lt_succ {x : ℚ_[p]} {k : ℤ} :
    ‖x‖ ≤ (p : ℝ) ^ k ↔ ‖x‖ < (p : ℝ) ^ (k + 1) := by
  have := padic_norm_lt_iff_le_pred (p := p) (x := x) (k := k + 1)
  simpa using this.symm

private lemma padic_norm_add_le_max (x y : ℚ_[p]) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_le_max x y

private lemma padic_norm_add_eq_left {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) :
    ‖x + y‖ = ‖x‖ :=
  (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)).trans (max_eq_left h.le)

private lemma padic_norm_sub_eq_left {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) :
    ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact padic_norm_add_eq_left (by simpa using h)

private def pUnit (p : ℕ) [Fact p.Prime] (k : ℤ) : ℚ_[p]ˣ :=
  Units.mk0 ((p : ℚ_[p]) ^ k) (zpow_ne_zero k (p_ne_zero_padic (p := p)))

@[simp]
private lemma pUnit_val (k : ℤ) : ((pUnit p k : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) ^ k := rfl

private lemma norm_pUnit (k : ℤ) : ‖((pUnit p k : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ (-k) := by
  simp [pUnit_val]

private lemma padicHaar_closedBall_zero_one :
    padicHaar p (Metric.closedBall (0 : ℚ_[p]) 1) = 1 :=
  Measure.addHaarMeasure_self

private lemma closedBall_padic_eq_iUnion_nat (n : ℕ) :
    Metric.closedBall (0 : ℚ_[p]) 1 =
      ⋃ j ∈ Finset.range (p ^ n),
        Metric.closedBall (j : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ))) := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · intro hx
    let z : ℤ_[p] := ⟨x, hx⟩
    refine ⟨z.appr n, z.appr_lt n, ?_⟩
    have hspec := ((z - (z.appr n : ℤ_[p])).norm_le_pow_iff_mem_span_pow n).mpr (z.appr_spec n)
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at hspec
    exact hspec
  · rintro ⟨j, _, hj⟩
    have h1 : ‖(j : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one (j : ℤ_[p])
    have h2 : ‖x - (j : ℚ_[p])‖ ≤ 1 :=
      le_trans hj (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega))
    have h3 : x = (x - (j : ℚ_[p])) + (j : ℚ_[p]) := by ring
    rw [h3]
    exact le_trans (padic_norm_add_le_max _ _) (max_le h2 h1)

private lemma pairwiseDisjoint_closedBall_nat (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (p ^ n)) : Set ℕ)
      (fun j => Metric.closedBall (j : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ)))) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [Metric.mem_closedBall, dist_eq_norm] at hx₁ hx₂
  have hdiff : ‖((j₁ : ℤ_[p]) - (j₂ : ℤ_[p]) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    have heq : (j₁ : ℚ_[p]) - (j₂ : ℚ_[p]) = (x - (j₂ : ℚ_[p])) + -(x - (j₁ : ℚ_[p])) := by ring
    change ‖(j₁ : ℚ_[p]) - (j₂ : ℚ_[p])‖ ≤ _
    rw [heq]
    exact le_trans (padic_norm_add_le_max _ _) (max_le hx₂ (by rw [norm_neg]; exact hx₁))
  have hmem : ((j₁ : ℤ_[p]) - (j₂ : ℤ_[p])) ∈ Ideal.span {(p : ℤ_[p]) ^ n} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp (by simpa using hdiff)
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero,
    map_natCast, map_natCast] at hmem
  have hval : (j₁ : ZMod (p ^ n)).val = (j₂ : ZMod (p ^ n)).val := congrArg ZMod.val hmem
  rw [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at hval
  exact hne hval

private lemma padicHaar_closedBall_translate (a : ℚ_[p]) (r : ℝ) :
    padicHaar p (Metric.closedBall a r) = padicHaar p (Metric.closedBall (0 : ℚ_[p]) r) := by
  have heq : Metric.closedBall a r = (a + ·) '' Metric.closedBall (0 : ℚ_[p]) r := by
    ext x
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · intro hx; exact ⟨x - a, hx, by ring⟩
    · rintro ⟨y, hy, rfl⟩; simpa [add_sub_cancel_left] using hy
  rw [heq, Set.image_add_left]
  exact measure_preimage_add (padicHaar p) (-a) _

private lemma padicHaar_closedBall_neg_nat (n : ℕ) :
    padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ)))) =
      ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ))) := by
  have hmul := padicHaar_closedBall_zero_one (p := p)
  rw [closedBall_padic_eq_iUnion_nat (p := p) n,
    measure_biUnion_finset (pairwiseDisjoint_closedBall_nat (p := p) n)
      (fun _ _ => measurableSet_closedBall)] at hmul
  simp only [padicHaar_closedBall_translate, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hmul
  have hne0 : ((p ^ n : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  have hnetop : ((p ^ n : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hinv : padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ)))) =
      ((p ^ n : ℕ) : ENNReal)⁻¹ := by
    calc padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ))))
        = ((p ^ n : ℕ) : ENNReal)⁻¹ *
            (((p ^ n : ℕ) : ENNReal) *
              padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ))))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
      _ = ((p ^ n : ℕ) : ENNReal)⁻¹ := by rw [hmul, mul_one]
  rw [hinv, zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos (p_pos (p := p)) n)]
  simp [ENNReal.ofReal_pow (le_of_lt (p_pos (p := p)))]

private lemma padicHaar_preimage_mul (c : ℚ_[p]) (hc : c ≠ 0) (s : Set ℚ_[p]) :
    padicHaar p ((c * ·) ⁻¹' s) = ENNReal.ofReal ‖c‖⁻¹ * padicHaar p s := by
  let e : ℚ_[p] ≃ₜ ℚ_[p] := Homeomorph.mulLeft₀ c hc
  let μ' : Measure ℚ_[p] := Measure.map (c * ·) (padicHaar p)
  have hmeas_e : Measurable (c * ·) := (continuous_const_mul c).measurable
  have : Measure.IsAddLeftInvariant μ' := by
    constructor
    intro a
    ext t ht
    rw [Measure.map_apply (continuous_const_add a).measurable ht,
      Measure.map_apply hmeas_e (ht.preimage (continuous_const_add a).measurable),
      Measure.map_apply hmeas_e ht]
    have hpre : (c * ·) ⁻¹' ((a + ·) ⁻¹' t) = (c⁻¹ * a + ·) ⁻¹' ((c * ·) ⁻¹' t) := by
      ext x
      simp only [Set.mem_preimage]
      have : c * (c⁻¹ * a + x) = a + c * x := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      rw [this]
    rw [hpre, measure_preimage_add]
  have : IsFiniteMeasureOnCompacts μ' := by
    constructor
    intro K hK
    rw [Measure.map_apply hmeas_e hK.measurableSet]
    have hcomp : IsCompact ((c * ·) ⁻¹' K) := by
      simpa [e] using e.isClosedEmbedding.isCompact_preimage hK
    exact hcomp.measure_lt_top
  have huniq := Measure.isAddLeftInvariant_eq_smul μ' (padicHaar p)
  have huniq_apply : ∀ t, μ' t =
      (Measure.addHaarScalarFactor μ' (padicHaar p) : ENNReal) * padicHaar p t := by
    intro t
    have ht := congrArg (fun m : Measure ℚ_[p] => m t) huniq
    rw [Measure.smul_apply, ENNReal.smul_def] at ht
    exact ht
  have hfactor : (Measure.addHaarScalarFactor μ' (padicHaar p) : ENNReal) =
      ENNReal.ofReal ‖c‖⁻¹ := by
    by_cases hvc : 0 ≤ c.valuation
    · let n : ℕ := c.valuation.toNat
      have hn : (n : ℤ) = c.valuation := Int.toNat_of_nonneg hvc
      have hnorm : ‖c‖ = (p : ℝ) ^ (-(n : ℤ)) := by
        rw [Padic.norm_eq_zpow_neg_valuation hc, hn]
      have h1 : μ' (Metric.closedBall (0 : ℚ_[p]) ‖c‖) = 1 := by
        rw [Measure.map_apply hmeas_e measurableSet_closedBall]
        have hpre : (c * ·) ⁻¹' Metric.closedBall (0 : ℚ_[p]) ‖c‖ =
            Metric.closedBall (0 : ℚ_[p]) 1 := by
          ext x
          simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_mul]
          exact mul_le_iff_le_one_right (norm_pos_iff.mpr hc)
        rw [hpre, padicHaar_closedBall_zero_one]
      have h2 := huniq_apply (Metric.closedBall (0 : ℚ_[p]) ‖c‖)
      rw [h1, hnorm, padicHaar_closedBall_neg_nat] at h2
      have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (p_pos (p := p)) _
      have hne0 : ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ))) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
      have hnetop : ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ))) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [hnorm, ENNReal.ofReal_inv_of_pos hpos]
      calc (Measure.addHaarScalarFactor μ' (padicHaar p) : ENNReal)
          = (Measure.addHaarScalarFactor μ' (padicHaar p) : ENNReal) *
              (ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ))) *
                (ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ))))⁻¹) := by
              rw [ENNReal.mul_inv_cancel hne0 hnetop, mul_one]
        _ = ((Measure.addHaarScalarFactor μ' (padicHaar p) : ENNReal) *
              ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ)))) *
              (ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ))))⁻¹ := by rw [mul_assoc]
        _ = (ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ))))⁻¹ := by rw [← h2, one_mul]
    · let n : ℕ := (-c.valuation).toNat
      have hn : (n : ℤ) = -c.valuation := Int.toNat_of_nonneg (by omega)
      have hnorm : ‖c‖ = (p : ℝ) ^ (n : ℤ) := by
        rw [Padic.norm_eq_zpow_neg_valuation hc, hn]
      have h1 : μ' (Metric.closedBall (0 : ℚ_[p]) 1) =
          ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ))) := by
        rw [Measure.map_apply hmeas_e measurableSet_closedBall]
        have hpre : (c * ·) ⁻¹' Metric.closedBall (0 : ℚ_[p]) 1 =
            Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ))) := by
          ext x
          simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_mul, hnorm]
          rw [zpow_neg, ← le_inv_mul_iff₀ (zpow_pos (p_pos (p := p)) _)]
          simp [mul_comm]
        rw [hpre, padicHaar_closedBall_neg_nat]
      have h2 := huniq_apply (Metric.closedBall (0 : ℚ_[p]) 1)
      rw [h1, padicHaar_closedBall_zero_one, mul_one] at h2
      rw [← h2, hnorm, zpow_neg]
  have hpre : padicHaar p ((c * ·) ⁻¹' s) = μ' s := by
    have hmap_apply := e.measurableEmbedding.map_apply (padicHaar p) s
    exact hmap_apply.symm
  rw [hpre, huniq_apply, hfactor]

private lemma padicHaar_closedBall (k : ℤ) :
    padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)) =
      ENNReal.ofReal ((p : ℝ) ^ k) := by
  have hpre' : Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) =
      (((p : ℚ_[p]) ^ k) * ·) ⁻¹' Metric.closedBall (0 : ℚ_[p]) 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_mul,
      Padic.norm_p_zpow]
    rw [zpow_neg, inv_mul_le_iff₀ (zpow_pos (p_pos (p := p)) k), mul_one]
  rw [hpre', padicHaar_preimage_mul ((p : ℚ_[p]) ^ k) (zpow_ne_zero k (p_ne_zero_padic (p := p))),
    padicHaar_closedBall_zero_one, mul_one, Padic.norm_p_zpow, zpow_neg, inv_inv]

private lemma padicHaar_closedBall_center (a : ℚ_[p]) (k : ℤ) :
    padicHaar p (Metric.closedBall a ((p : ℝ) ^ k)) = ENNReal.ofReal ((p : ℝ) ^ k) := by
  rw [padicHaar_closedBall_translate, padicHaar_closedBall]

private lemma closedBall_eq_closedBall_union_sphere (k : ℤ) :
    Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) =
      Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (k - 1)) ∪
        Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k) := by
  ext x
  simp only [Set.mem_union, Metric.mem_closedBall, Metric.mem_sphere, dist_zero_right]
  rw [← padic_norm_lt_iff_le_pred]
  exact le_iff_lt_or_eq

private lemma disjoint_closedBall_sphere (k : ℤ) :
    Disjoint (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (k - 1)))
      (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [Metric.mem_closedBall, dist_zero_right] at hx1
  rw [Metric.mem_sphere, dist_zero_right] at hx2
  have hlt : (p : ℝ) ^ (k - 1) < (p : ℝ) ^ k :=
    (zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)
  linarith

private lemma padicHaar_sphere (k : ℤ) :
    padicHaar p (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) =
      ENNReal.ofReal ((p : ℝ) ^ k * (1 - (p : ℝ)⁻¹)) := by
  have h := congrArg (padicHaar p) (closedBall_eq_closedBall_union_sphere (p := p) k)
  rw [measure_union (disjoint_closedBall_sphere (p := p) k)
      (isCompact_sphere _ _).isClosed.measurableSet,
    padicHaar_closedBall, padicHaar_closedBall] at h
  have hsub : (p : ℝ) ^ k - (p : ℝ) ^ (k - 1) = (p : ℝ) ^ k * (1 - (p : ℝ)⁻¹) := by
    rw [zpow_sub₀ (p_ne_zero_real (p := p)), zpow_one]; ring
  have hnonneg : 0 ≤ (p : ℝ) ^ (k - 1) := le_of_lt (zpow_pos (p_pos (p := p)) _)
  rw [← hsub, ENNReal.ofReal_sub _ hnonneg]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top (by rw [add_comm]; exact h.symm)

private lemma padicHaar_singleton_zero : padicHaar p ({0} : Set ℚ_[p]) = 0 := by
  apply le_antisymm _ zero_le
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  by_cases hεtop : ε = ⊤
  · rw [hεtop]; exact le_top
  have hεpos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hεtop
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (p_gt_one (p := p))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hεpos hinv_lt
  have hsub : ({0} : Set ℚ_[p]) ⊆ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ))) := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, Metric.mem_closedBall, dist_self]
    exact le_of_lt (zpow_pos (p_pos (p := p)) _)
  calc padicHaar p ({0} : Set ℚ_[p])
      ≤ padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ)))) := measure_mono hsub
    _ = ENNReal.ofReal ((p : ℝ) ^ (-(n : ℤ))) := padicHaar_closedBall _
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by
        rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hn.le)
    _ = ε := ENNReal.ofReal_toReal hεtop

private lemma integral_mul_left_padic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℚ_[p]) (hc : c ≠ 0) (f : ℚ_[p] → E) :
    ∫ x, f (c * x) ∂(padicHaar p) = (‖c‖⁻¹ : ℝ) • ∫ x, f x ∂(padicHaar p) := by
  let e : ℚ_[p] ≃ₜ ℚ_[p] := Homeomorph.mulLeft₀ c hc
  have hmap : Measure.map (c * ·) (padicHaar p) = ENNReal.ofReal ‖c‖⁻¹ • padicHaar p := by
    ext s _
    change (Measure.map e (padicHaar p)) s = _
    rw [e.measurableEmbedding.map_apply, Measure.smul_apply, smul_eq_mul]
    exact padicHaar_preimage_mul c hc s
  have h1 : ∫ x, f (c * x) ∂(padicHaar p) = ∫ y, f y ∂(Measure.map (c * ·) (padicHaar p)) :=
    (e.measurableEmbedding.integral_map f).symm
  rw [h1, hmap, integral_smul_measure]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg c))]

private lemma integral_padic_compl_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℚ_[p] → E) :
    ∫ x in ({0} : Set ℚ_[p])ᶜ, f x ∂(padicHaar p) = ∫ x, f x ∂(padicHaar p) := by
  have hres : (padicHaar p).restrict ({0} : Set ℚ_[p])ᶜ = padicHaar p :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp [padicHaar_singleton_zero (p := p)])
  rw [hres]

private lemma compl_zero_eq_iUnion_sphere :
    (({0} : Set ℚ_[p])ᶜ) = ⋃ k : ℤ, Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k) := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Metric.mem_sphere,
    dist_zero_right]
  constructor
  · intro hx
    exact ⟨-x.valuation, Padic.norm_eq_zpow_neg_valuation hx⟩
  · rintro ⟨k, hk⟩ rfl
    rw [norm_zero] at hk
    exact ne_of_lt (zpow_pos (p_pos (p := p)) k) hk

private lemma pairwise_disjoint_sphere :
    Pairwise (Function.onFun Disjoint (fun k : ℤ => Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k))) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  rw [Metric.mem_sphere, dist_zero_right] at hx1 hx2
  have heq : (p : ℝ) ^ k₁ = (p : ℝ) ^ k₂ := hx1.symm.trans hx2
  exact hne ((zpow_right_injective₀ (p_pos (p := p)) (ne_of_gt (p_gt_one (p := p)))) heq)

private lemma integral_padic_eq_tsum_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℚ_[p] → E} (hf : Integrable f (padicHaar p)) :
    ∫ x, f x ∂(padicHaar p) =
      ∑' k : ℤ, ∫ x in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k), f x ∂(padicHaar p) := by
  rw [← integral_padic_compl_zero, compl_zero_eq_iUnion_sphere]
  exact integral_iUnion (fun _ => (isCompact_sphere _ _).isClosed.measurableSet)
    (pairwise_disjoint_sphere (p := p)) hf.integrableOn

private lemma integrable_padic_of_spheres {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℚ_[p] → E}
    (hloc : ∀ k : ℤ, IntegrableOn f (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) (padicHaar p))
    (hsum : Summable (fun k : ℤ =>
      ∫ x in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k), ‖f x‖ ∂(padicHaar p))) :
    Integrable f (padicHaar p) := by
  have hae : AEStronglyMeasurable f (padicHaar p) := by
    have h1 : AEStronglyMeasurable f
        ((padicHaar p).restrict (⋃ k : ℤ, Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k))) :=
      aestronglyMeasurable_iUnion_iff.mpr (fun k => (hloc k).aestronglyMeasurable)
    rw [← compl_zero_eq_iUnion_sphere] at h1
    have hres : (padicHaar p).restrict ({0} : Set ℚ_[p])ᶜ = padicHaar p :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp [padicHaar_singleton_zero (p := p)])
    rwa [hres] at h1
  refine ⟨hae, ?_⟩
  rw [hasFiniteIntegral_def]
  have h1 : ∫⁻ x, ‖f x‖ₑ ∂(padicHaar p) =
      ∫⁻ x in ⋃ k : ℤ, Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k), ‖f x‖ₑ ∂(padicHaar p) := by
    rw [← compl_zero_eq_iUnion_sphere]
    have hres : (padicHaar p).restrict ({0} : Set ℚ_[p])ᶜ = padicHaar p :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp [padicHaar_singleton_zero (p := p)])
    rw [hres]
  rw [h1, lintegral_iUnion (fun _ => (isCompact_sphere _ _).isClosed.measurableSet)
    (pairwise_disjoint_sphere (p := p))]
  have hterm : ∀ k : ℤ, ∫⁻ x in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k), ‖f x‖ₑ ∂(padicHaar p) =
      ENNReal.ofReal (∫ x in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k), ‖f x‖ ∂(padicHaar p)) := by
    intro k
    rw [ofReal_integral_norm_eq_lintegral_enorm (hloc k)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hsum]
  exact ENNReal.ofReal_lt_top

/-! ### Section 2: Canonical unramified character `stdPsi` and character orthogonality -/

private lemma padic_mul_p_pow_norm_le_one (x : ℚ_[p]) :
    ‖(p : ℚ_[p]) ^ (-x.valuation).toNat * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hx,
      ← zpow_add₀ (p_ne_zero_real (p := p))]
    apply zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p)))
    omega

private lemma padicUnitScale_coe (x : ℚ_[p]) :
    ((padicUnitScale p x : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ (-x.valuation).toNat * x := by
  have h : padicUnitScale p x =
      ⟨(p : ℚ_[p]) ^ (-x.valuation).toNat * x, padic_mul_p_pow_norm_le_one x⟩ :=
    dif_pos (padic_mul_p_pow_norm_le_one x)
  rw [h]

private lemma zmod_val_toZModPow_mul_p (k : ℕ) (z : ℤ_[p]) :
    (PadicInt.toZModPow (k + 1) ((p : ℤ_[p]) * z)).val =
      p * (PadicInt.toZModPow k z).val := by
  let a := (PadicInt.toZModPow k z).val
  have ha_lt : a < p ^ k := ZMod.val_lt _
  have hsub : z - (a : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_self]
  rw [Ideal.mem_span_singleton] at hsub
  rcases hsub with ⟨w, hw⟩
  have hmul : (p : ℤ_[p]) * z - ((p * a : ℕ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨w, ?_⟩
    push_cast
    calc (p : ℤ_[p]) * z - (p : ℤ_[p]) * (a : ℤ_[p])
        = (p : ℤ_[p]) * (z - (a : ℤ_[p])) := by ring
      _ = (p : ℤ_[p]) * ((p : ℤ_[p]) ^ k * w) := by rw [hw]
      _ = (p : ℤ_[p]) ^ (k + 1) * w := by rw [pow_succ']; ring
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at hmul
  rw [hmul, ZMod.val_natCast_of_lt]
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left ha_lt (Fact.out : p.Prime).pos

private lemma zmod_val_toZModPow_mul_p_pow (k d : ℕ) (z : ℤ_[p]) :
    (PadicInt.toZModPow (k + d) ((p : ℤ_[p]) ^ d * z)).val =
      p ^ d * (PadicInt.toZModPow k z).val := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (p : ℤ_[p]) ^ (d + 1) * z = (p : ℤ_[p]) * ((p : ℤ_[p]) ^ d * z) := by
      rw [pow_succ']; ring
    rw [← add_assoc, h1, zmod_val_toZModPow_mul_p, ih, pow_succ']
    ring

private lemma stdPsiFun_eq_of_le (x : ℚ_[p]) (k : ℕ) (hk : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1) :
    stdPsiFun p x =
      Complex.exp (2 * Real.pi * Complex.I *
        (((PadicInt.toZModPow k ⟨(p : ℚ_[p]) ^ k * x, hk⟩).val : ℝ) / (p : ℝ) ^ k)) := by
  let k₀ := (-x.valuation).toNat
  by_cases hle : k₀ ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hz : (⟨(p : ℚ_[p]) ^ (k₀ + d) * x, hk⟩ : ℤ_[p]) =
        (p : ℤ_[p]) ^ d * padicUnitScale p x := by
      apply Subtype.ext
      change (p : ℚ_[p]) ^ (k₀ + d) * x = (p : ℚ_[p]) ^ d * ((padicUnitScale p x : ℤ_[p]) : ℚ_[p])
      rw [padicUnitScale_coe, pow_add]; ring
    rw [stdPsiFun]
    change Complex.exp (2 * Real.pi * Complex.I *
        (((PadicInt.toZModPow k₀ (padicUnitScale p x)).val : ℝ) / (p : ℝ) ^ k₀)) = _
    rw [hz, zmod_val_toZModPow_mul_p_pow]
    push_cast
    rw [pow_add]
    have hpd : ((p : ℂ) ^ d) ≠ 0 := pow_ne_zero d (p_ne_zero_complex (p := p))
    congr 1
    field_simp [hpd]
  · push Not at hle
    have hx0 : x = 0 := by
      by_contra hne
      rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hne,
        ← zpow_add₀ (p_ne_zero_real (p := p))] at hk
      have hnonpos : -(k : ℤ) + -x.valuation ≤ 0 :=
        (zpow_le_one_iff_right₀ (p_gt_one (p := p))).mp hk
      have : k₀ ≤ k := by omega
      omega
    subst hx0
    let z0 : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * 0, hk⟩
    have h0 : z0 = 0 := Subtype.ext (by simp [z0])
    have h1 : padicUnitScale p (0 : ℚ_[p]) = 0 := by
      apply Subtype.ext
      simp [padicUnitScale_coe]
    change stdPsiFun p 0 = Complex.exp (2 * Real.pi * Complex.I *
      (((PadicInt.toZModPow k z0).val : ℝ) / (p : ℝ) ^ k))
    rw [h0, stdPsiFun, h1, map_zero, ZMod.val_zero]
    simp

private lemma stdPsiFun_zero : stdPsiFun p 0 = 1 := by
  have hk : ‖(p : ℚ_[p]) ^ 0 * (0 : ℚ_[p])‖ ≤ 1 := by simp
  rw [stdPsiFun_eq_of_le 0 0 hk]
  let z0 : ℤ_[p] := ⟨(p : ℚ_[p]) ^ 0 * 0, hk⟩
  have h0 : z0 = 0 := Subtype.ext (by simp [z0])
  change Complex.exp (2 * Real.pi * Complex.I *
    (((PadicInt.toZModPow 0 z0).val : ℝ) / (p : ℝ) ^ 0)) = 1
  rw [h0, map_zero, ZMod.val_zero]
  simp

private lemma stdPsiFun_add (x y : ℚ_[p]) :
    stdPsiFun p (x + y) = stdPsiFun p x * stdPsiFun p y := by
  let k := max (-x.valuation).toNat (-y.valuation).toNat
  have hpow_le : ∀ d : ℕ, ‖(p : ℚ_[p]) ^ d‖ ≤ 1 := fun d => by
    rw [Padic.norm_p_pow]
    exact zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega)
  have hx : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_add_of_le (le_max_left (-x.valuation).toNat (-y.valuation).toNat)
    rw [show k = (-x.valuation).toNat + d from hd, pow_add, mul_right_comm, norm_mul]
    calc ‖(p : ℚ_[p]) ^ (-x.valuation).toNat * x‖ * ‖(p : ℚ_[p]) ^ d‖
        ≤ 1 * 1 :=
          mul_le_mul (padic_mul_p_pow_norm_le_one x) (hpow_le d) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hy : ‖(p : ℚ_[p]) ^ k * y‖ ≤ 1 := by
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_add_of_le (le_max_right (-x.valuation).toNat (-y.valuation).toNat)
    rw [show k = (-y.valuation).toNat + d from hd, pow_add, mul_right_comm, norm_mul]
    calc ‖(p : ℚ_[p]) ^ (-y.valuation).toNat * y‖ * ‖(p : ℚ_[p]) ^ d‖
        ≤ 1 * 1 :=
          mul_le_mul (padic_mul_p_pow_norm_le_one y) (hpow_le d) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hxy : ‖(p : ℚ_[p]) ^ k * (x + y)‖ ≤ 1 := by
    rw [mul_add]
    exact le_trans (padic_norm_add_le_max _ _) (max_le hx hy)
  rw [stdPsiFun_eq_of_le (x + y) k hxy, stdPsiFun_eq_of_le x k hx, stdPsiFun_eq_of_le y k hy,
    ← Complex.exp_add]
  let zx : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * x, hx⟩
  let zy : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * y, hy⟩
  have hsum : (⟨(p : ℚ_[p]) ^ k * (x + y), hxy⟩ : ℤ_[p]) = zx + zy := by
    apply Subtype.ext; change _ = _ + _; ring
  rw [hsum, map_add]
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  have hval : ((PadicInt.toZModPow k zx + PadicInt.toZModPow k zy).val : ℕ) =
      ((PadicInt.toZModPow k zx).val + (PadicInt.toZModPow k zy).val) % p ^ k :=
    ZMod.val_add _ _
  let q : ℕ := ((PadicInt.toZModPow k zx).val + (PadicInt.toZModPow k zy).val) / p ^ k
  have hdiv : (((PadicInt.toZModPow k zx).val + (PadicInt.toZModPow k zy).val : ℕ) : ℝ) =
      (((PadicInt.toZModPow k zx + PadicInt.toZModPow k zy).val : ℕ) : ℝ) +
        (p ^ k : ℝ) * (q : ℝ) := by
    rw [hval]
    have hmod := Nat.mod_add_div ((PadicInt.toZModPow k zx).val + (PadicInt.toZModPow k zy).val)
      (p ^ k)
    exact_mod_cast hmod.symm
  have hpk : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero k (p_ne_zero_real (p := p))
  have hdiff :
      2 * Real.pi * Complex.I *
        (((PadicInt.toZModPow k zx).val : ℝ) / (p : ℝ) ^ k) +
      2 * Real.pi * Complex.I *
        (((PadicInt.toZModPow k zy).val : ℝ) / (p : ℝ) ^ k) =
      2 * Real.pi * Complex.I *
        (((PadicInt.toZModPow k zx + PadicInt.toZModPow k zy).val : ℝ) / (p : ℝ) ^ k) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hr : (((PadicInt.toZModPow k zx).val : ℝ) / (p : ℝ) ^ k) +
        (((PadicInt.toZModPow k zy).val : ℝ) / (p : ℝ) ^ k) =
        (((PadicInt.toZModPow k zx + PadicInt.toZModPow k zy).val : ℝ) / (p : ℝ) ^ k) +
          (q : ℝ) := by
      rw [← add_div]
      have hcast : ((PadicInt.toZModPow k zx).val : ℝ) + ((PadicInt.toZModPow k zy).val : ℝ) =
          (((PadicInt.toZModPow k zx).val + (PadicInt.toZModPow k zy).val : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast, hdiv]
      field_simp [hpk]
    have hc : ((((PadicInt.toZModPow k zx).val : ℝ) / (p : ℝ) ^ k : ℝ) : ℂ) +
        ((((PadicInt.toZModPow k zy).val : ℝ) / (p : ℝ) ^ k : ℝ) : ℂ) =
        ((((PadicInt.toZModPow k zx + PadicInt.toZModPow k zy).val : ℝ) / (p : ℝ) ^ k : ℝ) : ℂ) +
          (q : ℂ) := by exact_mod_cast hr
    push_cast at hc ⊢
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hc
  rw [hdiff, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma exists_stdPsi :
    ∃ ψ : AddChar ℚ_[p] ℂ, (∀ x, ψ x = stdPsiFun p x) ∧ IsUnramifiedAddChar p ψ := by
  let ψ : AddChar ℚ_[p] ℂ :=
    { toFun := stdPsiFun p
      map_zero_eq_one' := stdPsiFun_zero
      map_add_eq_mul' := stdPsiFun_add }
  refine ⟨ψ, fun _ => rfl, ?_, ?_⟩
  · intro x hx
    change stdPsiFun p x = 1
    have h0 : ‖(p : ℚ_[p]) ^ 0 * x‖ ≤ 1 := by simpa using hx
    rw [stdPsiFun_eq_of_le x 0 h0]
    have hval : (PadicInt.toZModPow 0 ⟨(p : ℚ_[p]) ^ 0 * x, h0⟩).val = 0 := by
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      have heq : PadicInt.toZModPow 0 ⟨(p : ℚ_[p]) ^ 0 * x, h0⟩ = 0 := Subsingleton.elim _ _
      rw [heq]; exact ZMod.val_zero
    rw [hval]
    simp
  · refine ⟨(p : ℚ_[p])⁻¹, by rw [norm_inv, Padic.norm_p, inv_inv], ?_⟩
    change stdPsiFun p (p : ℚ_[p])⁻¹ ≠ 1
    have h1 : ‖(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹‖ ≤ 1 := by
      rw [pow_one, mul_inv_cancel₀ (p_ne_zero_padic (p := p)), norm_one]
    rw [stdPsiFun_eq_of_le (p : ℚ_[p])⁻¹ 1 h1]
    let z1 : ℤ_[p] := ⟨(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹, h1⟩
    have hone : z1 = 1 := Subtype.ext (by
      change (p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹ = ((1 : ℤ_[p]) : ℚ_[p])
      simp [p_ne_zero_padic (p := p)])
    change Complex.exp (2 * Real.pi * Complex.I *
      (((PadicInt.toZModPow 1 z1).val : ℝ) / (p : ℝ) ^ 1)) ≠ 1
    rw [hone, map_one, pow_one]
    have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one]
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨n, hn⟩
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq : ((1 : ℝ) / (p : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2pi
      simpa [mul_comm, mul_left_comm, mul_assoc] using hn
    have hr : (1 : ℝ) / (p : ℝ) = (n : ℝ) := by exact_mod_cast hq
    have hpos : (0 : ℝ) < (n : ℝ) := by rw [← hr]; exact one_div_pos.mpr (p_pos (p := p))
    have hlt1 : (n : ℝ) < 1 := by
      rw [← hr, div_lt_one (p_pos (p := p))]; exact p_gt_one (p := p)
    have h1n : (0 : ℤ) < n := by exact_mod_cast hpos
    have h2n : n < 1 := by exact_mod_cast hlt1
    omega

private lemma psi_norm_eq_one {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ) (x : ℚ_[p]) :
    ‖ψ x‖ = 1 := by
  let k := (-x.valuation).toNat
  have h1 : ‖(p ^ k : ℕ) • x‖ ≤ 1 := by
    rw [nsmul_eq_mul, Nat.cast_pow]
    exact padic_mul_p_pow_norm_le_one x
  have hpow : ψ x ^ (p ^ k) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    exact hψ.1 _ h1
  have hnpow : ‖ψ x‖ ^ (p ^ k) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (ne_of_gt hpos)).mp hnpow

private lemma psi_neg_eq_star {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ) (x : ℚ_[p]) :
    ψ (-x) = starRingEnd ℂ (ψ x) := by
  have hmul : ψ (-x) * ψ x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hnorm : Complex.normSq (ψ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq, psi_norm_eq_one hψ x, one_pow]
  have hmul' : starRingEnd ℂ (ψ x) * ψ x = 1 := by
    rw [mul_comm, Complex.mul_conj, hnorm, Complex.ofReal_one]
  have hne : ψ x ≠ 0 := by
    intro h0
    have h1 := psi_norm_eq_one hψ x
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (hmul.trans hmul'.symm)

private lemma psi_continuous {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ) :
    Continuous ψ := by
  rw [continuous_iff_continuousAt]
  intro x
  have hev : ψ =ᶠ[𝓝 x] fun _ => ψ x := by
    filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have : y = x + (y - x) := by ring
    rw [this, AddChar.map_add_eq_mul, hψ.1 _ hy, mul_one]
  exact continuousAt_const.congr hev.symm

private lemma integral_closedBall_psi {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    (k : ℤ) (y : ℚ_[p]) :
    ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k), ψ (-y * u) ∂(padicHaar p) =
      if ‖y‖ ≤ (p : ℝ) ^ (-k) then ((p : ℝ) ^ k : ℂ) else 0 := by
  split_ifs with hy
  · have hcongr : Set.EqOn (fun u => ψ (-y * u)) (fun _ => (1 : ℂ))
        (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)) := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      apply hψ.1
      rw [norm_mul, norm_neg]
      calc ‖y‖ * ‖u‖ ≤ (p : ℝ) ^ (-k) * (p : ℝ) ^ k :=
            mul_le_mul hy hu (norm_nonneg _) (le_of_lt (zpow_pos (p_pos (p := p)) _))
        _ = 1 := by rw [← zpow_add₀ (p_ne_zero_real (p := p)), neg_add_cancel, zpow_zero]
    rw [setIntegral_congr_fun measurableSet_closedBall hcongr, setIntegral_const,
      Measure.real_def, padicHaar_closedBall, ENNReal.toReal_ofReal
        (le_of_lt (zpow_pos (p_pos (p := p)) k)), Complex.real_smul, mul_one]
    push_cast; rfl
  · push Not at hy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hy
      exact not_lt_of_ge (le_of_lt (zpow_pos (p_pos (p := p)) _)) hy
    rcases hψ.2 with ⟨z₀, hz₀_norm, hz₀_ne⟩
    let δ : ℚ_[p] := z₀ / (-y)
    have hδ_le : ‖δ‖ ≤ (p : ℝ) ^ k := by
      rw [norm_div, norm_neg, hz₀_norm]
      have hge : (p : ℝ) ^ (1 - k) ≤ ‖y‖ := by
        rw [Padic.norm_eq_zpow_neg_valuation hy0] at hy ⊢
        have hlt : -k < -y.valuation := (zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mp hy
        exact (zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)
      rw [div_le_iff₀ (norm_pos_iff.mpr hy0)]
      calc (p : ℝ) = (p : ℝ) ^ k * (p : ℝ) ^ (1 - k) := by
            rw [← zpow_add₀ (p_ne_zero_real (p := p)), add_sub_cancel, zpow_one]
        _ ≤ (p : ℝ) ^ k * ‖y‖ :=
            mul_le_mul_of_nonneg_left hge (le_of_lt (zpow_pos (p_pos (p := p)) k))
    have hshift : ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k), ψ (-y * u) ∂(padicHaar p) =
        ψ z₀ * ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k), ψ (-y * u) ∂(padicHaar p) := by
      rw [← integral_const_mul]
      have hpre : (· + δ) ⁻¹' Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) =
          Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) := by
        ext u
        simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro hu
          have : u = (u + δ) + -δ := by ring
          rw [this]
          exact le_trans (padic_norm_add_le_max _ _) (max_le hu (by rw [norm_neg]; exact hδ_le))
        · intro hu
          exact le_trans (padic_norm_add_le_max _ _) (max_le hu hδ_le)
      have htr := integral_add_right_eq_self (μ := padicHaar p)
        (fun u => (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)).indicator (fun v => ψ (-y * v)) u) δ
      rw [← integral_indicator measurableSet_closedBall,
        ← integral_indicator measurableSet_closedBall, ← htr]
      congr 1
      ext u
      have hmem : u + δ ∈ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) ↔
          u ∈ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) :=
        Set.ext_iff.mp hpre u
      simp only [Set.indicator_apply, hmem]
      split_ifs
      · have hmul : -y * (u + δ) = z₀ + (-y * u) := by
          dsimp [δ]; field_simp [hy0]; ring
        rw [hmul, AddChar.map_add_eq_mul]
      · simp
    have hzero : (ψ z₀ - 1) *
        ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k), ψ (-y * u) ∂(padicHaar p) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz₀_ne)

private lemma integral_coset_psi {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    (a : ℚ_[p]) (k : ℤ) (y : ℚ_[p]) :
    ∫ u in Metric.closedBall a ((p : ℝ) ^ k), ψ (-y * u) ∂(padicHaar p) =
      ψ (-y * a) * (if ‖y‖ ≤ (p : ℝ) ^ (-k) then ((p : ℝ) ^ k : ℂ) else 0) := by
  rw [← integral_closedBall_psi hψ k y, ← integral_const_mul]
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  rw [← integral_add_left_eq_self (μ := padicHaar p)
    (fun u => (Metric.closedBall a ((p : ℝ) ^ k)).indicator (fun v => ψ (-y * v)) u) a]
  congr 1
  ext u
  have hmem : a + u ∈ Metric.closedBall a ((p : ℝ) ^ k) ↔
      u ∈ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) := by
    simp [Metric.mem_closedBall, dist_eq_norm]
  simp only [Set.indicator_apply, hmem]
  split_ifs
  · rw [mul_add, AddChar.map_add_eq_mul]
  · simp

private lemma integral_sphere_psi {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    (k : ℤ) (y : ℚ_[p]) :
    ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k), ψ (-y * u) ∂(padicHaar p) =
      (if ‖y‖ ≤ (p : ℝ) ^ (-k) then ((p : ℝ) ^ k : ℂ) else 0) -
      (if ‖y‖ ≤ (p : ℝ) ^ (-(k - 1)) then ((p : ℝ) ^ (k - 1) : ℂ) else 0) := by
  have hint : ∀ r : ℤ, IntegrableOn (fun u => ψ (-y * u))
      (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ r)) (padicHaar p) := fun r =>
    ((psi_continuous hψ).comp (continuous_const_mul (-y))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 _)
  have hint_s : IntegrableOn (fun u => ψ (-y * u))
      (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) (padicHaar p) :=
    ((psi_continuous hψ).comp (continuous_const_mul (-y))).continuousOn.integrableOn_compact
      (isCompact_sphere 0 _)
  have hunion := setIntegral_union (disjoint_closedBall_sphere (p := p) k)
    (isCompact_sphere _ _).isClosed.measurableSet (hint (k - 1)) hint_s
  rw [← closedBall_eq_closedBall_union_sphere, integral_closedBall_psi hψ k y,
    integral_closedBall_psi hψ (k - 1) y] at hunion
  linear_combination -hunion

private lemma plancherel_coset_sum {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {ι : Type*} (s : Finset ι) (a : ι → ℚ_[p]) (c : ι → ℂ) (m : ℤ)
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι)
      (fun i => Metric.closedBall (a i) ((p : ℝ) ^ (-m)))) :
    let φ : ℚ_[p] → ℂ := fun u =>
      ∑ i ∈ s, c i * (Metric.closedBall (a i) ((p : ℝ) ^ (-m))).indicator (fun _ => (1 : ℂ)) u
    let φhat : ℚ_[p] → ℂ := fun y => ∫ u, φ u * ψ (-y * u) ∂(padicHaar p)
    ∫ y, ‖φhat y‖ ^ 2 ∂(padicHaar p) = ∫ u, ‖φ u‖ ^ 2 ∂(padicHaar p) := by
  intro φ φhat
  have hhat_eq : ∀ y : ℚ_[p], φhat y =
      if ‖y‖ ≤ (p : ℝ) ^ m then
        ((p : ℝ) ^ (-m) : ℂ) * ∑ i ∈ s, c i * ψ (-y * a i)
      else 0 := by
    intro y
    change ∫ u, (∑ i ∈ s, c i *
      (Metric.closedBall (a i) ((p : ℝ) ^ (-m))).indicator (fun _ => (1 : ℂ)) u) *
      ψ (-y * u) ∂(padicHaar p) = _
    have hre : (fun u => (∑ i ∈ s, c i *
        (Metric.closedBall (a i) ((p : ℝ) ^ (-m))).indicator (fun _ => (1 : ℂ)) u) *
        ψ (-y * u)) =
        fun u => ∑ i ∈ s, c i *
          (Metric.closedBall (a i) ((p : ℝ) ^ (-m))).indicator (fun v => ψ (-y * v)) u := by
      ext u
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Set.indicator_apply]
      split_ifs <;> ring
    rw [hre, integral_finsetSum]
    · simp only [integral_const_mul, integral_indicator measurableSet_closedBall,
        integral_coset_psi hψ, neg_neg]
      split_ifs with hy
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · simp
    · intro i _
      exact (((psi_continuous hψ).comp (continuous_const_mul (-y))).continuousOn
        |>.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
          measurableSet_closedBall |>.const_mul (c i)
  have hlhs : ∫ y, ‖φhat y‖ ^ 2 ∂(padicHaar p) =
      (p : ℝ) ^ (-m) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    have hsupp : (fun y => ‖φhat y‖ ^ 2) =
        (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ m)).indicator
          (fun y => ‖((p : ℝ) ^ (-m) : ℂ) * ∑ i ∈ s, c i * ψ (-y * a i)‖ ^ 2) := by
      ext y
      rw [hhat_eq y, Set.indicator_apply, Metric.mem_closedBall, dist_zero_right]
      split_ifs <;> simp
    rw [hsupp, integral_indicator measurableSet_closedBall]
    have hexp : ∀ y : ℚ_[p],
        ((‖((p : ℝ) ^ (-m) : ℂ) * ∑ i ∈ s, c i * ψ (-y * a i)‖ ^ 2 : ℝ) : ℂ) =
          ((p : ℝ) ^ (-2 * m) : ℂ) *
            ∑ i ∈ s, ∑ j ∈ s, c i * starRingEnd ℂ (c j) * ψ (-y * (a i - a j)) := by
      intro y
      have hpnorm : ‖((p : ℝ) ^ (-m) : ℂ)‖ = (p : ℝ) ^ (-m) := by
        rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (p_pos (p := p)))]
      have hpsq : ((p : ℝ) ^ (-m)) ^ 2 = (p : ℝ) ^ (-2 * m) := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      rw [norm_mul, hpnorm, mul_pow, hpsq]
      push_cast
      congr 1
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        mul_comm, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(starRingEnd ℂ).map_mul, ← psi_neg_eq_star hψ]
      have hadd : ψ (-y * (a i - a j)) = ψ (-y * a i) * ψ (-(-y * a j)) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hadd]; ring
    have hc_int : (∫ y in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ m),
        ((‖((p : ℝ) ^ (-m) : ℂ) * ∑ i ∈ s, c i * ψ (-y * a i)‖ ^ 2 : ℝ) : ℂ) ∂(padicHaar p)) =
        (((p : ℝ) ^ (-m) * ∑ i ∈ s, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hexp, integral_const_mul]
      rw [integral_finsetSum]
      · have hinner : ∀ i ∈ s,
            (∫ y in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ m),
              ∑ j ∈ s, c i * starRingEnd ℂ (c j) * ψ (-y * (a i - a j)) ∂(padicHaar p)) =
            (‖c i‖ ^ 2 : ℂ) * ((p : ℝ) ^ m : ℂ) := by
          intro i hi
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul]
            have hterm : ∀ j ∈ s,
                c i * starRingEnd ℂ (c j) *
                  ∫ y in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ m),
                    ψ (-y * (a i - a j)) ∂(padicHaar p) =
                if j = i then (‖c i‖ ^ 2 : ℂ) * ((p : ℝ) ^ m : ℂ) else 0 := by
              intro j hj
              have hcomm : (fun y => ψ (-y * (a i - a j))) =
                  fun y => ψ (-(a i - a j) * y) := by ext y; congr 1; ring
              rw [hcomm, integral_closedBall_psi hψ m (a i - a j)]
              by_cases hji : j = i
              · subst hji
                rw [sub_self, norm_zero, if_pos (le_of_lt (zpow_pos (p_pos (p := p)) _)),
                  if_pos rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
              · have hgt : ¬ ‖a i - a j‖ ≤ (p : ℝ) ^ (-m) := by
                  intro hle
                  have hdis := hdisj hi hj (Ne.symm hji)
                  rw [Function.onFun, Set.disjoint_left] at hdis
                  exact hdis (Metric.mem_closedBall_self (le_of_lt (zpow_pos (p_pos (p := p)) _)))
                    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hle)
                rw [if_neg hgt, mul_zero, if_neg hji]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i, if_pos hi]
          · intro j _
            have hcont : Continuous (fun y : ℚ_[p] => ψ (-y * (a i - a j))) :=
              (psi_continuous hψ).comp (continuous_neg.mul continuous_const)
            exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul _
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
        push_cast
        rw [mul_comm (∑ i ∈ s, (‖c i‖ : ℂ) ^ 2), ← mul_assoc]
        congr 1
        rw [← zpow_add₀ (p_ne_zero_complex (p := p))]
        congr 1; omega
      · intro i _
        refine integrable_finsetSum s fun j _ => ?_
        have hcont : Continuous (fun y : ℚ_[p] => ψ (-y * (a i - a j))) :=
          (psi_continuous hψ).comp (continuous_neg.mul continuous_const)
        exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul _
    have hre := congrArg Complex.re hc_int
    rw [Complex.ofReal_re] at hre
    have hofReal : (∫ y in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ m),
        ((‖((p : ℝ) ^ (-m) : ℂ) * ∑ i ∈ s, c i * ψ (-y * a i)‖ ^ 2 : ℝ) : ℂ) ∂(padicHaar p)) =
        ((∫ y in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ m),
          ‖((p : ℝ) ^ (-m) : ℂ) * ∑ i ∈ s, c i * ψ (-y * a i)‖ ^ 2 ∂(padicHaar p) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofReal, Complex.ofReal_re] at hre
    exact hre
  have hrhs : ∫ u, ‖φ u‖ ^ 2 ∂(padicHaar p) =
      (p : ℝ) ^ (-m) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    have hsq : (fun u => ‖φ u‖ ^ 2) =
        fun u => ∑ i ∈ s,
          (Metric.closedBall (a i) ((p : ℝ) ^ (-m))).indicator (fun _ => ‖c i‖ ^ 2) u := by
      ext u
      by_cases hex : ∃ i ∈ s, u ∈ Metric.closedBall (a i) ((p : ℝ) ^ (-m))
      · rcases hex with ⟨i₀, hi₀, hu₀⟩
        have huniq : ∀ j ∈ s, u ∈ Metric.closedBall (a j) ((p : ℝ) ^ (-m)) → j = i₀ := by
          intro j hj huj
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hj hi₀ hne) huj hu₀
        have hφu : φ u = c i₀ := by
          dsimp [φ]
          rw [Finset.sum_eq_single i₀]
          · rw [Set.indicator_of_mem hu₀, mul_one]
          · intro j hj hne
            have hnot : u ∉ Metric.closedBall (a j) ((p : ℝ) ^ (-m)) :=
              fun huj => hne (huniq j hj huj)
            rw [Set.indicator_of_notMem hnot, mul_zero]
          · intro h; exact absurd hi₀ h
        rw [hφu, Finset.sum_eq_single i₀]
        · rw [Set.indicator_of_mem hu₀]
        · intro j hj hne
          have hnot : u ∉ Metric.closedBall (a j) ((p : ℝ) ^ (-m)) :=
            fun huj => hne (huniq j hj huj)
          rw [Set.indicator_of_notMem hnot]
        · intro h; exact absurd hi₀ h
      · push Not at hex
        have hφu : φ u = 0 := by
          dsimp [φ]
          exact Finset.sum_eq_zero fun i hi => by
            rw [Set.indicator_of_notMem (hex i hi), mul_zero]
        rw [hφu, norm_zero, zero_pow two_ne_zero]
        exact (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hex i hi) _).symm
    rw [hsq, integral_finsetSum]
    · simp only [integral_indicator measurableSet_closedBall, setIntegral_const,
        Measure.real_def, padicHaar_closedBall_center,
        ENNReal.toReal_ofReal (le_of_lt (zpow_pos (p_pos (p := p)) (-m))), smul_eq_mul,
        ← Finset.mul_sum]
    · intro i _
      refine (integrableOn_const (by
        rw [padicHaar_closedBall_center]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_closedBall
  exact hlhs.trans hrhs.symm

/-! ### Section 3: `cpowNorm`, `GL₂(ℚ_p)` algebra, Iwasawa/Bruhat, and flat sections -/

private lemma cpow_p_ofReal_cpow (r : ℝ) (s : ℂ) :
    ((((p : ℝ) ^ r : ℝ) : ℂ)) ^ s = (p : ℂ) ^ ((r : ℂ) * s) := by
  rw [Complex.ofReal_cpow (le_of_lt (p_pos (p := p))), Complex.ofReal_natCast,
    ← Complex.cpow_mul]
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (le_of_lt (p_pos (p := p))),
      ← Complex.ofReal_mul, Complex.ofReal_im]
    exact neg_lt_zero.mpr Real.pi_pos
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (le_of_lt (p_pos (p := p))),
      ← Complex.ofReal_mul, Complex.ofReal_im]
    exact le_of_lt Real.pi_pos

private lemma cpow_p_zpow_cpow (m : ℤ) (s : ℂ) :
    ((((p : ℝ) ^ m : ℝ) : ℂ)) ^ s = (p : ℂ) ^ ((m : ℂ) * s) := by
  rw [← Real.rpow_intCast, cpow_p_ofReal_cpow]
  simp

private lemma cpowNorm_mul (x y : ℚ_[p]) (s : ℂ) :
    cpowNorm p (x * y) s = cpowNorm p x s * cpowNorm p y s := by
  simp only [cpowNorm, norm_mul, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg x) (norm_nonneg y) s

private lemma cpowNorm_one (s : ℂ) : cpowNorm p 1 s = 1 := by
  simp [cpowNorm]

private lemma cpowNorm_of_norm_eq_one {x : ℚ_[p]} (hx : ‖x‖ = 1) (s : ℂ) :
    cpowNorm p x s = 1 := by
  simp [cpowNorm, hx]

private lemma cpowNorm_p_zpow (k : ℤ) (s : ℂ) :
    cpowNorm p ((p : ℚ_[p]) ^ k) s = (p : ℂ) ^ (-(k : ℂ) * s) := by
  simp only [cpowNorm, Padic.norm_p_zpow]
  rw [cpow_p_zpow_cpow]
  simp

private lemma cpowNorm_add {x : ℚ_[p]} (hx : x ≠ 0) (s t : ℂ) :
    cpowNorm p x (s + t) = cpowNorm p x s * cpowNorm p x t := by
  simp only [cpowNorm]
  exact Complex.cpow_add s t (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))

private lemma cpowNorm_inv (x : ℚ_[p]) (s : ℂ) :
    cpowNorm p x⁻¹ s = cpowNorm p x (-s) := by
  simp only [cpowNorm, norm_inv, Complex.ofReal_inv]
  rw [Complex.inv_cpow_eq_ite, if_neg]
  · rw [Complex.cpow_neg]
  · rw [Complex.arg_ofReal_of_nonneg (norm_nonneg x)]
    exact ne_of_lt Real.pi_pos

private lemma norm_cpowNorm {x : ℚ_[p]} (hx : x ≠ 0) (s : ℂ) :
    ‖cpowNorm p x s‖ = ‖x‖ ^ s.re := by
  simp only [cpowNorm]
  exact Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hx) s

private lemma cpowNorm_re_zero_norm {x : ℚ_[p]} (hx : x ≠ 0) {s : ℂ} (hs : s.re = 0) :
    ‖cpowNorm p x s‖ = 1 := by
  rw [norm_cpowNorm hx, hs, Real.rpow_zero]

private lemma star_cpowNorm (x : ℚ_[p]) (s : ℂ) :
    starRingEnd ℂ (cpowNorm p x s) = cpowNorm p x (starRingEnd ℂ s) := by
  by_cases hx : x = 0
  · subst hx
    simp only [cpowNorm, norm_zero, Complex.ofReal_zero]
    by_cases hs : s = 0
    · simp [hs]
    · have hs' : starRingEnd ℂ s ≠ 0 := by simpa using hs
      rw [Complex.zero_cpow hs, Complex.zero_cpow hs', map_zero]
  · simp only [cpowNorm]
    have harg : ((‖x‖ : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (norm_nonneg x)]
      exact ne_of_lt Real.pi_pos
    symm
    rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

private lemma differentiable_cpowNorm {x : ℚ_[p]} (hx : x ≠ 0) :
    Differentiable ℂ (fun s : ℂ => cpowNorm p x s) :=
  Differentiable.const_cpow differentiable_id
    (Or.inl (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)))

private lemma differentiable_p_cpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z => (p : ℂ) ^ (f z)) :=
  hf.const_cpow (Or.inl (p_ne_zero_complex (p := p)))

private def diag2Mat (p : ℕ) [Fact p.Prime] (a d : ℚ_[p]ˣ) : GL2 p :=
  diagMat p a * (weyl p * diagMat p d * (weyl p)⁻¹)

private def scalarMat (p : ℕ) [Fact p.Prime] (d : ℚ_[p]ˣ) : GL2 p :=
  diag2Mat p d d

private def borelMat (p : ℕ) [Fact p.Prime] (a d : ℚ_[p]ˣ) (b : ℚ_[p]) : GL2 p :=
  unipMat p (b * ((d⁻¹ : ℚ_[p]ˣ) : ℚ_[p])) * diag2Mat p a d

private def lowerUnip (p : ℕ) [Fact p.Prime] (c : ℚ_[p]) : GL2 p :=
  (weyl p)⁻¹ * unipMat p (-c) * weyl p

private lemma gl2_ext {g₁ g₂ : GL2 p} (h : ∀ i j, g₁.val i j = g₂.val i j) : g₁ = g₂ :=
  Units.ext (Matrix.ext h)

private lemma weyl_val : (weyl p).val = !![(0 : ℚ_[p]), -1; 1, 0] := rfl
private lemma weyl_inv_val : (weyl p)⁻¹.val = !![(0 : ℚ_[p]), 1; -1, 0] := rfl
private lemma unipMat_val (x : ℚ_[p]) : (unipMat p x).val = !![(1 : ℚ_[p]), x; 0, 1] := rfl
private lemma diagMat_val (y : ℚ_[p]ˣ) : (diagMat p y).val = !![(y : ℚ_[p]), 0; 0, 1] := rfl

private lemma diag2Mat_val (a d : ℚ_[p]ˣ) :
    (diag2Mat p a d).val = !![(a : ℚ_[p]), 0; 0, (d : ℚ_[p])] := by
  ext i j
  change ((diagMat p a).val * ((weyl p).val * (diagMat p d).val * (weyl p)⁻¹.val)) i j = _
  rw [diagMat_val, diagMat_val, weyl_val, weyl_inv_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma scalarMat_val (d : ℚ_[p]ˣ) :
    (scalarMat p d).val = !![(d : ℚ_[p]), 0; 0, (d : ℚ_[p])] :=
  diag2Mat_val d d

private lemma borelMat_val (a d : ℚ_[p]ˣ) (b : ℚ_[p]) :
    (borelMat p a d b).val = !![(a : ℚ_[p]), b; 0, (d : ℚ_[p])] := by
  ext i j
  change ((unipMat p (b * ((d⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))).val * (diag2Mat p a d).val) i j = _
  rw [unipMat_val, diag2Mat_val]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma lowerUnip_val (c : ℚ_[p]) :
    (lowerUnip p c).val = !![(1 : ℚ_[p]), 0; c, 1] := by
  ext i j
  change (((weyl p)⁻¹.val * (unipMat p (-c)).val) * (weyl p).val) i j = _
  rw [weyl_inv_val, unipMat_val, weyl_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2_det_val (g : GL2 p) :
    (g.det : ℚ_[p]) = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := by
  change Matrix.det g.val = _
  exact Matrix.det_fin_two g.val

private lemma weyl_det : ((weyl p).det : ℚ_[p]) = 1 := by
  rw [gl2_det_val, weyl_val]; simp

private lemma unipMat_det (x : ℚ_[p]) : ((unipMat p x).det : ℚ_[p]) = 1 := by
  rw [gl2_det_val, unipMat_val]; simp

private lemma diagMat_det (y : ℚ_[p]ˣ) : ((diagMat p y).det : ℚ_[p]) = (y : ℚ_[p]) := by
  rw [gl2_det_val, diagMat_val]; simp

private lemma lowerUnip_det (c : ℚ_[p]) : ((lowerUnip p c).det : ℚ_[p]) = 1 := by
  rw [gl2_det_val, lowerUnip_val]; simp

private lemma borelMat_isBorel (a d : ℚ_[p]ˣ) (b : ℚ_[p]) : IsBorel p (borelMat p a d b) := by
  simp [IsBorel, borelMat_val]

private lemma diag2Mat_isBorel (a d : ℚ_[p]ˣ) : IsBorel p (diag2Mat p a d) := by
  simp [IsBorel, diag2Mat_val]

private lemma unipMat_isBorel (x : ℚ_[p]) : IsBorel p (unipMat p x) := by
  simp [IsBorel, unipMat_val]

private lemma diagMat_isBorel (y : ℚ_[p]ˣ) : IsBorel p (diagMat p y) := by
  simp [IsBorel, diagMat_val]

private lemma scalarMat_isBorel (d : ℚ_[p]ˣ) : IsBorel p (scalarMat p d) := by
  simp [IsBorel, scalarMat_val]

private lemma unipMat_mul (x y : ℚ_[p]) : unipMat p x * unipMat p y = unipMat p (x + y) := by
  apply gl2_ext; intro i j
  change ((unipMat p x).val * (unipMat p y).val) i j = (unipMat p (x + y)).val i j
  rw [unipMat_val, unipMat_val, unipMat_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma unipMat_zero : unipMat p 0 = 1 := by
  apply gl2_ext; intro i j
  rw [unipMat_val]
  fin_cases i <;> fin_cases j <;> simp

private lemma unipMat_inv (x : ℚ_[p]) : (unipMat p x)⁻¹ = unipMat p (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [unipMat_mul, add_neg_cancel, unipMat_zero]

private lemma diagMat_mul (x y : ℚ_[p]ˣ) : diagMat p x * diagMat p y = diagMat p (x * y) := by
  apply gl2_ext; intro i j
  change ((diagMat p x).val * (diagMat p y).val) i j = (diagMat p (x * y)).val i j
  rw [diagMat_val, diagMat_val, diagMat_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagMat_one : diagMat p 1 = 1 := by
  apply gl2_ext; intro i j
  rw [diagMat_val]
  fin_cases i <;> fin_cases j <;> simp

private lemma lowerUnip_inv (c : ℚ_[p]) : (lowerUnip p c)⁻¹ = lowerUnip p (-c) := by
  apply inv_eq_of_mul_eq_one_right
  apply gl2_ext; intro i j
  change ((lowerUnip p c).val * (lowerUnip p (-c)).val) i j = (1 : GL2 p).val i j
  rw [lowerUnip_val, lowerUnip_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma scalarMat_comm (d : ℚ_[p]ˣ) (g : GL2 p) :
    scalarMat p d * g = g * scalarMat p d := by
  apply gl2_ext; intro i j
  change ((scalarMat p d).val * g.val) i j = (g.val * (scalarMat p d).val) i j
  rw [scalarMat_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma weyl_mul_unipMat_val (x : ℚ_[p]) :
    (weyl p * unipMat p x).val = !![(0 : ℚ_[p]), -1; 1, x] := by
  ext i j
  change ((weyl p).val * (unipMat p x).val) i j = _
  rw [weyl_val, unipMat_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma weyl_mul_unipMat_det (x : ℚ_[p]) :
    ((weyl p * unipMat p x).det : ℚ_[p]) = 1 := by
  rw [gl2_det_val, weyl_mul_unipMat_val]; simp

private lemma weyl_mul_unipMat_mul_diagMat (x : ℚ_[p]) (y : ℚ_[p]ˣ) :
    weyl p * unipMat p x * diagMat p y =
      diag2Mat p 1 y * (weyl p * unipMat p (x * ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) := by
  apply gl2_ext; intro i j
  change ((weyl p * unipMat p x).val * (diagMat p y).val) i j =
    ((diag2Mat p 1 y).val * (weyl p * unipMat p (x * ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))).val) i j
  rw [weyl_mul_unipMat_val, diagMat_val, diag2Mat_val, weyl_mul_unipMat_val]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_left_comm]

private lemma weyl_mul_unipMat_mul_weyl_mul_unipMat {x : ℚ_[p]} (hx : x ≠ 0) (v : ℚ_[p]) :
    weyl p * unipMat p x * (weyl p * unipMat p v) =
      borelMat p (Units.mk0 x hx)⁻¹ (Units.mk0 x hx) (-1) *
        (weyl p * unipMat p (v - x⁻¹)) := by
  apply gl2_ext; intro i j
  change ((weyl p * unipMat p x).val * (weyl p * unipMat p v).val) i j =
    ((borelMat p (Units.mk0 x hx)⁻¹ (Units.mk0 x hx) (-1)).val *
      (weyl p * unipMat p (v - x⁻¹)).val) i j
  rw [weyl_mul_unipMat_val, weyl_mul_unipMat_val, borelMat_val, weyl_mul_unipMat_val]
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, mul_sub, mul_inv_cancel₀ hx]; try ring)

private lemma weyl_mul_unipMat_eq_borel_lowerUnip {x : ℚ_[p]} (hx : x ≠ 0) :
    weyl p * unipMat p x =
      borelMat p (Units.mk0 x hx)⁻¹ (Units.mk0 x hx) (-1) * lowerUnip p x⁻¹ := by
  apply gl2_ext; intro i j
  change (weyl p * unipMat p x).val i j =
    ((borelMat p (Units.mk0 x hx)⁻¹ (Units.mk0 x hx) (-1)).val * (lowerUnip p x⁻¹).val) i j
  rw [weyl_mul_unipMat_val, borelMat_val, lowerUnip_val]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hx]

private lemma borel_diag_ne_zero {b : GL2 p} (hb : IsBorel p b) :
    b.val 0 0 ≠ 0 ∧ b.val 1 1 ≠ 0 := by
  have hdet : (b.det : ℚ_[p]) ≠ 0 := Units.ne_zero _
  rw [gl2_det_val, hb, mul_zero, sub_zero] at hdet
  exact mul_ne_zero_iff.mp hdet

private lemma weyl_mul_unipMat_mul_borel (x : ℚ_[p]) {b : GL2 p} (hb : IsBorel p b) :
    let ha := (borel_diag_ne_zero hb).1
    let hd := (borel_diag_ne_zero hb).2
    weyl p * unipMat p x * b =
      diag2Mat p (Units.mk0 (b.val 1 1) hd) (Units.mk0 (b.val 0 0) ha) *
        (weyl p * unipMat p ((b.val 0 1 + x * b.val 1 1) * (b.val 0 0)⁻¹)) := by
  intro ha hd
  have hb0 : b.val 1 0 = 0 := hb
  apply gl2_ext; intro i j
  change ((weyl p * unipMat p x).val * b.val) i j =
    ((diag2Mat p (Units.mk0 (b.val 1 1) hd) (Units.mk0 (b.val 0 0) ha)).val *
      (weyl p * unipMat p ((b.val 0 1 + x * b.val 1 1) * (b.val 0 0)⁻¹)).val) i j
  rw [weyl_mul_unipMat_val, diag2Mat_val, weyl_mul_unipMat_val]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb0]
  field_simp [ha]

private lemma diagMat_mul_unipMat_mul_diagMat (y : ℚ_[p]ˣ) (a : ℚ_[p]) (z : ℚ_[p]ˣ) :
    diagMat p y * (unipMat p (-a) * diagMat p z) =
      unipMat p (-(y : ℚ_[p]) * a) * diagMat p (y * z) := by
  apply gl2_ext; intro i j
  change ((diagMat p y).val * ((unipMat p (-a)).val * (diagMat p z).val)) i j =
    ((unipMat p (-(y : ℚ_[p]) * a)).val * (diagMat p (y * z)).val) i j
  rw [diagMat_val, unipMat_val, diagMat_val, unipMat_val, diagMat_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma isInK_one : IsInK p 1 := by
  refine ⟨fun i j => ?_, by simp⟩
  fin_cases i <;> fin_cases j <;> simp

private lemma isInK_weyl : IsInK p (weyl p) := by
  refine ⟨fun i j => ?_, by rw [weyl_det, norm_one]⟩
  rw [weyl_val]
  fin_cases i <;> fin_cases j <;> simp

private lemma isInK_unipMat {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : IsInK p (unipMat p x) := by
  refine ⟨fun i j => ?_, by rw [unipMat_det, norm_one]⟩
  rw [unipMat_val]
  fin_cases i <;> fin_cases j <;> simp [hx]

private lemma isInK_lowerUnip {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) : IsInK p (lowerUnip p c) := by
  refine ⟨fun i j => ?_, by rw [lowerUnip_det, norm_one]⟩
  rw [lowerUnip_val]
  fin_cases i <;> fin_cases j <;> simp [hc]

private lemma isInK_diagMat_of_norm_eq_one {y : ℚ_[p]ˣ} (hy : ‖(y : ℚ_[p])‖ = 1) :
    IsInK p (diagMat p y) := by
  refine ⟨fun i j => ?_, by rw [diagMat_det, hy]⟩
  rw [diagMat_val]
  fin_cases i <;> fin_cases j <;> simp [hy]

private lemma isInK_mul {g₁ g₂ : GL2 p} (h₁ : IsInK p g₁) (h₂ : IsInK p g₂) :
    IsInK p (g₁ * g₂) := by
  refine ⟨fun i j => ?_, ?_⟩
  · change ‖(g₁.val * g₂.val) i j‖ ≤ 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine le_trans (padic_norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_one₀ (h₁.1 i 0) (norm_nonneg _) (h₂.1 0 j)
    · rw [norm_mul]; exact mul_le_one₀ (h₁.1 i 1) (norm_nonneg _) (h₂.1 1 j)
  · rw [map_mul, Units.val_mul, norm_mul, h₁.2, h₂.2, mul_one]

private lemma isInK_inv {g : GL2 p} (hg : IsInK p g) : IsInK p g⁻¹ := by
  have hinv : g⁻¹.val = (g.det : ℚ_[p])⁻¹ • !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
    have hmul : g.val * ((g.det : ℚ_[p])⁻¹ •
        !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0]) = 1 := by
      have hne : g.val.det ≠ 0 := Units.ne_zero g.det
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, Fin.zero_ne_one.symm,
          ite_true, ite_false, Matrix.GeneralLinearGroup.val_det_apply];
          field_simp [hne]; rw [Matrix.det_fin_two]; ring)
    calc g⁻¹.val = g⁻¹.val * 1 := (Matrix.mul_one _).symm
      _ = g⁻¹.val * (g.val * ((g.det : ℚ_[p])⁻¹ •
            !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0])) := by rw [hmul]
      _ = (g⁻¹.val * g.val) * ((g.det : ℚ_[p])⁻¹ •
            !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0]) := by rw [Matrix.mul_assoc]
      _ = (g.det : ℚ_[p])⁻¹ • !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
          rw [show g⁻¹.val * g.val = 1 from g.inv_val, Matrix.one_mul]
  refine ⟨fun i j => ?_, ?_⟩
  · rw [hinv, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hg.2, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [hg.1]
  · rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, hg.2, inv_one]

private lemma isInK_max_row1 {g : GL2 p} (hg : IsInK p g) :
    max ‖g.val 1 0‖ ‖g.val 1 1‖ = 1 := by
  apply le_antisymm (max_le (hg.1 1 0) (hg.1 1 1))
  have h1 : (1 : ℝ) = ‖(g.det : ℚ_[p])‖ := hg.2.symm
  rw [gl2_det_val, sub_eq_add_neg] at h1
  calc (1 : ℝ) = ‖g.val 0 0 * g.val 1 1 + -(g.val 0 1 * g.val 1 0)‖ := h1
    _ ≤ max ‖g.val 0 0 * g.val 1 1‖ ‖-(g.val 0 1 * g.val 1 0)‖ := padic_norm_add_le_max _ _
    _ ≤ max ‖g.val 1 0‖ ‖g.val 1 1‖ := by
        rw [norm_neg, norm_mul, norm_mul]
        apply max_le
        · exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hg.1 0 0)) (le_max_right _ _)
        · exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hg.1 0 1)) (le_max_left _ _)

private lemma isInCongSub_one (m : ℕ) : IsInCongSub p m 1 := by
  refine ⟨isInK_one, fun i j => ?_⟩
  simp

private lemma isInCongSub_unipMat {m : ℕ} {x : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    IsInCongSub p m (unipMat p x) := by
  have hx1 : ‖x‖ ≤ 1 :=
    le_trans hx (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega))
  refine ⟨isInK_unipMat hx1, fun i j => ?_⟩
  rw [unipMat_val, zpow_neg, zpow_natCast]
  rw [zpow_neg, zpow_natCast] at hx
  fin_cases i <;> fin_cases j <;> simp [hx]

private lemma isInCongSub_lowerUnip {m : ℕ} {c : ℚ_[p]} (hc : ‖c‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    IsInCongSub p m (lowerUnip p c) := by
  have hc1 : ‖c‖ ≤ 1 :=
    le_trans hc (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega))
  refine ⟨isInK_lowerUnip hc1, fun i j => ?_⟩
  rw [lowerUnip_val, zpow_neg, zpow_natCast]
  rw [zpow_neg, zpow_natCast] at hc
  fin_cases i <;> fin_cases j <;> simp [hc]

private lemma isInCongSub_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {k : GL2 p}
    (hk : IsInCongSub p m₂ k) : IsInCongSub p m₁ k := by
  refine ⟨hk.1, fun i j => le_trans (hk.2 i j) ?_⟩
  exact (zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)

private lemma isInCongSub_conj_exists (h : GL2 p) (m : ℕ) :
    ∃ m' : ℕ, ∀ k : GL2 p, IsInCongSub p m' k → IsInCongSub p m (h⁻¹ * k * h) := by
  have hbdd : ∃ B : ℕ, (∀ i j, ‖h.val i j‖ ≤ (p : ℝ) ^ (B : ℤ)) ∧
      (∀ i j, ‖h.inv i j‖ ≤ (p : ℝ) ^ (B : ℤ)) := by
    let M : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, (‖h.val i j‖ + ‖h.inv i j‖)
    obtain ⟨B, hB⟩ := exists_nat_gt M
    have hpow : (B : ℝ) ≤ (p : ℝ) ^ (B : ℤ) := by
      rw [zpow_natCast]
      have h2 : (2 : ℕ) ≤ p := (Fact.out : p.Prime).two_le
      have hnat : B ≤ p ^ B := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left h2 B)
      exact_mod_cast hnat
    have hnonneg : ∀ i j : Fin 2, 0 ≤ ‖h.val i j‖ + ‖h.inv i j‖ := fun i j =>
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hle_M : ∀ i j : Fin 2, ‖h.val i j‖ + ‖h.inv i j‖ ≤ M := fun i j =>
      le_trans (Finset.single_le_sum (f := fun j' => ‖h.val i j'‖ + ‖h.inv i j'‖)
        (fun j' _ => hnonneg i j') (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun i' => ∑ j' : Fin 2, (‖h.val i' j'‖ + ‖h.inv i' j'‖))
          (fun i' _ => Finset.sum_nonneg fun j' _ => hnonneg i' j') (Finset.mem_univ i))
    refine ⟨B, fun i j => ?_, fun i j => ?_⟩
    · have h1 := hle_M i j; have h2 := norm_nonneg (h.inv i j); linarith
    · have h1 := hle_M i j; have h2 := norm_nonneg (h.val i j); linarith
  rcases hbdd with ⟨B, hBh, hBinv⟩
  refine ⟨m + 2 * B, fun k hk => ?_⟩
  have hsub : (h⁻¹ * k * h).val - 1 = h.inv * (k.val - 1) * h.val := by
    change h.inv * k.val * h.val - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h.inv_val]
  have hnorm_sub : ∀ i j, ‖((h⁻¹ * k * h).val - 1) i j‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    intro i j
    rw [hsub]
    have hmul_le : ∀ (A B' : Matrix (Fin 2) (Fin 2) ℚ_[p]) (r₁ r₂ : ℝ),
        0 ≤ r₁ → 0 ≤ r₂ →
        (∀ a b, ‖A a b‖ ≤ r₁) → (∀ a b, ‖B' a b‖ ≤ r₂) →
        ∀ a b, ‖(A * B') a b‖ ≤ r₁ * r₂ := by
      intro A B' r₁ r₂ hr₁ _ hA hB' a b
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      refine le_trans (padic_norm_add_le_max _ _) (max_le ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul (hA a 0) (hB' 0 b) (norm_nonneg _) hr₁
      · rw [norm_mul]; exact mul_le_mul (hA a 1) (hB' 1 b) (norm_nonneg _) hr₁
    have h1 := hmul_le h.inv (k.val - 1) ((p : ℝ) ^ (B : ℤ)) ((p : ℝ) ^ (-((m + 2 * B : ℕ) : ℤ)))
      (le_of_lt (zpow_pos (p_pos (p := p)) _)) (le_of_lt (zpow_pos (p_pos (p := p)) _))
      hBinv (fun a b => hk.2 a b)
    have h2 := hmul_le (h.inv * (k.val - 1)) h.val
      ((p : ℝ) ^ (B : ℤ) * (p : ℝ) ^ (-((m + 2 * B : ℕ) : ℤ))) ((p : ℝ) ^ (B : ℤ))
      (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) _)) (le_of_lt (zpow_pos (p_pos (p := p)) _)))
      (le_of_lt (zpow_pos (p_pos (p := p)) _)) h1 hBh i j
    refine le_trans h2 ?_
    rw [← zpow_add₀ (p_ne_zero_real (p := p)), ← zpow_add₀ (p_ne_zero_real (p := p))]
    apply (zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr
    omega
  refine ⟨⟨fun i j => ?_, ?_⟩, fun i j => hnorm_sub i j⟩
  · have hsplit : (h⁻¹ * k * h).val i j =
        ((h⁻¹ * k * h).val - 1) i j + (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j := by
      simp
    rw [hsplit]
    have hle1 : ‖((h⁻¹ * k * h).val - 1) i j‖ ≤ 1 :=
      le_trans (hnorm_sub i j)
        (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega))
    have h1le : ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    exact le_trans (padic_norm_add_le_max _ _) (max_le hle1 h1le)
  · rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      norm_mul, norm_mul, norm_inv, mul_right_comm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Units.ne_zero _)), one_mul, hk.1.2]

private lemma iwasawa_decomp (g : GL2 p) :
    ∃ (x : ℚ_[p]) (d y : ℚ_[p]ˣ) (k : GL2 p),
      IsInK p k ∧ g = unipMat p x * scalarMat p d * diagMat p y * k := by
  have hrow : g.val 1 0 ≠ 0 ∨ g.val 1 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    have hdet : (g.det : ℚ_[p]) = 0 := by rw [gl2_det_val, h0.1, h0.2]; ring
    exact Units.ne_zero _ hdet
  have hex_bk : ∃ b k : GL2 p, IsBorel p b ∧ IsInK p k ∧ g = b * k := by
    by_cases hle : ‖g.val 1 0‖ ≤ ‖g.val 1 1‖
    · have hd : g.val 1 1 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hle
        have hc : g.val 1 0 = 0 := norm_le_zero_iff.mp hle
        exact hrow.elim (fun h => h hc) (fun h => h h0)
      let k : GL2 p := lowerUnip p (g.val 1 0 / g.val 1 1)
      have hk : IsInK p k := isInK_lowerUnip (by
        rw [norm_div, div_le_one (norm_pos_iff.mpr hd)]; exact hle)
      refine ⟨g * k⁻¹, k, ?_, hk, by simp⟩
      change (g.val * k⁻¹.val) 1 0 = 0
      rw [show k⁻¹ = lowerUnip p (-(g.val 1 0 / g.val 1 1)) from lowerUnip_inv _,
        lowerUnip_val, Matrix.mul_apply, Fin.sum_univ_two]
      simp [mul_div_cancel₀ _ hd]
    · push Not at hle
      have hc : g.val 1 0 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hle
        exact not_lt_of_ge (norm_nonneg _) hle
      let k : GL2 p := weyl p * unipMat p (g.val 1 1 / g.val 1 0)
      have hk : IsInK p k := isInK_mul isInK_weyl (isInK_unipMat (by
        rw [norm_div, div_le_one (norm_pos_iff.mpr hc)]; exact hle.le))
      refine ⟨g * k⁻¹, k, ?_, hk, by simp⟩
      change (g.val * k⁻¹.val) 1 0 = 0
      have hkinv : k⁻¹.val = (unipMat p (-(g.val 1 1 / g.val 1 0))).val * (weyl p)⁻¹.val := by
        change ((weyl p * unipMat p (g.val 1 1 / g.val 1 0))⁻¹).val = _
        rw [mul_inv_rev, unipMat_inv]; rfl
      rw [hkinv, unipMat_val, weyl_inv_val]
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀ _ hc]
  rcases hex_bk with ⟨b, k, hb, hk, rfl⟩
  have hb0 : b.val 1 0 = 0 := hb
  rcases borel_diag_ne_zero hb with ⟨ha, hd⟩
  let du : ℚ_[p]ˣ := Units.mk0 (b.val 1 1) hd
  let yu : ℚ_[p]ˣ := Units.mk0 (b.val 0 0 / b.val 1 1) (div_ne_zero ha hd)
  refine ⟨b.val 0 1 / b.val 1 1, du, yu, k, hk, ?_⟩
  congr 1
  apply gl2_ext; intro i j
  change b.val i j = (((unipMat p (b.val 0 1 / b.val 1 1)).val * (scalarMat p du).val) *
    (diagMat p yu).val) i j
  rw [unipMat_val, scalarMat_val, diagMat_val]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb0, du, yu, div_mul_cancel₀ _ hd,
      mul_div_cancel₀ _ hd]

private lemma bruhat_decomp (g : GL2 p) :
    IsBorel p g ∨ ∃ (b : GL2 p) (u : ℚ_[p]), IsBorel p b ∧ g = b * (weyl p * unipMat p u) := by
  by_cases hc : g.val 1 0 = 0
  · exact Or.inl hc
  · right
    let cu : ℚ_[p]ˣ := Units.mk0 (g.val 1 0) hc
    let au : ℚ_[p]ˣ := g.det * cu⁻¹
    refine ⟨borelMat p au cu (g.val 0 0), g.val 1 1 / g.val 1 0, borelMat_isBorel _ _ _, ?_⟩
    apply gl2_ext; intro i j
    change g.val i j = ((borelMat p au cu (g.val 0 0)).val *
      (weyl p * unipMat p (g.val 1 1 / g.val 1 0)).val) i j
    rw [borelMat_val, weyl_mul_unipMat_val]
    have hau : (au : ℚ_[p]) = (g.det : ℚ_[p]) / g.val 1 0 := by
      simp [au, cu, div_eq_mul_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, cu, hau, mul_div_cancel₀ _ hc]
    field_simp [hc]; rw [Matrix.det_fin_two]; ring

private lemma inPrincipalSeries_smul {μ ν : ℂ} {f : GL2 p → ℂ}
    (hf : InPrincipalSeries p μ ν f) (c : ℂ) :
    InPrincipalSeries p μ ν (fun g => c * f g) := by
  refine ⟨fun b g hb => ?_, ?_⟩
  · dsimp only; rw [hf.1 b g hb]; ring
  · rcases hf.2 with ⟨m, hm⟩
    exact ⟨m, fun g k hk => by dsimp only; rw [hm g k hk]⟩

private lemma inPrincipalSeries_add {μ ν : ℂ} {f₁ f₂ : GL2 p → ℂ}
    (h₁ : InPrincipalSeries p μ ν f₁) (h₂ : InPrincipalSeries p μ ν f₂) :
    InPrincipalSeries p μ ν (fun g => f₁ g + f₂ g) := by
  refine ⟨fun b g hb => ?_, ?_⟩
  · dsimp only; rw [h₁.1 b g hb, h₂.1 b g hb]; ring
  · rcases h₁.2 with ⟨m₁, hm₁⟩
    rcases h₂.2 with ⟨m₂, hm₂⟩
    refine ⟨max m₁ m₂, fun g k hk => ?_⟩
    dsimp only
    rw [hm₁ g k (isInCongSub_mono (le_max_left _ _) hk),
      hm₂ g k (isInCongSub_mono (le_max_right _ _) hk)]

private lemma inPrincipalSeries_sub {μ ν : ℂ} {f₁ f₂ : GL2 p → ℂ}
    (h₁ : InPrincipalSeries p μ ν f₁) (h₂ : InPrincipalSeries p μ ν f₂) :
    InPrincipalSeries p μ ν (fun g => f₁ g - f₂ g) := by
  simpa [sub_eq_add_neg] using inPrincipalSeries_add h₁ (inPrincipalSeries_smul h₂ (-1))

private lemma inPrincipalSeries_right_mul {μ ν : ℂ} {f : GL2 p → ℂ}
    (hf : InPrincipalSeries p μ ν f) (h : GL2 p) :
    InPrincipalSeries p μ ν (fun g => f (g * h)) := by
  refine ⟨fun b g hb => ?_, ?_⟩
  · dsimp only; rw [mul_assoc, hf.1 b (g * h) hb]
  · rcases hf.2 with ⟨m, hm⟩
    rcases isInCongSub_conj_exists h m with ⟨m', hm'⟩
    refine ⟨m', fun g k hk => ?_⟩
    dsimp only
    have heq : g * k * h = (g * h) * (h⁻¹ * k * h) := by group
    rw [heq, hm (g * h) _ (hm' k hk)]

private lemma inPrincipalSeries_finsetSum {ι : Type*} {μ ν : ℂ}
    (t : Finset ι) (F : ι → GL2 p → ℂ)
    (hF : ∀ i ∈ t, InPrincipalSeries p μ ν (F i)) :
    InPrincipalSeries p μ ν (fun g => ∑ i ∈ t, F i g) := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun b g _ => by simp, ⟨0, fun _ _ _ => rfl⟩⟩
  | @insert a t hat ih =>
    have hfun : (fun g => ∑ i ∈ insert a t, F i g) =
        fun g => F a g + ∑ i ∈ t, F i g := by
      ext g; exact Finset.sum_insert hat
    rw [hfun]
    exact inPrincipalSeries_add (hF a (Finset.mem_insert_self a t))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma flatSection_uniform_level {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ μ ν g k, IsInCongSub p m k → f μ ν (g * k) = f μ ν g := by
  rcases (hf.1 0 0).2 with ⟨m₀, hm₀⟩
  refine ⟨max m₀ 1, le_max_right _ _, fun μ ν g k hk => ?_⟩
  rcases iwasawa_decomp g with ⟨x, d, y, k₀, hk₀, rfl⟩
  let b : GL2 p := unipMat p x * scalarMat p d * diagMat p y
  have hb : IsBorel p b := by
    change (((unipMat p x).val * (scalarMat p d).val) * (diagMat p y).val) 1 0 = 0
    rw [unipMat_val, scalarMat_val, diagMat_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hkk : IsInK p (k₀ * k) := isInK_mul hk₀ hk.1
  change f μ ν (b * k₀ * k) = f μ ν (b * k₀)
  rw [mul_assoc, (hf.1 μ ν).1 b (k₀ * k) hb, (hf.1 μ ν).1 b k₀ hb,
    hf.2 μ ν 0 0 (k₀ * k) hkk, hf.2 μ ν 0 0 k₀ hk₀,
    hm₀ k₀ k (isInCongSub_mono (le_max_left _ _) hk)]

private lemma flatSection_right_mul_K {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f)
    {k : GL2 p} (hk : IsInK p k) :
    FlatSection p (fun μ ν g => f μ ν (g * k)) := by
  refine ⟨fun μ ν => inPrincipalSeries_right_mul (hf.1 μ ν) k, fun μ₁ ν₁ μ₂ ν₂ g hg => ?_⟩
  exact hf.2 μ₁ ν₁ μ₂ ν₂ (g * k) (isInK_mul hg hk)

private lemma flatSection_conjRefl {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) :
    FlatSection p (conjReflFlat p f) := by
  have hd : IsInK p (diagMat p (-1)) := isInK_diagMat_of_norm_eq_one (by simp)
  have hfr := flatSection_right_mul_K hf hd
  refine ⟨fun μ ν => ⟨fun b g hb => ?_, ?_⟩, fun μ₁ ν₁ μ₂ ν₂ g hg => ?_⟩
  · simp only [conjReflFlat]
    rw [mul_assoc, (hf.1 _ _).1 b (g * diagMat p (-1)) hb, map_mul, map_mul,
      star_cpowNorm, star_cpowNorm]
    simp [map_ofNat]
  · rcases (hfr.1 (starRingEnd ℂ μ) (starRingEnd ℂ ν)).2 with ⟨m, hm⟩
    refine ⟨m, fun g k hk => ?_⟩
    dsimp only [conjReflFlat]
    dsimp only at hm
    rw [hm g k hk]
  · simp only [conjReflFlat]
    rw [hf.2 _ _ _ _ (g * diagMat p (-1)) (isInK_mul hg hd)]

private lemma sphericalFlat_borel (μ ν : ℂ) (b g : GL2 p) (hb : IsBorel p b) :
    sphericalFlat p μ ν (b * g) =
      cpowNorm p (b.val 0 0) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (ν - 1 / 2) *
        sphericalFlat p μ ν g := by
  rcases borel_diag_ne_zero hb with ⟨ha, hd⟩
  have hdet_b : (b.det : ℚ_[p]) = b.val 0 0 * b.val 1 1 := by
    rw [gl2_det_val, hb, mul_zero, sub_zero]
  have hrow0 : (b * g).val 1 0 = b.val 1 1 * g.val 1 0 := by
    change (b.val * g.val) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hb, zero_mul, zero_add]
  have hrow1 : (b * g).val 1 1 = b.val 1 1 * g.val 1 1 := by
    change (b.val * g.val) 1 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hb, zero_mul, zero_add]
  have hmax : max ‖(b * g).val 1 0‖ ‖(b * g).val 1 1‖ =
      ‖b.val 1 1‖ * max ‖g.val 1 0‖ ‖g.val 1 1‖ := by
    rw [hrow0, hrow1, norm_mul, norm_mul, mul_max_of_nonneg _ _ (norm_nonneg _)]
  dsimp only [sphericalFlat]
  rw [map_mul, Units.val_mul, hdet_b, cpowNorm_mul, cpowNorm_mul, hmax, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))]
  have hcomb : cpowNorm p (b.val 1 1) (μ + 1 / 2) *
      (((‖b.val 1 1‖ : ℝ) : ℂ) ^ (-(μ - ν) - 1)) =
      cpowNorm p (b.val 1 1) (ν - 1 / 2) := by
    change cpowNorm p (b.val 1 1) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (-(μ - ν) - 1) = _
    rw [← cpowNorm_add hd]
    congr 1; ring
  calc cpowNorm p (b.val 0 0) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (μ + 1 / 2) *
        cpowNorm p (g.det : ℚ_[p]) (μ + 1 / 2) *
        (((‖b.val 1 1‖ : ℝ) : ℂ) ^ (-(μ - ν) - 1) *
          ((max ‖g.val 1 0‖ ‖g.val 1 1‖ : ℝ) : ℂ) ^ (-(μ - ν) - 1))
      = cpowNorm p (b.val 0 0) (μ + 1 / 2) *
          (cpowNorm p (b.val 1 1) (μ + 1 / 2) * ((‖b.val 1 1‖ : ℝ) : ℂ) ^ (-(μ - ν) - 1)) *
          (cpowNorm p (g.det : ℚ_[p]) (μ + 1 / 2) *
            ((max ‖g.val 1 0‖ ‖g.val 1 1‖ : ℝ) : ℂ) ^ (-(μ - ν) - 1)) := by ring
    _ = cpowNorm p (b.val 0 0) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (ν - 1 / 2) *
          (cpowNorm p (g.det : ℚ_[p]) (μ + 1 / 2) *
            ((max ‖g.val 1 0‖ ‖g.val 1 1‖ : ℝ) : ℂ) ^ (-(μ - ν) - 1)) := by rw [hcomb]

private lemma sphericalFlat_isSpherical (μ ν : ℂ) : IsSpherical p (sphericalFlat p μ ν) := by
  intro g k hk
  have hmax_le : ∀ g' k' : GL2 p, IsInK p k' →
      max ‖(g' * k').val 1 0‖ ‖(g' * k').val 1 1‖ ≤ max ‖g'.val 1 0‖ ‖g'.val 1 1‖ := by
    intro g' k' hk'
    apply max_le
    · change ‖(g'.val * k'.val) 1 0‖ ≤ _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      refine le_trans (padic_norm_add_le_max _ _) (max_le ?_ ?_)
      · rw [norm_mul]
        exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hk'.1 0 0)) (le_max_left _ _)
      · rw [norm_mul]
        exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hk'.1 1 0)) (le_max_right _ _)
    · change ‖(g'.val * k'.val) 1 1‖ ≤ _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      refine le_trans (padic_norm_add_le_max _ _) (max_le ?_ ?_)
      · rw [norm_mul]
        exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hk'.1 0 1)) (le_max_left _ _)
      · rw [norm_mul]
        exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hk'.1 1 1)) (le_max_right _ _)
  have hmax : max ‖(g * k).val 1 0‖ ‖(g * k).val 1 1‖ = max ‖g.val 1 0‖ ‖g.val 1 1‖ := by
    apply le_antisymm (hmax_le g k hk)
    have h2 := hmax_le (g * k) k⁻¹ (isInK_inv hk)
    simpa using h2
  dsimp only [sphericalFlat]
  rw [map_mul, Units.val_mul, cpowNorm_mul, cpowNorm_of_norm_eq_one hk.2, mul_one, hmax]

private lemma sphericalFlat_one (μ ν : ℂ) : sphericalFlat p μ ν 1 = 1 := by
  simp [sphericalFlat, cpowNorm]

private lemma sphericalFlat_on_K (μ ν : ℂ) {k : GL2 p} (hk : IsInK p k) :
    sphericalFlat p μ ν k = 1 := by
  simpa using (sphericalFlat_isSpherical μ ν 1 k hk).trans (sphericalFlat_one μ ν)

private lemma sphericalFlat_flatSection : FlatSection p (sphericalFlat p) := by
  refine ⟨fun μ ν => ⟨sphericalFlat_borel μ ν, ⟨0, fun g k hk =>
    sphericalFlat_isSpherical μ ν g k hk.1⟩⟩, fun μ₁ ν₁ μ₂ ν₂ g hg => ?_⟩
  rw [sphericalFlat_on_K μ₁ ν₁ hg, sphericalFlat_on_K μ₂ ν₂ hg]

private lemma sphericalFlat_weyl_unipMat (μ ν : ℂ) (u : ℚ_[p]) :
    sphericalFlat p μ ν (weyl p * unipMat p u) =
      ((max 1 ‖u‖ : ℝ) : ℂ) ^ (-(μ - ν) - 1) := by
  dsimp only [sphericalFlat]
  rw [weyl_mul_unipMat_det, weyl_mul_unipMat_val, cpowNorm_one, one_mul]
  simp

private lemma sphericalFlat_differentiable (g : GL2 p) :
    Differentiable ℂ (fun z : ℂ × ℂ => sphericalFlat p z.1 z.2 g) := by
  have hdet : (g.det : ℚ_[p]) ≠ 0 := Units.ne_zero _
  have hmax_pos : (0 : ℝ) < max ‖g.val 1 0‖ ‖g.val 1 1‖ := by
    by_contra hle
    push Not at hle
    have h10 : g.val 1 0 = 0 := norm_le_zero_iff.mp (le_trans (le_max_left _ _) hle)
    have h11 : g.val 1 1 = 0 := norm_le_zero_iff.mp (le_trans (le_max_right _ _) hle)
    have h0 : (g.det : ℚ_[p]) = 0 := by rw [gl2_det_val, h10, h11]; ring
    exact hdet h0
  have h1 : Differentiable ℂ (fun z : ℂ × ℂ => cpowNorm p (g.det : ℚ_[p]) (z.1 + 1 / 2)) :=
    (differentiable_cpowNorm hdet).comp (differentiable_fst.add (differentiable_const _))
  have h2 : Differentiable ℂ (fun z : ℂ × ℂ =>
      ((max ‖g.val 1 0‖ ‖g.val 1 1‖ : ℝ) : ℂ) ^ (-(z.1 - z.2) - 1)) :=
    Differentiable.const_cpow
      ((differentiable_fst.sub differentiable_snd).neg.sub (differentiable_const _))
      (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hmax_pos)))
  exact h1.mul h2

private def f0 (p : ℕ) [Fact p.Prime] (μ ν : ℂ) (g : GL2 p) : ℂ :=
  if ‖g.val 1 1‖ ≤ ‖g.val 1 0‖ ∧ g.val 1 0 ≠ 0 then
    cpowNorm p (g.det : ℚ_[p]) (μ + 1 / 2) * cpowNorm p (g.val 1 0) (-(μ - ν) - 1)
  else 0

private lemma f0_weyl_unipMat (μ ν : ℂ) (u : ℚ_[p]) :
    f0 p μ ν (weyl p * unipMat p u) = if ‖u‖ ≤ 1 then 1 else 0 := by
  dsimp only [f0]
  rw [weyl_mul_unipMat_val, weyl_mul_unipMat_det, cpowNorm_one]
  simp [cpowNorm_one]

private lemma f0_of_isBorel (μ ν : ℂ) {b : GL2 p} (hb : IsBorel p b) :
    f0 p μ ν b = 0 := by
  have hb0 : b.val 1 0 = 0 := hb
  rw [f0, if_neg (fun h => h.2 hb0)]

private lemma f0_borel (μ ν : ℂ) (b g : GL2 p) (hb : IsBorel p b) :
    f0 p μ ν (b * g) =
      cpowNorm p (b.val 0 0) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (ν - 1 / 2) * f0 p μ ν g := by
  rcases borel_diag_ne_zero hb with ⟨_, hd⟩
  have hdet_b : (b.det : ℚ_[p]) = b.val 0 0 * b.val 1 1 := by
    rw [gl2_det_val, hb, mul_zero, sub_zero]
  have hrow0 : (b * g).val 1 0 = b.val 1 1 * g.val 1 0 := by
    change (b.val * g.val) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hb, zero_mul, zero_add]
  have hrow1 : (b * g).val 1 1 = b.val 1 1 * g.val 1 1 := by
    change (b.val * g.val) 1 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hb, zero_mul, zero_add]
  have hcond : (‖(b * g).val 1 1‖ ≤ ‖(b * g).val 1 0‖ ∧ (b * g).val 1 0 ≠ 0) ↔
      (‖g.val 1 1‖ ≤ ‖g.val 1 0‖ ∧ g.val 1 0 ≠ 0) := by
    rw [hrow0, hrow1, norm_mul, norm_mul,
      mul_le_mul_iff_right₀ (norm_pos_iff.mpr hd), mul_ne_zero_iff]
    simp [hd]
  simp only [f0, hcond]
  split_ifs
  · simp only [map_mul, Units.val_mul, hdet_b, hrow0, cpowNorm_mul]
    have hcomb : cpowNorm p (b.val 1 1) (μ + 1 / 2) *
        cpowNorm p (b.val 1 1) (-(μ - ν) - 1) = cpowNorm p (b.val 1 1) (ν - 1 / 2) := by
      rw [← cpowNorm_add hd]; congr 1; ring
    calc cpowNorm p (b.val 0 0) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (μ + 1 / 2) *
          cpowNorm p (g.det : ℚ_[p]) (μ + 1 / 2) *
          (cpowNorm p (b.val 1 1) (-(μ - ν) - 1) * cpowNorm p (g.val 1 0) (-(μ - ν) - 1))
        = cpowNorm p (b.val 0 0) (μ + 1 / 2) *
            (cpowNorm p (b.val 1 1) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (-(μ - ν) - 1)) *
            (cpowNorm p (g.det : ℚ_[p]) (μ + 1 / 2) *
              cpowNorm p (g.val 1 0) (-(μ - ν) - 1)) := by ring
      _ = _ := by rw [hcomb]
  · ring

private lemma f0_flatSection : FlatSection p (f0 p) := by
  refine ⟨fun μ ν => ⟨f0_borel μ ν, ⟨1, fun g k hk => ?_⟩⟩, fun μ₁ ν₁ μ₂ ν₂ g hg => ?_⟩
  · have hk00 : ‖k.val 0 0‖ = 1 := by
      have h1 : ‖k.val 0 0 - 1‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := hk.2 0 0
      rw [zpow_neg_one] at h1
      have hlt : ‖k.val 0 0 - 1‖ < ‖(1 : ℚ_[p])‖ := by
        rw [norm_one]
        exact lt_of_le_of_lt h1 (inv_lt_one_of_one_lt₀ (p_gt_one (p := p)))
      rw [show k.val 0 0 = 1 + (k.val 0 0 - 1) by ring, padic_norm_add_eq_left hlt, norm_one]
    have hk11 : ‖k.val 1 1‖ = 1 := by
      have h1 : ‖k.val 1 1 - 1‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := hk.2 1 1
      rw [zpow_neg_one] at h1
      have hlt : ‖k.val 1 1 - 1‖ < ‖(1 : ℚ_[p])‖ := by
        rw [norm_one]
        exact lt_of_le_of_lt h1 (inv_lt_one_of_one_lt₀ (p_gt_one (p := p)))
      rw [show k.val 1 1 = 1 + (k.val 1 1 - 1) by ring, padic_norm_add_eq_left hlt, norm_one]
    have hk01 : ‖k.val 0 1‖ < 1 := by
      have h1 : ‖k.val 0 1‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by simpa using hk.2 0 1
      rw [zpow_neg_one] at h1
      exact lt_of_le_of_lt h1 (inv_lt_one_of_one_lt₀ (p_gt_one (p := p)))
    have hk10 : ‖k.val 1 0‖ < 1 := by
      have h1 : ‖k.val 1 0‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by simpa using hk.2 1 0
      rw [zpow_neg_one] at h1
      exact lt_of_le_of_lt h1 (inv_lt_one_of_one_lt₀ (p_gt_one (p := p)))
    have hgk10 : (g * k).val 1 0 = g.val 1 0 * k.val 0 0 + g.val 1 1 * k.val 1 0 := by
      change (g.val * k.val) 1 0 = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hgk11 : (g * k).val 1 1 = g.val 1 0 * k.val 0 1 + g.val 1 1 * k.val 1 1 := by
      change (g.val * k.val) 1 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
    by_cases h : ‖g.val 1 1‖ ≤ ‖g.val 1 0‖ ∧ g.val 1 0 ≠ 0
    · have hpos : 0 < ‖g.val 1 0‖ := norm_pos_iff.mpr h.2
      have hlt1 : ‖g.val 1 1 * k.val 1 0‖ < ‖g.val 1 0 * k.val 0 0‖ := by
        rw [norm_mul, norm_mul, hk00, mul_one]
        calc ‖g.val 1 1‖ * ‖k.val 1 0‖ ≤ ‖g.val 1 0‖ * ‖k.val 1 0‖ :=
              mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)
          _ < ‖g.val 1 0‖ * 1 := mul_lt_mul_of_pos_left hk10 hpos
          _ = ‖g.val 1 0‖ := mul_one _
      have hnorm10 : ‖(g * k).val 1 0‖ = ‖g.val 1 0‖ := by
        rw [hgk10, padic_norm_add_eq_left hlt1, norm_mul, hk00, mul_one]
      have hne10 : (g * k).val 1 0 ≠ 0 := norm_pos_iff.mp (hnorm10.symm ▸ hpos)
      have hnorm11 : ‖(g * k).val 1 1‖ ≤ ‖(g * k).val 1 0‖ := by
        rw [hgk11, hnorm10]
        refine le_trans (padic_norm_add_le_max _ _) (max_le ?_ ?_)
        · rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) hk01.le
        · rw [norm_mul, hk11, mul_one]; exact h.1
      rw [f0, f0, if_pos (And.intro hnorm11 hne10), if_pos h, map_mul, Units.val_mul,
        cpowNorm_mul, cpowNorm_of_norm_eq_one hk.1.2, mul_one]
      congr 1
      simp only [cpowNorm, hnorm10]
    · have hlt_dc : ‖g.val 1 0‖ < ‖g.val 1 1‖ := by
        by_contra hge
        push Not at hge
        have hc0 : g.val 1 0 = 0 := by
          by_contra hc; exact h ⟨hge, hc⟩
        rw [hc0, norm_zero] at hge
        have hd0 : g.val 1 1 = 0 := norm_le_zero_iff.mp hge
        have hdet : (g.det : ℚ_[p]) = 0 := by rw [gl2_det_val, hc0, hd0]; ring
        exact Units.ne_zero _ hdet
      have hd_pos : 0 < ‖g.val 1 1‖ := lt_of_le_of_lt (norm_nonneg _) hlt_dc
      have hlt2 : ‖g.val 1 0 * k.val 0 1‖ < ‖g.val 1 1 * k.val 1 1‖ := by
        rw [norm_mul, norm_mul, hk11, mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hk01.le) hlt_dc
      have hnorm11 : ‖(g * k).val 1 1‖ = ‖g.val 1 1‖ := by
        rw [hgk11, add_comm, padic_norm_add_eq_left hlt2, norm_mul, hk11, mul_one]
      have hnorm10 : ‖(g * k).val 1 0‖ < ‖(g * k).val 1 1‖ := by
        rw [hgk10, hnorm11]
        refine lt_of_le_of_lt (padic_norm_add_le_max _ _) (max_lt ?_ ?_)
        · rw [norm_mul, hk00, mul_one]; exact hlt_dc
        · rw [norm_mul]; exact mul_lt_of_lt_one_right hd_pos hk10
      have hnot : ¬ (‖(g * k).val 1 1‖ ≤ ‖(g * k).val 1 0‖ ∧ (g * k).val 1 0 ≠ 0) :=
        fun h' => not_lt_of_ge h'.1 hnorm10
      rw [f0, f0, if_neg h, if_neg hnot]
  · simp only [f0]
    split_ifs with h
    · have hmax := isInK_max_row1 hg
      have h10 : ‖g.val 1 0‖ = 1 := by rwa [max_eq_left h.1] at hmax
      rw [cpowNorm_of_norm_eq_one hg.2, cpowNorm_of_norm_eq_one h10,
        cpowNorm_of_norm_eq_one hg.2, cpowNorm_of_norm_eq_one h10]
    · rfl

private lemma f0_not_isSpherical (μ ν : ℂ) : ¬ IsSpherical p (f0 p μ ν) := by
  intro hsph
  have h1 := hsph 1 (weyl p) isInK_weyl
  rw [one_mul] at h1
  have hw : f0 p μ ν (weyl p) = 1 := by
    have := f0_weyl_unipMat (p := p) μ ν 0
    simpa [unipMat_zero] using this
  have h0 : f0 p μ ν 1 = 0 := f0_of_isBorel μ ν (by simp [IsBorel])
  rw [hw, h0] at h1
  exact one_ne_zero h1

private lemma f0_differentiable (g : GL2 p) :
    Differentiable ℂ (fun z : ℂ × ℂ => f0 p z.1 z.2 g) := by
  by_cases h : ‖g.val 1 1‖ ≤ ‖g.val 1 0‖ ∧ g.val 1 0 ≠ 0
  · have hdet : (g.det : ℚ_[p]) ≠ 0 := Units.ne_zero _
    have heq : (fun z : ℂ × ℂ => f0 p z.1 z.2 g) =
        fun z => cpowNorm p (g.det : ℚ_[p]) (z.1 + 1 / 2) *
          cpowNorm p (g.val 1 0) (-(z.1 - z.2) - 1) := by
      ext z; simp [f0, h]
    rw [heq]
    exact ((differentiable_cpowNorm hdet).comp
      (differentiable_fst.add (differentiable_const _))).mul
      ((differentiable_cpowNorm h.2).comp
        ((differentiable_fst.sub differentiable_snd).neg.sub (differentiable_const _)))
  · have heq : (fun z : ℂ × ℂ => f0 p z.1 z.2 g) = fun _ => 0 := by
      ext z; simp [f0, h]
    rw [heq]
    exact differentiable_const 0

private def bigCellCoset (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) (m : ℤ)
    (μ ν : ℂ) (g : GL2 p) : ℂ :=
  ((p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2))) *
    f0 p μ ν (g * unipMat p (-a) * diagMat p (pUnit p m))

private lemma bigCellCoset_inPrincipalSeries (a : ℚ_[p]) (m : ℤ) (μ ν : ℂ) :
    InPrincipalSeries p μ ν (bigCellCoset p a m μ ν) := by
  have h1 := inPrincipalSeries_right_mul (f0_flatSection.1 μ ν)
    (unipMat p (-a) * diagMat p (pUnit p m))
  have h2 := inPrincipalSeries_smul h1 ((p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2)))
  convert h2 using 1
  ext g
  simp [bigCellCoset, mul_assoc]

private lemma bigCellCoset_of_isBorel (a : ℚ_[p]) (m : ℤ) (μ ν : ℂ)
    {b : GL2 p} (hb : IsBorel p b) :
    bigCellCoset p a m μ ν b = 0 := by
  have hb0 : b.val 1 0 = 0 := hb
  have hb' : IsBorel p (b * unipMat p (-a) * diagMat p (pUnit p m)) := by
    change ((b.val * (unipMat p (-a)).val) * (diagMat p (pUnit p m)).val) 1 0 = 0
    rw [unipMat_val, diagMat_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb0]
  simp [bigCellCoset, f0_of_isBorel μ ν hb']

private lemma bigCellCoset_weyl_unipMat (a : ℚ_[p]) (m : ℤ) (μ ν : ℂ) (u : ℚ_[p]) :
    bigCellCoset p a m μ ν (weyl p * unipMat p u) =
      if ‖u - a‖ ≤ (p : ℝ) ^ (-m) then 1 else 0 := by
  have hmul : weyl p * unipMat p u * unipMat p (-a) * diagMat p (pUnit p m) =
      diag2Mat p 1 (pUnit p m) *
        (weyl p * unipMat p ((u - a) * (((pUnit p m)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) := by
    rw [mul_assoc (weyl p), unipMat_mul, ← sub_eq_add_neg, weyl_mul_unipMat_mul_diagMat]
  simp only [bigCellCoset, hmul, f0_borel _ _ _ _ (diag2Mat_isBorel _ _),
    diag2Mat_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Units.val_one, cpowNorm_one, one_mul, pUnit_val, cpowNorm_p_zpow, f0_weyl_unipMat]
  have hcancel : (p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2)) *
      (p : ℂ) ^ (-(m : ℂ) * (ν - 1 / 2)) = 1 := by
    rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
    ring_nf
    exact Complex.cpow_zero _
  rw [← mul_assoc, hcancel, one_mul]
  have hnorm : ‖(u - a) * (((pUnit p m)⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 ↔
      ‖u - a‖ ≤ (p : ℝ) ^ (-m) := by
    have hinv : (((pUnit p m)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) ^ (-m) := by
      simp [pUnit, zpow_neg]
    rw [hinv, norm_mul, Padic.norm_p_zpow, neg_neg,
      ← le_div_iff₀ (zpow_pos (p_pos (p := p)) m), one_div, zpow_neg]
  simp only [hnorm]

private lemma bigCellCoset_differentiable (a : ℚ_[p]) (m : ℤ) (g : GL2 p) :
    Differentiable ℂ (fun z : ℂ × ℂ => bigCellCoset p a m z.1 z.2 g) := by
  have h1 : Differentiable ℂ (fun z : ℂ × ℂ => (p : ℂ) ^ ((m : ℂ) * (z.2 - 1 / 2))) :=
    differentiable_p_cpow ((differentiable_const _).mul
      (differentiable_snd.sub (differentiable_const _)))
  exact h1.mul (f0_differentiable _)

private lemma padic_grid_decomp (m : ℕ) (hm1 : 1 ≤ m) :
    ∃ s : Finset ℚ_[p],
      (∀ a ∈ s, ‖a‖ ≤ (p : ℝ) ^ ((m : ℤ) - 1)) ∧
      Set.PairwiseDisjoint (↑s : Set ℚ_[p])
        (fun a => Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))) ∧
      (∀ u : ℚ_[p], ‖u‖ ≤ (p : ℝ) ^ ((m : ℤ) - 1) →
        ∃ a ∈ s, ‖u - a‖ ≤ (p : ℝ) ^ (-(m : ℤ))) := by
  let r : ℤ := (m : ℤ) - 1
  let e : ℕ → ℚ_[p] := fun j => (p : ℚ_[p]) ^ (-r) * (j : ℚ_[p])
  let s : Finset ℚ_[p] := (Finset.range (p ^ (2 * m - 1))).image e
  refine ⟨s, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨j, _, rfl⟩
    dsimp [e]
    rw [norm_mul, Padic.norm_p_zpow, neg_neg]
    exact mul_le_of_le_one_right (le_of_lt (zpow_pos (p_pos (p := p)) _))
      (PadicInt.norm_le_one (j : ℤ_[p]))
  · intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at ha₁ ha₂
    rcases ha₁ with ⟨j₁, hj₁, rfl⟩
    rcases ha₂ with ⟨j₂, hj₂, rfl⟩
    have hjne : j₁ ≠ j₂ := fun heq => hne (congrArg e heq)
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_closedBall, dist_eq_norm] at hx₁ hx₂
    have hmul : ∀ j : ℕ, ‖(p : ℚ_[p]) ^ r * x - (j : ℚ_[p])‖ =
        (p : ℝ) ^ (-r) * ‖x - e j‖ := by
      intro j
      have heq : (p : ℚ_[p]) ^ r * x - (j : ℚ_[p]) = (p : ℚ_[p]) ^ r * (x - e j) := by
        dsimp [e]
        rw [mul_sub, ← mul_assoc, ← zpow_add₀ (p_ne_zero_padic (p := p)), add_neg_cancel,
          zpow_zero, one_mul]
      rw [heq, norm_mul, Padic.norm_p_zpow]
    have hrad : (p : ℝ) ^ (-r) * (p : ℝ) ^ (-(m : ℤ)) =
        (p : ℝ) ^ (-((2 * m - 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (p_ne_zero_real (p := p))]
      congr 1; omega
    have h1 : (p : ℚ_[p]) ^ r * x ∈
        Metric.closedBall (j₁ : ℚ_[p]) ((p : ℝ) ^ (-((2 * m - 1 : ℕ) : ℤ))) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hmul j₁, ← hrad]
      exact mul_le_mul_of_nonneg_left hx₁ (le_of_lt (zpow_pos (p_pos (p := p)) _))
    have h2 : (p : ℚ_[p]) ^ r * x ∈
        Metric.closedBall (j₂ : ℚ_[p]) ((p : ℝ) ^ (-((2 * m - 1 : ℕ) : ℤ))) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hmul j₂, ← hrad]
      exact mul_le_mul_of_nonneg_left hx₂ (le_of_lt (zpow_pos (p_pos (p := p)) _))
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_closedBall_nat (p := p) (2 * m - 1)
        (Finset.mem_coe.mpr hj₁) (Finset.mem_coe.mpr hj₂) hjne) h1 h2
  · intro u hu
    have hpr : (p : ℚ_[p]) ^ r * u ∈ Metric.closedBall (0 : ℚ_[p]) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Padic.norm_p_zpow]
      calc (p : ℝ) ^ (-r) * ‖u‖ ≤ (p : ℝ) ^ (-r) * (p : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left hu (le_of_lt (zpow_pos (p_pos (p := p)) _))
        _ = 1 := by rw [← zpow_add₀ (p_ne_zero_real (p := p)), neg_add_cancel, zpow_zero]
    rw [closedBall_padic_eq_iUnion_nat (p := p) (2 * m - 1), Set.mem_iUnion₂] at hpr
    rcases hpr with ⟨j, hj, hju⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hju
    refine ⟨e j, Finset.mem_image.mpr ⟨j, hj, rfl⟩, ?_⟩
    have heq : u - e j = (p : ℚ_[p]) ^ (-r) * ((p : ℚ_[p]) ^ r * u - (j : ℚ_[p])) := by
      dsimp [e]
      rw [mul_sub, ← mul_assoc, ← zpow_add₀ (p_ne_zero_padic (p := p)), neg_add_cancel,
        zpow_zero, one_mul]
    rw [heq, norm_mul, Padic.norm_p_zpow, neg_neg]
    calc (p : ℝ) ^ r * ‖(p : ℚ_[p]) ^ r * u - (j : ℚ_[p])‖
        ≤ (p : ℝ) ^ r * (p : ℝ) ^ (-((2 * m - 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hju (le_of_lt (zpow_pos (p_pos (p := p)) _))
      _ = (p : ℝ) ^ (-(m : ℤ)) := by
          rw [← zpow_add₀ (p_ne_zero_real (p := p))]; congr 1; omega

private lemma flatSection_decomp {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) :
    ∃ (m : ℕ) (s : Finset ℚ_[p]) (c : ℚ_[p] → ℂ → ℂ → ℂ),
      1 ≤ m ∧
      (∀ a ∈ s, ‖a‖ ≤ (p : ℝ) ^ ((m : ℤ) - 1)) ∧
      Set.PairwiseDisjoint (↑s : Set ℚ_[p])
        (fun a => Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))) ∧
      (∀ a ∈ s, Differentiable ℂ (fun z : ℂ × ℂ => c a z.1 z.2)) ∧
      (∀ μ ν g, f μ ν g = f 0 0 1 * sphericalFlat p μ ν g +
        ∑ a ∈ s, c a μ ν * bigCellCoset p a m μ ν g) := by
  rcases flatSection_uniform_level hf with ⟨m, hm1, hinv⟩
  rcases padic_grid_decomp (p := p) m hm1 with ⟨s, hnorm_s, hdisj_s, hcov⟩
  let r : ℤ := (m : ℤ) - 1
  let h : ℂ → ℂ → GL2 p → ℂ := fun μ ν g => f μ ν g - f 0 0 1 * sphericalFlat p μ ν g
  let c : ℚ_[p] → ℂ → ℂ → ℂ := fun a μ ν =>
    (if ‖a‖ ≤ 1 then 1 else cpowNorm p a (-(μ - ν))) * h 0 0 (weyl p * unipMat p a)
  have hflat_h : FlatSection p h := by
    refine ⟨fun μ ν => inPrincipalSeries_sub (hf.1 μ ν)
      (inPrincipalSeries_smul (sphericalFlat_flatSection.1 μ ν) _),
      fun μ₁ ν₁ μ₂ ν₂ g hg => ?_⟩
    simp only [h, hf.2 μ₁ ν₁ μ₂ ν₂ g hg, sphericalFlat_flatSection.2 μ₁ ν₁ μ₂ ν₂ g hg]
  have hinv_h : ∀ μ ν g k, IsInCongSub p m k → h μ ν (g * k) = h μ ν g := by
    intro μ ν g k hk
    simp only [h, hinv μ ν g k hk, sphericalFlat_isSpherical μ ν g k hk.1]
  have hh1 : ∀ μ ν, h μ ν 1 = 0 := by
    intro μ ν
    simp only [h, hf.2 μ ν 0 0 1 isInK_one, sphericalFlat_one, mul_one, sub_self]
  have hhb : ∀ μ ν (b : GL2 p), IsBorel p b → h μ ν b = 0 := by
    intro μ ν b hb
    have := (hflat_h.1 μ ν).1 b 1 hb
    rw [mul_one, hh1 μ ν, mul_zero] at this
    exact this
  refine ⟨m, s, c, hm1, hnorm_s, hdisj_s, ?_, ?_⟩
  · intro a _
    by_cases ha1 : ‖a‖ ≤ 1
    · have heq : (fun z : ℂ × ℂ => c a z.1 z.2) = fun _ => h 0 0 (weyl p * unipMat p a) := by
        ext z; simp [c, ha1]
      rw [heq]; exact differentiable_const _
    · have ha0 : a ≠ 0 := by
        intro h0; rw [h0, norm_zero] at ha1; exact ha1 zero_le_one
      have heq : (fun z : ℂ × ℂ => c a z.1 z.2) =
          fun z => cpowNorm p a (-(z.1 - z.2)) * h 0 0 (weyl p * unipMat p a) := by
        ext z; simp [c, ha1]
      rw [heq]
      exact ((differentiable_cpowNorm ha0).comp
        (differentiable_fst.sub differentiable_snd).neg).mul (differentiable_const _)
  · intro μ ν g
    have hsum_eq : h μ ν g = ∑ a ∈ s, c a μ ν * bigCellCoset p a m μ ν g := by
      rcases bruhat_decomp g with hb | ⟨b, u, hb, rfl⟩
      · rw [hhb μ ν g hb]
        symm
        exact Finset.sum_eq_zero fun a _ => by rw [bigCellCoset_of_isBorel a m μ ν hb, mul_zero]
      · have hrhs_ips : InPrincipalSeries p μ ν
            (fun g' => ∑ a ∈ s, c a μ ν * bigCellCoset p a m μ ν g') :=
          inPrincipalSeries_finsetSum s (fun a g' => c a μ ν * bigCellCoset p a m μ ν g')
            (fun a _ => inPrincipalSeries_smul (bigCellCoset_inPrincipalSeries a m μ ν) _)
        have hrhs_b := hrhs_ips.1 b (weyl p * unipMat p u) hb
        dsimp only at hrhs_b
        rw [(hflat_h.1 μ ν).1 b _ hb, hrhs_b]
        congr 1
        by_cases hu : ‖u‖ ≤ (p : ℝ) ^ r
        · rcases hcov u hu with ⟨a₀, ha₀, hua₀⟩
          have huniq : ∀ a ∈ s, ‖u - a‖ ≤ (p : ℝ) ^ (-(m : ℤ)) → a = a₀ := by
            intro a ha hua
            by_contra hne
            exact Set.disjoint_left.mp
              (hdisj_s (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr ha₀) hne)
              (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hua)
              (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hua₀)
          rw [Finset.sum_eq_single a₀]
          · rw [bigCellCoset_weyl_unipMat, if_pos hua₀, mul_one]
            have hshift : weyl p * unipMat p u =
                (weyl p * unipMat p a₀) * unipMat p (u - a₀) := by
              rw [mul_assoc, unipMat_mul, add_sub_cancel]
            rw [hshift, hinv_h μ ν _ _ (isInCongSub_unipMat hua₀)]
            dsimp [c]
            by_cases ha1 : ‖a₀‖ ≤ 1
            · rw [if_pos ha1, one_mul]
              exact hflat_h.2 μ ν 0 0 _ (isInK_mul isInK_weyl (isInK_unipMat ha1))
            · rw [if_neg ha1]
              have ha0 : a₀ ≠ 0 := by
                intro h0; rw [h0, norm_zero] at ha1; exact ha1 zero_le_one
              rw [weyl_mul_unipMat_eq_borel_lowerUnip ha0,
                (hflat_h.1 μ ν).1 _ _ (borelMat_isBorel _ _ _),
                (hflat_h.1 0 0).1 _ _ (borelMat_isBorel _ _ _)]
              have hk_low : IsInK p (lowerUnip p a₀⁻¹) := by
                apply isInK_lowerUnip
                rw [norm_inv]
                exact inv_le_one_of_one_le₀ (le_of_not_ge ha1)
              rw [hflat_h.2 μ ν 0 0 _ hk_low]
              simp only [borelMat_val, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Units.val_inv_eq_inv_val,
                Units.val_mk0, cpowNorm_inv]
              rw [← cpowNorm_add ha0, ← cpowNorm_add ha0, ← mul_assoc, ← cpowNorm_add ha0]
              congr 2; ring
          · intro a ha hne
            have hnot : ¬ ‖u - a‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := fun hua => hne (huniq a ha hua)
            rw [bigCellCoset_weyl_unipMat, if_neg hnot, mul_zero]
          · intro hnot; exact absurd ha₀ hnot
        · push Not at hu
          have hu0 : u ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hu
            exact not_lt_of_ge (le_of_lt (zpow_pos (p_pos (p := p)) _)) hu
          have hge : (p : ℝ) ^ (m : ℤ) ≤ ‖u‖ := by
            rw [Padic.norm_eq_zpow_neg_valuation hu0] at hu ⊢
            have hlt : r < -u.valuation :=
              (zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mp hu
            exact (zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)
          have hlow : IsInCongSub p m (lowerUnip p u⁻¹) := by
            apply isInCongSub_lowerUnip
            rw [norm_inv, zpow_neg]
            exact (inv_le_inv₀ (norm_pos_iff.mpr hu0) (zpow_pos (p_pos (p := p)) _)).mpr hge
          have hlhs0 : h μ ν (weyl p * unipMat p u) = 0 := by
            rw [weyl_mul_unipMat_eq_borel_lowerUnip hu0,
              (hflat_h.1 μ ν).1 _ _ (borelMat_isBorel _ _ _),
              show lowerUnip p u⁻¹ = 1 * lowerUnip p u⁻¹ from (one_mul _).symm,
              hinv_h μ ν 1 _ hlow, hh1 μ ν, mul_zero]
          rw [hlhs0]
          symm
          refine Finset.sum_eq_zero fun a ha => ?_
          have hlt : ‖a‖ < ‖u‖ := lt_of_le_of_lt (hnorm_s a ha) hu
          have hsub_norm : ‖u - a‖ = ‖u‖ := padic_norm_sub_eq_left hlt
          have hnot : ¬ ‖u - a‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
            rw [hsub_norm]
            push Not
            exact lt_of_lt_of_le
              ((zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)) hge
          rw [bigCellCoset_weyl_unipMat, if_neg hnot, mul_zero]
    dsimp [h] at hsum_eq
    linear_combination hsum_eq

/-! ### Section 4: Uniqueness, intertwining operators, and Whittaker continuations -/

private lemma entire_pair_eq_of_re_pos (A B : ℂ → ℂ → ℂ)
    (hA : Differentiable ℂ (fun z : ℂ × ℂ => A z.1 z.2))
    (hB : Differentiable ℂ (fun z : ℂ × ℂ => B z.1 z.2))
    (heq : ∀ μ ν : ℂ, 0 < (μ - ν).re → A μ ν = B μ ν) :
    ∀ μ ν : ℂ, A μ ν = B μ ν := by
  intro μ ν
  let φ : ℂ → ℂ := fun t => A (ν + t) ν - B (ν + t) ν
  have hdiff : Differentiable ℂ φ :=
    (hA.comp ((differentiable_const ν |>.add differentiable_id).prodMk
        (differentiable_const ν))).sub
      (hB.comp ((differentiable_const ν |>.add differentiable_id).prodMk (differentiable_const ν)))
  have hana : AnalyticOnNhd ℂ φ Set.univ := fun z _ => hdiff.analyticAt z
  have hzero_ball : ∀ t ∈ Metric.ball (1 : ℂ) 1, φ t = 0 := by
    intro t ht
    rw [Metric.mem_ball, Complex.dist_eq] at ht
    have hre : 0 < t.re := by
      have habs : |t.re - 1| ≤ ‖t - 1‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (t - 1)
      linarith [(abs_lt.mp (lt_of_le_of_lt habs ht)).1]
    have hsub : ((ν + t) - ν).re = t.re := by simp
    dsimp [φ]
    rw [heq (ν + t) ν (hsub.symm ▸ hre), sub_self]
  have hev : φ =ᶠ[𝓝 (1 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) zero_lt_one] with t ht
    exact hzero_ball t ht
  have hall : Set.EqOn φ 0 Set.univ :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 1) hev
  have hval := hall (Set.mem_univ (μ - ν))
  dsimp [φ] at hval
  rw [add_sub_cancel] at hval
  exact sub_eq_zero.mp hval

private lemma isNormIntertwineCont_unique {f F₁ F₂ : ℂ → ℂ → GL2 p → ℂ}
    (h₁ : IsNormIntertwineCont p f F₁) (h₂ : IsNormIntertwineCont p f F₂) : F₁ = F₂ := by
  funext μ ν g
  exact entire_pair_eq_of_re_pos (fun a b => F₁ a b g) (fun a b => F₂ a b g)
    (h₁.2.1 g) (h₂.2.1 g) (fun a b hab => by
      rw [h₁.2.2 a b g hab, h₂.2.2 a b g hab]) μ ν

private lemma isWhittakerCont_unique {ψ : AddChar ℚ_[p] ℂ} {f W₁ W₂ : ℂ → ℂ → GL2 p → ℂ}
    (h₁ : IsWhittakerCont p ψ f W₁) (h₂ : IsWhittakerCont p ψ f W₂) : W₁ = W₂ := by
  funext μ ν g
  exact entire_pair_eq_of_re_pos (fun a b => W₁ a b g) (fun a b => W₂ a b g)
    (h₁.1 g) (h₂.1 g) (fun a b hab => by
      rw [h₁.2 a b g hab, h₂.2 a b g hab]) μ ν

private lemma tsum_int_split (f : ℤ → ℂ)
    (hpos : Summable (fun n : ℕ => f (n : ℤ)))
    (hneg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)))) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  let f₁ : ℤ → ℂ := fun k => if 0 ≤ k then f k else 0
  let f₂ : ℤ → ℂ := fun k => if 0 ≤ k then 0 else f k
  have h1 : HasSum f₁ (∑' n : ℕ, f (n : ℤ)) := by
    rw [← Function.Injective.hasSum_iff (g := fun n : ℕ => (n : ℤ)) Nat.cast_injective]
    · have hcomp : f₁ ∘ (fun n : ℕ => (n : ℤ)) = fun n : ℕ => f (n : ℤ) := by
        ext n; simp [f₁]
      rw [hcomp]; exact hpos.hasSum
    · intro k hk
      simp only [f₁]
      rw [if_neg]
      intro h0
      exact hk ⟨k.toNat, Int.toNat_of_nonneg h0⟩
  have h2 : HasSum f₂ (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
    let g : ℕ → ℤ := fun n => -((n + 1 : ℕ) : ℤ)
    have hg : Function.Injective g := fun a b hab => by dsimp [g] at hab; omega
    rw [← Function.Injective.hasSum_iff (g := g) hg]
    · have hcomp : f₂ ∘ g = fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)) := by
        ext n; simp only [Function.comp_apply, f₂, g]; rw [if_neg (by omega)]
      rw [hcomp]; exact hneg.hasSum
    · intro k hk
      simp only [f₂]
      rw [if_pos]
      by_contra hlt
      exact hk ⟨(-k - 1).toNat, by
        dsimp [g]
        have : ((-k - 1).toNat : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
        omega⟩
  have heq : (fun k => f₁ k + f₂ k) = f := by
    ext k; simp only [f₁, f₂]; split_ifs <;> simp
  have hadd := h1.add h2
  rw [heq] at hadd
  exact hadd.tsum_eq

private lemma differentiable_conj_conj {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    Differentiable ℂ (fun t => starRingEnd ℂ (h (starRingEnd ℂ t))) := by
  intro t
  have hd : HasDerivAt h (deriv h (starRingEnd ℂ t)) (starRingEnd ℂ t) :=
    (hh (starRingEnd ℂ t)).hasDerivAt
  have hlo := (hasDerivAt_iff_isLittleO.mp hd).comp_tendsto
    (Continuous.tendsto (Complex.continuous_conj.comp continuous_id) t)
  have hd' : HasDerivAt (fun u => starRingEnd ℂ (h (starRingEnd ℂ u)))
      (starRingEnd ℂ (deriv h (starRingEnd ℂ t))) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    rw [Asymptotics.isLittleO_iff] at hlo
    intro c hc
    filter_upwards [hlo hc] with u hu
    have hstar : ‖starRingEnd ℂ (h (starRingEnd ℂ u)) - starRingEnd ℂ (h (starRingEnd ℂ t)) -
        (u - t) • starRingEnd ℂ (deriv h (starRingEnd ℂ t))‖ =
        ‖h (starRingEnd ℂ u) - h (starRingEnd ℂ t) -
          (starRingEnd ℂ u - starRingEnd ℂ t) • deriv h (starRingEnd ℂ t)‖ := by
      rw [← Complex.norm_conj]
      congr 1
      simp [smul_eq_mul, mul_comm]
    have hnorm_u : ‖starRingEnd ℂ u - starRingEnd ℂ t‖ = ‖u - t‖ := by
      rw [← map_sub, Complex.norm_conj]
    rw [hstar, ← hnorm_u]
    exact hu
  exact hd'.differentiableAt

private lemma norm_p_cpow (s : ℂ) : ‖(p : ℂ) ^ s‖ = (p : ℝ) ^ s.re := by
  have := Complex.norm_cpow_eq_rpow_re_of_pos (p_pos (p := p)) s
  simpa using this

private lemma norm_p_cpow_neg_lt_one {s : ℂ} (hs : 0 < s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_p_cpow, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (p_gt_one (p := p)) (neg_lt_zero.mpr hs)

private lemma one_sub_p_inv_ne_zero : (1 - (p : ℂ) ^ (-1 : ℂ)) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-1 : ℂ) = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖(p : ℂ) ^ (-1 : ℂ)‖ = 1 := by rw [h1, norm_one]
  rw [norm_p_cpow, Complex.neg_re, Complex.one_re, Real.rpow_neg_one] at hnorm
  exact ne_of_lt (inv_lt_one_of_one_lt₀ (p_gt_one (p := p))) hnorm

private lemma one_sub_p_cpow_neg_ne_zero {s : ℂ} (hs : 0 < s.re) :
    (1 - (p : ℂ) ^ (-s)) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hlt := norm_p_cpow_neg_lt_one (p := p) hs
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma normFactor_differentiable : Differentiable ℂ (fun s : ℂ => normFactor p s) := by
  unfold normFactor
  exact ((differentiable_const 1).sub (differentiable_p_cpow differentiable_neg)).div_const _

private lemma stdIntertwine_right_mul (f : GL2 p → ℂ) (g h : GL2 p) :
    stdIntertwine p (fun g' => f (g' * h)) g = stdIntertwine p f (g * h) := by
  simp only [stdIntertwine, mul_assoc]

private lemma stdIntertwine_smul (c : ℂ) (f : GL2 p → ℂ) (g : GL2 p) :
    stdIntertwine p (fun g' => c * f g') g = c * stdIntertwine p f g := by
  simp only [stdIntertwine, integral_const_mul]

private lemma stdIntertwine_borel_mul {μ ν : ℂ} {f : GL2 p → ℂ}
    (hf : InPrincipalSeries p μ ν f) {b : GL2 p} (hb : IsBorel p b) (g : GL2 p) :
    stdIntertwine p f (b * g) =
      cpowNorm p (b.val 0 0) (ν + 1 / 2) * cpowNorm p (b.val 1 1) (μ - 1 / 2) *
        stdIntertwine p f g := by
  rcases borel_diag_ne_zero hb with ⟨ha, hd⟩
  have hrew : ∀ x : ℚ_[p], f (weyl p * unipMat p x * (b * g)) =
      cpowNorm p (b.val 1 1) (μ + 1 / 2) * cpowNorm p (b.val 0 0) (ν - 1 / 2) *
        f (weyl p * unipMat p ((b.val 0 1 + x * b.val 1 1) * (b.val 0 0)⁻¹) * g) := by
    intro x
    rw [← mul_assoc (weyl p * unipMat p x) b g, weyl_mul_unipMat_mul_borel x hb, mul_assoc,
      hf.1 _ _ (diag2Mat_isBorel _ _)]
    simp [diag2Mat_val]
  simp only [stdIntertwine, hrew, integral_const_mul]
  let c : ℚ_[p] := b.val 1 1 * (b.val 0 0)⁻¹
  have hc : c ≠ 0 := mul_ne_zero hd (inv_ne_zero ha)
  have hlin : (fun x : ℚ_[p] =>
      f (weyl p * unipMat p ((b.val 0 1 + x * b.val 1 1) * (b.val 0 0)⁻¹) * g)) =
      fun x => f (weyl p * unipMat p (b.val 0 1 * (b.val 0 0)⁻¹ + c * x) * g) := by
    ext x; congr 3; dsimp [c]; ring
  rw [hlin, integral_mul_left_padic c hc (fun u =>
      f (weyl p * unipMat p (b.val 0 1 * (b.val 0 0)⁻¹ + u) * g)),
    integral_add_left_eq_self (μ := padicHaar p) (fun u => f (weyl p * unipMat p u * g))
      (b.val 0 1 * (b.val 0 0)⁻¹), Complex.real_smul]
  have hcnorm : ((‖c‖⁻¹ : ℝ) : ℂ) =
      cpowNorm p (b.val 0 0) 1 * cpowNorm p (b.val 1 1) (-1) := by
    dsimp [c]
    rw [norm_mul, norm_inv, mul_inv, inv_inv, Complex.ofReal_mul]
    simp only [cpowNorm, Complex.cpow_one, Complex.cpow_neg_one, Complex.ofReal_inv]
    ring
  rw [hcnorm]
  have ha_comb : cpowNorm p (b.val 0 0) (ν - 1 / 2) * cpowNorm p (b.val 0 0) 1 =
      cpowNorm p (b.val 0 0) (ν + 1 / 2) := by
    rw [← cpowNorm_add ha]; congr 1; ring
  have hd_comb : cpowNorm p (b.val 1 1) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (-1) =
      cpowNorm p (b.val 1 1) (μ - 1 / 2) := by
    rw [← cpowNorm_add hd]; congr 1; ring
  calc cpowNorm p (b.val 1 1) (μ + 1 / 2) * cpowNorm p (b.val 0 0) (ν - 1 / 2) *
        (cpowNorm p (b.val 0 0) 1 * cpowNorm p (b.val 1 1) (-1) *
          ∫ x, f (weyl p * unipMat p x * g) ∂(padicHaar p))
      = (cpowNorm p (b.val 0 0) (ν - 1 / 2) * cpowNorm p (b.val 0 0) 1) *
        (cpowNorm p (b.val 1 1) (μ + 1 / 2) * cpowNorm p (b.val 1 1) (-1)) *
        ∫ x, f (weyl p * unipMat p x * g) ∂(padicHaar p) := by ring
    _ = _ := by rw [ha_comb, hd_comb]

private lemma jacquetWhittaker_right_mul (ψ : AddChar ℚ_[p] ℂ) (f : GL2 p → ℂ) (g h : GL2 p) :
    jacquetWhittaker p ψ (fun g' => f (g' * h)) g = jacquetWhittaker p ψ f (g * h) := by
  simp only [jacquetWhittaker, mul_assoc]

private lemma jacquetWhittaker_smul (ψ : AddChar ℚ_[p] ℂ) (c : ℂ) (f : GL2 p → ℂ) (g : GL2 p) :
    jacquetWhittaker p ψ (fun g' => c * f g') g = c * jacquetWhittaker p ψ f g := by
  simp only [jacquetWhittaker, mul_assoc, integral_const_mul]

private lemma jacquetWhittaker_unipMat_mul (ψ : AddChar ℚ_[p] ℂ) (f : GL2 p → ℂ)
    (x : ℚ_[p]) (g : GL2 p) :
    jacquetWhittaker p ψ f (unipMat p x * g) = ψ x * jacquetWhittaker p ψ f g := by
  simp only [jacquetWhittaker]
  rw [← integral_const_mul, ← integral_add_right_eq_self (μ := padicHaar p)
    (fun u => ψ x * (f (weyl p * unipMat p u * g) * ψ (-u))) x]
  congr 1
  ext t
  have hmat : weyl p * unipMat p t * (unipMat p x * g) = weyl p * unipMat p (t + x) * g := by
    rw [← mul_assoc (weyl p * unipMat p t), mul_assoc (weyl p), unipMat_mul]
  have hpsi : ψ x * ψ (-(t + x)) = ψ (-t) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [hmat, ← hpsi]; ring

private lemma jacquetWhittaker_scalarMat_mul {μ ν : ℂ} (ψ : AddChar ℚ_[p] ℂ) {f : GL2 p → ℂ}
    (hf : InPrincipalSeries p μ ν f) (d : ℚ_[p]ˣ) (g : GL2 p) :
    jacquetWhittaker p ψ f (scalarMat p d * g) =
      cpowNorm p (d : ℚ_[p]) (μ + ν) * jacquetWhittaker p ψ f g := by
  have hd : (d : ℚ_[p]) ≠ 0 := Units.ne_zero d
  have hrew : ∀ x : ℚ_[p], f (weyl p * unipMat p x * (scalarMat p d * g)) =
      cpowNorm p (d : ℚ_[p]) (μ + ν) * f (weyl p * unipMat p x * g) := by
    intro x
    rw [← mul_assoc (weyl p * unipMat p x), ← scalarMat_comm d, mul_assoc,
      hf.1 _ _ (scalarMat_isBorel d)]
    simp only [scalarMat_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← cpowNorm_add hd]
    congr 2; ring
  unfold jacquetWhittaker
  simp_rw [hrew, mul_assoc]
  exact integral_const_mul _ _

private lemma jacquetWhittaker_diagMat {μ ν : ℂ} (ψ : AddChar ℚ_[p] ℂ) {f : GL2 p → ℂ}
    (hf : InPrincipalSeries p μ ν f) (y : ℚ_[p]ˣ) :
    jacquetWhittaker p ψ f (diagMat p y) =
      cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) *
        ∫ u, f (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) := by
  have hy : (y : ℚ_[p]) ≠ 0 := Units.ne_zero y
  have hrew : ∀ x : ℚ_[p], f (weyl p * unipMat p x * diagMat p y) * ψ (-x) =
      cpowNorm p (y : ℚ_[p]) (ν - 1 / 2) *
        (f (weyl p * unipMat p (x * ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) * ψ (-x)) := by
    intro x
    rw [weyl_mul_unipMat_mul_diagMat, hf.1 _ _ (diag2Mat_isBorel _ _)]
    simp [diag2Mat_val, cpowNorm_one, mul_assoc]
  simp only [jacquetWhittaker, hrew, integral_const_mul]
  have hsub : ∫ x, f (weyl p * unipMat p (x * ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) * ψ (-x) ∂(padicHaar p) =
      ((‖(y : ℚ_[p])‖ : ℝ) : ℂ) *
        ∫ u, f (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) := by
    have hmul := integral_mul_left_padic (p := p) (y : ℚ_[p]) hy
      (fun x => f (weyl p * unipMat p (x * ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) * ψ (-x))
    have hsimp : (fun u : ℚ_[p] =>
        f (weyl p * unipMat p ((y : ℚ_[p]) * u * ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) *
          ψ (-((y : ℚ_[p]) * u))) =
        fun u => f (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) := by
      ext u
      have hyu : (y : ℚ_[p]) * u * ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = u := by
        rw [mul_right_comm, Units.val_inv_eq_inv_val, mul_inv_cancel₀ hy, one_mul]
      rw [hyu, neg_mul]
    rw [hsimp, Complex.real_smul] at hmul
    have hny : ((‖(y : ℚ_[p])‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
    have hinv : ((‖(y : ℚ_[p])‖ : ℝ) : ℂ) * ((‖(y : ℚ_[p])‖⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), Complex.ofReal_one]
    calc ∫ x, f (weyl p * unipMat p (x * ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) * ψ (-x) ∂(padicHaar p)
        = ((‖(y : ℚ_[p])‖ : ℝ) : ℂ) * (((‖(y : ℚ_[p])‖⁻¹ : ℝ) : ℂ) *
            ∫ x, f (weyl p * unipMat p (x * ((y⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))) *
              ψ (-x) ∂(padicHaar p)) := by rw [← mul_assoc, hinv, one_mul]
      _ = ((‖(y : ℚ_[p])‖ : ℝ) : ℂ) *
            ∫ u, f (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) := by rw [← hmul]
  rw [hsub, ← mul_assoc]
  congr 1
  have h1 : ((‖(y : ℚ_[p])‖ : ℝ) : ℂ) = cpowNorm p (y : ℚ_[p]) 1 := by
    simp [cpowNorm]
  rw [h1, ← cpowNorm_add hy]
  congr 1; ring

private lemma integrable_sphericalFlat_weyl {μ ν : ℂ} (hre : 0 < (μ - ν).re) :
    Integrable (fun x : ℚ_[p] => sphericalFlat p μ ν (weyl p * unipMat p x)) (padicHaar p) := by
  apply integrable_padic_of_spheres
  · intro k
    have hconst : Set.EqOn (fun x : ℚ_[p] => sphericalFlat p μ ν (weyl p * unipMat p x))
        (fun _ => ((max 1 ((p : ℝ) ^ k) : ℝ) : ℂ) ^ (-(μ - ν) - 1))
        (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) := by
      intro x hx
      rw [Metric.mem_sphere, dist_zero_right] at hx
      dsimp only
      rw [sphericalFlat_weyl_unipMat, hx]
    exact (integrableOn_const (by rw [padicHaar_sphere]; exact ENNReal.ofReal_ne_top)).congr_fun
      hconst.symm (isCompact_sphere _ _).isClosed.measurableSet
  · have hterm : ∀ k : ℤ,
        ∫ x in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k),
          ‖sphericalFlat p μ ν (weyl p * unipMat p x)‖ ∂(padicHaar p) =
        (max 1 ((p : ℝ) ^ k)) ^ (-(μ - ν).re - 1) * ((p : ℝ) ^ k * (1 - (p : ℝ)⁻¹)) := by
      intro k
      have hconst : Set.EqOn (fun x : ℚ_[p] => ‖sphericalFlat p μ ν (weyl p * unipMat p x)‖)
          (fun _ => (max 1 ((p : ℝ) ^ k)) ^ (-(μ - ν).re - 1))
          (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) := by
        intro x hx
        rw [Metric.mem_sphere, dist_zero_right] at hx
        dsimp only
        rw [sphericalFlat_weyl_unipMat, hx,
          Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
        simp
      rw [setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet hconst,
        setIntegral_const, Measure.real_def, padicHaar_sphere,
        ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) k))
          (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt (p_gt_one (p := p)))))),
        smul_eq_mul, mul_comm]
    simp_rw [hterm]
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · have heq : (fun n : ℕ =>
          (max 1 ((p : ℝ) ^ (n : ℤ))) ^ (-(μ - ν).re - 1) *
            ((p : ℝ) ^ (n : ℤ) * (1 - (p : ℝ)⁻¹))) =
          fun n : ℕ => (1 - (p : ℝ)⁻¹) * (((p : ℝ) ^ (-(μ - ν).re)) ^ n) := by
        ext n
        have h1 : max (1 : ℝ) ((p : ℝ) ^ (n : ℤ)) = (p : ℝ) ^ (n : ℝ) := by
          rw [max_eq_right (one_le_zpow₀ (le_of_lt (p_gt_one (p := p))) (Int.natCast_nonneg n)),
            Real.rpow_natCast, zpow_natCast]
        rw [h1, ← Real.rpow_mul (le_of_lt (p_pos (p := p))), zpow_natCast, ← Real.rpow_natCast,
          ← mul_assoc, mul_comm _ (1 - (p : ℝ)⁻¹)]
        congr 1
        rw [← Real.rpow_add (p_pos (p := p)), ← Real.rpow_natCast,
          ← Real.rpow_mul (le_of_lt (p_pos (p := p)))]
        congr 1; ring
      rw [heq]
      refine Summable.mul_left _ (summable_geometric_of_lt_one
        (Real.rpow_nonneg (le_of_lt (p_pos (p := p))) _)
        (Real.rpow_lt_one_of_one_lt_of_neg (p_gt_one (p := p)) (neg_lt_zero.mpr hre)))
    · have heq : (fun n : ℕ =>
          (max 1 ((p : ℝ) ^ (-(n : ℤ)))) ^ (-(μ - ν).re - 1) *
            ((p : ℝ) ^ (-(n : ℤ)) * (1 - (p : ℝ)⁻¹))) =
          fun n : ℕ => (1 - (p : ℝ)⁻¹) * (((p : ℝ)⁻¹) ^ n) := by
        ext n
        have h1 : max (1 : ℝ) ((p : ℝ) ^ (-(n : ℤ))) = 1 :=
          max_eq_left (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega))
        rw [h1, Real.one_rpow, one_mul, zpow_neg, zpow_natCast, ← inv_pow, mul_comm]
      rw [heq]
      refine Summable.mul_left _ (summable_geometric_of_lt_one
        (inv_nonneg.mpr (le_of_lt (p_pos (p := p))))
        (inv_lt_one_of_one_lt₀ (p_gt_one (p := p))))

private lemma integrable_sphericalFlat_translate {μ ν : ℂ} (hre : 0 < (μ - ν).re) (g : GL2 p) :
    Integrable (fun x : ℚ_[p] => sphericalFlat p μ ν (weyl p * unipMat p x * g)) (padicHaar p) := by
  rcases iwasawa_decomp g with ⟨x₀, d, y, k, hk, rfl⟩
  let b : GL2 p := unipMat p x₀ * scalarMat p d * diagMat p y
  have hb : IsBorel p b := by
    change (((unipMat p x₀).val * (scalarMat p d).val) * (diagMat p y).val) 1 0 = 0
    rw [unipMat_val, scalarMat_val, diagMat_val]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rcases borel_diag_ne_zero hb with ⟨ha, hd⟩
  have hfun : (fun x : ℚ_[p] => sphericalFlat p μ ν (weyl p * unipMat p x * (b * k))) =
      fun x => (cpowNorm p (b.val 1 1) (μ + 1 / 2) * cpowNorm p (b.val 0 0) (ν - 1 / 2)) *
        sphericalFlat p μ ν
          (weyl p * unipMat p ((b.val 0 1 + x * b.val 1 1) * (b.val 0 0)⁻¹)) := by
    ext x
    rw [← mul_assoc (weyl p * unipMat p x) b k, sphericalFlat_isSpherical μ ν _ k hk,
      weyl_mul_unipMat_mul_borel x hb, sphericalFlat_borel _ _ _ _ (diag2Mat_isBorel _ _)]
    simp [diag2Mat_val]
  rw [hfun]
  refine Integrable.const_mul ?_ _
  let c : ℚ_[p] := b.val 1 1 * (b.val 0 0)⁻¹
  have hc : c ≠ 0 := mul_ne_zero hd (inv_ne_zero ha)
  have hlin : (fun x : ℚ_[p] => sphericalFlat p μ ν
      (weyl p * unipMat p ((b.val 0 1 + x * b.val 1 1) * (b.val 0 0)⁻¹))) =
      fun x => (fun u => sphericalFlat p μ ν
        (weyl p * unipMat p (b.val 0 1 * (b.val 0 0)⁻¹ + u))) (c * x) := by
    ext x; congr 3; dsimp [c]; ring
  rw [hlin]
  have hshift : Integrable (fun u => sphericalFlat p μ ν
      (weyl p * unipMat p (b.val 0 1 * (b.val 0 0)⁻¹ + u))) (padicHaar p) :=
    (integrable_sphericalFlat_weyl hre).comp_add_left (b.val 0 1 * (b.val 0 0)⁻¹)
  let e : ℚ_[p] ≃ₜ ℚ_[p] := Homeomorph.mulLeft₀ c hc
  have hmap : Measure.map e (padicHaar p) = ENNReal.ofReal ‖c‖⁻¹ • padicHaar p := by
    ext s _
    rw [e.measurableEmbedding.map_apply, Measure.smul_apply, smul_eq_mul]
    exact padicHaar_preimage_mul c hc s
  have hint_map : Integrable (fun u => sphericalFlat p μ ν
      (weyl p * unipMat p (b.val 0 1 * (b.val 0 0)⁻¹ + u))) (Measure.map e (padicHaar p)) := by
    rw [hmap]
    exact hshift.smul_measure ENNReal.ofReal_ne_top
  exact (e.measurableEmbedding.integrable_map_iff).mp hint_map

private lemma stdIntertwine_sphericalFlat_one {μ ν : ℂ} (hre : 0 < (μ - ν).re) :
    stdIntertwine p (sphericalFlat p μ ν) 1 =
      (1 - (p : ℂ) ^ (-(μ - ν) - 1)) / (1 - (p : ℂ) ^ (-(μ - ν))) := by
  simp only [stdIntertwine, mul_one]
  rw [integral_padic_eq_tsum_sphere (integrable_sphericalFlat_weyl hre)]
  have hterm : ∀ k : ℤ,
      ∫ x in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k),
        sphericalFlat p μ ν (weyl p * unipMat p x) ∂(padicHaar p) =
      ((max 1 ((p : ℝ) ^ k) : ℝ) : ℂ) ^ (-(μ - ν) - 1) *
        (((p : ℝ) ^ k * (1 - (p : ℝ)⁻¹) : ℝ) : ℂ) := by
    intro k
    have hconst : Set.EqOn (fun x : ℚ_[p] => sphericalFlat p μ ν (weyl p * unipMat p x))
        (fun _ => ((max 1 ((p : ℝ) ^ k) : ℝ) : ℂ) ^ (-(μ - ν) - 1))
        (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) := by
      intro x hx
      rw [Metric.mem_sphere, dist_zero_right] at hx
      dsimp only
      rw [sphericalFlat_weyl_unipMat, hx]
    rw [setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet hconst,
      setIntegral_const, Measure.real_def, padicHaar_sphere,
      ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) k))
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt (p_gt_one (p := p)))))),
      Complex.real_smul, mul_comm]
  simp_rw [hterm]
  have hpos_eq : (fun n : ℕ =>
      ((max 1 ((p : ℝ) ^ (n : ℤ)) : ℝ) : ℂ) ^ (-(μ - ν) - 1) *
        (((p : ℝ) ^ (n : ℤ) * (1 - (p : ℝ)⁻¹) : ℝ) : ℂ)) =
      fun n : ℕ => (1 - (p : ℂ) ^ (-1 : ℂ)) * ((p : ℂ) ^ (-(μ - ν))) ^ n := by
    ext n
    rw [max_eq_right (one_le_zpow₀ (le_of_lt (p_gt_one (p := p))) (Int.natCast_nonneg n)),
      cpow_p_zpow_cpow, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_zpow, Complex.ofReal_natCast,
      ← Complex.cpow_neg_one, ← Complex.cpow_nat_mul, ← Complex.cpow_intCast,
      ← mul_assoc, ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
    have hexp : (n : ℂ) * (-(μ - ν) - 1) + (n : ℂ) = (n : ℂ) * -(μ - ν) := by ring
    rw [show ((n : ℤ) : ℂ) = (n : ℂ) from Int.cast_natCast n, hexp, mul_comm]
  have hneg_eq : (fun n : ℕ =>
      ((max 1 ((p : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) : ℝ) : ℂ) ^ (-(μ - ν) - 1) *
        (((p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * (1 - (p : ℝ)⁻¹) : ℝ) : ℂ)) =
      fun n : ℕ => ((p : ℂ)⁻¹ * (1 - (p : ℂ)⁻¹)) * ((p : ℂ)⁻¹) ^ n := by
    ext n
    rw [max_eq_left (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega)),
      Complex.ofReal_one, Complex.one_cpow, one_mul, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_zpow, Complex.ofReal_natCast,
      zpow_neg, zpow_natCast, pow_succ', mul_inv, ← inv_pow]
    ring
  have hlt_inv : ‖((p : ℂ)⁻¹)‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (p_gt_one (p := p))
  have hpos_sum : Summable (fun n : ℕ =>
      ((max 1 ((p : ℝ) ^ (n : ℤ)) : ℝ) : ℂ) ^ (-(μ - ν) - 1) *
        (((p : ℝ) ^ (n : ℤ) * (1 - (p : ℝ)⁻¹) : ℝ) : ℂ)) := by
    rw [hpos_eq]
    exact (summable_geometric_of_norm_lt_one (norm_p_cpow_neg_lt_one hre)).mul_left _
  have hneg_sum : Summable (fun n : ℕ =>
      ((max 1 ((p : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) : ℝ) : ℂ) ^ (-(μ - ν) - 1) *
        (((p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * (1 - (p : ℝ)⁻¹) : ℝ) : ℂ)) := by
    rw [hneg_eq]
    exact (summable_geometric_of_norm_lt_one hlt_inv).mul_left _
  rw [tsum_int_split (fun k : ℤ => ((max 1 ((p : ℝ) ^ k) : ℝ) : ℂ) ^ (-(μ - ν) - 1) *
      (((p : ℝ) ^ k * (1 - (p : ℝ)⁻¹) : ℝ) : ℂ)) hpos_sum hneg_sum,
    hpos_eq, hneg_eq, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_norm_lt_one (norm_p_cpow_neg_lt_one hre),
    tsum_geometric_of_norm_lt_one hlt_inv]
  have hne_inv : (1 - (p : ℂ)⁻¹) ≠ 0 := by
    simpa [Complex.cpow_neg_one] using one_sub_p_inv_ne_zero (p := p)
  rw [mul_assoc ((p : ℂ)⁻¹), mul_inv_cancel₀ hne_inv, mul_one, ← Complex.cpow_neg_one (p : ℂ),
    ← div_eq_mul_inv]
  have hne := one_sub_p_cpow_neg_ne_zero (p := p) hre
  have hmul : (p : ℂ) ^ (-1 : ℂ) * (p : ℂ) ^ (-(μ - ν)) = (p : ℂ) ^ (-(μ - ν) - 1) := by
    rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
    congr 1; ring
  field_simp [hne]
  linear_combination -hmul

private def F_sph (p : ℕ) [Fact p.Prime] (μ ν : ℂ) (g : GL2 p) : ℂ :=
  ((1 - (p : ℂ) ^ (-(μ - ν) - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * sphericalFlat p ν μ g

private lemma isNormIntertwineCont_sphericalFlat :
    IsNormIntertwineCont p (sphericalFlat p) (F_sph p) := by
  refine ⟨fun μ ν => inPrincipalSeries_smul (sphericalFlat_flatSection.1 ν μ) _, fun g => ?_, ?_⟩
  · have hfst : Differentiable ℂ (fun z : ℂ × ℂ => z.1) := differentiable_fst
    have hsnd : Differentiable ℂ (fun z : ℂ × ℂ => z.2) := differentiable_snd
    have h1 : Differentiable ℂ (fun z : ℂ × ℂ =>
        (1 - (p : ℂ) ^ (-(z.1 - z.2) - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) := by
      simp_rw [div_eq_mul_inv]
      exact ((differentiable_const 1).sub (differentiable_p_cpow
        ((hfst.sub hsnd).neg.sub (differentiable_const 1)))).mul (differentiable_const _)
    have h2 : Differentiable ℂ (fun z : ℂ × ℂ => sphericalFlat p z.2 z.1 g) :=
      (sphericalFlat_differentiable g).comp (hsnd.prodMk hfst)
    exact h1.mul h2
  · intro μ ν g hre
    rcases iwasawa_decomp g with ⟨x, d, y, k, hk, rfl⟩
    let b : GL2 p := unipMat p x * scalarMat p d * diagMat p y
    have hb : IsBorel p b := by
      change (((unipMat p x).val * (scalarMat p d).val) * (diagMat p y).val) 1 0 = 0
      rw [unipMat_val, scalarMat_val, diagMat_val]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hrhs : stdIntertwine p (sphericalFlat p μ ν) (b * k) =
        cpowNorm p (b.val 0 0) (ν + 1 / 2) * cpowNorm p (b.val 1 1) (μ - 1 / 2) *
          stdIntertwine p (sphericalFlat p μ ν) 1 := by
      have h1 : stdIntertwine p (sphericalFlat p μ ν) (b * k) =
          stdIntertwine p (sphericalFlat p μ ν) b := by
        simp only [stdIntertwine, ← mul_assoc, sphericalFlat_isSpherical μ ν _ k hk]
      have h2 := stdIntertwine_borel_mul (sphericalFlat_flatSection.1 μ ν) hb 1
      rw [mul_one] at h2
      exact h1.trans h2
    have hlhs : sphericalFlat p ν μ (b * k) =
        cpowNorm p (b.val 0 0) (ν + 1 / 2) * cpowNorm p (b.val 1 1) (μ - 1 / 2) := by
      have h2 := sphericalFlat_borel ν μ b 1 hb
      rw [mul_one, sphericalFlat_one, mul_one] at h2
      exact (sphericalFlat_isSpherical ν μ b k hk).trans h2
    rw [F_sph, hlhs, hrhs, stdIntertwine_sphericalFlat_one hre, normFactor]
    have hne1 := one_sub_p_cpow_neg_ne_zero (p := p) hre
    have hne2 := one_sub_p_inv_ne_zero (p := p)
    field_simp [hne1, hne2]

private def F_0 (p : ℕ) [Fact p.Prime] (μ ν : ℂ) (g : GL2 p) : ℂ :=
  normFactor p (μ - ν) * sphericalFlat p ν μ g + (1 - normFactor p (μ - ν)) * f0 p ν μ g

private lemma continuous_inPrincipalSeries_weyl_translate {μ ν : ℂ} {f : GL2 p → ℂ}
    (hf : InPrincipalSeries p μ ν f) (g : GL2 p) :
    Continuous (fun x : ℚ_[p] => f (weyl p * unipMat p x * g)) := by
  rcases (inPrincipalSeries_right_mul hf g).2 with ⟨m, hm⟩
  dsimp only at hm
  rw [continuous_iff_continuousAt]
  intro x
  have hev : (fun u => f (weyl p * unipMat p u * g)) =ᶠ[𝓝 x]
      fun _ => f (weyl p * unipMat p x * g) := by
    filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (p_pos (p := p)) (-(m : ℤ)))] with u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hstep : weyl p * unipMat p u = (weyl p * unipMat p x) * unipMat p (u - x) := by
      rw [mul_assoc, unipMat_mul, add_sub_cancel]
    rw [hstep, hm (weyl p * unipMat p x) (unipMat p (u - x)) (isInCongSub_unipMat hu)]
  exact continuousAt_const.congr hev.symm

private lemma integrable_f0_translate {μ ν : ℂ} (hre : 0 < (μ - ν).re) (g : GL2 p) :
    Integrable (fun x : ℚ_[p] => f0 p μ ν (weyl p * unipMat p x * g)) (padicHaar p) := by
  have hdom : ∀ x : ℚ_[p], ‖f0 p μ ν (weyl p * unipMat p x * g)‖ ≤
      ‖sphericalFlat p μ ν (weyl p * unipMat p x * g)‖ := by
    intro x
    let g' := weyl p * unipMat p x * g
    dsimp only [f0, sphericalFlat]
    split_ifs with h
    · have hmax : max ‖g'.val 1 0‖ ‖g'.val 1 1‖ = ‖g'.val 1 0‖ := max_eq_left h.1
      rw [hmax]; rfl
    · rw [norm_zero]; exact norm_nonneg _
  exact (integrable_sphericalFlat_translate hre g).mono
    (continuous_inPrincipalSeries_weyl_translate (f0_flatSection.1 μ ν) g).aestronglyMeasurable
    (Filter.Eventually.of_forall hdom)

private lemma integrable_bigCellCoset_translate {μ ν : ℂ} (hre : 0 < (μ - ν).re)
    (a : ℚ_[p]) (m : ℤ) (g : GL2 p) :
    Integrable (fun x : ℚ_[p] => bigCellCoset p a m μ ν (weyl p * unipMat p x * g))
      (padicHaar p) := by
  have hfun : (fun x : ℚ_[p] => bigCellCoset p a m μ ν (weyl p * unipMat p x * g)) =
      fun x => ((p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2))) *
        f0 p μ ν (weyl p * unipMat p x * (g * unipMat p (-a) * diagMat p (pUnit p m))) := by
    ext x; simp [bigCellCoset, mul_assoc]
  rw [hfun]
  exact (integrable_f0_translate hre _).const_mul _

private lemma stdIntertwine_f0_one (μ ν : ℂ) :
    stdIntertwine p (f0 p μ ν) 1 = 1 := by
  simp only [stdIntertwine, mul_one, f0_weyl_unipMat]
  have hind : (fun x : ℚ_[p] => if ‖x‖ ≤ 1 then (1 : ℂ) else 0) =
      (Metric.closedBall (0 : ℚ_[p]) 1).indicator (fun _ => (1 : ℂ)) := by
    ext x; simp [Set.indicator_apply, Metric.mem_closedBall, dist_zero_right]
  rw [hind, integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def,
    padicHaar_closedBall_zero_one, ENNReal.toReal_one, one_smul]

private lemma f0_weyl_mul_weyl {x : ℚ_[p]} (hx : x ≠ 0) (v : ℚ_[p]) (μ ν : ℂ) :
    f0 p μ ν (weyl p * unipMat p x * (weyl p * unipMat p v)) =
      if ‖v - x⁻¹‖ ≤ 1 then cpowNorm p x (-(μ - ν) - 1) else 0 := by
  rw [weyl_mul_unipMat_mul_weyl_mul_unipMat hx v, f0_borel _ _ _ _ (borelMat_isBorel _ _ _),
    f0_weyl_unipMat]
  simp only [borelMat_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Units.val_inv_eq_inv_val, Units.val_mk0, cpowNorm_inv]
  rw [← cpowNorm_add hx]
  have hexp : -(μ + 1 / 2) + (ν - 1 / 2) = -(μ - ν) - 1 := by ring
  rw [hexp]
  split_ifs <;> simp

private lemma stdIntertwine_f0_weyl_unipMat_le_one {μ ν : ℂ} (hre : 0 < (μ - ν).re)
    {v : ℚ_[p]} (hv : ‖v‖ ≤ 1) :
    normFactor p (μ - ν) * stdIntertwine p (f0 p μ ν) (weyl p * unipMat p v) =
      F_0 p μ ν (weyl p * unipMat p v) := by
  have hint : stdIntertwine p (f0 p μ ν) (weyl p * unipMat p v) =
      (1 - (p : ℂ) ^ (-1 : ℂ)) / (1 - (p : ℂ) ^ (-(μ - ν))) := by
    unfold stdIntertwine
    rw [integral_padic_eq_tsum_sphere (integrable_f0_translate hre _)]
    have hterm : ∀ k : ℤ,
        ∫ x in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k),
          f0 p μ ν (weyl p * unipMat p x * (weyl p * unipMat p v)) ∂(padicHaar p) =
        if 0 ≤ k then (1 - (p : ℂ) ^ (-1 : ℂ)) * (p : ℂ) ^ ((k : ℂ) * (-(μ - ν))) else 0 := by
      intro k
      have hconst : Set.EqOn
          (fun x : ℚ_[p] => f0 p μ ν (weyl p * unipMat p x * (weyl p * unipMat p v)))
          (fun _ => if 0 ≤ k then (p : ℂ) ^ ((k : ℂ) * (-(μ - ν) - 1)) else 0)
          (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) := by
        intro x hx
        rw [Metric.mem_sphere, dist_zero_right] at hx
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hx
          exact ne_of_lt (zpow_pos (p_pos (p := p)) k) hx
        dsimp only
        rw [f0_weyl_mul_weyl hx0 v]
        have hiff : ‖v - x⁻¹‖ ≤ 1 ↔ 0 ≤ k := by
          constructor
          · intro hle
            have hxinv : ‖x⁻¹‖ ≤ 1 := by
              have : x⁻¹ = v - (v - x⁻¹) := by ring
              rw [this, sub_eq_add_neg]
              exact le_trans (padic_norm_add_le_max _ _) (max_le hv (by rw [norm_neg]; exact hle))
            rw [norm_inv, hx, ← zpow_neg] at hxinv
            have hle0 : -k ≤ 0 := (zpow_le_one_iff_right₀ (p_gt_one (p := p))).mp hxinv
            omega
          · intro hk
            have hxinv : ‖x⁻¹‖ ≤ 1 := by
              rw [norm_inv, hx, ← zpow_neg]
              exact zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega)
            rw [sub_eq_add_neg]
            exact le_trans (padic_norm_add_le_max _ _) (max_le hv (by rw [norm_neg]; exact hxinv))
        simp only [hiff]
        split_ifs
        · simp only [cpowNorm, hx, cpow_p_zpow_cpow]
        · rfl
      rw [setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet hconst,
        setIntegral_const, Measure.real_def, padicHaar_sphere,
        ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) k))
          (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt (p_gt_one (p := p)))))),
        Complex.real_smul]
      split_ifs with hk
      · rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
          Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_neg_one,
          ← Complex.cpow_intCast, mul_comm ((p : ℂ) ^ (k : ℂ)), mul_assoc,
          mul_comm ((p : ℂ) ^ (k : ℂ)), ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
        have hexp : (k : ℂ) * (-(μ - ν) - 1) + (k : ℂ) = (k : ℂ) * -(μ - ν) := by ring
        rw [hexp]
      · simp
    simp_rw [hterm]
    let fk : ℤ → ℂ := fun k =>
      if 0 ≤ k then (1 - (p : ℂ) ^ (-1 : ℂ)) * (p : ℂ) ^ ((k : ℂ) * (-(μ - ν))) else 0
    have hpos_eq : (fun n : ℕ => fk (n : ℤ)) =
        fun n : ℕ => (1 - (p : ℂ) ^ (-1 : ℂ)) * ((p : ℂ) ^ (-(μ - ν))) ^ n := by
      ext n; simp [fk, ← Complex.cpow_nat_mul]
    have hneg_zero : (fun n : ℕ => fk (-((n + 1 : ℕ) : ℤ))) = fun _ => 0 := by
      ext n; dsimp only [fk]; rw [if_neg (by omega)]
    have hpos_sum : Summable (fun n : ℕ => fk (n : ℤ)) := by
      rw [hpos_eq]
      exact (summable_geometric_of_norm_lt_one (norm_p_cpow_neg_lt_one hre)).mul_left _
    change ∑' k : ℤ, fk k = _
    rw [tsum_int_split fk hpos_sum (by rw [hneg_zero]; exact summable_zero),
      hneg_zero, tsum_zero, add_zero, hpos_eq, tsum_mul_left,
      tsum_geometric_of_norm_lt_one (norm_p_cpow_neg_lt_one hre), div_eq_mul_inv]
  rw [hint, F_0, sphericalFlat_weyl_unipMat, f0_weyl_unipMat, if_pos hv, max_eq_left hv,
    Complex.ofReal_one, Complex.one_cpow, mul_one, mul_one, normFactor]
  have hne1 := one_sub_p_cpow_neg_ne_zero (p := p) hre
  have hne2 := one_sub_p_inv_ne_zero (p := p)
  field_simp [hne1, hne2]
  ring

private lemma stdIntertwine_f0_weyl_unipMat_gt_one {μ ν : ℂ}
    {v : ℚ_[p]} (hv : 1 < ‖v‖) :
    normFactor p (μ - ν) * stdIntertwine p (f0 p μ ν) (weyl p * unipMat p v) =
      F_0 p μ ν (weyl p * unipMat p v) := by
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv; exact not_lt_of_ge zero_le_one hv
  let r : ℤ := -v.valuation
  have hv_norm : ‖v‖ = (p : ℝ) ^ r := Padic.norm_eq_zpow_neg_valuation hv0
  have hr1 : 1 ≤ r := by
    rw [hv_norm, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))] at hv
    omega
  have hball_eq : ∀ x : ℚ_[p],
      f0 p μ ν (weyl p * unipMat p x * (weyl p * unipMat p v)) =
        (Metric.closedBall v⁻¹ ((p : ℝ) ^ (-2 * r))).indicator
          (fun _ => (p : ℂ) ^ (-(r : ℂ) * (-(μ - ν) - 1))) x := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hb : IsBorel p (weyl p * unipMat p 0 * (weyl p * unipMat p v)) := by
        change ((weyl p * unipMat p 0).val * (weyl p * unipMat p v).val) 1 0 = 0
        rw [weyl_mul_unipMat_val, weyl_mul_unipMat_val]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [f0_of_isBorel _ _ hb]
      symm
      apply Set.indicator_of_notMem
      rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg, norm_inv, hv_norm, ← zpow_neg]
      push Not
      exact (zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)
    · rw [f0_weyl_mul_weyl hx0 v, Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm]
      have hiff : ‖v - x⁻¹‖ ≤ 1 ↔ ‖x - v⁻¹‖ ≤ (p : ℝ) ^ (-2 * r) := by
        constructor
        · intro hle
          have hlt : ‖v - x⁻¹‖ < ‖v‖ := lt_of_le_of_lt hle hv
          have hxinv : ‖x⁻¹‖ = (p : ℝ) ^ r := by
            have : x⁻¹ = v - (v - x⁻¹) := by ring
            rw [this, padic_norm_sub_eq_left hlt, hv_norm]
          have hxnorm : ‖x‖ = (p : ℝ) ^ (-r) := by
            rw [norm_inv] at hxinv
            rw [← inv_inv ‖x‖, hxinv, ← zpow_neg]
          have hmul : x - v⁻¹ = x * v⁻¹ * (v - x⁻¹) := by field_simp [hx0, hv0]
          rw [hmul, norm_mul, norm_mul, norm_inv, hxnorm, hv_norm, ← zpow_neg,
            ← zpow_add₀ (p_ne_zero_real (p := p))]
          have hexp : -r + -r = -2 * r := by ring
          rw [hexp]
          exact mul_le_of_le_one_right (le_of_lt (zpow_pos (p_pos (p := p)) _)) hle
        · intro hle
          have hlt : ‖x - v⁻¹‖ < ‖v⁻¹‖ := by
            rw [norm_inv, hv_norm, ← zpow_neg]
            exact lt_of_le_of_lt hle
              ((zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega))
          have hxnorm : ‖x‖ = (p : ℝ) ^ (-r) := by
            have : x = v⁻¹ + (x - v⁻¹) := by ring
            rw [this, padic_norm_add_eq_left hlt, norm_inv, hv_norm, ← zpow_neg]
          have hmul : v - x⁻¹ = v * x⁻¹ * (x - v⁻¹) := by field_simp [hx0, hv0]
          rw [hmul, norm_mul, norm_mul, norm_inv, hv_norm, hxnorm, ← zpow_neg, neg_neg,
            ← zpow_add₀ (p_ne_zero_real (p := p))]
          calc (p : ℝ) ^ (r + r) * ‖x - v⁻¹‖
              ≤ (p : ℝ) ^ (r + r) * (p : ℝ) ^ (-2 * r) :=
                mul_le_mul_of_nonneg_left hle (le_of_lt (zpow_pos (p_pos (p := p)) _))
            _ = 1 := by
                rw [← zpow_add₀ (p_ne_zero_real (p := p)), show r + r + -2 * r = 0 by ring,
                  zpow_zero]
      simp only [hiff]
      split_ifs with hmem
      · have hlt : ‖x - v⁻¹‖ < ‖v⁻¹‖ := by
          rw [norm_inv, hv_norm, ← zpow_neg]
          exact lt_of_le_of_lt hmem
            ((zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega))
        have hxnorm : ‖x‖ = (p : ℝ) ^ (-r) := by
          have : x = v⁻¹ + (x - v⁻¹) := by ring
          rw [this, padic_norm_add_eq_left hlt, norm_inv, hv_norm, ← zpow_neg]
        simp only [cpowNorm, hxnorm, cpow_p_zpow_cpow, Int.cast_neg]
      · rfl
  have hint : stdIntertwine p (f0 p μ ν) (weyl p * unipMat p v) =
      sphericalFlat p ν μ (weyl p * unipMat p v) := by
    unfold stdIntertwine
    simp_rw [hball_eq]
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def,
      padicHaar_closedBall_center, ENNReal.toReal_ofReal (le_of_lt (zpow_pos (p_pos (p := p)) _)),
      Complex.real_smul, Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_intCast,
      ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)), sphericalFlat_weyl_unipMat,
      max_eq_right hv.le, hv_norm, cpow_p_zpow_cpow]
    congr 1; push_cast; ring
  rw [hint, F_0, f0_weyl_unipMat, if_neg (not_le_of_gt hv), mul_zero, add_zero]

private lemma stdIntertwine_f0_weyl_unipMat {μ ν : ℂ} (hre : 0 < (μ - ν).re) (v : ℚ_[p]) :
    normFactor p (μ - ν) * stdIntertwine p (f0 p μ ν) (weyl p * unipMat p v) =
      F_0 p μ ν (weyl p * unipMat p v) := by
  by_cases hv : ‖v‖ ≤ 1
  · exact stdIntertwine_f0_weyl_unipMat_le_one hre hv
  · exact stdIntertwine_f0_weyl_unipMat_gt_one (lt_of_not_ge hv)

private lemma isNormIntertwineCont_f0 : IsNormIntertwineCont p (f0 p) (F_0 p) := by
  refine ⟨fun μ ν => inPrincipalSeries_add
      (inPrincipalSeries_smul (sphericalFlat_flatSection.1 ν μ) _)
      (inPrincipalSeries_smul (f0_flatSection.1 ν μ) _), fun g => ?_, ?_⟩
  · have hnf : Differentiable ℂ (fun z : ℂ × ℂ => normFactor p (z.1 - z.2)) :=
      normFactor_differentiable.comp (differentiable_fst.sub differentiable_snd)
    have hsph : Differentiable ℂ (fun z : ℂ × ℂ => sphericalFlat p z.2 z.1 g) :=
      (sphericalFlat_differentiable g).comp (differentiable_snd.prodMk differentiable_fst)
    have hf0d : Differentiable ℂ (fun z : ℂ × ℂ => f0 p z.2 z.1 g) :=
      (f0_differentiable g).comp (differentiable_snd.prodMk differentiable_fst)
    exact (hnf.mul hsph).add (((differentiable_const 1).sub hnf).mul hf0d)
  · intro μ ν g hre
    rcases bruhat_decomp g with hb | ⟨b, v, hb, rfl⟩
    · have h1 : stdIntertwine p (f0 p μ ν) g =
          cpowNorm p (g.val 0 0) (ν + 1 / 2) * cpowNorm p (g.val 1 1) (μ - 1 / 2) := by
        have h := stdIntertwine_borel_mul (f0_flatSection.1 μ ν) hb 1
        rw [mul_one, stdIntertwine_f0_one, mul_one] at h
        exact h
      have h2 : F_0 p μ ν g =
          normFactor p (μ - ν) *
            (cpowNorm p (g.val 0 0) (ν + 1 / 2) * cpowNorm p (g.val 1 1) (μ - 1 / 2)) := by
        have hs := sphericalFlat_borel ν μ g 1 hb
        rw [mul_one, sphericalFlat_one, mul_one] at hs
        rw [F_0, f0_of_isBorel ν μ hb, mul_zero, add_zero, hs]
      rw [h1, h2]
    · rw [stdIntertwine_borel_mul (f0_flatSection.1 μ ν) hb (weyl p * unipMat p v),
        F_0, sphericalFlat_borel ν μ b _ hb, f0_borel ν μ b _ hb]
      have hweyl := stdIntertwine_f0_weyl_unipMat hre v
      dsimp only [F_0] at hweyl
      linear_combination
        -(cpowNorm p (b.val 0 0) (ν + 1 / 2) * cpowNorm p (b.val 1 1) (μ - 1 / 2)) * hweyl

private def F_bigCellCoset (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) (m : ℤ)
    (μ ν : ℂ) (g : GL2 p) : ℂ :=
  ((p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2))) *
    F_0 p μ ν (g * unipMat p (-a) * diagMat p (pUnit p m))

private lemma isNormIntertwineCont_bigCellCoset (a : ℚ_[p]) (m : ℤ) :
    IsNormIntertwineCont p (bigCellCoset p a m) (F_bigCellCoset p a m) := by
  refine ⟨fun μ ν => ?_, fun g => ?_, fun μ ν g hre => ?_⟩
  · have h1 := inPrincipalSeries_right_mul (isNormIntertwineCont_f0.1 μ ν)
      (unipMat p (-a) * diagMat p (pUnit p m))
    have h2 := inPrincipalSeries_smul h1 ((p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2)))
    convert h2 using 1
    ext g; simp [F_bigCellCoset, mul_assoc]
  · have h1 : Differentiable ℂ (fun z : ℂ × ℂ => (p : ℂ) ^ ((m : ℂ) * (z.2 - 1 / 2))) :=
      differentiable_p_cpow ((differentiable_const _).mul
        (differentiable_snd.sub (differentiable_const _)))
    exact h1.mul (isNormIntertwineCont_f0.2.1 _)
  · simp only [F_bigCellCoset]
    rw [isNormIntertwineCont_f0.2.2 μ ν _ hre]
    have hst : stdIntertwine p (bigCellCoset p a m μ ν) g =
        ((p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2))) *
          stdIntertwine p (f0 p μ ν) (g * unipMat p (-a) * diagMat p (pUnit p m)) := by
      simp only [stdIntertwine, bigCellCoset, integral_const_mul, mul_assoc]
    rw [hst]; ring

private lemma intertwine_comp_algebra_zero (s : ℂ) :
    normFactor p s * ((1 - (p : ℂ) ^ (s - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) +
      (1 - normFactor p s) * normFactor p (-s) = 0 := by
  have hne := one_sub_p_inv_ne_zero (p := p)
  have h1 : (p : ℂ) ^ (-s) * (p : ℂ) ^ (s - 1) = (p : ℂ) ^ (-1 : ℂ) := by
    rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]; congr 1; ring
  have h2 : (p : ℂ) ^ (-s) * (p : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)), neg_add_cancel, Complex.cpow_zero]
  have h3 : (p : ℂ) ^ (-1 : ℂ) * (p : ℂ) ^ s = (p : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]; congr 1; ring
  unfold normFactor
  rw [neg_neg]
  field_simp [hne]
  linear_combination h1 - h2 + h3

private lemma intertwine_comp_algebra_prod (s : ℂ) :
    (1 - normFactor p s) * (1 - normFactor p (-s)) = intertwineProdScalar p s := by
  have hne := one_sub_p_inv_ne_zero (p := p)
  have h1 : (p : ℂ) ^ (-s) * (p : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)), neg_add_cancel, Complex.cpow_zero]
  have h2 : (p : ℂ) ^ (-1 : ℂ) * (p : ℂ) ^ s = (p : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]; congr 1; ring
  have h3 : (p : ℂ) ^ (-1 : ℂ) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (-s - 1) := by
    rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]; congr 1; ring
  have h4 : (p : ℂ) ^ (s - 1) * (p : ℂ) ^ (-s - 1) = ((p : ℂ) ^ (-1 : ℂ)) ^ 2 := by
    rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)), sq,
      ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
    congr 1; ring
  unfold normFactor intertwineProdScalar
  rw [neg_neg]
  field_simp [hne]
  linear_combination h1 - h2 - h3 - h4

private lemma stdIntertwine_F_sph_swap {μ ν : ℂ} (hre : 0 < (ν - μ).re) (g : GL2 p) :
    normFactor p (ν - μ) * stdIntertwine p (F_sph p μ ν) g =
      intertwineProdScalar p (μ - ν) * sphericalFlat p μ ν g := by
  have hst : stdIntertwine p (F_sph p μ ν) g =
      ((1 - (p : ℂ) ^ (-(μ - ν) - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) *
        stdIntertwine p (sphericalFlat p ν μ) g := by
    unfold F_sph
    exact stdIntertwine_smul _ _ _
  rw [hst, mul_left_comm, ← isNormIntertwineCont_sphericalFlat.2.2 ν μ g hre, F_sph,
    intertwineProdScalar]
  have hneg : -(ν - μ) - 1 = μ - ν - 1 := by ring
  rw [hneg]
  have hne := one_sub_p_inv_ne_zero (p := p)
  field_simp [hne]

private lemma stdIntertwine_F_0_swap {μ ν : ℂ} (hre : 0 < (ν - μ).re) (g : GL2 p) :
    normFactor p (ν - μ) * stdIntertwine p (F_0 p μ ν) g =
      intertwineProdScalar p (μ - ν) * f0 p μ ν g := by
  have hsum : stdIntertwine p (F_0 p μ ν) g =
      normFactor p (μ - ν) * stdIntertwine p (sphericalFlat p ν μ) g +
        (1 - normFactor p (μ - ν)) * stdIntertwine p (f0 p ν μ) g := by
    unfold stdIntertwine F_0
    rw [integral_add
      ((integrable_sphericalFlat_translate hre g).const_mul _)
      ((integrable_f0_translate hre g).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsum, mul_add, mul_left_comm (normFactor p (ν - μ)) (normFactor p (μ - ν)),
    mul_left_comm (normFactor p (ν - μ)) (1 - normFactor p (μ - ν)),
    ← isNormIntertwineCont_sphericalFlat.2.2 ν μ g hre,
    ← isNormIntertwineCont_f0.2.2 ν μ g hre, F_sph, F_0]
  have hneg : -(ν - μ) - 1 = μ - ν - 1 := by ring
  have hswap : ν - μ = -(μ - ν) := by ring
  rw [hneg, hswap]
  calc normFactor p (μ - ν) *
          (((1 - (p : ℂ) ^ (μ - ν - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * sphericalFlat p μ ν g) +
        (1 - normFactor p (μ - ν)) *
          (normFactor p (-(μ - ν)) * sphericalFlat p μ ν g +
            (1 - normFactor p (-(μ - ν))) * f0 p μ ν g)
      = (normFactor p (μ - ν) * ((1 - (p : ℂ) ^ (μ - ν - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) +
          (1 - normFactor p (μ - ν)) * normFactor p (-(μ - ν))) * sphericalFlat p μ ν g +
        ((1 - normFactor p (μ - ν)) * (1 - normFactor p (-(μ - ν)))) * f0 p μ ν g := by ring
    _ = 0 * sphericalFlat p μ ν g + intertwineProdScalar p (μ - ν) * f0 p μ ν g := by
        rw [intertwine_comp_algebra_zero, intertwine_comp_algebra_prod]
    _ = intertwineProdScalar p (μ - ν) * f0 p μ ν g := by ring

private lemma F_of_decomp_isNormIntertwineCont {f : ℂ → ℂ → GL2 p → ℂ}
    {m : ℕ} {s : Finset ℚ_[p]} {c : ℚ_[p] → ℂ → ℂ → ℂ}
    (hc_diff : ∀ a ∈ s, Differentiable ℂ (fun z : ℂ × ℂ => c a z.1 z.2))
    (hdecomp : ∀ μ ν g, f μ ν g = f 0 0 1 * sphericalFlat p μ ν g +
      ∑ a ∈ s, c a μ ν * bigCellCoset p a m μ ν g) :
    IsNormIntertwineCont p f
      (fun μ ν g => f 0 0 1 * F_sph p μ ν g + ∑ a ∈ s, c a μ ν * F_bigCellCoset p a m μ ν g) := by
  refine ⟨fun μ ν => inPrincipalSeries_add
      (inPrincipalSeries_smul (isNormIntertwineCont_sphericalFlat.1 μ ν) _)
      (inPrincipalSeries_finsetSum s (fun a g => c a μ ν * F_bigCellCoset p a m μ ν g)
        (fun a _ => inPrincipalSeries_smul ((isNormIntertwineCont_bigCellCoset a m).1 μ ν) _)),
    fun g => ((differentiable_const _).mul (isNormIntertwineCont_sphericalFlat.2.1 g)).add
      (Differentiable.fun_sum fun a ha =>
        (hc_diff a ha).mul ((isNormIntertwineCont_bigCellCoset a m).2.1 g)),
    fun μ ν g hre => ?_⟩
  have hint_sum : stdIntertwine p (f μ ν) g =
      f 0 0 1 * stdIntertwine p (sphericalFlat p μ ν) g +
        ∑ a ∈ s, c a μ ν * stdIntertwine p (bigCellCoset p a m μ ν) g := by
    unfold stdIntertwine
    have hfun : (fun x : ℚ_[p] => f μ ν (weyl p * unipMat p x * g)) =
        fun x => f 0 0 1 * sphericalFlat p μ ν (weyl p * unipMat p x * g) +
          ∑ a ∈ s, c a μ ν * bigCellCoset p a m μ ν (weyl p * unipMat p x * g) := by
      ext x; exact hdecomp μ ν _
    rw [hfun, integral_add ((integrable_sphericalFlat_translate hre g).const_mul _)
        (integrable_finsetSum s fun a _ =>
          (integrable_bigCellCoset_translate hre a m g).const_mul _),
      integral_const_mul, integral_finsetSum s fun a _ =>
        (integrable_bigCellCoset_translate hre a m g).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  dsimp only
  rw [hint_sum, mul_add, mul_left_comm (normFactor p (μ - ν)) (f 0 0 1),
    ← isNormIntertwineCont_sphericalFlat.2.2 μ ν g hre, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, ← (isNormIntertwineCont_bigCellCoset a m).2.2 μ ν g hre]

private lemma differentiable_intertwineProdScalar_swap :
    Differentiable ℂ (fun z : ℂ × ℂ => intertwineProdScalar p (z.2 - z.1)) := by
  have hfst : Differentiable ℂ (fun z : ℂ × ℂ => z.1) := differentiable_fst
  have hsnd : Differentiable ℂ (fun z : ℂ × ℂ => z.2) := differentiable_snd
  unfold intertwineProdScalar
  have h1 : Differentiable ℂ (fun z : ℂ × ℂ => 1 - (p : ℂ) ^ (z.2 - z.1 - 1)) :=
    (differentiable_const 1).sub
      (differentiable_p_cpow ((hsnd.sub hfst).sub (differentiable_const 1)))
  have h2 : Differentiable ℂ (fun z : ℂ × ℂ => 1 - (p : ℂ) ^ (-(z.2 - z.1) - 1)) :=
    (differentiable_const 1).sub (differentiable_p_cpow
      ((hsnd.sub hfst).neg.sub (differentiable_const 1)))
  exact ((differentiable_const _).mul h1).mul h2

private lemma integrable_F_bigCellCoset_swap {a b : ℂ} (hre : 0 < (a - b).re)
    (a₀ : ℚ_[p]) (m : ℤ) (g : GL2 p) :
    Integrable (fun x : ℚ_[p] => F_bigCellCoset p a₀ m b a (weyl p * unipMat p x * g))
      (padicHaar p) := by
  have hfun : (fun x : ℚ_[p] => F_bigCellCoset p a₀ m b a (weyl p * unipMat p x * g)) =
      fun x => ((p : ℂ) ^ ((m : ℂ) * (a - 1 / 2))) *
        (normFactor p (b - a) * sphericalFlat p a b
          (weyl p * unipMat p x * (g * unipMat p (-a₀) * diagMat p (pUnit p m))) +
        (1 - normFactor p (b - a)) * f0 p a b
          (weyl p * unipMat p x * (g * unipMat p (-a₀) * diagMat p (pUnit p m)))) := by
    ext x; simp [F_bigCellCoset, F_0, mul_assoc]
  rw [hfun]
  exact (((integrable_sphericalFlat_translate hre _).const_mul _).add
    ((integrable_f0_translate hre _).const_mul _)).const_mul _

private lemma differentiable_swap_pair (F : ℂ → ℂ → ℂ)
    (hF : Differentiable ℂ (fun z : ℂ × ℂ => F z.1 z.2)) :
    Differentiable ℂ (fun z : ℂ × ℂ => F z.2 z.1) :=
  hF.comp (differentiable_snd.prodMk differentiable_fst)

private lemma G_of_decomp_differentiable {f : ℂ → ℂ → GL2 p → ℂ}
    {m : ℕ} {s : Finset ℚ_[p]} {c : ℚ_[p] → ℂ → ℂ → ℂ}
    (hc_diff : ∀ a ∈ s, Differentiable ℂ (fun z : ℂ × ℂ => c a z.1 z.2))
    (hdecomp : ∀ μ ν g, f μ ν g = f 0 0 1 * sphericalFlat p μ ν g +
      ∑ a ∈ s, c a μ ν * bigCellCoset p a m μ ν g) (g : GL2 p) :
    Differentiable ℂ (fun z : ℂ × ℂ => intertwineProdScalar p (z.2 - z.1) * f z.2 z.1 g) := by
  have hfd : Differentiable ℂ (fun z : ℂ × ℂ => f z.2 z.1 g) := by
    have heq : (fun z : ℂ × ℂ => f z.2 z.1 g) = fun z =>
        f 0 0 1 * sphericalFlat p z.2 z.1 g +
          ∑ a ∈ s, c a z.2 z.1 * bigCellCoset p a m z.2 z.1 g := by
      ext z; exact hdecomp z.2 z.1 g
    rw [heq]
    have hsph : Differentiable ℂ (fun z : ℂ × ℂ => sphericalFlat p z.2 z.1 g) :=
      differentiable_swap_pair (fun μ ν => sphericalFlat p μ ν g) (sphericalFlat_differentiable g)
    refine ((differentiable_const _).mul hsph).add (Differentiable.fun_sum fun a ha => ?_)
    have hc1 : Differentiable ℂ (fun z : ℂ × ℂ => c a z.2 z.1) :=
      differentiable_swap_pair (c a) (hc_diff a ha)
    have hb1 : Differentiable ℂ (fun z : ℂ × ℂ => bigCellCoset p a m z.2 z.1 g) :=
      differentiable_swap_pair (fun μ ν => bigCellCoset p a m μ ν g)
        (bigCellCoset_differentiable a m g)
    exact hc1.mul hb1
  exact (differentiable_intertwineProdScalar_swap (p := p)).mul hfd

private lemma exists_F_G_of_flatSection {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) :
    ∃ F G : ℂ → ℂ → GL2 p → ℂ,
      IsNormIntertwineCont p f F ∧
      IsNormIntertwineCont p (fun a b => F b a) G ∧
      (∀ μ ν g, G ν μ g = intertwineProdScalar p (μ - ν) * f μ ν g) := by
  rcases flatSection_decomp hf with ⟨m, s, c, _, _, _, hc_diff, hdecomp⟩
  let F : ℂ → ℂ → GL2 p → ℂ := fun μ ν g =>
    f 0 0 1 * F_sph p μ ν g + ∑ a ∈ s, c a μ ν * F_bigCellCoset p a m μ ν g
  let G : ℂ → ℂ → GL2 p → ℂ := fun a b g => intertwineProdScalar p (b - a) * f b a g
  have hF : IsNormIntertwineCont p f F := F_of_decomp_isNormIntertwineCont hc_diff hdecomp
  have hG : IsNormIntertwineCont p (fun a b => F b a) G := by
    refine ⟨fun a b => inPrincipalSeries_smul (hf.1 b a) _,
      G_of_decomp_differentiable hc_diff hdecomp, fun a b g hre => ?_⟩
    have hint_Fsph : Integrable (fun x : ℚ_[p] => F_sph p b a (weyl p * unipMat p x * g))
        (padicHaar p) := by
      unfold F_sph; exact (integrable_sphericalFlat_translate hre g).const_mul _
    have hst_F : stdIntertwine p (F b a) g =
        f 0 0 1 * stdIntertwine p (F_sph p b a) g +
          ∑ a₀ ∈ s, c a₀ b a * stdIntertwine p (F_bigCellCoset p a₀ m b a) g := by
      unfold stdIntertwine
      dsimp only [F]
      rw [integral_add (hint_Fsph.const_mul _)
          (integrable_finsetSum s fun a₀ _ =>
            (integrable_F_bigCellCoset_swap hre a₀ m g).const_mul _),
        integral_const_mul, integral_finsetSum s fun a₀ _ =>
          (integrable_F_bigCellCoset_swap hre a₀ m g).const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun a₀ _ => integral_const_mul _ _
    rw [hst_F, mul_add, mul_left_comm (normFactor p (a - b)) (f 0 0 1),
      stdIntertwine_F_sph_swap hre g, Finset.mul_sum]
    have hterm : ∀ a₀ ∈ s,
        normFactor p (a - b) * (c a₀ b a * stdIntertwine p (F_bigCellCoset p a₀ m b a) g) =
          intertwineProdScalar p (b - a) * (c a₀ b a * bigCellCoset p a₀ m b a g) := by
      intro a₀ _
      have hst_bc : stdIntertwine p (F_bigCellCoset p a₀ m b a) g =
          ((p : ℂ) ^ ((m : ℂ) * (a - 1 / 2))) *
            stdIntertwine p (F_0 p b a) (g * unipMat p (-a₀) * diagMat p (pUnit p m)) := by
        simp only [stdIntertwine, F_bigCellCoset, integral_const_mul, mul_assoc, Int.cast_natCast]
      rw [hst_bc, mul_left_comm (normFactor p (a - b)) (c a₀ b a),
        mul_left_comm (normFactor p (a - b)) ((p : ℂ) ^ ((m : ℂ) * (a - 1 / 2))),
        stdIntertwine_F_0_swap hre]
      dsimp only [bigCellCoset]
      rw [Int.cast_natCast]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    dsimp only [G]
    rw [hdecomp b a g]; ring
  exact ⟨F, G, hF, hG, fun _ _ _ => rfl⟩

private def W_sph_diag (p : ℕ) [Fact p.Prime] (μ ν : ℂ) (y : ℚ_[p]ˣ) : ℂ :=
  if ‖(y : ℚ_[p])‖ ≤ 1 then
    let m : ℕ := (y : ℚ_[p]).valuation.toNat
    (1 - (p : ℂ) ^ (-(μ - ν) - 1)) * cpowNorm p (y : ℚ_[p]) (1 / 2) *
      ∑ k ∈ Finset.range (m + 1),
        (p : ℂ) ^ (-(k : ℂ) * μ - ((m - k : ℕ) : ℂ) * ν)
  else 0

private def W_f0_diag (p : ℕ) [Fact p.Prime] (_μ ν : ℂ) (y : ℚ_[p]ˣ) : ℂ :=
  if ‖(y : ℚ_[p])‖ ≤ 1 then cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) else 0

private lemma integrable_mul_psi_neg {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {φ : ℚ_[p] → ℂ} (hφ_cont : Continuous φ) (hφ_int : Integrable φ (padicHaar p))
    (c : ℚ_[p]) :
    Integrable (fun u : ℚ_[p] => φ u * ψ (c * u)) (padicHaar p) :=
  hφ_int.mono
    ((hφ_cont.mul ((psi_continuous hψ).comp (continuous_const_mul c))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => by rw [norm_mul, psi_norm_eq_one hψ, mul_one])

private lemma compl_unitBall_eq_iUnion_sphere :
    (Metric.closedBall (0 : ℚ_[p]) 1)ᶜ =
      ⋃ r : ℕ, Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)) := by
  ext u
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_iUnion,
    Metric.mem_sphere]
  constructor
  · intro hu
    push Not at hu
    have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; exact not_lt_of_ge zero_le_one hu
    rw [Padic.norm_eq_zpow_neg_valuation hu0, ← zpow_zero (p : ℝ),
      zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))] at hu
    rw [Padic.norm_eq_zpow_neg_valuation hu0]
    refine ⟨(-u.valuation - 1).toNat, ?_⟩
    congr 1; omega
  · rintro ⟨r, hr⟩
    rw [hr]
    exact not_le_of_gt (one_lt_zpow₀ (p_gt_one (p := p)) (by omega))

private lemma jacquetWhittaker_f0_diagMat {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    (μ ν : ℂ) (y : ℚ_[p]ˣ) :
    jacquetWhittaker p ψ (f0 p μ ν) (diagMat p y) = W_f0_diag p μ ν y := by
  rw [jacquetWhittaker_diagMat ψ (f0_flatSection.1 μ ν) y]
  have hfun : (fun u : ℚ_[p] => f0 p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u)) =
      (Metric.closedBall (0 : ℚ_[p]) 1).indicator (fun u => ψ (-(y : ℚ_[p]) * u)) := by
    ext u
    rw [f0_weyl_unipMat, Set.indicator_apply, Metric.mem_closedBall, dist_zero_right]
    split_ifs <;> simp
  rw [hfun, integral_indicator measurableSet_closedBall,
    show (1 : ℝ) = (p : ℝ) ^ (0 : ℤ) by simp, integral_closedBall_psi hψ 0 (y : ℚ_[p])]
  simp [W_f0_diag]

private lemma sphericalFlat_weyl_integral_psi_le_one {ψ : AddChar ℚ_[p] ℂ}
    (hψ : IsUnramifiedAddChar p ψ) {μ ν : ℂ} (hre : 0 < (μ - ν).re)
    {y : ℚ_[p]ˣ} (hy : ‖(y : ℚ_[p])‖ ≤ 1) :
    ∫ u, sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
      (1 - (p : ℂ) ^ (-(μ - ν) - 1)) *
        ∑ k ∈ Finset.range ((y : ℚ_[p]).valuation.toNat + 1),
          (p : ℂ) ^ (-(k : ℂ) * (μ - ν)) := by
  have hcont : Continuous (fun u : ℚ_[p] => sphericalFlat p μ ν (weyl p * unipMat p u)) := by
    simpa only [mul_one] using
      continuous_inPrincipalSeries_weyl_translate (sphericalFlat_flatSection.1 μ ν) 1
  have hint := integrable_mul_psi_neg hψ hcont (integrable_sphericalFlat_weyl hre) (-(y : ℚ_[p]))
  have hhy0 : (y : ℚ_[p]) ≠ 0 := Units.ne_zero y
  have hv_nonneg : 0 ≤ (y : ℚ_[p]).valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hhy0] at hy
    have := (zpow_le_one_iff_right₀ (p_gt_one (p := p))).mp hy
    omega
  let m : ℕ := (y : ℚ_[p]).valuation.toNat
  have hm : (m : ℤ) = (y : ℚ_[p]).valuation := Int.toNat_of_nonneg hv_nonneg
  have hynorm : ‖(y : ℚ_[p])‖ = (p : ℝ) ^ (-(m : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hhy0, hm]
  have hball_eq : ∫ u in Metric.closedBall (0 : ℚ_[p]) 1,
        sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
      1 := by
    have hcongr : Set.EqOn
        (fun u => sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u))
        (fun u => ψ (-(y : ℚ_[p]) * u)) (Metric.closedBall (0 : ℚ_[p]) 1) := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      dsimp only
      rw [sphericalFlat_weyl_unipMat, max_eq_left hu, Complex.ofReal_one, Complex.one_cpow, one_mul]
    rw [setIntegral_congr_fun measurableSet_closedBall hcongr,
      show (1 : ℝ) = (p : ℝ) ^ (0 : ℤ) by simp, integral_closedBall_psi hψ 0 (y : ℚ_[p]),
      show (p : ℝ) ^ (-(0 : ℤ)) = 1 by simp, if_pos hy, zpow_zero]
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun r : ℕ => Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)))) :=
    fun _ _ hne => pairwise_disjoint_sphere (p := p) (by omega)
  have htot :=
    integral_add_compl (s := Metric.closedBall (0 : ℚ_[p]) 1) measurableSet_closedBall hint
  rw [← htot, hball_eq, compl_unitBall_eq_iUnion_sphere,
    integral_iUnion (fun _ => (isCompact_sphere _ _).isClosed.measurableSet) hdisj
      hint.integrableOn]
  have hsph : ∀ r : ℕ,
      ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
        sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
      ((p : ℂ) ^ ((((r + 1 : ℕ) : ℤ) : ℂ) * (-(μ - ν) - 1))) *
        ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
          ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) := by
    intro r
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet fun u hu => ?_
    rw [Metric.mem_sphere, dist_zero_right] at hu
    rw [sphericalFlat_weyl_unipMat, hu,
      max_eq_right (one_le_zpow₀ (le_of_lt (p_gt_one (p := p))) (by omega)), cpow_p_zpow_cpow]
  simp_rw [hsph]
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · have hterm_r : ∀ r ∈ Finset.range (m + 1),
        ((p : ℂ) ^ ((((r + 1 : ℕ) : ℤ) : ℂ) * (-(μ - ν) - 1))) *
          ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
            ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
        (if r < m then (p : ℂ) ^ (-((r + 1 : ℕ) : ℂ) * (μ - ν)) else 0) -
          (p : ℂ) ^ (-(μ - ν) - 1) * (p : ℂ) ^ (-(r : ℂ) * (μ - ν)) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [integral_sphere_psi hψ ((r + 1 : ℕ) : ℤ) (y : ℚ_[p]), hynorm]
      have h2 : (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-(((r + 1 : ℕ) : ℤ) - 1)) :=
        (zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)
      rw [if_pos h2]
      have hiff : (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ↔ r < m := by
        rw [zpow_le_zpow_iff_right₀ (p_gt_one (p := p))]; omega
      simp only [hiff, mul_sub]
      congr 1
      · split_ifs
        · rw [Complex.ofReal_natCast, ← Complex.cpow_intCast,
            ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
          congr 1; push_cast; ring
        · rw [mul_zero]
      · rw [Complex.ofReal_natCast, ← Complex.cpow_intCast,
          ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)),
          ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
        congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm_r, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hshift : 1 + ∑ r ∈ Finset.range (m + 1),
          (if r < m then (p : ℂ) ^ (-((r + 1 : ℕ) : ℂ) * (μ - ν)) else 0) =
        ∑ k ∈ Finset.range (m + 1), (p : ℂ) ^ (-(k : ℂ) * (μ - ν)) := by
      rw [Finset.sum_range_succ, if_neg (lt_irrefl m), add_zero]
      have hsub : ∑ r ∈ Finset.range m,
            (if r < m then (p : ℂ) ^ (-((r + 1 : ℕ) : ℂ) * (μ - ν)) else 0) =
          ∑ r ∈ Finset.range m, (p : ℂ) ^ (-((r + 1 : ℕ) : ℂ) * (μ - ν)) :=
        Finset.sum_congr rfl fun r hr => by rw [if_pos (Finset.mem_range.mp hr)]
      rw [hsub, Finset.sum_range_succ']
      simp [add_comm]
    linear_combination hshift
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [integral_sphere_psi hψ ((r + 1 : ℕ) : ℤ) (y : ℚ_[p]), hynorm]
    have h1 : ¬ (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
      rw [zpow_le_zpow_iff_right₀ (p_gt_one (p := p))]; omega
    have h2 : ¬ (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-(((r + 1 : ℕ) : ℤ) - 1)) := by
      rw [zpow_le_zpow_iff_right₀ (p_gt_one (p := p))]; omega
    rw [if_neg h1, if_neg h2, sub_self, mul_zero]

private lemma sphericalFlat_weyl_integral_psi_gt_one {ψ : AddChar ℚ_[p] ℂ}
    (hψ : IsUnramifiedAddChar p ψ) {μ ν : ℂ} (hre : 0 < (μ - ν).re)
    {y : ℚ_[p]ˣ} (hy : ¬ ‖(y : ℚ_[p])‖ ≤ 1) :
    ∫ u, sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) = 0 := by
  have hcont : Continuous (fun u : ℚ_[p] => sphericalFlat p μ ν (weyl p * unipMat p u)) := by
    simpa only [mul_one] using
      continuous_inPrincipalSeries_weyl_translate (sphericalFlat_flatSection.1 μ ν) 1
  have hint := integrable_mul_psi_neg hψ hcont (integrable_sphericalFlat_weyl hre) (-(y : ℚ_[p]))
  have htot :=
    integral_add_compl (s := Metric.closedBall (0 : ℚ_[p]) 1) measurableSet_closedBall hint
  rw [← htot]
  have hball : ∫ u in Metric.closedBall (0 : ℚ_[p]) 1,
      sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) = 0 := by
    have hcongr : Set.EqOn
        (fun u => sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u))
        (fun u => ψ (-(y : ℚ_[p]) * u)) (Metric.closedBall (0 : ℚ_[p]) 1) := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      dsimp only
      rw [sphericalFlat_weyl_unipMat, max_eq_left hu, Complex.ofReal_one, Complex.one_cpow, one_mul]
    rw [setIntegral_congr_fun measurableSet_closedBall hcongr,
      show (1 : ℝ) = (p : ℝ) ^ (0 : ℤ) by simp, integral_closedBall_psi hψ 0 (y : ℚ_[p])]
    simp [hy]
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun r : ℕ => Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)))) :=
    fun _ _ hne => pairwise_disjoint_sphere (p := p) (by omega)
  rw [hball, zero_add, compl_unitBall_eq_iUnion_sphere,
    integral_iUnion (fun _ => (isCompact_sphere _ _).isClosed.measurableSet) hdisj
      hint.integrableOn]
  have hzero_r : (fun r : ℕ =>
      ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
        sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p)) =
      fun _ => 0 := by
    ext r
    have hconst : Set.EqOn
        (fun u => sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u))
        (fun u => ((p : ℂ) ^ ((((r + 1 : ℕ) : ℤ) : ℂ) * (-(μ - ν) - 1))) *
          ψ (-(y : ℚ_[p]) * u))
        (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ))) := by
      intro u hu
      rw [Metric.mem_sphere, dist_zero_right] at hu
      dsimp only
      rw [sphericalFlat_weyl_unipMat, hu,
        max_eq_right (one_le_zpow₀ (le_of_lt (p_gt_one (p := p))) (by omega)), cpow_p_zpow_cpow]
    rw [setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet hconst,
      integral_const_mul, integral_sphere_psi hψ ((r + 1 : ℕ) : ℤ) (y : ℚ_[p])]
    have h1 : ¬ ‖(y : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := fun hle =>
      hy (le_trans hle (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega)))
    have h2 : ¬ ‖(y : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(((r + 1 : ℕ) : ℤ) - 1)) := fun hle =>
      hy (le_trans hle (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega)))
    rw [if_neg h1, if_neg h2, sub_self, mul_zero]
  rw [hzero_r, tsum_zero]

private lemma jacquetWhittaker_sphericalFlat_diagMat {ψ : AddChar ℚ_[p] ℂ}
    (hψ : IsUnramifiedAddChar p ψ) {μ ν : ℂ} (hre : 0 < (μ - ν).re) (y : ℚ_[p]ˣ) :
    jacquetWhittaker p ψ (sphericalFlat p μ ν) (diagMat p y) = W_sph_diag p μ ν y := by
  rw [jacquetWhittaker_diagMat ψ (sphericalFlat_flatSection.1 μ ν) y]
  by_cases hy : ‖(y : ℚ_[p])‖ ≤ 1
  · rw [sphericalFlat_weyl_integral_psi_le_one hψ hre hy, W_sph_diag, if_pos hy]
    have hhy0 : (y : ℚ_[p]) ≠ 0 := Units.ne_zero y
    have hv_nonneg : 0 ≤ (y : ℚ_[p]).valuation := by
      rw [Padic.norm_eq_zpow_neg_valuation hhy0] at hy
      have := (zpow_le_one_iff_right₀ (p_gt_one (p := p))).mp hy
      omega
    let m : ℕ := (y : ℚ_[p]).valuation.toNat
    have hm : (m : ℤ) = (y : ℚ_[p]).valuation := Int.toNat_of_nonneg hv_nonneg
    have hynorm : ‖(y : ℚ_[p])‖ = (p : ℝ) ^ (-(m : ℤ)) := by
      rw [Padic.norm_eq_zpow_neg_valuation hhy0, hm]
    have hyn : cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) =
        cpowNorm p (y : ℚ_[p]) (1 / 2) * (p : ℂ) ^ (-(m : ℂ) * ν) := by
      rw [show ν + 1 / 2 = (1 / 2 : ℂ) + ν by ring, cpowNorm_add hhy0]
      congr 1
      simp only [cpowNorm, hynorm, cpow_p_zpow_cpow, Int.cast_neg, Int.cast_natCast]
    rw [hyn]
    dsimp only
    calc cpowNorm p (y : ℚ_[p]) (1 / 2) * (p : ℂ) ^ (-(m : ℂ) * ν) *
          ((1 - (p : ℂ) ^ (-(μ - ν) - 1)) *
            ∑ k ∈ Finset.range (m + 1), (p : ℂ) ^ (-(k : ℂ) * (μ - ν)))
        = (1 - (p : ℂ) ^ (-(μ - ν) - 1)) * cpowNorm p (y : ℚ_[p]) (1 / 2) *
            ((p : ℂ) ^ (-(m : ℂ) * ν) *
              ∑ k ∈ Finset.range (m + 1), (p : ℂ) ^ (-(k : ℂ) * (μ - ν))) := by ring
      _ = (1 - (p : ℂ) ^ (-(μ - ν) - 1)) * cpowNorm p (y : ℚ_[p]) (1 / 2) *
            ∑ k ∈ Finset.range (m + 1),
              (p : ℂ) ^ (-(k : ℂ) * μ - ((m - k : ℕ) : ℂ) * ν) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
          congr 1
          have hkm : ((m - k : ℕ) : ℂ) = (m : ℂ) - (k : ℂ) := Nat.cast_sub (by omega)
          rw [hkm]; ring
  · rw [sphericalFlat_weyl_integral_psi_gt_one hψ hre hy, mul_zero, W_sph_diag, if_neg hy]

private lemma W_sph_diag_differentiable (y : ℚ_[p]ˣ) :
    Differentiable ℂ (fun z : ℂ × ℂ => W_sph_diag p z.1 z.2 y) := by
  have hfst : Differentiable ℂ (fun z : ℂ × ℂ => z.1) := differentiable_fst
  have hsnd : Differentiable ℂ (fun z : ℂ × ℂ => z.2) := differentiable_snd
  by_cases hy : ‖(y : ℚ_[p])‖ ≤ 1
  · let m : ℕ := (y : ℚ_[p]).valuation.toNat
    have heq : (fun z : ℂ × ℂ => W_sph_diag p z.1 z.2 y) = fun z =>
        (1 - (p : ℂ) ^ (-(z.1 - z.2) - 1)) * cpowNorm p (y : ℚ_[p]) (1 / 2) *
          ∑ k ∈ Finset.range (m + 1),
            (p : ℂ) ^ (-(k : ℂ) * z.1 - ((m - k : ℕ) : ℂ) * z.2) := by
      ext z; simp [W_sph_diag, hy, m]
    rw [heq]
    refine (((differentiable_const 1).sub (differentiable_p_cpow
      ((hfst.sub hsnd).neg.sub (differentiable_const 1)))).mul
        (differentiable_const _)).mul (Differentiable.fun_sum fun k _ => ?_)
    exact differentiable_p_cpow (((differentiable_const _).mul hfst).sub
      ((differentiable_const _).mul hsnd))
  · have heq : (fun z : ℂ × ℂ => W_sph_diag p z.1 z.2 y) = fun _ => 0 := by
      ext z; simp [W_sph_diag, hy]
    rw [heq]; exact differentiable_const 0

private lemma W_f0_diag_differentiable (y : ℚ_[p]ˣ) :
    Differentiable ℂ (fun z : ℂ × ℂ => W_f0_diag p z.1 z.2 y) := by
  have hsnd : Differentiable ℂ (fun z : ℂ × ℂ => z.2) := differentiable_snd
  by_cases hy : ‖(y : ℚ_[p])‖ ≤ 1
  · have heq : (fun z : ℂ × ℂ => W_f0_diag p z.1 z.2 y) =
        fun z => cpowNorm p (y : ℚ_[p]) (z.2 + 1 / 2) := by
      ext z; simp [W_f0_diag, hy]
    rw [heq]
    exact (differentiable_cpowNorm (Units.ne_zero y)).comp (hsnd.add (differentiable_const _))
  · have heq : (fun z : ℂ × ℂ => W_f0_diag p z.1 z.2 y) = fun _ => 0 := by
      ext z; simp [W_f0_diag, hy]
    rw [heq]; exact differentiable_const 0

private lemma jacquetWhittaker_bigCellCoset_diagMat {ψ : AddChar ℚ_[p] ℂ}
    (hψ : IsUnramifiedAddChar p ψ) (a : ℚ_[p]) (m : ℤ) (μ ν : ℂ) (y : ℚ_[p]ˣ) :
    jacquetWhittaker p ψ (bigCellCoset p a m μ ν) (diagMat p y) =
      cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) * ψ (-(y : ℚ_[p]) * a) *
        (if ‖(y : ℚ_[p])‖ ≤ (p : ℝ) ^ m then ((p : ℝ) ^ (-m) : ℂ) else 0) := by
  rw [jacquetWhittaker_diagMat ψ (bigCellCoset_inPrincipalSeries a m μ ν) y]
  have hfun : (fun u : ℚ_[p] => bigCellCoset p a m μ ν (weyl p * unipMat p u) *
      ψ (-(y : ℚ_[p]) * u)) =
      (Metric.closedBall a ((p : ℝ) ^ (-m))).indicator (fun u => ψ (-(y : ℚ_[p]) * u)) := by
    ext u
    rw [bigCellCoset_weyl_unipMat, Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm]
    split_ifs <;> simp
  rw [hfun, integral_indicator measurableSet_closedBall, integral_coset_psi hψ a (-m) (y : ℚ_[p]),
    neg_neg, mul_assoc]

private lemma bigCellCoset_diag_eq_W_f0 {ψ : AddChar ℚ_[p] ℂ}
    (a₀ : ℚ_[p]) (m : ℕ) (μ ν : ℂ) (y : ℚ_[p]ˣ) :
    cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) * ψ (-(y : ℚ_[p]) * a₀) *
        (if ‖(y : ℚ_[p])‖ ≤ (p : ℝ) ^ (m : ℤ) then ((p : ℝ) ^ (-(m : ℤ)) : ℂ) else 0) =
      (p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2)) * ψ (-(y : ℚ_[p]) * a₀) *
        W_f0_diag p μ ν (y * pUnit p m) := by
  have hnorm_iff : ‖(y : ℚ_[p])‖ ≤ (p : ℝ) ^ (m : ℤ) ↔
      ‖((y * pUnit p m : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
    rw [Units.val_mul, norm_mul, norm_pUnit, zpow_neg,
      mul_inv_le_iff₀ (zpow_pos (p_pos (p := p)) (m : ℤ)), one_mul]
  simp only [W_f0_diag, ← hnorm_iff]
  split_ifs with hle
  · rw [Units.val_mul, cpowNorm_mul, pUnit_val, cpowNorm_p_zpow]
    have hpow : (p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2)) *
        (p : ℂ) ^ (-((m : ℤ) : ℂ) * (ν + 1 / 2)) = ((p : ℝ) ^ (-(m : ℤ)) : ℂ) := by
      rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)), Complex.ofReal_natCast,
        ← Complex.cpow_intCast]
      congr 1; push_cast; ring
    calc cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) * ψ (-(y : ℚ_[p]) * a₀) * ((p : ℝ) ^ (-(m : ℤ)) : ℂ)
        = cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) * ψ (-(y : ℚ_[p]) * a₀) *
            ((p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2)) * (p : ℂ) ^ (-((m : ℤ) : ℂ) * (ν + 1 / 2))) := by
          rw [hpow]
      _ = _ := by ring
  · simp

private def W_decomp_diag (p : ℕ) [Fact p.Prime] (ψ : AddChar ℚ_[p] ℂ)
    (c₀ : ℂ) (m : ℕ) (s : Finset ℚ_[p]) (c : ℚ_[p] → ℂ → ℂ → ℂ)
    (μ ν : ℂ) (y : ℚ_[p]ˣ) : ℂ :=
  c₀ * W_sph_diag p μ ν y +
    ∑ a ∈ s, c a μ ν * ((p : ℂ) ^ ((m : ℂ) * (ν - 1 / 2)) *
      ψ (-(y : ℚ_[p]) * a) * W_f0_diag p μ ν (y * pUnit p m))

private lemma W_diag_of_decomp {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {f : ℂ → ℂ → GL2 p → ℂ} {m : ℕ} {s : Finset ℚ_[p]} {c : ℚ_[p] → ℂ → ℂ → ℂ}
    (hc_diff : ∀ a ∈ s, Differentiable ℂ (fun z : ℂ × ℂ => c a z.1 z.2))
    (hdecomp : ∀ μ ν g, f μ ν g = f 0 0 1 * sphericalFlat p μ ν g +
      ∑ a ∈ s, c a μ ν * bigCellCoset p a m μ ν g) :
    (∀ y, Differentiable ℂ (fun z : ℂ × ℂ => W_decomp_diag p ψ (f 0 0 1) m s c z.1 z.2 y)) ∧
    (∀ μ ν y, 0 < (μ - ν).re →
      W_decomp_diag p ψ (f 0 0 1) m s c μ ν y = jacquetWhittaker p ψ (f μ ν) (diagMat p y)) := by
  have hsnd : Differentiable ℂ (fun z : ℂ × ℂ => z.2) := differentiable_snd
  refine ⟨fun y => ((differentiable_const _).mul (W_sph_diag_differentiable y)).add
      (Differentiable.fun_sum fun a ha => (hc_diff a ha).mul
        (((differentiable_p_cpow ((differentiable_const _).mul
          (hsnd.sub (differentiable_const _)))).mul (differentiable_const _)).mul
            (W_f0_diag_differentiable _))),
    fun μ ν y hre => ?_⟩
  have hint_sph : Integrable
      (fun x : ℚ_[p] => sphericalFlat p μ ν (weyl p * unipMat p x * diagMat p y) * ψ (-x))
      (padicHaar p) := by
    simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
      (continuous_inPrincipalSeries_weyl_translate (sphericalFlat_flatSection.1 μ ν) (diagMat p y))
      (integrable_sphericalFlat_translate hre (diagMat p y)) (-1)
  have hint_bc : ∀ a ∈ s, Integrable
      (fun x : ℚ_[p] => bigCellCoset p a m μ ν (weyl p * unipMat p x * diagMat p y) * ψ (-x))
      (padicHaar p) := fun a _ => by
    simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
      (continuous_inPrincipalSeries_weyl_translate (bigCellCoset_inPrincipalSeries a m μ ν)
        (diagMat p y))
      (integrable_bigCellCoset_translate hre a m (diagMat p y)) (-1)
  unfold jacquetWhittaker
  have hfun : (fun x : ℚ_[p] => f μ ν (weyl p * unipMat p x * diagMat p y) * ψ (-x)) =
      fun x => f 0 0 1 * (sphericalFlat p μ ν (weyl p * unipMat p x * diagMat p y) * ψ (-x)) +
        ∑ a ∈ s, c a μ ν *
          (bigCellCoset p a m μ ν (weyl p * unipMat p x * diagMat p y) * ψ (-x)) := by
    ext x
    rw [hdecomp μ ν _, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun a _ => by ring
  rw [hfun, integral_add (hint_sph.const_mul _)
      (integrable_finsetSum s fun a ha => (hint_bc a ha).const_mul _),
    integral_const_mul, integral_finsetSum s fun a ha => (hint_bc a ha).const_mul _]
  dsimp only [W_decomp_diag]
  congr 1
  · rw [← jacquetWhittaker_sphericalFlat_diagMat hψ hre y]; rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, ← bigCellCoset_diag_eq_W_f0 a m μ ν y,
      ← jacquetWhittaker_bigCellCoset_diagMat hψ a m μ ν y]; rfl

private lemma exists_W_diag_of_flatSection {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) :
    ∃ Wd : ℂ → ℂ → ℚ_[p]ˣ → ℂ,
      (∀ y, Differentiable ℂ (fun z : ℂ × ℂ => Wd z.1 z.2 y)) ∧
      (∀ μ ν y, 0 < (μ - ν).re → Wd μ ν y = jacquetWhittaker p ψ (f μ ν) (diagMat p y)) := by
  rcases flatSection_decomp hf with ⟨m, s, c, _, _, _, hc_diff, hdecomp⟩
  exact ⟨W_decomp_diag p ψ (f 0 0 1) m s c, W_diag_of_decomp hψ hc_diff hdecomp⟩

private def iwasawaX (p : ℕ) [Fact p.Prime] (g : GL2 p) : ℚ_[p] :=
  (iwasawa_decomp g).choose

private def iwasawaD (p : ℕ) [Fact p.Prime] (g : GL2 p) : ℚ_[p]ˣ :=
  (iwasawa_decomp g).choose_spec.choose

private def iwasawaY (p : ℕ) [Fact p.Prime] (g : GL2 p) : ℚ_[p]ˣ :=
  (iwasawa_decomp g).choose_spec.choose_spec.choose

private def iwasawaK (p : ℕ) [Fact p.Prime] (g : GL2 p) : GL2 p :=
  (iwasawa_decomp g).choose_spec.choose_spec.choose_spec.choose

private lemma iwasawaK_isInK (g : GL2 p) : IsInK p (iwasawaK p g) :=
  (iwasawa_decomp g).choose_spec.choose_spec.choose_spec.choose_spec.1

private lemma iwasawa_choice_eq (g : GL2 p) :
    g = unipMat p (iwasawaX p g) * scalarMat p (iwasawaD p g) *
      diagMat p (iwasawaY p g) * iwasawaK p g :=
  (iwasawa_decomp g).choose_spec.choose_spec.choose_spec.choose_spec.2

private lemma exists_W_of_flatSection {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) :
    ∃ W : ℂ → ℂ → GL2 p → ℂ, IsWhittakerCont p ψ f W := by
  let Wd_of : GL2 p → ℂ → ℂ → ℚ_[p]ˣ → ℂ := fun g =>
    (exists_W_diag_of_flatSection hψ (flatSection_right_mul_K hf (iwasawaK_isInK g))).choose
  let W : ℂ → ℂ → GL2 p → ℂ := fun μ ν g =>
    ψ (iwasawaX p g) * cpowNorm p (iwasawaD p g : ℚ_[p]) (μ + ν) * Wd_of g μ ν (iwasawaY p g)
  refine ⟨W, fun g => ?_, fun μ ν g hre => ?_⟩
  · have hfst : Differentiable ℂ (fun z : ℂ × ℂ => z.1) := differentiable_fst
    have hsnd : Differentiable ℂ (fun z : ℂ × ℂ => z.2) := differentiable_snd
    have hdiff_d : Differentiable ℂ
        (fun z : ℂ × ℂ => cpowNorm p (iwasawaD p g : ℚ_[p]) (z.1 + z.2)) :=
      (differentiable_cpowNorm (Units.ne_zero _)).comp (hfst.add hsnd)
    have hdiff_Wd := (exists_W_diag_of_flatSection hψ
      (flatSection_right_mul_K hf (iwasawaK_isInK g))).choose_spec.1 (iwasawaY p g)
    exact ((differentiable_const _).mul hdiff_d).mul hdiff_Wd
  · dsimp only [W, Wd_of]
    have hWd := (exists_W_diag_of_flatSection hψ
      (flatSection_right_mul_K hf (iwasawaK_isInK g))).choose_spec.2 μ ν (iwasawaY p g) hre
    rw [hWd, jacquetWhittaker_right_mul, mul_assoc (ψ _),
      ← jacquetWhittaker_scalarMat_mul ψ (hf.1 μ ν) (iwasawaD p g),
      ← jacquetWhittaker_unipMat_mul ψ (f μ ν) (iwasawaX p g)]
    rw [show unipMat p (iwasawaX p g) * (scalarMat p (iwasawaD p g) *
        (diagMat p (iwasawaY p g) * iwasawaK p g)) = g by
      calc unipMat p (iwasawaX p g) * (scalarMat p (iwasawaD p g) *
            (diagMat p (iwasawaY p g) * iwasawaK p g))
          = unipMat p (iwasawaX p g) * scalarMat p (iwasawaD p g) *
              diagMat p (iwasawaY p g) * iwasawaK p g := by group
        _ = g := (iwasawa_choice_eq g).symm]

private lemma whittaker_right_mul_K {ψ : AddChar ℚ_[p] ℂ}
    {f W Wk : ℂ → ℂ → GL2 p → ℂ} {k : GL2 p}
    (hW : IsWhittakerCont p ψ f W)
    (hWk : IsWhittakerCont p ψ (fun μ ν g => f μ ν (g * k)) Wk)
    (μ ν : ℂ) (g : GL2 p) :
    Wk μ ν g = W μ ν (g * k) := by
  have h1 : IsWhittakerCont p ψ (fun μ ν g => f μ ν (g * k)) (fun μ ν g => W μ ν (g * k)) :=
    ⟨fun g' => hW.1 (g' * k), fun a b g' hab => by
      dsimp only; rw [hW.2 a b (g' * k) hab, jacquetWhittaker_right_mul]⟩
  have heq := isWhittakerCont_unique hWk h1
  exact congrFun (congrFun (congrFun heq μ) ν) g

private lemma whittaker_unipMat_mul {ψ : AddChar ℚ_[p] ℂ}
    {f W : ℂ → ℂ → GL2 p → ℂ} (hW : IsWhittakerCont p ψ f W)
    (μ ν : ℂ) (x : ℚ_[p]) (g : GL2 p) :
    W μ ν (unipMat p x * g) = ψ x * W μ ν g :=
  entire_pair_eq_of_re_pos (fun a b => W a b (unipMat p x * g)) (fun a b => ψ x * W a b g)
    (hW.1 (unipMat p x * g)) ((differentiable_const _).mul (hW.1 g))
    (fun a b hab => by rw [hW.2 a b _ hab, hW.2 a b _ hab, jacquetWhittaker_unipMat_mul]) μ ν

private lemma whittaker_scalarMat_mul {ψ : AddChar ℚ_[p] ℂ}
    {f W : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) (hW : IsWhittakerCont p ψ f W)
    (μ ν : ℂ) (d : ℚ_[p]ˣ) (g : GL2 p) :
    W μ ν (scalarMat p d * g) = cpowNorm p (d : ℚ_[p]) (μ + ν) * W μ ν g :=
  entire_pair_eq_of_re_pos (fun a b => W a b (scalarMat p d * g))
    (fun a b => cpowNorm p (d : ℚ_[p]) (a + b) * W a b g)
    (hW.1 (scalarMat p d * g))
    (((differentiable_cpowNorm (Units.ne_zero d)).comp
      (differentiable_fst.add differentiable_snd)).mul (hW.1 g))
    (fun a b hab => by
      rw [hW.2 a b _ hab, hW.2 a b _ hab, jacquetWhittaker_scalarMat_mul ψ (hf.1 a b)]) μ ν

private lemma whittaker_conjRefl_one {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {f W W_refl : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f)
    (hW : IsWhittakerCont p ψ f W)
    (hW_refl : IsWhittakerCont p ψ (conjReflFlat p f) W_refl)
    (μ ν : ℂ) :
    W_refl μ ν 1 = starRingEnd ℂ (W (starRingEnd ℂ μ) (starRingEnd ℂ ν) 1) := by
  let φ : ℂ → ℂ := fun t => W_refl (ν + t) ν 1 -
    starRingEnd ℂ (W (starRingEnd ℂ ν + starRingEnd ℂ t) (starRingEnd ℂ ν) 1)
  have hdiff1 : Differentiable ℂ (fun t : ℂ => W_refl (ν + t) ν 1) :=
    (hW_refl.1 1).comp ((differentiable_const ν |>.add differentiable_id).prodMk
      (differentiable_const ν))
  have hdiff2 : Differentiable ℂ (fun t : ℂ =>
      starRingEnd ℂ (W (starRingEnd ℂ ν + starRingEnd ℂ t) (starRingEnd ℂ ν) 1)) :=
    differentiable_conj_conj ((hW.1 1).comp
      ((differentiable_const (starRingEnd ℂ ν) |>.add differentiable_id).prodMk
        (differentiable_const (starRingEnd ℂ ν))))
  have hana : AnalyticOnNhd ℂ φ Set.univ := fun z _ => (hdiff1.sub hdiff2).analyticAt z
  have hre_eq : ∀ t : ℂ, 0 < t.re → φ t = 0 := by
    intro t ht
    have hre1 : 0 < ((ν + t) - ν).re := by simpa using ht
    have hre2 : 0 < ((starRingEnd ℂ ν + starRingEnd ℂ t) - starRingEnd ℂ ν).re := by
      simpa using ht
    dsimp only [φ]
    rw [hW_refl.2 (ν + t) ν 1 hre1, hW.2 _ _ 1 hre2]
    have hconj : jacquetWhittaker p ψ (conjReflFlat p f (ν + t) ν) 1 =
        starRingEnd ℂ (jacquetWhittaker p ψ
          (f (starRingEnd ℂ ν + starRingEnd ℂ t) (starRingEnd ℂ ν)) 1) := by
      simp only [jacquetWhittaker, conjReflFlat, mul_one, map_add]
      have hrew : ∀ x : ℚ_[p],
          starRingEnd ℂ (f (starRingEnd ℂ ν + starRingEnd ℂ t) (starRingEnd ℂ ν)
            (weyl p * unipMat p x * diagMat p (-1))) * ψ (-x) =
          starRingEnd ℂ (f (starRingEnd ℂ ν + starRingEnd ℂ t) (starRingEnd ℂ ν)
            (weyl p * unipMat p (-x)) * ψ (-(-x))) := by
        intro x
        rw [weyl_mul_unipMat_mul_diagMat x (-1),
          (hf.1 _ _).1 _ _ (diag2Mat_isBorel _ _)]
        have hdiag1 : (diag2Mat p 1 (-1)).val 0 0 = 1 := by simp [diag2Mat_val]
        have hdiag2 : (diag2Mat p 1 (-1)).val 1 1 = -1 := by simp [diag2Mat_val]
        have hinv1 : ((((-1 : ℚ_[p]ˣ)⁻¹ : ℚ_[p]ˣ) : ℚ_[p])) = -1 := by simp
        rw [hdiag1, hdiag2, hinv1, cpowNorm_one, cpowNorm_of_norm_eq_one (by simp),
          one_mul, one_mul, mul_neg_one, map_mul, ← psi_neg_eq_star hψ, neg_neg]
      simp_rw [hrew]
      have hsub := integral_mul_left_padic (p := p) (-1 : ℚ_[p]) (by simp)
        (fun u => starRingEnd ℂ (f (starRingEnd ℂ ν + starRingEnd ℂ t) (starRingEnd ℂ ν)
          (weyl p * unipMat p u) * ψ (-u)))
      simp only [neg_one_mul, norm_neg, norm_one, inv_one, one_smul] at hsub
      rw [hsub, integral_conj]
    rw [hconj, sub_self]
  have hev : φ =ᶠ[𝓝 (1 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) zero_lt_one] with t ht
    rw [Metric.mem_ball, Complex.dist_eq] at ht
    have hre : 0 < t.re := by
      have habs : |t.re - 1| ≤ ‖t - 1‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (t - 1)
      linarith [(abs_lt.mp (lt_of_le_of_lt habs ht)).1]
    exact hre_eq t hre
  have hall := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ 1) hev (Set.mem_univ (μ - ν))
  dsimp only [φ] at hall
  rw [add_sub_cancel, ← map_add, add_sub_cancel] at hall
  exact sub_eq_zero.mp hall

private lemma whittaker_f0_intertwine_diag (μ ν : ℂ) (y : ℚ_[p]ˣ) :
    normFactor p (μ - ν) * W_sph_diag p ν μ y +
      (1 - normFactor p (μ - ν)) * W_f0_diag p ν μ y =
      ((1 - (p : ℂ) ^ (μ - ν - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * W_f0_diag p μ ν y := by
  by_cases hy : ‖(y : ℚ_[p])‖ ≤ 1
  · have hhy0 : (y : ℚ_[p]) ≠ 0 := Units.ne_zero y
    have hv_nonneg : 0 ≤ (y : ℚ_[p]).valuation := by
      rw [Padic.norm_eq_zpow_neg_valuation hhy0] at hy
      have := (zpow_le_one_iff_right₀ (p_gt_one (p := p))).mp hy
      omega
    let m : ℕ := (y : ℚ_[p]).valuation.toNat
    have hm : (m : ℤ) = (y : ℚ_[p]).valuation := Int.toNat_of_nonneg hv_nonneg
    have hynorm : ‖(y : ℚ_[p])‖ = (p : ℝ) ^ (-(m : ℤ)) := by
      rw [Padic.norm_eq_zpow_neg_valuation hhy0, hm]
    let A : ℂ := (p : ℂ) ^ (-μ)
    let B : ℂ := (p : ℂ) ^ (-ν)
    let q : ℂ := (p : ℂ) ^ (-1 : ℂ)
    have hA0 : A ≠ 0 := by
      dsimp [A]; rw [Complex.cpow_def_of_ne_zero (p_ne_zero_complex (p := p))]
      exact Complex.exp_ne_zero _
    have hB0 : B ≠ 0 := by
      dsimp [B]; rw [Complex.cpow_def_of_ne_zero (p_ne_zero_complex (p := p))]
      exact Complex.exp_ne_zero _
    have hq1 : 1 - q ≠ 0 := one_sub_p_inv_ne_zero (p := p)
    have hps_neg : (p : ℂ) ^ (-(μ - ν)) = A / B := by
      dsimp [A, B]; rw [← Complex.cpow_sub _ _ (p_ne_zero_complex (p := p))]; congr 1; ring
    have hps_m1 : (p : ℂ) ^ (μ - ν - 1) = q * B / A := by
      dsimp [A, B, q]
      rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)),
        ← Complex.cpow_sub _ _ (p_ne_zero_complex (p := p))]
      congr 1; ring
    have hsum_AB : ∑ k ∈ Finset.range (m + 1),
          (p : ℂ) ^ (-(k : ℂ) * ν - ((m - k : ℕ) : ℂ) * μ) =
        ∑ k ∈ Finset.range (m + 1), B ^ k * A ^ (m - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [A, B]
      rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul,
        ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
      congr 1; ring
    have hgeom : (B - A) * ∑ k ∈ Finset.range (m + 1), B ^ k * A ^ (m - k) =
        B ^ (m + 1) - A ^ (m + 1) := by
      have := geom_sum₂_mul B A (m + 1)
      simpa [Nat.add_sub_add_right, mul_comm (B - A)] using this
    have hW_μ : cpowNorm p (y : ℚ_[p]) (μ + 1 / 2) =
        cpowNorm p (y : ℚ_[p]) (1 / 2) * A ^ m := by
      rw [show μ + 1 / 2 = (1 / 2 : ℂ) + μ by ring, cpowNorm_add hhy0]
      congr 1
      dsimp [A]
      rw [cpowNorm, hynorm, cpow_p_zpow_cpow, ← Complex.cpow_nat_mul]
      congr 1; push_cast; ring
    have hW_ν : cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) =
        cpowNorm p (y : ℚ_[p]) (1 / 2) * B ^ m := by
      rw [show ν + 1 / 2 = (1 / 2 : ℂ) + ν by ring, cpowNorm_add hhy0]
      congr 1
      dsimp [B]
      rw [cpowNorm, hynorm, cpow_p_zpow_cpow, ← Complex.cpow_nat_mul]
      congr 1; push_cast; ring
    simp only [W_sph_diag, W_f0_diag, if_pos hy]
    rw [show -(ν - μ) - 1 = μ - ν - 1 by ring, hsum_AB, hW_μ, hW_ν, normFactor, hps_neg, hps_m1]
    change (1 - A / B) / (1 - q) *
          ((1 - q * B / A) * cpowNorm p (y : ℚ_[p]) (1 / 2) *
            ∑ k ∈ Finset.range (m + 1), B ^ k * A ^ (m - k)) +
        (1 - (1 - A / B) / (1 - q)) * (cpowNorm p (y : ℚ_[p]) (1 / 2) * A ^ m) =
      (1 - q * B / A) / (1 - q) * (cpowNorm p (y : ℚ_[p]) (1 / 2) * B ^ m)
    have hpowA : A ^ (m + 1) = A ^ m * A := pow_succ A m
    have hpowB : B ^ (m + 1) = B ^ m * B := pow_succ B m
    field_simp [hA0, hB0, hq1]
    linear_combination cpowNorm p (y : ℚ_[p]) (1 / 2) * (A - q * B) * hgeom +
      cpowNorm p (y : ℚ_[p]) (1 / 2) * (A - q * B) * (hpowB - hpowA)
  · simp [W_sph_diag, W_f0_diag, hy]

private lemma whittaker_sph_intertwine_diag (μ ν : ℂ) (y : ℚ_[p]ˣ) :
    ((1 - (p : ℂ) ^ (-(μ - ν) - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * W_sph_diag p ν μ y =
      ((1 - (p : ℂ) ^ (μ - ν - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * W_sph_diag p μ ν y := by
  by_cases hy : ‖(y : ℚ_[p])‖ ≤ 1
  · simp only [W_sph_diag, if_pos hy]
    let m : ℕ := (y : ℚ_[p]).valuation.toNat
    have hsym : ∑ k ∈ Finset.range (m + 1),
          (p : ℂ) ^ (-(k : ℂ) * ν - ((m - k : ℕ) : ℂ) * μ) =
        ∑ k ∈ Finset.range (m + 1),
          (p : ℂ) ^ (-(k : ℂ) * μ - ((m - k : ℕ) : ℂ) * ν) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have h1 : m + 1 - 1 - k = m - k := by omega
      have h2 : m - (m - k) = k := by omega
      rw [h1, h2]; congr 1; ring
    rw [hsym, show -(ν - μ) - 1 = μ - ν - 1 by ring]
    ring
  · simp [W_sph_diag, hy]

private lemma jacquetWhittaker_F0_diagMat {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {a b : ℂ} (hre : 0 < (a - b).re) (y : ℚ_[p]ˣ) :
    jacquetWhittaker p ψ (F_0 p b a) (diagMat p y) =
      normFactor p (b - a) * W_sph_diag p a b y +
        (1 - normFactor p (b - a)) * W_f0_diag p a b y := by
  unfold jacquetWhittaker F_0
  have hfun : (fun x : ℚ_[p] =>
      (normFactor p (b - a) * sphericalFlat p a b (weyl p * unipMat p x * diagMat p y) +
        (1 - normFactor p (b - a)) * f0 p a b (weyl p * unipMat p x * diagMat p y)) * ψ (-x)) =
      fun x => normFactor p (b - a) *
          (sphericalFlat p a b (weyl p * unipMat p x * diagMat p y) * ψ (-x)) +
        (1 - normFactor p (b - a)) *
          (f0 p a b (weyl p * unipMat p x * diagMat p y) * ψ (-x)) := by
    ext x; ring
  have hs1 : Integrable (fun x : ℚ_[p] =>
      sphericalFlat p a b (weyl p * unipMat p x * diagMat p y) * ψ (-x)) (padicHaar p) := by
    simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
      (continuous_inPrincipalSeries_weyl_translate (sphericalFlat_flatSection.1 a b) _)
      (integrable_sphericalFlat_translate hre _) (-1)
  have hs2 : Integrable (fun x : ℚ_[p] =>
      f0 p a b (weyl p * unipMat p x * diagMat p y) * ψ (-x)) (padicHaar p) := by
    simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
      (continuous_inPrincipalSeries_weyl_translate (f0_flatSection.1 a b) _)
      (integrable_f0_translate hre _) (-1)
  rw [hfun, integral_add (hs1.const_mul _) (hs2.const_mul _),
    integral_const_mul, integral_const_mul,
    ← jacquetWhittaker_sphericalFlat_diagMat hψ hre,
    ← jacquetWhittaker_f0_diagMat hψ]
  rfl

private lemma whittaker_F_functional_eq_diag {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {f F W : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f)
    (hF : IsNormIntertwineCont p f F) (hW : IsWhittakerCont p ψ f W)
    {a b : ℂ} (hre : 0 < (a - b).re) (y : ℚ_[p]ˣ) :
    ((1 - (p : ℂ) ^ (b - a - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * W b a (diagMat p y) =
      jacquetWhittaker p ψ (F b a) (diagMat p y) := by
  rcases flatSection_decomp hf with ⟨m, s, c, _, _, _, hc_diff, hdecomp⟩
  let F_ex : ℂ → ℂ → GL2 p → ℂ := fun μ ν g =>
    f 0 0 1 * F_sph p μ ν g + ∑ a₀ ∈ s, c a₀ μ ν * F_bigCellCoset p a₀ m μ ν g
  have hF_eq : F = F_ex :=
    isNormIntertwineCont_unique hF (F_of_decomp_isNormIntertwineCont hc_diff hdecomp)
  have hWd := W_diag_of_decomp hψ hc_diff hdecomp
  have hW_diag : W b a (diagMat p y) = W_decomp_diag p ψ (f 0 0 1) m s c b a y :=
    entire_pair_eq_of_re_pos (fun μ ν => W μ ν (diagMat p y))
      (fun μ ν => W_decomp_diag p ψ (f 0 0 1) m s c μ ν y)
      (hW.1 (diagMat p y)) (hWd.1 y)
      (fun μ ν hab => by rw [hW.2 μ ν (diagMat p y) hab, hWd.2 μ ν y hab]) b a
  dsimp only [W_decomp_diag] at hW_diag
  rw [hF_eq]
  have hint_Fsph : Integrable
      (fun x : ℚ_[p] => F_sph p b a (weyl p * unipMat p x * diagMat p y) * ψ (-x))
      (padicHaar p) := by
    have hdom : Integrable (fun x : ℚ_[p] => F_sph p b a (weyl p * unipMat p x * diagMat p y))
        (padicHaar p) := by
      unfold F_sph; exact (integrable_sphericalFlat_translate hre _).const_mul _
    simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
      (continuous_inPrincipalSeries_weyl_translate (isNormIntertwineCont_sphericalFlat.1 b a) _)
      hdom (-1)
  have hint_Fbc : ∀ a₀ ∈ s, Integrable
      (fun x : ℚ_[p] => F_bigCellCoset p a₀ m b a (weyl p * unipMat p x * diagMat p y) * ψ (-x))
      (padicHaar p) := fun a₀ _ => by
    simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
      (continuous_inPrincipalSeries_weyl_translate
        ((isNormIntertwineCont_bigCellCoset a₀ m).1 b a) _)
      (integrable_F_bigCellCoset_swap hre a₀ m (diagMat p y)) (-1)
  have hW_F : jacquetWhittaker p ψ (F_ex b a) (diagMat p y) =
      f 0 0 1 * jacquetWhittaker p ψ (F_sph p b a) (diagMat p y) +
        ∑ a₀ ∈ s, c a₀ b a * jacquetWhittaker p ψ (F_bigCellCoset p a₀ m b a) (diagMat p y) := by
    unfold jacquetWhittaker
    dsimp only [F_ex]
    have hfun : (fun x : ℚ_[p] =>
        (f 0 0 1 * F_sph p b a (weyl p * unipMat p x * diagMat p y) +
          ∑ a₀ ∈ s, c a₀ b a * F_bigCellCoset p a₀ m b a (weyl p * unipMat p x * diagMat p y)) *
          ψ (-x)) =
        fun x => f 0 0 1 * (F_sph p b a (weyl p * unipMat p x * diagMat p y) * ψ (-x)) +
          ∑ a₀ ∈ s, c a₀ b a *
            (F_bigCellCoset p a₀ m b a (weyl p * unipMat p x * diagMat p y) * ψ (-x)) := by
      ext x; rw [add_mul, Finset.sum_mul]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun a₀ _ => by ring
    rw [hfun, integral_add (hint_Fsph.const_mul _)
        (integrable_finsetSum s fun a₀ ha₀ => (hint_Fbc a₀ ha₀).const_mul _),
      integral_const_mul, integral_finsetSum s fun a₀ ha₀ => (hint_Fbc a₀ ha₀).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun a₀ _ => integral_const_mul _ _
  rw [hW_F, hW_diag, mul_add, Finset.mul_sum]
  congr 1
  · have h1 : jacquetWhittaker p ψ (F_sph p b a) (diagMat p y) =
        ((1 - (p : ℂ) ^ (-(b - a) - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * W_sph_diag p a b y := by
      unfold F_sph
      rw [jacquetWhittaker_smul, jacquetWhittaker_sphericalFlat_diagMat hψ hre y]
    rw [h1, whittaker_sph_intertwine_diag b a y]; ring
  · refine Finset.sum_congr rfl fun a₀ _ => ?_
    have hstep : jacquetWhittaker p ψ (F_bigCellCoset p a₀ m b a) (diagMat p y) =
        (p : ℂ) ^ ((m : ℂ) * (a - 1 / 2)) *
          jacquetWhittaker p ψ (F_0 p b a)
            (diagMat p y * (unipMat p (-a₀) * diagMat p (pUnit p m))) := by
      simp only [jacquetWhittaker, F_bigCellCoset, mul_assoc, integral_const_mul, Int.cast_natCast]
    rw [hstep, diagMat_mul_unipMat_mul_diagMat, jacquetWhittaker_unipMat_mul,
      jacquetWhittaker_F0_diagMat hψ hre, whittaker_f0_intertwine_diag b a (y * pUnit p m)]
    ring

private lemma whittaker_F_functional_eq {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {f F W : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f)
    (hF : IsNormIntertwineCont p f F) (hW : IsWhittakerCont p ψ f W) :
    IsWhittakerCont p ψ (fun a b => F b a)
      (fun a b g => ((1 - (p : ℂ) ^ (b - a - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * W b a g) := by
  refine ⟨fun g => ?_, fun a b g hre => ?_⟩
  · have hfst : Differentiable ℂ (fun z : ℂ × ℂ => z.1) := differentiable_fst
    have hsnd : Differentiable ℂ (fun z : ℂ × ℂ => z.2) := differentiable_snd
    simp_rw [div_eq_mul_inv]
    have hnum : Differentiable ℂ (fun z : ℂ × ℂ => 1 - (p : ℂ) ^ (z.2 - z.1 - 1)) :=
      (differentiable_const 1).sub
        (differentiable_p_cpow ((hsnd.sub hfst).sub (differentiable_const 1)))
    exact (hnum.mul (differentiable_const _)).mul ((hW.1 g).comp (hsnd.prodMk hfst))
  · dsimp only
    rcases iwasawa_decomp g with ⟨x, d, y, k, hk, rfl⟩
    let fk : ℂ → ℂ → GL2 p → ℂ := fun μ ν g' => f μ ν (g' * k)
    let Fk : ℂ → ℂ → GL2 p → ℂ := fun μ ν g' => F μ ν (g' * k)
    let Wk : ℂ → ℂ → GL2 p → ℂ := fun μ ν g' => W μ ν (g' * k)
    have hfk : FlatSection p fk := flatSection_right_mul_K hf hk
    have hFk : IsNormIntertwineCont p fk Fk :=
      ⟨fun μ ν => inPrincipalSeries_right_mul (hF.1 μ ν) k,
        fun g' => hF.2.1 (g' * k),
        fun μ ν g' hab => by
          dsimp only [Fk, fk]; rw [hF.2.2 μ ν (g' * k) hab, stdIntertwine_right_mul]⟩
    have hWk : IsWhittakerCont p ψ fk Wk :=
      ⟨fun g' => hW.1 (g' * k),
        fun μ ν g' hab => by
          dsimp only [Wk, fk]; rw [hW.2 μ ν (g' * k) hab, jacquetWhittaker_right_mul]⟩
    have hdiag := whittaker_F_functional_eq_diag hψ hfk hFk hWk hre y
    rw [show unipMat p x * scalarMat p d * diagMat p y * k =
        unipMat p x * (scalarMat p d * (diagMat p y * k)) by group,
      whittaker_unipMat_mul hW, whittaker_scalarMat_mul hf hW,
      jacquetWhittaker_unipMat_mul, jacquetWhittaker_scalarMat_mul ψ (hF.1 b a)]
    have hcomm_sum : a + b = b + a := add_comm a b
    rw [hcomm_sum]
    have hwk_eq : W b a (diagMat p y * k) = Wk b a (diagMat p y) := rfl
    have hfk_eq : jacquetWhittaker p ψ (F b a) (diagMat p y * k) =
        jacquetWhittaker p ψ (Fk b a) (diagMat p y) := (jacquetWhittaker_right_mul ψ _ _ k).symm
    rw [hwk_eq, hfk_eq, ← hdiag]; ring

/-! ### Section 5: Kirillov norms, Plancherel constancy, kernel at `s = -1`, and counterexamples -/

private lemma kirillovNormSq_smul (c : ℂ) (W : GL2 p → ℂ) :
    kirillovNormSq p (fun g => c * W g) = ‖c‖ ^ 2 * kirillovNormSq p W := by
  unfold kirillovNormSq
  have hfun : (fun y : ℚ_[p] => if h : y = 0 then (0 : ℝ) else
      (‖y‖ : ℝ)⁻¹ * ‖c * W (diagMat p (Units.mk0 y h))‖ ^ 2) =
      fun y => ‖c‖ ^ 2 * (if h : y = 0 then (0 : ℝ) else
        (‖y‖ : ℝ)⁻¹ * ‖W (diagMat p (Units.mk0 y h))‖ ^ 2) := by
    ext y
    split_ifs with h
    · ring
    · rw [norm_mul, mul_pow]; ring
  rw [hfun, integral_const_mul]; ring

private lemma kirillovNormSq_of_radial {W : GL2 p → ℂ} {c : ℤ → ℝ}
    (hc_nonneg : ∀ k, 0 ≤ c k)
    (hW_rad : ∀ (k : ℤ) (y : ℚ_[p]ˣ), ‖(y : ℚ_[p])‖ = (p : ℝ) ^ k →
      ‖W (diagMat p y)‖ ^ 2 = c k)
    (hsum : Summable c) :
    kirillovNormSq p W = ∑' k : ℤ, c k := by
  let φ : ℚ_[p] → ℝ := fun y =>
    if h : y = 0 then (0 : ℝ) else (‖y‖ : ℝ)⁻¹ * ‖W (diagMat p (Units.mk0 y h))‖ ^ 2
  have hconst_sph : ∀ k : ℤ, Set.EqOn φ (fun _ => (p : ℝ) ^ (-k) * c k)
      (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) := by
    intro k y hy
    rw [Metric.mem_sphere, dist_zero_right] at hy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hy
      exact ne_of_lt (zpow_pos (p_pos (p := p)) k) hy
    dsimp only [φ]
    rw [dif_neg hy0, hy, ← zpow_neg, hW_rad k (Units.mk0 y hy0) hy]
  have hsph_int : ∀ k : ℤ,
      ∫ y in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k), φ y ∂(padicHaar p) =
        (1 - (p : ℝ)⁻¹) * c k := by
    intro k
    rw [setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet (hconst_sph k),
      setIntegral_const, Measure.real_def, padicHaar_sphere,
      ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) k))
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt (p_gt_one (p := p)))))),
      smul_eq_mul]
    have hmul : (p : ℝ) ^ k * (p : ℝ) ^ (-k) = 1 := by
      rw [← zpow_add₀ (p_ne_zero_real (p := p)), add_neg_cancel, zpow_zero]
    calc (p : ℝ) ^ k * (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ (-k) * c k)
        = ((p : ℝ) ^ k * (p : ℝ) ^ (-k)) * ((1 - (p : ℝ)⁻¹) * c k) := by ring
      _ = (1 - (p : ℝ)⁻¹) * c k := by rw [hmul, one_mul]
  have hint : Integrable φ (padicHaar p) := by
    apply integrable_padic_of_spheres
    · intro k
      exact (integrableOn_const (by rw [padicHaar_sphere]; exact ENNReal.ofReal_ne_top)).congr_fun
        (hconst_sph k).symm (isCompact_sphere _ _).isClosed.measurableSet
    · have hnorm_sph : ∀ k : ℤ,
          ∫ y in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k), ‖φ y‖ ∂(padicHaar p) =
            (1 - (p : ℝ)⁻¹) * c k := by
        intro k
        have hpos_φ : Set.EqOn (fun y => ‖φ y‖) φ (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ k)) := by
          intro y hy
          dsimp only
          rw [hconst_sph k hy, Real.norm_of_nonneg
            (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) _)) (hc_nonneg k))]
        rw [setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet hpos_φ, hsph_int k]
      simp_rw [hnorm_sph]
      exact hsum.mul_left _
  unfold kirillovNormSq
  change ((p : ℝ) / ((p : ℝ) - 1)) * ∫ y, φ y ∂(padicHaar p) = _
  rw [integral_padic_eq_tsum_sphere hint]
  simp_rw [hsph_int]
  rw [tsum_mul_left, ← mul_assoc]
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (p_gt_one (p := p)))
  have hp0 : (p : ℝ) ≠ 0 := p_ne_zero_real (p := p)
  have hcancel : (p : ℝ) / ((p : ℝ) - 1) * (1 - (p : ℝ)⁻¹) = 1 := by
    field_simp [hp1, hp0]
  rw [hcancel, one_mul]

private lemma padic_grid_ball_decomp (R m : ℕ) :
    ∃ s : Finset ℚ_[p],
      (∀ a ∈ s, ‖a‖ ≤ (p : ℝ) ^ (R : ℤ)) ∧
      Set.PairwiseDisjoint (↑s : Set ℚ_[p])
        (fun a => Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))) ∧
      (∀ u : ℚ_[p], ‖u‖ ≤ (p : ℝ) ^ (R : ℤ) →
        ∃ a ∈ s, ‖u - a‖ ≤ (p : ℝ) ^ (-(m : ℤ))) := by
  let e : ℕ → ℚ_[p] := fun j => (p : ℚ_[p]) ^ (-(R : ℤ)) * (j : ℚ_[p])
  let s : Finset ℚ_[p] := (Finset.range (p ^ (R + m))).image e
  refine ⟨s, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨j, _, rfl⟩
    dsimp [e]
    rw [norm_mul, Padic.norm_p_zpow, neg_neg]
    exact mul_le_of_le_one_right (le_of_lt (zpow_pos (p_pos (p := p)) _))
      (PadicInt.norm_le_one (j : ℤ_[p]))
  · intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at ha₁ ha₂
    rcases ha₁ with ⟨j₁, hj₁, rfl⟩
    rcases ha₂ with ⟨j₂, hj₂, rfl⟩
    have hjne : j₁ ≠ j₂ := fun heq => hne (congrArg e heq)
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_closedBall, dist_eq_norm] at hx₁ hx₂
    have hmul : ∀ j : ℕ, ‖(p : ℚ_[p]) ^ (R : ℤ) * x - (j : ℚ_[p])‖ =
        (p : ℝ) ^ (-(R : ℤ)) * ‖x - e j‖ := by
      intro j
      have heq : (p : ℚ_[p]) ^ (R : ℤ) * x - (j : ℚ_[p]) =
          (p : ℚ_[p]) ^ (R : ℤ) * (x - e j) := by
        dsimp [e]
        rw [mul_sub, ← mul_assoc, ← zpow_add₀ (p_ne_zero_padic (p := p)), add_neg_cancel,
          zpow_zero, one_mul]
      rw [heq, norm_mul, Padic.norm_p_zpow]
    have hrad : (p : ℝ) ^ (-(R : ℤ)) * (p : ℝ) ^ (-(m : ℤ)) =
        (p : ℝ) ^ (-((R + m : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (p_ne_zero_real (p := p))]; congr 1; omega
    have h1 : (p : ℚ_[p]) ^ (R : ℤ) * x ∈
        Metric.closedBall (j₁ : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hmul j₁, ← hrad]
      exact mul_le_mul_of_nonneg_left hx₁ (le_of_lt (zpow_pos (p_pos (p := p)) _))
    have h2 : (p : ℚ_[p]) ^ (R : ℤ) * x ∈
        Metric.closedBall (j₂ : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hmul j₂, ← hrad]
      exact mul_le_mul_of_nonneg_left hx₂ (le_of_lt (zpow_pos (p_pos (p := p)) _))
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_closedBall_nat (p := p) (R + m)
        (Finset.mem_coe.mpr hj₁) (Finset.mem_coe.mpr hj₂) hjne) h1 h2
  · intro u hu
    have hpr : (p : ℚ_[p]) ^ (R : ℤ) * u ∈ Metric.closedBall (0 : ℚ_[p]) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Padic.norm_p_zpow]
      calc (p : ℝ) ^ (-(R : ℤ)) * ‖u‖ ≤ (p : ℝ) ^ (-(R : ℤ)) * (p : ℝ) ^ (R : ℤ) :=
            mul_le_mul_of_nonneg_left hu (le_of_lt (zpow_pos (p_pos (p := p)) _))
        _ = 1 := by rw [← zpow_add₀ (p_ne_zero_real (p := p)), neg_add_cancel, zpow_zero]
    rw [closedBall_padic_eq_iUnion_nat (p := p) (R + m), Set.mem_iUnion₂] at hpr
    rcases hpr with ⟨j, hj, hju⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hju
    refine ⟨e j, Finset.mem_image.mpr ⟨j, hj, rfl⟩, ?_⟩
    have heq : u - e j = (p : ℚ_[p]) ^ (-(R : ℤ)) * ((p : ℚ_[p]) ^ (R : ℤ) * u - (j : ℚ_[p])) := by
      dsimp [e]
      rw [mul_sub, ← mul_assoc, ← zpow_add₀ (p_ne_zero_padic (p := p)), neg_add_cancel,
        zpow_zero, one_mul]
    rw [heq, norm_mul, Padic.norm_p_zpow, neg_neg]
    calc (p : ℝ) ^ (R : ℤ) * ‖(p : ℚ_[p]) ^ (R : ℤ) * u - (j : ℚ_[p])‖
        ≤ (p : ℝ) ^ (R : ℤ) * (p : ℝ) ^ (-((R + m : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hju (le_of_lt (zpow_pos (p_pos (p := p)) _))
      _ = (p : ℝ) ^ (-(m : ℤ)) := by
          rw [← zpow_add₀ (p_ne_zero_real (p := p))]; congr 1; omega

private lemma setIntegral_closedBall_eq_unit_add_spheres {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℚ_[p] → E} (hφ : Continuous φ) (R : ℕ) :
    ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)), φ u ∂(padicHaar p) =
      (∫ u in Metric.closedBall (0 : ℚ_[p]) 1, φ u ∂(padicHaar p)) +
        ∑ r ∈ Finset.range R,
          ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)), φ u ∂(padicHaar p) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hsplit := closedBall_eq_closedBall_union_sphere (p := p) ((R + 1 : ℕ) : ℤ)
    have hsub : ((R + 1 : ℕ) : ℤ) - 1 = (R : ℤ) := by omega
    rw [hsub] at hsplit
    have hdisj : Disjoint (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)))
        (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((R + 1 : ℕ) : ℤ))) := by
      simpa [hsub] using disjoint_closedBall_sphere (p := p) ((R + 1 : ℕ) : ℤ)
    rw [hsplit, setIntegral_union hdisj (isCompact_sphere _ _).isClosed.measurableSet
      (hφ.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (hφ.continuousOn.integrableOn_compact (isCompact_sphere _ _)),
      ih, Finset.sum_range_succ, add_assoc]

private lemma continuous_inPrincipalSeries_weyl_unip {μ ν : ℂ} {φ : GL2 p → ℂ}
    (hφ : InPrincipalSeries p μ ν φ) :
    Continuous (fun u : ℚ_[p] => φ (weyl p * unipMat p u)) := by
  simpa only [mul_one] using continuous_inPrincipalSeries_weyl_translate hφ 1

private lemma sphericalFlat_trunc_integral_psi {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    (μ ν : ℂ) (R : ℕ) {y : ℚ_[p]ˣ} (hyR : (p : ℝ) ^ (-(R : ℤ)) < ‖(y : ℚ_[p])‖) :
    cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) *
        ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
          sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
      W_sph_diag p μ ν y := by
  have hcont : Continuous (fun u : ℚ_[p] =>
      sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u)) :=
    (continuous_inPrincipalSeries_weyl_unip (sphericalFlat_flatSection.1 μ ν)).mul
      ((psi_continuous hψ).comp (continuous_const_mul (-(y : ℚ_[p]))))
  rw [setIntegral_closedBall_eq_unit_add_spheres hcont R]
  have hsph : ∀ r : ℕ,
      ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
        sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
      ((p : ℂ) ^ ((((r + 1 : ℕ) : ℤ) : ℂ) * (-(μ - ν) - 1))) *
        ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
          ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) := by
    intro r
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet fun u hu => ?_
    rw [Metric.mem_sphere, dist_zero_right] at hu
    rw [sphericalFlat_weyl_unipMat, hu,
      max_eq_right (one_le_zpow₀ (le_of_lt (p_gt_one (p := p))) (by omega)), cpow_p_zpow_cpow]
  have hunit : ∫ u in Metric.closedBall (0 : ℚ_[p]) 1,
      sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
      if ‖(y : ℚ_[p])‖ ≤ 1 then 1 else 0 := by
    have hcongr : Set.EqOn
        (fun u => sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-(y : ℚ_[p]) * u))
        (fun u => ψ (-(y : ℚ_[p]) * u)) (Metric.closedBall (0 : ℚ_[p]) 1) := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      dsimp only
      rw [sphericalFlat_weyl_unipMat, max_eq_left hu, Complex.ofReal_one, Complex.one_cpow, one_mul]
    rw [setIntegral_congr_fun measurableSet_closedBall hcongr,
      show (1 : ℝ) = (p : ℝ) ^ (0 : ℤ) by simp, integral_closedBall_psi hψ 0 (y : ℚ_[p])]
    simp
  simp_rw [hsph, hunit]
  by_cases hy : ‖(y : ℚ_[p])‖ ≤ 1
  · have hhy0 : (y : ℚ_[p]) ≠ 0 := Units.ne_zero y
    have hv_nonneg : 0 ≤ (y : ℚ_[p]).valuation := by
      rw [Padic.norm_eq_zpow_neg_valuation hhy0] at hy
      have := (zpow_le_one_iff_right₀ (p_gt_one (p := p))).mp hy
      omega
    let m : ℕ := (y : ℚ_[p]).valuation.toNat
    have hm : (m : ℤ) = (y : ℚ_[p]).valuation := Int.toNat_of_nonneg hv_nonneg
    have hynorm : ‖(y : ℚ_[p])‖ = (p : ℝ) ^ (-(m : ℤ)) := by
      rw [Padic.norm_eq_zpow_neg_valuation hhy0, hm]
    have hm_lt : m < R := by
      rw [hynorm, zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))] at hyR
      omega
    have hsub_sum : ∑ r ∈ Finset.range R,
          ((p : ℂ) ^ ((((r + 1 : ℕ) : ℤ) : ℂ) * (-(μ - ν) - 1))) *
            ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
              ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
        ∑ r ∈ Finset.range (m + 1),
          ((p : ℂ) ^ ((((r + 1 : ℕ) : ℤ) : ℂ) * (-(μ - ν) - 1))) *
            ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
              ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot => ?_
      rw [Finset.mem_range] at hr hnot
      rw [integral_sphere_psi hψ ((r + 1 : ℕ) : ℤ) (y : ℚ_[p]), hynorm]
      have h1 : ¬ (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
        rw [zpow_le_zpow_iff_right₀ (p_gt_one (p := p))]; omega
      have h2 : ¬ (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-(((r + 1 : ℕ) : ℤ) - 1)) := by
        rw [zpow_le_zpow_iff_right₀ (p_gt_one (p := p))]; omega
      rw [if_neg h1, if_neg h2, sub_self, mul_zero]
    rw [if_pos hy, hsub_sum]
    have hterm_r : ∀ r ∈ Finset.range (m + 1),
        ((p : ℂ) ^ ((((r + 1 : ℕ) : ℤ) : ℂ) * (-(μ - ν) - 1))) *
          ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
            ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
        (if r < m then (p : ℂ) ^ (-((r + 1 : ℕ) : ℂ) * (μ - ν)) else 0) -
          (p : ℂ) ^ (-(μ - ν) - 1) * (p : ℂ) ^ (-(r : ℂ) * (μ - ν)) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [integral_sphere_psi hψ ((r + 1 : ℕ) : ℤ) (y : ℚ_[p]), hynorm]
      have h2 : (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-(((r + 1 : ℕ) : ℤ) - 1)) :=
        (zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)
      rw [if_pos h2]
      have hiff : (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ↔ r < m := by
        rw [zpow_le_zpow_iff_right₀ (p_gt_one (p := p))]; omega
      simp only [hiff, mul_sub]
      congr 1
      · split_ifs
        · rw [Complex.ofReal_natCast, ← Complex.cpow_intCast,
            ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
          congr 1; push_cast; ring
        · rw [mul_zero]
      · rw [Complex.ofReal_natCast, ← Complex.cpow_intCast,
          ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)),
          ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
        congr 1; push_cast; ring
    have hshift : 1 + ∑ r ∈ Finset.range (m + 1),
          (if r < m then (p : ℂ) ^ (-((r + 1 : ℕ) : ℂ) * (μ - ν)) else 0) =
        ∑ k ∈ Finset.range (m + 1), (p : ℂ) ^ (-(k : ℂ) * (μ - ν)) := by
      rw [Finset.sum_range_succ, if_neg (lt_irrefl m), add_zero]
      have hsub : ∑ r ∈ Finset.range m,
            (if r < m then (p : ℂ) ^ (-((r + 1 : ℕ) : ℂ) * (μ - ν)) else 0) =
          ∑ r ∈ Finset.range m, (p : ℂ) ^ (-((r + 1 : ℕ) : ℂ) * (μ - ν)) :=
        Finset.sum_congr rfl fun r hr => by rw [if_pos (Finset.mem_range.mp hr)]
      rw [hsub, Finset.sum_range_succ']
      simp [add_comm]
    have heval : 1 + ∑ r ∈ Finset.range (m + 1),
          ((p : ℂ) ^ ((((r + 1 : ℕ) : ℤ) : ℂ) * (-(μ - ν) - 1))) *
            ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
              ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) =
        (1 - (p : ℂ) ^ (-(μ - ν) - 1)) *
          ∑ k ∈ Finset.range (m + 1), (p : ℂ) ^ (-(k : ℂ) * (μ - ν)) := by
      rw [Finset.sum_congr rfl hterm_r, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination hshift
    rw [heval, W_sph_diag, if_pos hy]
    have hyn : cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) =
        cpowNorm p (y : ℚ_[p]) (1 / 2) * (p : ℂ) ^ (-(m : ℂ) * ν) := by
      rw [show ν + 1 / 2 = (1 / 2 : ℂ) + ν by ring, cpowNorm_add hhy0]
      congr 1
      simp only [cpowNorm, hynorm, cpow_p_zpow_cpow, Int.cast_neg, Int.cast_natCast]
    rw [hyn]
    dsimp only
    calc cpowNorm p (y : ℚ_[p]) (1 / 2) * (p : ℂ) ^ (-(m : ℂ) * ν) *
          ((1 - (p : ℂ) ^ (-(μ - ν) - 1)) *
            ∑ k ∈ Finset.range (m + 1), (p : ℂ) ^ (-(k : ℂ) * (μ - ν)))
        = (1 - (p : ℂ) ^ (-(μ - ν) - 1)) * cpowNorm p (y : ℚ_[p]) (1 / 2) *
            ((p : ℂ) ^ (-(m : ℂ) * ν) *
              ∑ k ∈ Finset.range (m + 1), (p : ℂ) ^ (-(k : ℂ) * (μ - ν))) := by ring
      _ = (1 - (p : ℂ) ^ (-(μ - ν) - 1)) * cpowNorm p (y : ℚ_[p]) (1 / 2) *
            ∑ k ∈ Finset.range (m + 1),
              (p : ℂ) ^ (-(k : ℂ) * μ - ((m - k : ℕ) : ℂ) * ν) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
          congr 1
          have hkm : ((m - k : ℕ) : ℂ) = (m : ℂ) - (k : ℂ) := Nat.cast_sub (by omega)
          rw [hkm]; ring
  · rw [if_neg hy, zero_add, W_sph_diag, if_neg hy]
    have h0 : ∑ r ∈ Finset.range R,
          ((p : ℂ) ^ ((((r + 1 : ℕ) : ℤ) : ℂ) * (-(μ - ν) - 1))) *
            ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
              ψ (-(y : ℚ_[p]) * u) ∂(padicHaar p) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [integral_sphere_psi hψ ((r + 1 : ℕ) : ℤ) (y : ℚ_[p])]
      have h1 : ¬ ‖(y : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := fun hle =>
        hy (le_trans hle (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega)))
      have h2 : ¬ ‖(y : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(((r + 1 : ℕ) : ℤ) - 1)) := fun hle =>
        hy (le_trans hle (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega)))
      rw [if_neg h1, if_neg h2, sub_self, mul_zero]
    rw [h0, mul_zero]

private lemma flatSection_weyl_norm_eq_zero {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f)
    {μ ν : ℂ} (hμ : μ.re = 0) (hν : ν.re = 0) (u : ℚ_[p]) :
    ‖f μ ν (weyl p * unipMat p u)‖ = ‖f 0 0 (weyl p * unipMat p u)‖ := by
  by_cases hu : ‖u‖ ≤ 1
  · rw [hf.2 μ ν 0 0 _ (isInK_mul isInK_weyl (isInK_unipMat hu))]
  · have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; exact hu zero_le_one
    have hk : IsInK p (lowerUnip p u⁻¹) := isInK_lowerUnip (by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hu))
    rw [weyl_mul_unipMat_eq_borel_lowerUnip hu0,
      (hf.1 μ ν).1 _ _ (borelMat_isBorel _ _ _),
      (hf.1 0 0).1 _ _ (borelMat_isBorel _ _ _),
      hf.2 μ ν 0 0 _ hk]
    simp only [borelMat_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_inv_eq_inv_val, Units.val_mk0, cpowNorm_inv, norm_mul]
    rw [norm_cpowNorm hu0, norm_cpowNorm hu0, norm_cpowNorm hu0, norm_cpowNorm hu0]
    simp [hμ, hν]

private lemma flatSection_weyl_norm_sq_integrable {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) :
    Integrable (fun u : ℚ_[p] => ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2) (padicHaar p) := by
  rcases flatSection_uniform_level hf with ⟨m, hm1, hinv⟩
  have hcont : Continuous (fun u : ℚ_[p] => ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2) :=
    ((continuous_inPrincipalSeries_weyl_unip (hf.1 0 0)).norm).pow 2
  have htail : ∀ u : ℚ_[p], (p : ℝ) ^ (m : ℤ) ≤ ‖u‖ →
      ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2 = ‖f 0 0 1‖ ^ 2 * ‖u‖ ^ (-2 : ℤ) := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu
      exact not_lt_of_ge hu (zpow_pos (p_pos (p := p)) _)
    have hlow : IsInCongSub p m (lowerUnip p u⁻¹) := by
      apply isInCongSub_lowerUnip
      rw [norm_inv, zpow_neg]
      exact (inv_le_inv₀ (norm_pos_iff.mpr hu0) (zpow_pos (p_pos (p := p)) _)).mpr hu
    rw [weyl_mul_unipMat_eq_borel_lowerUnip hu0, (hf.1 0 0).1 _ _ (borelMat_isBorel _ _ _),
      show lowerUnip p u⁻¹ = 1 * lowerUnip p u⁻¹ from (one_mul _).symm, hinv 0 0 1 _ hlow]
    simp only [borelMat_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_inv_eq_inv_val, Units.val_mk0, cpowNorm_inv, norm_mul]
    rw [norm_cpowNorm hu0, norm_cpowNorm hu0]
    have hre1 : (-(0 + 1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by simp
    have hre2 : (0 - 1 / 2 : ℂ).re = -(1 / 2 : ℝ) := by simp
    rw [hre1, hre2, ← Real.rpow_add (norm_pos_iff.mpr hu0),
      show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, mul_pow,
      inv_pow, mul_comm, zpow_neg, zpow_two]
    ring
  apply integrable_padic_of_spheres
  · intro k; exact hcont.continuousOn.integrableOn_compact (isCompact_sphere _ _)
  · rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · rw [← summable_nat_add_iff m]
      have hterm : ∀ n : ℕ,
          ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((n + m : ℕ) : ℤ)),
            ‖‖f 0 0 (weyl p * unipMat p u)‖ ^ 2‖ ∂(padicHaar p) =
          (‖f 0 0 1‖ ^ 2 * (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(m : ℤ))) * ((p : ℝ)⁻¹) ^ n := by
        intro n
        have hconst : Set.EqOn (fun u => ‖‖f 0 0 (weyl p * unipMat p u)‖ ^ 2‖)
            (fun _ => ‖f 0 0 1‖ ^ 2 * ((p : ℝ) ^ ((n + m : ℕ) : ℤ)) ^ (-2 : ℤ))
            (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((n + m : ℕ) : ℤ))) := by
          intro u hu
          rw [Metric.mem_sphere, dist_zero_right] at hu
          dsimp only
          rw [Real.norm_of_nonneg (sq_nonneg _), htail u (by
            rw [hu]; exact (zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)), hu]
        rw [setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet hconst,
          setIntegral_const, Measure.real_def, padicHaar_sphere,
          ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) _))
            (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt (p_gt_one (p := p)))))),
          smul_eq_mul]
        have hpow : (p : ℝ) ^ ((n + m : ℕ) : ℤ) * (((p : ℝ) ^ ((n + m : ℕ) : ℤ)) ^ (-2 : ℤ)) =
            (p : ℝ) ^ (-(m : ℤ)) * ((p : ℝ)⁻¹) ^ n := by
          rw [← zpow_mul, ← zpow_add₀ (p_ne_zero_real (p := p)), ← zpow_natCast ((p : ℝ)⁻¹) n,
            inv_zpow, ← zpow_neg, ← zpow_add₀ (p_ne_zero_real (p := p))]
          congr 1; omega
        calc (p : ℝ) ^ ((n + m : ℕ) : ℤ) * (1 - (p : ℝ)⁻¹) *
              (‖f 0 0 1‖ ^ 2 * ((p : ℝ) ^ ((n + m : ℕ) : ℤ)) ^ (-2 : ℤ))
            = ‖f 0 0 1‖ ^ 2 * (1 - (p : ℝ)⁻¹) *
              ((p : ℝ) ^ ((n + m : ℕ) : ℤ) * (((p : ℝ) ^ ((n + m : ℕ) : ℤ)) ^ (-2 : ℤ))) := by ring
          _ = ‖f 0 0 1‖ ^ 2 * (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ (-(m : ℤ)) * ((p : ℝ)⁻¹) ^ n) := by
              rw [hpow]
          _ = _ := by ring
      simp_rw [hterm]
      exact (summable_geometric_of_lt_one (inv_nonneg.mpr (le_of_lt (p_pos (p := p))))
        (inv_lt_one_of_one_lt₀ (p_gt_one (p := p)))).mul_left _
    · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℚ_[p]) 1).exists_bound_of_continuousOn
        hcont.continuousOn
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (f := fun n : ℕ => M * (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ n) (fun n => ?_)
        ((summable_geometric_of_lt_one (inv_nonneg.mpr (le_of_lt (p_pos (p := p))))
          (inv_lt_one_of_one_lt₀ (p_gt_one (p := p)))).mul_left _)
      calc ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ))),
            ‖‖f 0 0 (weyl p * unipMat p u)‖ ^ 2‖ ∂(padicHaar p)
          ≤ ∫ _ in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ (-(n : ℤ))), M ∂(padicHaar p) := by
            refine setIntegral_mono_on
              (hcont.norm.continuousOn.integrableOn_compact (isCompact_sphere _ _))
              (integrableOn_const (by rw [padicHaar_sphere]; exact ENNReal.ofReal_ne_top))
              (isCompact_sphere _ _).isClosed.measurableSet fun u hu => ?_
            apply hM u
            rw [Metric.mem_closedBall, dist_zero_right]
            rw [Metric.mem_sphere, dist_zero_right] at hu
            rw [hu]
            exact zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega)
        _ = M * (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ n := by
            rw [setIntegral_const, Measure.real_def, padicHaar_sphere,
              ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) _))
                (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt (p_gt_one (p := p)))))),
              smul_eq_mul, zpow_neg, zpow_natCast, ← inv_pow]
            ring

private lemma flatSection_weyl_unip_const_on_coset {f : ℂ → ℂ → GL2 p → ℂ}
    {m : ℕ} {s : Finset ℚ_[p]} {c : ℚ_[p] → ℂ → ℂ → ℂ} (hm1 : 1 ≤ m)
    (hdecomp : ∀ μ ν g, f μ ν g = f 0 0 1 * sphericalFlat p μ ν g +
      ∑ a ∈ s, c a μ ν * bigCellCoset p a m μ ν g)
    (μ ν : ℂ) {b₀ u : ℚ_[p]} (hub₀ : ‖u - b₀‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    f μ ν (weyl p * unipMat p b₀) = f μ ν (weyl p * unipMat p u) := by
  have hsph : sphericalFlat p μ ν (weyl p * unipMat p b₀) =
      sphericalFlat p μ ν (weyl p * unipMat p u) := by
    rw [sphericalFlat_weyl_unipMat, sphericalFlat_weyl_unipMat]
    have hmax : max (1 : ℝ) ‖b₀‖ = max (1 : ℝ) ‖u‖ := by
      by_cases hb1 : ‖b₀‖ ≤ 1
      · have hu1 : ‖u‖ ≤ 1 := by
          rw [show u = b₀ + (u - b₀) by ring]
          exact le_trans (padic_norm_add_le_max _ _) (max_le hb1 (le_trans hub₀
            (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega))))
        rw [max_eq_left hb1, max_eq_left hu1]
      · push Not at hb1
        have hlt : ‖u - b₀‖ < ‖b₀‖ := lt_of_le_of_lt hub₀ (lt_of_le_of_lt
          (zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) (by omega)) hb1)
        have hnu : ‖u‖ = ‖b₀‖ := by
          rw [show u = b₀ + (u - b₀) by ring, padic_norm_add_eq_left hlt]
        rw [hnu]
    rw [hmax]
  have hbc : ∀ a ∈ s, bigCellCoset p a m μ ν (weyl p * unipMat p b₀) =
      bigCellCoset p a m μ ν (weyl p * unipMat p u) := fun a _ => by
    rw [bigCellCoset_weyl_unipMat, bigCellCoset_weyl_unipMat]
    have hiff : ‖b₀ - a‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ↔ ‖u - a‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
      constructor
      · intro hle
        rw [show u - a = (u - b₀) + (b₀ - a) by ring]
        exact le_trans (padic_norm_add_le_max _ _) (max_le hub₀ hle)
      · intro hle
        rw [show b₀ - a = -(u - b₀) + (u - a) by ring]
        exact le_trans (padic_norm_add_le_max _ _) (max_le (by rw [norm_neg]; exact hub₀) hle)
    simp only [hiff]
  rw [hdecomp μ ν _, hdecomp μ ν _, hsph]
  rw [Finset.sum_congr rfl fun a ha => by rw [hbc a ha]]

private lemma flatSection_weyl_norm_trunc_bound {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f)
    {m : ℕ} {s : Finset ℚ_[p]} {c : ℚ_[p] → ℂ → ℂ → ℂ}
    (hdecomp : ∀ μ ν g, f μ ν g = f 0 0 1 * sphericalFlat p μ ν g +
      ∑ a ∈ s, c a μ ν * bigCellCoset p a m μ ν g)
    {μ ν : ℂ} (hμ : μ.re = 0) (hν : ν.re = 0) {C₁ : ℝ}
    (hC₁_ge : (∫ u in Metric.closedBall (0 : ℚ_[p]) 1,
        ‖f μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p)) +
        ∑ a ∈ s, ‖c a μ ν‖ * (p : ℝ) ^ (-(m : ℤ)) ≤ C₁) (R : ℕ) :
    ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
        ‖f μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) ≤
      C₁ + ‖f 0 0 1‖ * (R : ℝ) := by
  have hcont_f : Continuous (fun u : ℚ_[p] => f μ ν (weyl p * unipMat p u)) :=
    continuous_inPrincipalSeries_weyl_unip (hf.1 μ ν)
  rw [setIntegral_closedBall_eq_unit_add_spheres hcont_f.norm R]
  have hbound_r : ∀ r ∈ Finset.range R,
      ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
        ‖f μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) ≤
      ‖f 0 0 1‖ +
        ∑ a ∈ s, ‖c a μ ν‖ *
          ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
            ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) := by
    intro r _
    have hle_pt : ∀ u ∈ Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
        ‖f μ ν (weyl p * unipMat p u)‖ ≤
          ‖f 0 0 1‖ * (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) +
          ∑ a ∈ s, ‖c a μ ν‖ * ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖ := by
      intro u hu
      rw [Metric.mem_sphere, dist_zero_right] at hu
      rw [hdecomp μ ν _]
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · rw [norm_mul, sphericalFlat_weyl_unipMat, hu,
          max_eq_right (one_le_zpow₀ (le_of_lt (p_gt_one (p := p))) (by omega)),
          Complex.norm_cpow_eq_rpow_re_of_pos (zpow_pos (p_pos (p := p)) _)]
        have hre : (-(μ - ν) - 1).re = -1 := by simp [hμ, hν]
        rw [hre, Real.rpow_neg_one, ← zpow_neg]
      · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_mul]
    have hint_bc_sph : ∀ a ∈ s, IntegrableOn
        (fun u => ‖c a μ ν‖ * ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖)
        (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ))) (padicHaar p) := fun a _ =>
      ((continuous_inPrincipalSeries_weyl_unip
          (bigCellCoset_inPrincipalSeries a m μ ν)).norm.continuousOn.integrableOn_compact
        (isCompact_sphere _ _)).const_mul _
    have hconst_int : IntegrableOn
        (fun _ : ℚ_[p] => ‖f 0 0 1‖ * (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)))
        (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ))) (padicHaar p) :=
      integrableOn_const (by rw [padicHaar_sphere]; exact ENNReal.ofReal_ne_top)
    calc ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
            ‖f μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p)
        ≤ ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
            (‖f 0 0 1‖ * (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) +
              ∑ a ∈ s, ‖c a μ ν‖ * ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖)
            ∂(padicHaar p) := by
          refine setIntegral_mono_on
            (hcont_f.norm.continuousOn.integrableOn_compact (isCompact_sphere _ _))
            (hconst_int.add (integrable_finsetSum s fun a ha => hint_bc_sph a ha))
            (isCompact_sphere _ _).isClosed.measurableSet hle_pt
      _ = (∫ _ in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
            ‖f 0 0 1‖ * (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ∂(padicHaar p)) +
          ∑ a ∈ s, ‖c a μ ν‖ *
            ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
              ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) := by
          rw [integral_add hconst_int (integrable_finsetSum s fun a ha => hint_bc_sph a ha),
            integral_finsetSum s fun a ha => hint_bc_sph a ha]
          congr 1; exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
      _ ≤ ‖f 0 0 1‖ + ∑ a ∈ s, ‖c a μ ν‖ *
            ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
              ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) := by
          refine add_le_add ?_ le_rfl
          rw [setIntegral_const, Measure.real_def, padicHaar_sphere,
            ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) _))
              (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt (p_gt_one (p := p)))))),
            smul_eq_mul]
          have h1 : (p : ℝ) ^ ((r + 1 : ℕ) : ℤ) * (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) = 1 := by
            rw [← zpow_add₀ (p_ne_zero_real (p := p)), add_neg_cancel, zpow_zero]
          have h2 : 1 - (p : ℝ)⁻¹ ≤ 1 := by
            linarith [inv_pos.mpr (p_pos (p := p))]
          calc (p : ℝ) ^ ((r + 1 : ℕ) : ℤ) * (1 - (p : ℝ)⁻¹) *
                (‖f 0 0 1‖ * (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ)))
              = ‖f 0 0 1‖ * (1 - (p : ℝ)⁻¹) *
                ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ) * (p : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) := by ring
            _ = ‖f 0 0 1‖ * (1 - (p : ℝ)⁻¹) := by rw [h1, mul_one]
            _ ≤ ‖f 0 0 1‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
            _ = ‖f 0 0 1‖ := mul_one _
  have hsum_le : ∑ r ∈ Finset.range R,
        ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
          ‖f μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) ≤
      ‖f 0 0 1‖ * (R : ℝ) + ∑ a ∈ s, ‖c a μ ν‖ * (p : ℝ) ^ (-(m : ℤ)) := by
    calc ∑ r ∈ Finset.range R,
          ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
            ‖f μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p)
        ≤ ∑ r ∈ Finset.range R, (‖f 0 0 1‖ +
            ∑ a ∈ s, ‖c a μ ν‖ *
              ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
                ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p)) :=
          Finset.sum_le_sum hbound_r
      _ = ‖f 0 0 1‖ * (R : ℝ) + ∑ a ∈ s, ‖c a μ ν‖ *
            ∑ r ∈ Finset.range R,
              ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
                ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_comm (R : ℝ), Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ‖f 0 0 1‖ * (R : ℝ) + ∑ a ∈ s, ‖c a μ ν‖ * (p : ℝ) ^ (-(m : ℤ)) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          have hbc_cont : Continuous (fun u : ℚ_[p] =>
              ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖) :=
            (continuous_inPrincipalSeries_weyl_unip (bigCellCoset_inPrincipalSeries a m μ ν)).norm
          have hbc_tot := setIntegral_closedBall_eq_unit_add_spheres hbc_cont R
          have hbc_full : ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
                ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) ≤
              (p : ℝ) ^ (-(m : ℤ)) := by
            have hfun_bc : (fun u => ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖) =
                (Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))).indicator (fun _ => (1 : ℝ)) := by
              ext u; rw [bigCellCoset_weyl_unipMat, Set.indicator_apply,
                Metric.mem_closedBall, dist_eq_norm]; split_ifs <;> simp
            rw [hfun_bc]
            have hfin_a : padicHaar p (Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))) ≠ ⊤ := by
              rw [padicHaar_closedBall_center]; exact ENNReal.ofReal_ne_top
            calc ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
                    (Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))).indicator (fun _ => (1 : ℝ)) u
                    ∂(padicHaar p)
                ≤ ∫ u, (Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))).indicator
                    (fun _ => (1 : ℝ)) u ∂(padicHaar p) := by
                  apply setIntegral_le_integral
                  · exact (integrableOn_const hfin_a).integrable_indicator measurableSet_closedBall
                  · exact Filter.Eventually.of_forall fun u =>
                      Set.indicator_nonneg (fun _ _ => zero_le_one) u
              _ = (p : ℝ) ^ (-(m : ℤ)) := by
                  rw [integral_indicator measurableSet_closedBall, setIntegral_const,
                    Measure.real_def, padicHaar_closedBall_center,
                    ENNReal.toReal_ofReal (le_of_lt (zpow_pos (p_pos (p := p)) _)),
                    smul_eq_mul, mul_one]
          linarith [integral_nonneg (μ := (padicHaar p).restrict
            (Metric.closedBall (0 : ℚ_[p]) 1))
            (f := fun u => ‖bigCellCoset p a m μ ν (weyl p * unipMat p u)‖)
            (fun _ => norm_nonneg _)]
  linarith

private lemma flatSection_plancherel_trunc {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {f W : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) (hW : IsWhittakerCont p ψ f W)
    {μ ν : ℂ} (hμ : μ.re = 0) (hν : ν.re = 0) :
    ∃ (m : ℕ) (C₁ : ℝ), 1 ≤ m ∧ 0 ≤ C₁ ∧
      ∀ R : ℕ, m ≤ R →
        (∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
            ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2 ∂(padicHaar p)) -
          (p : ℝ) ^ (-(R : ℤ)) * (C₁ + ‖f 0 0 1‖ * (R : ℝ)) ^ 2 ≤
          ∫ y in (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(R : ℤ))))ᶜ,
            (if h : y = 0 then (0 : ℝ) else
              (‖y‖ : ℝ)⁻¹ * ‖W μ ν (diagMat p (Units.mk0 y h))‖ ^ 2) ∂(padicHaar p) ∧
        (∫ y in (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(R : ℤ))))ᶜ,
            (if h : y = 0 then (0 : ℝ) else
              (‖y‖ : ℝ)⁻¹ * ‖W μ ν (diagMat p (Units.mk0 y h))‖ ^ 2) ∂(padicHaar p)) ≤
          ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
            ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2 ∂(padicHaar p) := by
  rcases flatSection_decomp hf with ⟨m, s, c, hm1, hnorm_s, _, hc_diff, hdecomp⟩
  have hWd := W_diag_of_decomp hψ hc_diff hdecomp
  have hW_diag : ∀ y : ℚ_[p]ˣ, W μ ν (diagMat p y) =
      f 0 0 1 * W_sph_diag p μ ν y +
        ∑ a ∈ s, c a μ ν * (cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) * ψ (-(y : ℚ_[p]) * a) *
          (if ‖(y : ℚ_[p])‖ ≤ (p : ℝ) ^ (m : ℤ) then ((p : ℝ) ^ (-(m : ℤ)) : ℂ) else 0)) := by
    intro y
    have heq := entire_pair_eq_of_re_pos (fun a b => W a b (diagMat p y))
      (fun a b => W_decomp_diag p ψ (f 0 0 1) m s c a b y)
      (hW.1 (diagMat p y)) (hWd.1 y)
      (fun a b hab => by rw [hW.2 a b (diagMat p y) hab, hWd.2 a b y hab]) μ ν
    rw [heq]
    dsimp only [W_decomp_diag]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [bigCellCoset_diag_eq_W_f0 a m μ ν y]
  have hC1_ex : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∫ u in Metric.closedBall (0 : ℚ_[p]) 1, ‖f μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) +
        ∑ a ∈ s, ‖c a μ ν‖ * (p : ℝ) ^ (-(m : ℤ)) ≤ C₁ :=
    ⟨‖f 0 0 1‖ + ∑ a ∈ s, ‖c a μ ν‖ * (p : ℝ) ^ (-(m : ℤ)) +
      ∫ u in Metric.closedBall (0 : ℚ_[p]) 1, ‖f μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p),
      add_nonneg (add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
          (le_of_lt (zpow_pos (p_pos (p := p)) _))))
        (integral_nonneg fun _ => norm_nonneg _),
      by linarith [norm_nonneg (f 0 0 1)]⟩
  rcases hC1_ex with ⟨C₁, hC₁_nn, hC₁_ge⟩
  refine ⟨m, C₁, hm1, hC₁_nn, fun R hRm => ?_⟩
  rcases padic_grid_ball_decomp (p := p) R m with ⟨t, hnorm_t, hdisj_t, hcov_t⟩
  let φ : ℚ_[p] → ℂ := fun u =>
    ∑ b ∈ t, f μ ν (weyl p * unipMat p b) *
      (Metric.closedBall b ((p : ℝ) ^ (-(m : ℤ)))).indicator (fun _ => (1 : ℂ)) u
  let φhat : ℚ_[p] → ℂ := fun y => ∫ u, φ u * ψ (-y * u) ∂(padicHaar p)
  have hφ_eq : ∀ u : ℚ_[p], φ u =
      (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ))).indicator
        (fun v => f μ ν (weyl p * unipMat p v)) u := by
    intro u
    by_cases hu : ‖u‖ ≤ (p : ℝ) ^ (R : ℤ)
    · rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu)]
      rcases hcov_t u hu with ⟨b₀, hb₀, hub₀⟩
      have huniq : ∀ b ∈ t, u ∈ Metric.closedBall b ((p : ℝ) ^ (-(m : ℤ))) → b = b₀ := by
        intro b hb hub
        by_contra hne
        exact Set.disjoint_left.mp
          (hdisj_t (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hb₀) hne) hub
          (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hub₀)
      dsimp only [φ]
      rw [Finset.sum_eq_single b₀]
      · rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hub₀), mul_one]
        exact flatSection_weyl_unip_const_on_coset hm1 hdecomp μ ν hub₀
      · intro b hb hne
        have hnot : u ∉ Metric.closedBall b ((p : ℝ) ^ (-(m : ℤ))) :=
          fun hub => hne (huniq b hb hub)
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · intro hnot; exact absurd hb₀ hnot
    · rw [Set.indicator_of_notMem (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu)]
      dsimp only [φ]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hnot : u ∉ Metric.closedBall b ((p : ℝ) ^ (-(m : ℤ))) := by
        intro hub
        rw [Metric.mem_closedBall, dist_eq_norm] at hub
        apply hu
        rw [show u = b + (u - b) by ring]
        exact le_trans (padic_norm_add_le_max _ _)
          (max_le (hnorm_t b hb) (le_trans hub
            ((zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega))))
      rw [Set.indicator_of_notMem hnot, mul_zero]
  have hplanch := plancherel_coset_sum hψ t id (fun b => f μ ν (weyl p * unipMat p b)) m hdisj_t
  change ∫ y, ‖φhat y‖ ^ 2 ∂(padicHaar p) = ∫ u, ‖φ u‖ ^ 2 ∂(padicHaar p) at hplanch
  have hrhs_pl : ∫ u, ‖φ u‖ ^ 2 ∂(padicHaar p) =
      ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
        ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2 ∂(padicHaar p) := by
    have hsq : (fun u => ‖φ u‖ ^ 2) =
        (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ))).indicator
          (fun u => ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2) := by
      ext u
      rw [hφ_eq u, Set.indicator_apply, Set.indicator_apply]
      split_ifs
      · rw [flatSection_weyl_norm_eq_zero hf hμ hν u]
      · simp
    rw [hsq, integral_indicator measurableSet_closedBall]
  have hφhat_eq_W : ∀ (y : ℚ_[p]) (hy : y ≠ 0), (p : ℝ) ^ (-(R : ℤ)) < ‖y‖ →
      ‖φhat y‖ ^ 2 = (‖y‖ : ℝ)⁻¹ * ‖W μ ν (diagMat p (Units.mk0 y hy))‖ ^ 2 := by
    intro y hy hyR
    let yu : ℚ_[p]ˣ := Units.mk0 y hy
    have hhat : cpowNorm p y (ν + 1 / 2) * φhat y = W μ ν (diagMat p yu) := by
      dsimp only [φhat]
      have hfun : (fun u => φ u * ψ (-y * u)) =
          (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ))).indicator
            (fun u => f μ ν (weyl p * unipMat p u) * ψ (-y * u)) := by
        ext u; rw [hφ_eq u, Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp
      rw [hfun, integral_indicator measurableSet_closedBall]
      have hdec : (fun u => f μ ν (weyl p * unipMat p u) * ψ (-y * u)) =
          fun u => f 0 0 1 * (sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-y * u)) +
            ∑ a ∈ s, c a μ ν * (bigCellCoset p a m μ ν (weyl p * unipMat p u) * ψ (-y * u)) := by
        ext u; rw [hdecomp μ ν _, add_mul, Finset.sum_mul]; congr 1
        · ring
        · exact Finset.sum_congr rfl fun a _ => by ring
      have hcont_sph : Continuous (fun u : ℚ_[p] =>
          sphericalFlat p μ ν (weyl p * unipMat p u) * ψ (-y * u)) :=
        (continuous_inPrincipalSeries_weyl_unip (sphericalFlat_flatSection.1 μ ν)).mul
          ((psi_continuous hψ).comp (continuous_const_mul (-y)))
      have hcont_bc : ∀ a ∈ s, Continuous (fun u : ℚ_[p] =>
          bigCellCoset p a m μ ν (weyl p * unipMat p u) * ψ (-y * u)) := fun a _ =>
        (continuous_inPrincipalSeries_weyl_unip (bigCellCoset_inPrincipalSeries a m μ ν)).mul
          ((psi_continuous hψ).comp (continuous_const_mul (-y)))
      have hsph_tr := sphericalFlat_trunc_integral_psi hψ μ ν R (y := yu) hyR
      dsimp only [yu, Units.val_mk0] at hsph_tr
      rw [hdec, integral_add
          ((hcont_sph.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul _)
          (integrable_finsetSum s fun a ha =>
            ((hcont_bc a ha).continuousOn.integrableOn_compact
              (isCompact_closedBall _ _)).const_mul _),
        integral_const_mul, integral_finsetSum s fun a ha =>
          ((hcont_bc a ha).continuousOn.integrableOn_compact
            (isCompact_closedBall _ _)).const_mul _,
        mul_add, mul_left_comm (cpowNorm p y (ν + 1 / 2)) (f 0 0 1),
        hsph_tr, hW_diag yu, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [integral_const_mul, mul_left_comm (cpowNorm p y (ν + 1 / 2)) (c a μ ν)]
      congr 1
      have hsub_ball : Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ))) ⊆
          Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)) := by
        intro u hu
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        rw [Metric.mem_closedBall, dist_zero_right, show u = a + (u - a) by ring]
        exact le_trans (padic_norm_add_le_max _ _) (max_le
          (le_trans (hnorm_s a ha) ((zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)))
          (le_trans hu ((zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega))))
      have hbc_eq : ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
            bigCellCoset p a m μ ν (weyl p * unipMat p u) * ψ (-y * u) ∂(padicHaar p) =
          ∫ u in Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ))), ψ (-y * u) ∂(padicHaar p) := by
        rw [← integral_indicator measurableSet_closedBall,
          ← integral_indicator measurableSet_closedBall]
        congr 1; ext u
        rw [Set.indicator_apply, Set.indicator_apply, bigCellCoset_weyl_unipMat]
        by_cases hma : u ∈ Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))
        · rw [if_pos (hsub_ball hma), if_pos hma,
            if_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hma), one_mul]
        · have hnot_norm : ¬ ‖u - a‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hma
          rw [if_neg hma, if_neg hnot_norm, zero_mul, ite_self]
      rw [hbc_eq, integral_coset_psi hψ a (-(m : ℤ)) y, neg_neg, mul_assoc]
      rfl
    have hnorm_hat := congrArg (fun z : ℂ => ‖z‖ ^ 2) hhat
    rw [norm_mul, norm_cpowNorm hy, show (ν + 1 / 2).re = 1 / 2 by simp [hν],
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hnorm_hat
    rw [← hnorm_hat, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]
  have hφhat_sq_int : Integrable (fun y => ‖φhat y‖ ^ 2) (padicHaar p) := by
    have hhat_fin : φhat = fun y => (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m : ℤ))).indicator
        (fun y => ((p : ℝ) ^ (-(m : ℤ)) : ℂ) * ∑ b ∈ t, f μ ν (weyl p * unipMat p b) *
          ψ (-y * b)) y := by
      ext y
      dsimp only [φhat, φ]
      have hre : (fun u => (∑ b ∈ t, f μ ν (weyl p * unipMat p b) *
          (Metric.closedBall b ((p : ℝ) ^ (-(m : ℤ)))).indicator (fun _ => (1 : ℂ)) u) *
          ψ (-y * u)) =
          fun u => ∑ b ∈ t, f μ ν (weyl p * unipMat p b) *
            (Metric.closedBall b ((p : ℝ) ^ (-(m : ℤ)))).indicator (fun v => ψ (-y * v)) u := by
        ext u; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Set.indicator_apply]; split_ifs <;> ring
      rw [hre, integral_finsetSum]
      · simp_rw [integral_const_mul, integral_indicator measurableSet_closedBall,
          integral_coset_psi hψ, neg_neg]
        rw [Set.indicator_apply, Metric.mem_closedBall, dist_zero_right]
        split_ifs with hy
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        · refine Finset.sum_eq_zero fun b _ => by rw [mul_zero, mul_zero]
      · intro b _
        exact (((psi_continuous hψ).comp (continuous_const_mul (-y))).continuousOn
          |>.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
            measurableSet_closedBall |>.const_mul _
    have hcont_hat : Continuous φhat := by
      have hcont_inner : Continuous (fun y : ℚ_[p] =>
          ((p : ℝ) ^ (-(m : ℤ)) : ℂ) * ∑ b ∈ t, f μ ν (weyl p * unipMat p b) * ψ (-y * b)) :=
        continuous_const.mul (continuous_finsetSum t fun b _ =>
          continuous_const.mul ((psi_continuous hψ).comp (continuous_neg.mul continuous_const)))
      rw [hhat_fin]
      exact continuous_iff_continuousAt.mpr fun y => by
        by_cases hy : y ∈ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m : ℤ))
        · have hopen : IsOpen (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m : ℤ))) :=
            IsUltrametricDist.isOpen_closedBall 0 (zpow_ne_zero _ (p_ne_zero_real (p := p)))
          refine hcont_inner.continuousAt.congr ?_
          filter_upwards [hopen.mem_nhds hy] with z hz
          rw [Set.indicator_of_mem hz]
        · have hopen : IsOpen (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m : ℤ)))ᶜ :=
            Metric.isClosed_closedBall.isOpen_compl
          have hzero_c : ContinuousAt (fun _ : ℚ_[p] => (0 : ℂ)) y := continuousAt_const
          refine hzero_c.congr ?_
          filter_upwards [hopen.mem_nhds hy] with z hz
          rw [Set.indicator_of_notMem hz]
    have hsupp : Function.support (fun y => ‖φhat y‖ ^ 2) ⊆
        Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m : ℤ)) := by
      intro y hy
      by_contra hnot
      apply hy
      rw [hhat_fin]
      dsimp only
      rw [Set.indicator_of_notMem hnot, norm_zero, zero_pow two_ne_zero]
    exact (hcont_hat.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp)
  have hsplit := integral_add_compl (s := Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(R : ℤ))))
    measurableSet_closedBall hφhat_sq_int
  have hcompl_eq : ∫ y in (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(R : ℤ))))ᶜ,
        ‖φhat y‖ ^ 2 ∂(padicHaar p) =
      ∫ y in (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(R : ℤ))))ᶜ,
        (if h : y = 0 then (0 : ℝ) else
          (‖y‖ : ℝ)⁻¹ * ‖W μ ν (diagMat p (Units.mk0 y h))‖ ^ 2) ∂(padicHaar p) := by
    refine setIntegral_congr_fun measurableSet_closedBall.compl fun y hy => ?_
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hy
    push Not at hy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hy
      exact not_lt_of_ge (le_of_lt (zpow_pos (p_pos (p := p)) _)) hy
    rw [dif_neg hy0]
    exact hφhat_eq_W y hy0 hy
  have hball_le : ∫ y in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(R : ℤ))),
        ‖φhat y‖ ^ 2 ∂(padicHaar p) ≤
      (p : ℝ) ^ (-(R : ℤ)) * (C₁ + ‖f 0 0 1‖ * (R : ℝ)) ^ 2 := by
    have hpt : ∀ y : ℚ_[p], ‖φhat y‖ ≤ C₁ + ‖f 0 0 1‖ * (R : ℝ) := by
      intro y
      dsimp only [φhat]
      have hfun : (fun u => φ u * ψ (-y * u)) =
          (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ))).indicator
            (fun u => f μ ν (weyl p * unipMat p u) * ψ (-y * u)) := by
        ext u; rw [hφ_eq u, Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp
      rw [hfun, integral_indicator measurableSet_closedBall]
      calc ‖∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
              f μ ν (weyl p * unipMat p u) * ψ (-y * u) ∂(padicHaar p)‖
          ≤ ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
              ‖f μ ν (weyl p * unipMat p u) * ψ (-y * u)‖ ∂(padicHaar p) :=
            norm_integral_le_integral_norm _
        _ = ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (R : ℤ)),
              ‖f μ ν (weyl p * unipMat p u)‖ ∂(padicHaar p) := by
            congr 1; ext u; rw [norm_mul, psi_norm_eq_one hψ, mul_one]
        _ ≤ C₁ + ‖f 0 0 1‖ * (R : ℝ) :=
            flatSection_weyl_norm_trunc_bound hf hdecomp hμ hν hC₁_ge R
    calc ∫ y in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(R : ℤ))), ‖φhat y‖ ^ 2 ∂(padicHaar p)
        ≤ ∫ _ in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(R : ℤ))),
            (C₁ + ‖f 0 0 1‖ * (R : ℝ)) ^ 2 ∂(padicHaar p) := by
          refine setIntegral_mono_on hφhat_sq_int.integrableOn
            (integrableOn_const (by rw [padicHaar_closedBall]; exact ENNReal.ofReal_ne_top))
            measurableSet_closedBall fun y _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hpt y) 2
      _ = (p : ℝ) ^ (-(R : ℤ)) * (C₁ + ‖f 0 0 1‖ * (R : ℝ)) ^ 2 := by
          rw [setIntegral_const, Measure.real_def, padicHaar_closedBall,
            ENNReal.toReal_ofReal (le_of_lt (zpow_pos (p_pos (p := p)) _)), smul_eq_mul]
  have hball_nn : 0 ≤ ∫ y in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(R : ℤ))),
      ‖φhat y‖ ^ 2 ∂(padicHaar p) := integral_nonneg fun _ => sq_nonneg _
  rw [hplanch, hrhs_pl, hcompl_eq] at hsplit
  constructor <;> linarith

private lemma tendsto_pow_neg_mul_quad_zero (C₁ C₂ : ℝ) :
    Tendsto (fun R : ℕ => (p : ℝ) ^ (-(R : ℤ)) * (C₁ + C₂ * (R : ℝ)) ^ 2) atTop (𝓝 0) := by
  have hr : 0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 :=
    ⟨inv_pos.mpr (p_pos (p := p)), inv_lt_one_of_one_lt₀ (p_gt_one (p := p))⟩
  have h0 : Tendsto (fun R : ℕ => ((p : ℝ)⁻¹) ^ R) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
  have h1 : Tendsto (fun R : ℕ => (R : ℝ) * ((p : ℝ)⁻¹) ^ R) atTop (𝓝 0) := by
    simpa [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.1.le hr.2
  have h2 : Tendsto (fun R : ℕ => (R : ℝ) ^ 2 * ((p : ℝ)⁻¹) ^ R) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hr.1.le hr.2
  have heq : (fun R : ℕ => (p : ℝ) ^ (-(R : ℤ)) * (C₁ + C₂ * (R : ℝ)) ^ 2) =
      fun R : ℕ => C₁ ^ 2 * ((p : ℝ)⁻¹) ^ R +
        (2 * C₁ * C₂) * ((R : ℝ) * ((p : ℝ)⁻¹) ^ R) +
        C₂ ^ 2 * ((R : ℝ) ^ 2 * ((p : ℝ)⁻¹) ^ R) := by
    ext R; rw [zpow_neg, zpow_natCast, ← inv_pow]; ring
  rw [heq]
  simpa using ((h0.const_mul (C₁ ^ 2)).add (h1.const_mul (2 * C₁ * C₂))).add (h2.const_mul (C₂ ^ 2))

private lemma flatSection_plancherel_constancy {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {f W : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) (hW : IsWhittakerCont p ψ f W)
    {μ ν : ℂ} (hμ : μ.re = 0) (hν : ν.re = 0) :
    kirillovNormSq p (W μ ν) = flatNormConst p f := by
  unfold kirillovNormSq flatNormConst
  congr 1
  rcases flatSection_plancherel_trunc hψ hf hW hμ hν with ⟨m, C₁, _, _, htr⟩
  let gW : ℚ_[p] → ℝ := fun y =>
    if h : y = 0 then (0 : ℝ) else (‖y‖ : ℝ)⁻¹ * ‖W μ ν (diagMat p (Units.mk0 y h))‖ ^ 2
  let gF : ℚ_[p] → ℝ := fun u => ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2
  have hgW_nn : ∀ y, 0 ≤ gW y := fun y => by
    dsimp only [gW]; split_ifs
    · exact le_refl 0
    · exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
  have hgF_nn : ∀ u, 0 ≤ gF u := fun _ => sq_nonneg _
  have hgF_int : Integrable gF (padicHaar p) := flatSection_weyl_norm_sq_integrable hf
  have hcont_gW : ContinuousOn gW ({0} : Set ℚ_[p])ᶜ := by
    rcases flatSection_decomp hf with ⟨m₀, s₀, c₀, _, _, _, hc₀_diff, hdec₀⟩
    have hWd := W_diag_of_decomp hψ hc₀_diff hdec₀
    have hW_eq : ∀ y : ℚ_[p]ˣ, W μ ν (diagMat p y) =
        W_decomp_diag p ψ (f 0 0 1) m₀ s₀ c₀ μ ν y := fun y =>
      entire_pair_eq_of_re_pos (fun a b => W a b (diagMat p y))
        (fun a b => W_decomp_diag p ψ (f 0 0 1) m₀ s₀ c₀ a b y)
        (hW.1 (diagMat p y)) (hWd.1 y)
        (fun a b hab => by rw [hW.2 a b (diagMat p y) hab, hWd.2 a b y hab]) μ ν
    intro y hy
    have hy0 : y ≠ 0 := hy
    have hloc : gW =ᶠ[𝓝 y] fun _ =>
        (‖y‖ : ℝ)⁻¹ * ‖W μ ν (diagMat p (Units.mk0 y hy0))‖ ^ 2 := by
      let B : ℝ := 1 + ∑ a ∈ s₀, ‖a‖
      have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      filter_upwards [Metric.ball_mem_nhds y (lt_min (norm_pos_iff.mpr hy0) (inv_pos.mpr hB))]
        with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hlt_y : ‖z - y‖ < ‖y‖ := lt_of_lt_of_le hz (min_le_left _ _)
      have hnz : ‖z‖ = ‖y‖ := by
        rw [show z = y + (z - y) by ring, padic_norm_add_eq_left hlt_y]
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hnz.symm ▸ norm_pos_iff.mpr hy0)
      have hv_eq : z.valuation = y.valuation := by
        have h1 := Padic.norm_eq_zpow_neg_valuation hz0
        have h2 := Padic.norm_eq_zpow_neg_valuation hy0
        rw [h1, h2] at hnz
        have := zpow_right_injective₀ (p_pos (p := p)) (ne_of_gt (p_gt_one (p := p))) hnz
        omega
      dsimp only [gW]
      rw [dif_neg hz0, hnz, hW_eq (Units.mk0 z hz0), hW_eq (Units.mk0 y hy0)]
      congr 2
      dsimp only [W_decomp_diag, W_sph_diag, W_f0_diag]
      have hcp_eq : ∀ s' : ℂ, cpowNorm p z s' = cpowNorm p y s' := fun s' => by
        simp [cpowNorm, hnz]
      have hcp_mul_eq : ∀ s' : ℂ, cpowNorm p ((Units.mk0 z hz0 * pUnit p m₀ : ℚ_[p]ˣ) : ℚ_[p]) s' =
          cpowNorm p ((Units.mk0 y hy0 * pUnit p m₀ : ℚ_[p]ˣ) : ℚ_[p]) s' := fun s' => by
        simp [cpowNorm, hnz]
      have hnorm_mul_eq : ‖((Units.mk0 z hz0 * pUnit p m₀ : ℚ_[p]ˣ) : ℚ_[p])‖ =
          ‖((Units.mk0 y hy0 * pUnit p m₀ : ℚ_[p]ˣ) : ℚ_[p])‖ := by
        simp [hnz]
      have hpsi_eq : ∀ a ∈ s₀, ψ (-z * a) = ψ (-y * a) := by
        intro a ha
        have h1 : -z * a = -y * a + (-(z - y) * a) := by ring
        have hsmall : ‖-(z - y) * a‖ ≤ 1 := by
          rw [norm_mul, norm_neg]
          have ha_le : ‖a‖ ≤ B := by
            have := Finset.single_le_sum (f := fun b => ‖b‖) (fun _ _ => norm_nonneg _) ha
            linarith
          calc ‖z - y‖ * ‖a‖ ≤ B⁻¹ * B :=
                mul_le_mul (le_of_lt (lt_of_lt_of_le hz (min_le_right _ _))) ha_le
                  (norm_nonneg _) (inv_nonneg.mpr hB.le)
            _ = 1 := inv_mul_cancel₀ hB.ne'
        rw [h1, AddChar.map_add_eq_mul, hψ.1 _ hsmall, mul_one]
      simp only [Units.val_mk0, hnz, hv_eq, hcp_eq, hnorm_mul_eq, hcp_mul_eq]
      congr 2
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hpsi_eq a ha]
    exact (continuousAt_const.congr hloc.symm).continuousWithinAt
  have hgW_ae : AEStronglyMeasurable gW (padicHaar p) := by
    have hres : (padicHaar p).restrict ({0} : Set ℚ_[p])ᶜ = padicHaar p :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp [padicHaar_singleton_zero (p := p)])
    rw [← hres]
    exact hcont_gW.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet
  -- Monotone convergence on lintegals of (closedBall 0 (p^(-(R+m))))ᶜ
  have hlim_F : Tendsto (fun R : ℕ =>
      ∫ u in Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ ((R + m : ℕ) : ℤ)), gF u ∂(padicHaar p))
      atTop (𝓝 (∫ u, gF u ∂(padicHaar p))) := by
    have hfull : Tendsto (fun R : ℕ =>
        ∫ u, (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ ((R + m : ℕ) : ℤ))).indicator gF u
          ∂(padicHaar p))
        atTop (𝓝 (∫ u, gF u ∂(padicHaar p))) := by
      refine tendsto_integral_of_dominated_convergence gF
        (fun R => hgF_int.aestronglyMeasurable.indicator measurableSet_closedBall)
        hgF_int (fun R => Filter.Eventually.of_forall fun u => by
          rw [Set.indicator_apply]; split_ifs <;> simp [Real.norm_of_nonneg (hgF_nn u), hgF_nn u])
        (Filter.Eventually.of_forall fun u => ?_)
      refine tendsto_atTop_of_eventually_const (i₀ := (-u.valuation).toNat + 1) fun R hR => ?_
      rw [Set.indicator_of_mem]
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hu0 : u = 0
      · rw [hu0, norm_zero]; exact le_of_lt (zpow_pos (p_pos (p := p)) _)
      · rw [Padic.norm_eq_zpow_neg_valuation hu0]
        exact (zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)
    simpa only [integral_indicator measurableSet_closedBall] using hfull
  have hlim_err : Tendsto (fun R : ℕ =>
      (p : ℝ) ^ (-((R + m : ℕ) : ℤ)) * (C₁ + ‖f 0 0 1‖ * ((R + m : ℕ) : ℝ)) ^ 2)
      atTop (𝓝 0) :=
    (tendsto_pow_neg_mul_quad_zero (p := p) C₁ ‖f 0 0 1‖).comp (tendsto_add_atTop_nat m)
  have hlim_W : Tendsto (fun R : ℕ =>
      ∫ y in (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ, gW y ∂(padicHaar p))
      atTop (𝓝 (∫ u, gF u ∂(padicHaar p))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hlim_F.sub hlim_err) hlim_F
      (fun R => (htr (R + m) (by omega)).1) (fun R => (htr (R + m) (by omega)).2)
  have hlint_eq : ∫⁻ y, ENNReal.ofReal (gW y) ∂(padicHaar p) =
      ENNReal.ofReal (∫ u, gF u ∂(padicHaar p)) := by
    have hsup_fun : (fun y : ℚ_[p] => ENNReal.ofReal (gW y)) =
        fun y => ⨆ R : ℕ,
          (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ.indicator
            (fun z => ENNReal.ofReal (gW z)) y := by
      ext y
      by_cases hy0 : y = 0
      · subst hy0
        have h0 : gW 0 = 0 := by simp [gW]
        rw [h0, ENNReal.ofReal_zero]
        symm
        exact le_antisymm (iSup_le fun R => by
          rw [Set.indicator_of_notMem
            (by simp [Metric.mem_closedBall, le_of_lt (zpow_pos (p_pos (p := p)) _)])])
          zero_le
      · symm
        apply le_antisymm
        · exact iSup_le fun R => by
            rw [Set.indicator_apply]; split_ifs
            · exact le_refl _
            · exact zero_le
        · let R₀ : ℕ := y.valuation.toNat + 1
          refine le_trans ?_ (le_iSup (fun R : ℕ =>
            (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ.indicator
              (fun z => ENNReal.ofReal (gW z)) y) R₀)
          rw [Set.indicator_of_mem]
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
            Padic.norm_eq_zpow_neg_valuation hy0]
          push Not
          exact (zpow_lt_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)
    have hmono : Monotone (fun R : ℕ =>
        (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ.indicator
          (fun z => ENNReal.ofReal (gW z))) := by
      intro R₁ R₂ hle y
      dsimp only
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at h1 ⊢
        intro hle2
        exact h1 (le_trans hle2 ((zpow_le_zpow_iff_right₀ (p_gt_one (p := p))).mpr (by omega)))
      · exact zero_le
      · exact le_refl _
    have hlint_term : ∀ R : ℕ,
        ∫⁻ y, (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ.indicator
          (fun z => ENNReal.ofReal (gW z)) y ∂(padicHaar p) =
        ENNReal.ofReal (∫ y in (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ,
          gW y ∂(padicHaar p)) := by
      intro R
      rw [lintegral_indicator measurableSet_closedBall.compl]
      have hint_R : IntegrableOn gW
          (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ (padicHaar p) := by
        rcases flatSection_decomp hf with ⟨m₀, s₀, c₀, _, _, _, hc₀_diff, hdec₀⟩
        have hWd := W_diag_of_decomp hψ hc₀_diff hdec₀
        have hW_eq : ∀ y : ℚ_[p]ˣ, W μ ν (diagMat p y) =
            W_decomp_diag p ψ (f 0 0 1) m₀ s₀ c₀ μ ν y := fun y =>
          entire_pair_eq_of_re_pos (fun a b => W a b (diagMat p y))
            (fun a b => W_decomp_diag p ψ (f 0 0 1) m₀ s₀ c₀ a b y)
            (hW.1 (diagMat p y)) (hWd.1 y)
            (fun a b hab => by rw [hW.2 a b (diagMat p y) hab, hWd.2 a b y hab]) μ ν
        have hsupp_R : (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ ∩
            Function.support gW ⊆
            Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m₀ : ℤ)) := by
          intro y ⟨_, hny⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          apply hny
          by_cases hy0 : y = 0
          · simp [gW, hy0]
          · dsimp only [gW]; rw [dif_neg hy0, hW_eq (Units.mk0 y hy0)]
            have h1 : ¬ ‖y‖ ≤ 1 := fun hle => hgt (le_trans hle
              (one_le_zpow₀ (le_of_lt (p_gt_one (p := p))) (Int.natCast_nonneg m₀)))
            have h2 : ¬ ‖((Units.mk0 y hy0 * pUnit p m₀ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
              rw [Units.val_mul, Units.val_mk0, norm_mul, norm_pUnit, zpow_neg,
                mul_inv_le_iff₀ (zpow_pos (p_pos (p := p)) (m₀ : ℤ)), one_mul]
              exact hgt
            have hW0 : W_decomp_diag p ψ (f 0 0 1) m₀ s₀ c₀ μ ν (Units.mk0 y hy0) = 0 := by
              dsimp only [W_decomp_diag, W_sph_diag, W_f0_diag]
              rw [Units.val_mk0, if_neg h1, mul_zero, zero_add]
              refine Finset.sum_eq_zero fun a _ => ?_
              rw [if_neg h2, mul_zero, mul_zero]
            rw [hW0, norm_zero, zero_pow two_ne_zero, mul_zero]
        have hcomp_ann : IsCompact ((Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m₀ : ℤ))) \
            Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ)))) :=
          (isCompact_closedBall _ _).diff
            (IsUltrametricDist.isOpen_closedBall 0 (zpow_ne_zero _ (p_ne_zero_real (p := p))))
        have hsub0 : (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m₀ : ℤ))) \
            Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))) ⊆
            ({0} : Set ℚ_[p])ᶜ := by
          intro y hy h0
          rw [Set.mem_singleton_iff.mp h0] at hy
          exact hy.2 (Metric.mem_closedBall_self (le_of_lt (zpow_pos (p_pos (p := p)) _)))
        have hint_ann : IntegrableOn gW ((Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m₀ : ℤ))) \
            Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ)))) (padicHaar p) :=
          (hcont_gW.mono hsub0).integrableOn_compact hcomp_ann
        have hzero_out : ∀ y ∈ (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ \
            ((Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m₀ : ℤ))) \
              Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ)))), gW y = 0 := by
          intro y ⟨hyc, hnot⟩
          by_contra hny
          exact hnot ⟨hsupp_R ⟨hyc, hny⟩, hyc⟩
        have hind_eq : ((Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ).indicator
            gW = ((Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m₀ : ℤ))) \
              Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ)))).indicator gW := by
          ext y
          rw [Set.indicator_apply, Set.indicator_apply]
          split_ifs with h1 h2 h2
          · rfl
          · exact hzero_out y ⟨h1, h2⟩
          · exact absurd h2.2 h1
          · rfl
        have hA_meas : MeasurableSet ((Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m₀ : ℤ))) \
            Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ)))) :=
          measurableSet_closedBall.diff measurableSet_closedBall
        exact (integrable_indicator_iff measurableSet_closedBall.compl).mp
          (hind_eq ▸ (integrable_indicator_iff hA_meas).mpr hint_ann)
      exact (ofReal_integral_eq_lintegral_ofReal hint_R
        (Filter.Eventually.of_forall hgW_nn)).symm
    have hmeas_ind : ∀ R : ℕ, AEMeasurable
        ((Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ.indicator
          (fun z => ENNReal.ofReal (gW z))) (padicHaar p) := fun R =>
      (ENNReal.measurable_ofReal.comp_aemeasurable hgW_ae.aemeasurable).indicator
        measurableSet_closedBall.compl
    rw [hsup_fun,
      lintegral_iSup' hmeas_ind (Filter.Eventually.of_forall fun y _ _ hle => hmono hle y)]
    simp_rw [hlint_term]
    have htend := (ENNReal.continuous_ofReal.tendsto _).comp hlim_W
    have hsup_eq : (⨆ R : ℕ, ENNReal.ofReal
        (∫ y in (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ,
          gW y ∂(padicHaar p))) =
        ENNReal.ofReal (∫ u, gF u ∂(padicHaar p)) := by
      have hmono_int : Monotone (fun R : ℕ => ENNReal.ofReal
          (∫ y in (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-((R + m : ℕ) : ℤ))))ᶜ,
            gW y ∂(padicHaar p))) := by
        intro R₁ R₂ hle
        dsimp only
        rw [← hlint_term R₁, ← hlint_term R₂]
        exact lintegral_mono fun y => hmono hle y
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) htend
    exact hsup_eq
  have hgW_int : Integrable gW (padicHaar p) := by
    refine ⟨hgW_ae, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun y => ‖gW y‖ₑ) = fun y => ENNReal.ofReal (gW y) := by
      ext y; rw [Real.enorm_eq_ofReal (hgW_nn y)]
    rw [heq, hlint_eq]
    exact ENNReal.ofReal_lt_top
  have hofReal : ENNReal.ofReal (∫ y, gW y ∂(padicHaar p)) =
      ENNReal.ofReal (∫ u, gF u ∂(padicHaar p)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgW_int (Filter.Eventually.of_forall hgW_nn), hlint_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hgW_nn) (integral_nonneg hgF_nn)).mp hofReal

private lemma flatNormConst_pos_of_ne_zero {f : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f)
    (hne : ∃ g, f 0 0 g ≠ 0) : 0 < flatNormConst p f := by
  rcases flatSection_uniform_level hf with ⟨m, _, hinv⟩
  have hex_u : ∃ u : ℚ_[p], f 0 0 (weyl p * unipMat p u) ≠ 0 := by
    by_contra h0
    push Not at h0
    have h1 : f 0 0 1 = 0 := by
      let u := (p : ℚ_[p]) ^ (-(m : ℤ))
      have hu0 : u ≠ 0 := zpow_ne_zero _ (p_ne_zero_padic (p := p))
      have hlow : IsInCongSub p m (lowerUnip p u⁻¹) := by
        apply isInCongSub_lowerUnip
        simp [u]
      have hfu := h0 u
      rw [weyl_mul_unipMat_eq_borel_lowerUnip hu0, (hf.1 0 0).1 _ _ (borelMat_isBorel _ _ _),
        show lowerUnip p u⁻¹ = 1 * lowerUnip p u⁻¹ from (one_mul _).symm, hinv 0 0 1 _ hlow] at hfu
      have hcp_ne : cpowNorm p ((borelMat p (Units.mk0 u hu0)⁻¹ (Units.mk0 u hu0) (-1)).val 0 0)
            (0 + 1 / 2) *
          cpowNorm p ((borelMat p (Units.mk0 u hu0)⁻¹ (Units.mk0 u hu0) (-1)).val 1 1)
            (0 - 1 / 2) ≠ 0 := by
        simp only [borelMat_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Units.val_inv_eq_inv_val, Units.val_mk0, cpowNorm_inv, ← cpowNorm_add hu0]
        intro hcz
        have hnorm := norm_cpowNorm (p := p) hu0 (-(0 + 1 / 2) + (0 - 1 / 2))
        rw [hcz, norm_zero] at hnorm
        exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu0) _) hnorm.symm
      exact (mul_eq_zero.mp hfu).resolve_left hcp_ne
    rcases hne with ⟨g, hg⟩
    apply hg
    rcases bruhat_decomp g with hb | ⟨b, u, hb, rfl⟩
    · have := (hf.1 0 0).1 g 1 hb; rw [mul_one, h1, mul_zero] at this; exact this
    · rw [(hf.1 0 0).1 b _ hb, h0 u, mul_zero]
  rcases hex_u with ⟨u₀, hu₀⟩
  unfold flatNormConst
  have hfac : 0 < (p : ℝ) / ((p : ℝ) - 1) :=
    div_pos (p_pos (p := p)) (sub_pos.mpr (p_gt_one (p := p)))
  refine mul_pos hfac ?_
  have hconst : Set.EqOn (fun u : ℚ_[p] => ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2)
      (fun _ => ‖f 0 0 (weyl p * unipMat p u₀)‖ ^ 2)
      (Metric.closedBall u₀ ((p : ℝ) ^ (-(m : ℤ)))) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hshift : weyl p * unipMat p u = (weyl p * unipMat p u₀) * unipMat p (u - u₀) := by
      rw [mul_assoc, unipMat_mul, add_sub_cancel]
    dsimp only
    rw [hshift, hinv 0 0 _ _ (isInCongSub_unipMat hu)]
  have hball_pos : 0 < ∫ u in Metric.closedBall u₀ ((p : ℝ) ^ (-(m : ℤ))),
      ‖f 0 0 (weyl p * unipMat p u)‖ ^ 2 ∂(padicHaar p) := by
    rw [setIntegral_congr_fun measurableSet_closedBall hconst, setIntegral_const, Measure.real_def,
      padicHaar_closedBall_center, ENNReal.toReal_ofReal (le_of_lt (zpow_pos (p_pos (p := p)) _)),
      smul_eq_mul]
    exact mul_pos (zpow_pos (p_pos (p := p)) _) (sq_pos_of_pos (norm_pos_iff.mpr hu₀))
  exact lt_of_lt_of_le hball_pos (setIntegral_le_integral (flatSection_weyl_norm_sq_integrable hf)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _))

private lemma ker_normIntertwine_neg_one {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ)
    {f F : ℂ → ℂ → GL2 p → ℂ} (hf : FlatSection p f) (hF : IsNormIntertwineCont p f F)
    {μ ν : ℂ} (hμν : μ - ν = -1) :
    (∀ g, F μ ν g = 0) ↔ ∃ c : ℂ, ∀ g, f μ ν g = c * sphericalFlat p μ ν g := by
  constructor
  · intro hF0
    let h : ℂ → ℂ → GL2 p → ℂ := fun a b g => f a b g - f 0 0 1 * sphericalFlat p a b g
    have hflat_h : FlatSection p h := by
      refine ⟨fun a b => inPrincipalSeries_sub (hf.1 a b)
        (inPrincipalSeries_smul (sphericalFlat_flatSection.1 a b) _),
        fun a₁ b₁ a₂ b₂ g hg => ?_⟩
      simp only [h, hf.2 a₁ b₁ a₂ b₂ g hg, sphericalFlat_flatSection.2 a₁ b₁ a₂ b₂ g hg]
    let Fh : ℂ → ℂ → GL2 p → ℂ := fun a b g => F a b g - f 0 0 1 * F_sph p a b g
    have hFh : IsNormIntertwineCont p h Fh := by
      refine ⟨fun a b => inPrincipalSeries_sub (hF.1 a b)
          (inPrincipalSeries_smul (isNormIntertwineCont_sphericalFlat.1 a b) _),
        fun g => (hF.2.1 g).sub ((differentiable_const _).mul
          (isNormIntertwineCont_sphericalFlat.2.1 g)),
        fun a b g hab => ?_⟩
      dsimp only [Fh]
      rw [hF.2.2 a b g hab, isNormIntertwineCont_sphericalFlat.2.2 a b g hab]
      have hst : stdIntertwine p (h a b) g =
          stdIntertwine p (f a b) g - f 0 0 1 * stdIntertwine p (sphericalFlat p a b) g := by
        unfold stdIntertwine
        have hint_f : Integrable (fun x => f a b (weyl p * unipMat p x * g)) (padicHaar p) := by
          rcases flatSection_decomp hf with ⟨m, s, c, _, _, _, _, hdec⟩
          have hfun : (fun x => f a b (weyl p * unipMat p x * g)) =
              fun x => f 0 0 1 * sphericalFlat p a b (weyl p * unipMat p x * g) +
                ∑ a₀ ∈ s, c a₀ a b * bigCellCoset p a₀ m a b (weyl p * unipMat p x * g) := by
            ext x; exact hdec a b _
          rw [hfun]
          exact ((integrable_sphericalFlat_translate hab g).const_mul _).add
            (integrable_finsetSum s fun a₀ _ =>
              (integrable_bigCellCoset_translate hab a₀ m g).const_mul _)
        dsimp only [h]
        rw [integral_sub hint_f ((integrable_sphericalFlat_translate hab g).const_mul _),
          integral_const_mul]
      rw [hst]; ring
    have hFh_zero : ∀ g, Fh μ ν g = 0 := by
      intro g
      dsimp only [Fh, F_sph]
      rw [hF0 g, hμν]
      simp
    rcases exists_W_of_flatSection hψ hflat_h with ⟨Wh, hWh⟩
    have hWFh := whittaker_F_functional_eq hψ hflat_h hFh hWh
    have hWh_zero : ∀ g, Wh μ ν g = 0 := by
      intro g
      have hre : 0 < (ν - μ).re := by
        have : ν - μ = 1 := by linear_combination -hμν
        rw [this]; simp
      have heq := hWFh.2 ν μ g hre
      dsimp only at heq
      have hjac0 : jacquetWhittaker p ψ (Fh μ ν) g = 0 := by
        unfold jacquetWhittaker; simp [hFh_zero]
      rw [hjac0] at heq
      have hcoeff_ne : (1 - (p : ℂ) ^ (μ - ν - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ)) ≠ 0 := by
        apply div_ne_zero _ (one_sub_p_inv_ne_zero (p := p))
        rw [hμν]
        intro h0
        have h1 : (p : ℂ) ^ ((-1 : ℂ) - 1) = 1 := (sub_eq_zero.mp h0).symm
        have hnorm := congrArg (fun z : ℂ => ‖z‖) h1
        rw [norm_p_cpow, norm_one] at hnorm
        have hre2 : ((-1 : ℂ) - 1).re = -2 := by norm_num
        rw [hre2] at hnorm
        exact ne_of_lt (Real.rpow_lt_one_of_one_lt_of_neg (p_gt_one (p := p)) (by norm_num)) hnorm
      exact (mul_eq_zero.mp heq).resolve_left hcoeff_ne
    rcases flatSection_decomp hflat_h with ⟨m, s, c, _, _, hdisj, hc_diff, hdec_h⟩
    have hh01 : h 0 0 1 = 0 := by simp [h, sphericalFlat_one]
    have hWd := W_diag_of_decomp hψ hc_diff hdec_h
    let φ : ℚ_[p] → ℂ := fun u =>
      ∑ a ∈ s, c a μ ν * (Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))).indicator (fun _ => (1 : ℂ)) u
    let φhat : ℚ_[p] → ℂ := fun y => ∫ u, φ u * ψ (-y * u) ∂(padicHaar p)
    have hφhat_zero : ∀ y : ℚ_[p], y ≠ 0 → φhat y = 0 := by
      intro y hy
      let yu : ℚ_[p]ˣ := Units.mk0 y hy
      have hW_eval := entire_pair_eq_of_re_pos (fun a b => Wh a b (diagMat p yu))
        (fun a b => W_decomp_diag p ψ (h 0 0 1) m s c a b yu)
        (hWh.1 (diagMat p yu)) (hWd.1 yu)
        (fun a b hab => by rw [hWh.2 a b (diagMat p yu) hab, hWd.2 a b yu hab]) μ ν
      rw [hWh_zero (diagMat p yu), hh01] at hW_eval
      dsimp only [W_decomp_diag] at hW_eval
      rw [zero_mul, zero_add] at hW_eval
      have hhat_eq : cpowNorm p y (ν + 1 / 2) * φhat y = 0 := by
        rw [hW_eval]
        dsimp only [φhat, φ]
        have hre : (fun u => (∑ a ∈ s, c a μ ν *
            (Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))).indicator (fun _ => (1 : ℂ)) u) *
            ψ (-y * u)) =
            fun u => ∑ a ∈ s, c a μ ν *
              (Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))).indicator (fun v => ψ (-y * v)) u := by
          ext u; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Set.indicator_apply]; split_ifs <;> ring
        rw [hre, integral_finsetSum]
        · simp only [integral_const_mul, integral_indicator measurableSet_closedBall,
            integral_coset_psi hψ, neg_neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← bigCellCoset_diag_eq_W_f0 (ψ := ψ) a m μ ν yu]; simp [yu]; ring
        · intro a _
          exact (((psi_continuous hψ).comp (continuous_const_mul (-y))).continuousOn
            |>.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
              measurableSet_closedBall |>.const_mul _
      have hcp_ne : cpowNorm p y (ν + 1 / 2) ≠ 0 := by
        intro h0
        have hnorm := norm_cpowNorm (p := p) hy (ν + 1 / 2)
        rw [h0, norm_zero] at hnorm
        exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _) hnorm.symm
      exact (mul_eq_zero.mp hhat_eq).resolve_left hcp_ne
    have hpl := plancherel_coset_sum hψ s id (fun a => c a μ ν) m hdisj
    change ∫ y, ‖φhat y‖ ^ 2 ∂(padicHaar p) = ∫ u, ‖φ u‖ ^ 2 ∂(padicHaar p) at hpl
    have hlhs0 : ∫ y, ‖φhat y‖ ^ 2 ∂(padicHaar p) = 0 := by
      rw [← integral_padic_compl_zero]
      have hcongr : Set.EqOn (fun y => ‖φhat y‖ ^ 2) (fun _ => (0 : ℝ)) ({0} : Set ℚ_[p])ᶜ := by
        intro y hy; dsimp only; rw [hφhat_zero y hy, norm_zero, zero_pow two_ne_zero]
      rw [setIntegral_congr_fun isClosed_singleton.isOpen_compl.measurableSet hcongr,
        setIntegral_const, smul_zero]
    have hrhs_val : ∫ u, ‖φ u‖ ^ 2 ∂(padicHaar p) =
        (p : ℝ) ^ (-(m : ℤ)) * ∑ a ∈ s, ‖c a μ ν‖ ^ 2 := by
      have hsq : (fun u => ‖φ u‖ ^ 2) =
          fun u => ∑ a ∈ s,
            (Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))).indicator (fun _ => ‖c a μ ν‖ ^ 2) u := by
        ext u
        by_cases hex : ∃ a ∈ s, u ∈ Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))
        · rcases hex with ⟨a₀, ha₀, hu₀⟩
          have huniq : ∀ a ∈ s, u ∈ Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ))) → a = a₀ := by
            intro a ha hua; by_contra hne
            exact Set.disjoint_left.mp (hdisj ha ha₀ hne) hua hu₀
          have hφu : φ u = c a₀ μ ν := by
            dsimp [φ]; rw [Finset.sum_eq_single a₀]
            · rw [Set.indicator_of_mem hu₀, mul_one]
            · intro a ha hne
              rw [Set.indicator_of_notMem (fun hua => hne (huniq a ha hua)), mul_zero]
            · intro hnot; exact absurd ha₀ hnot
          rw [hφu, Finset.sum_eq_single a₀]
          · rw [Set.indicator_of_mem hu₀]
          · intro a ha hne
            rw [Set.indicator_of_notMem (fun hua => hne (huniq a ha hua))]
          · intro hnot; exact absurd ha₀ hnot
        · push Not at hex
          have hφu : φ u = 0 := Finset.sum_eq_zero fun a ha => by
            rw [Set.indicator_of_notMem (hex a ha), mul_zero]
          rw [hφu, norm_zero, zero_pow two_ne_zero]
          exact (Finset.sum_eq_zero fun a ha => Set.indicator_of_notMem (hex a ha) _).symm
      rw [hsq, integral_finsetSum]
      · simp only [integral_indicator measurableSet_closedBall, setIntegral_const,
          Measure.real_def, padicHaar_closedBall_center,
          ENNReal.toReal_ofReal (le_of_lt (zpow_pos (p_pos (p := p)) _)), smul_eq_mul,
          ← Finset.mul_sum]
      · intro a _
        have hfin_a : padicHaar p (Metric.closedBall a ((p : ℝ) ^ (-(m : ℤ)))) ≠ ⊤ := by
          rw [padicHaar_closedBall_center]; exact ENNReal.ofReal_ne_top
        exact (integrableOn_const hfin_a).integrable_indicator measurableSet_closedBall
    rw [hlhs0, hrhs_val] at hpl
    have hsum0 : ∑ a ∈ s, ‖c a μ ν‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hpl.symm).resolve_left (ne_of_gt (zpow_pos (p_pos (p := p)) _))
    have hc0 : ∀ a ∈ s, c a μ ν = 0 := by
      intro a ha
      have hsq0 : ‖c a μ ν‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 a ha
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    refine ⟨f 0 0 1, fun g => ?_⟩
    have hhg := hdec_h μ ν g
    rw [hh01, zero_mul, zero_add,
      Finset.sum_eq_zero (fun a ha => by rw [hc0 a ha, zero_mul])] at hhg
    exact sub_eq_zero.mp hhg
  · rintro ⟨c, hc⟩
    have hall : f = fun a b g => c * sphericalFlat p a b g := by
      funext a b g
      rcases iwasawa_decomp g with ⟨x, d, y, k, hk, rfl⟩
      let b' : GL2 p := unipMat p x * scalarMat p d * diagMat p y
      have hb' : IsBorel p b' := by
        change (((unipMat p x).val * (scalarMat p d).val) * (diagMat p y).val) 1 0 = 0
        rw [unipMat_val, scalarMat_val, diagMat_val]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      change f a b (b' * k) = c * sphericalFlat p a b (b' * k)
      rw [(hf.1 a b).1 b' k hb', sphericalFlat_borel a b b' k hb', hf.2 a b μ ν k hk,
        hc k, sphericalFlat_on_K μ ν hk, sphericalFlat_on_K a b hk]; ring
    have hFc : IsNormIntertwineCont p f (fun a b g => c * F_sph p a b g) := by
      rw [hall]
      refine ⟨fun a b => inPrincipalSeries_smul (isNormIntertwineCont_sphericalFlat.1 a b) c,
        fun g => (differentiable_const c).mul (isNormIntertwineCont_sphericalFlat.2.1 g),
        fun a b g hab => ?_⟩
      dsimp only
      rw [stdIntertwine_smul, isNormIntertwineCont_sphericalFlat.2.2 a b g hab]; ring
    have hFeq := isNormIntertwineCont_unique hF hFc
    intro g
    rw [hFeq]
    dsimp only [F_sph]
    rw [hμν]
    simp

private lemma flatNormConst_sphericalFlat :
    flatNormConst p (sphericalFlat p) = ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
  unfold flatNormConst
  have hint : ∫ u : ℚ_[p], ‖sphericalFlat p 0 0 (weyl p * unipMat p u)‖ ^ 2 ∂(padicHaar p) =
      1 + (p : ℝ)⁻¹ := by
    have htot := integral_add_compl (s := Metric.closedBall (0 : ℚ_[p]) 1)
      measurableSet_closedBall (flatSection_weyl_norm_sq_integrable sphericalFlat_flatSection)
    rw [← htot]
    have hball : ∫ u in Metric.closedBall (0 : ℚ_[p]) 1,
        ‖sphericalFlat p 0 0 (weyl p * unipMat p u)‖ ^ 2 ∂(padicHaar p) = 1 := by
      have hcongr : Set.EqOn (fun u => ‖sphericalFlat p 0 0 (weyl p * unipMat p u)‖ ^ 2)
          (fun _ => (1 : ℝ)) (Metric.closedBall (0 : ℚ_[p]) 1) := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        dsimp only; rw [sphericalFlat_weyl_unipMat, max_eq_left hu]; simp
      rw [setIntegral_congr_fun measurableSet_closedBall hcongr, setIntegral_const,
        Measure.real_def, padicHaar_closedBall_zero_one, ENNReal.toReal_one, one_smul]
    have hdisj : Pairwise (Function.onFun Disjoint
        (fun r : ℕ => Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)))) :=
      fun _ _ hne => pairwise_disjoint_sphere (p := p) (by omega)
    rw [hball, compl_unitBall_eq_iUnion_sphere,
      integral_iUnion (fun _ => (isCompact_sphere _ _).isClosed.measurableSet) hdisj
        (flatSection_weyl_norm_sq_integrable sphericalFlat_flatSection).integrableOn]
    congr 1
    have hterm : ∀ r : ℕ,
        ∫ u in Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)),
          ‖sphericalFlat p 0 0 (weyl p * unipMat p u)‖ ^ 2 ∂(padicHaar p) =
        ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) * ((p : ℝ)⁻¹) ^ r := by
      intro r
      have hconst : Set.EqOn (fun u => ‖sphericalFlat p 0 0 (weyl p * unipMat p u)‖ ^ 2)
          (fun _ => ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)) ^ (-2 : ℤ))
          (Metric.sphere (0 : ℚ_[p]) ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ))) := by
        intro u hu
        rw [Metric.mem_sphere, dist_zero_right] at hu
        dsimp only
        rw [sphericalFlat_weyl_unipMat, hu,
          max_eq_right (one_le_zpow₀ (le_of_lt (p_gt_one (p := p))) (by omega)),
          Complex.norm_cpow_eq_rpow_re_of_pos (zpow_pos (p_pos (p := p)) _)]
        have hre : (-(0 - 0 : ℂ) - 1).re = -1 := by simp
        rw [hre, Real.rpow_neg_one, inv_pow, zpow_neg, zpow_two, sq]
      rw [setIntegral_congr_fun (isCompact_sphere _ _).isClosed.measurableSet hconst,
        setIntegral_const, Measure.real_def, padicHaar_sphere,
        ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (zpow_pos (p_pos (p := p)) _))
          (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt (p_gt_one (p := p)))))),
        smul_eq_mul]
      have hpow : (p : ℝ) ^ ((r + 1 : ℕ) : ℤ) * (((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)) ^ (-2 : ℤ)) =
          (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ r := by
        rw [← zpow_mul, ← zpow_add₀ (p_ne_zero_real (p := p)),
          show ((r + 1 : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ) * -2 = -((r + 1 : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast, pow_succ', mul_inv, ← inv_pow]
      calc (p : ℝ) ^ ((r + 1 : ℕ) : ℤ) * (1 - (p : ℝ)⁻¹) *
            (((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)) ^ (-2 : ℤ))
          = (1 - (p : ℝ)⁻¹) *
            ((p : ℝ) ^ ((r + 1 : ℕ) : ℤ) * (((p : ℝ) ^ ((r + 1 : ℕ) : ℤ)) ^ (-2 : ℤ))) := by ring
        _ = (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ r) := by rw [hpow]
        _ = _ := by ring
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr (le_of_lt (p_pos (p := p))))
      (inv_lt_one_of_one_lt₀ (p_gt_one (p := p))), mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ (p_gt_one (p := p))))),
      mul_one]
  rw [hint]
  have hp0 : (p : ℝ) ≠ 0 := p_ne_zero_real (p := p)
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (p_gt_one (p := p)))
  field_simp [hp0, hp1]

private lemma flatNormConst_f0 :
    flatNormConst p (f0 p) = (p : ℝ) / ((p : ℝ) - 1) := by
  unfold flatNormConst
  have hind : (fun u : ℚ_[p] => ‖f0 p 0 0 (weyl p * unipMat p u)‖ ^ 2) =
      (Metric.closedBall (0 : ℚ_[p]) 1).indicator (fun _ => (1 : ℝ)) := by
    ext u; rw [f0_weyl_unipMat, Set.indicator_apply, Metric.mem_closedBall, dist_zero_right]
    split_ifs <;> simp
  rw [hind, integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def,
    padicHaar_closedBall_zero_one, ENNReal.toReal_one, one_smul, mul_one]

private def f1 (p : ℕ) [Fact p.Prime] (μ ν : ℂ) (g : GL2 p) : ℂ :=
  sphericalFlat p μ ν g - f0 p μ ν g

private lemma f1_flatSection : FlatSection p (f1 p) := by
  refine ⟨fun μ ν => inPrincipalSeries_sub (sphericalFlat_flatSection.1 μ ν) (f0_flatSection.1 μ ν),
    fun μ₁ ν₁ μ₂ ν₂ g hg => ?_⟩
  simp only [f1, sphericalFlat_flatSection.2 μ₁ ν₁ μ₂ ν₂ g hg, f0_flatSection.2 μ₁ ν₁ μ₂ ν₂ g hg]

private lemma f1_not_isSpherical (μ ν : ℂ) : ¬ IsSpherical p (f1 p μ ν) := by
  intro hsph
  have h1 := hsph 1 (weyl p) isInK_weyl
  rw [one_mul] at h1
  have hw : f1 p μ ν (weyl p) = 0 := by
    have h0 := f0_weyl_unipMat (p := p) μ ν 0
    rw [unipMat_zero, mul_one] at h0
    simp [f1, sphericalFlat_on_K μ ν isInK_weyl, h0]
  have hone : f1 p μ ν 1 = 1 := by
    simp [f1, sphericalFlat_one, f0_of_isBorel (b := 1) μ ν (by simp [IsBorel])]
  rw [hw, hone] at h1
  exact zero_ne_one h1

private lemma flatNormConst_f1 :
    flatNormConst p (f1 p) = 1 / ((p : ℝ) - 1) := by
  have hsplit : flatNormConst p (sphericalFlat p) =
      flatNormConst p (f0 p) + flatNormConst p (f1 p) := by
    unfold flatNormConst
    rw [← mul_add]
    congr 1
    rw [← integral_add (flatSection_weyl_norm_sq_integrable f0_flatSection)
      (flatSection_weyl_norm_sq_integrable f1_flatSection)]
    congr 1; ext u
    dsimp only [f1]
    rw [f0_weyl_unipMat, sphericalFlat_weyl_unipMat]
    by_cases hu : ‖u‖ ≤ 1
    · rw [if_pos hu, max_eq_left hu]; simp
    · rw [if_neg hu]; simp
  rw [flatNormConst_sphericalFlat, flatNormConst_f0] at hsplit
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (p_gt_one (p := p)))
  field_simp [hp1] at hsplit ⊢
  linarith

private lemma tsum_int_split_real (f : ℤ → ℝ)
    (hpos : Summable (fun n : ℕ => f (n : ℤ)))
    (hneg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)))) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  let f₁ : ℤ → ℝ := fun k => if 0 ≤ k then f k else 0
  let f₂ : ℤ → ℝ := fun k => if 0 ≤ k then 0 else f k
  have h1 : HasSum f₁ (∑' n : ℕ, f (n : ℤ)) := by
    rw [← Function.Injective.hasSum_iff (g := fun n : ℕ => (n : ℤ)) Nat.cast_injective]
    · have hcomp : f₁ ∘ (fun n : ℕ => (n : ℤ)) = fun n : ℕ => f (n : ℤ) := by
        ext n; simp [f₁]
      rw [hcomp]; exact hpos.hasSum
    · intro k hk
      simp only [f₁]
      rw [if_neg]
      intro h0
      exact hk ⟨k.toNat, Int.toNat_of_nonneg h0⟩
  have h2 : HasSum f₂ (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
    let g : ℕ → ℤ := fun n => -((n + 1 : ℕ) : ℤ)
    have hg : Function.Injective g := fun a b hab => by dsimp [g] at hab; omega
    rw [← Function.Injective.hasSum_iff (g := g) hg]
    · have hcomp : f₂ ∘ g = fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)) := by
        ext n; simp only [Function.comp_apply, f₂, g]; rw [if_neg (by omega)]
      rw [hcomp]; exact hneg.hasSum
    · intro k hk
      simp only [f₂]
      rw [if_pos]
      by_contra hlt
      exact hk ⟨(-k - 1).toNat, by
        dsimp [g]
        have : ((-k - 1).toNat : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
        omega⟩
  have heq : (fun k => f₁ k + f₂ k) = f := by
    ext k; simp only [f₁, f₂]; split_ifs <;> simp
  have hadd := h1.add h2
  rw [heq] at hadd
  exact hadd.tsum_eq

private lemma tsum_neg_nat_le_tsum_int {f : ℤ → ℝ} (hf : Summable f) (hnn : ∀ k, 0 ≤ f k) :
    ∑' m : ℕ, f (-(m : ℤ)) ≤ ∑' k : ℤ, f k := by
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hneg : Summable (fun m : ℕ => f (-(m : ℤ))) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).2
  have hneg_shift : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff (f := fun m : ℕ => f (-(m : ℤ))) 1).mpr hneg
  rw [tsum_int_split_real f hpos hneg_shift, hneg.tsum_eq_zero_add]
  have h0_le : f 0 ≤ ∑' n : ℕ, f (n : ℤ) := by
    simpa only [Nat.cast_zero] using hpos.le_tsum 0 (fun _ _ => hnn _)
  have h0_eq : f (-(0 : ℕ)) = f 0 := by simp
  rw [h0_eq]
  exact add_le_add h0_le le_rfl

private lemma spherical_real_kirillov_lower_bound {ψ : AddChar ℚ_[p] ℂ}
    (hψ : IsUnramifiedAddChar p ψ) {W₀ : ℂ → ℂ → GL2 p → ℂ}
    (hW₀ : IsWhittakerCont p ψ (sphericalFlat p) W₀)
    {σ : ℝ} (hσ : |σ| < 1 / 2) :
    (1 - (p : ℝ) ^ (-(1 - 2 * |σ|)))⁻¹ ≤
      kirillovNormSq p (fun g => (W₀ σ (-σ) 1)⁻¹ * W₀ σ (-σ) g) := by
  have hW_diag : ∀ y : ℚ_[p]ˣ, W₀ σ (-σ) (diagMat p y) = W_sph_diag p σ (-σ) y := fun y =>
    entire_pair_eq_of_re_pos (fun a b => W₀ a b (diagMat p y)) (fun a b => W_sph_diag p a b y)
      (hW₀.1 (diagMat p y)) (W_sph_diag_differentiable y)
      (fun a b hab => by
        rw [hW₀.2 a b (diagMat p y) hab, jacquetWhittaker_sphericalFlat_diagMat hψ hab])
      σ (-σ)
  have hW1 : W₀ σ (-σ) 1 = 1 - (p : ℂ) ^ (-((σ : ℂ) - (-σ)) - 1) := by
    have h := hW_diag 1
    rw [diagMat_one] at h
    simpa [W_sph_diag, cpowNorm_one] using h
  have hW1_ne : W₀ σ (-σ) 1 ≠ 0 := by
    rw [hW1]
    intro h0
    have h1 : (p : ℂ) ^ (-((σ : ℂ) - (-σ)) - 1) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg (fun z : ℂ => ‖z‖) h1
    rw [norm_p_cpow, norm_one] at hnorm
    have hre : (-((σ : ℂ) - (-σ)) - 1).re = -2 * σ - 1 := by simp; ring
    rw [hre] at hnorm
    have hneg : -2 * σ - 1 < 0 := by linarith [(abs_lt.mp hσ).1]
    exact ne_of_lt (Real.rpow_lt_one_of_one_lt_of_neg (p_gt_one (p := p)) hneg) hnorm
  let c : ℤ → ℝ := fun k =>
    if k ≤ 0 then
      let m : ℕ := (-k).toNat
      (p : ℝ) ^ (-(m : ℝ)) *
        (∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ)) ^ 2
    else 0
  have hc_nn : ∀ k, 0 ≤ c k := fun k => by
    dsimp only [c]; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (le_of_lt (p_pos (p := p))) _) (sq_nonneg _)
    · exact le_refl 0
  have hrad : ∀ (k : ℤ) (y : ℚ_[p]ˣ), ‖(y : ℚ_[p])‖ = (p : ℝ) ^ k →
      ‖(W₀ σ (-σ) 1)⁻¹ * W₀ σ (-σ) (diagMat p y)‖ ^ 2 = c k := by
    intro k y hy
    rw [hW_diag y]
    by_cases hk : k ≤ 0
    · have hy1 : ‖(y : ℚ_[p])‖ ≤ 1 := by
        rw [hy]; exact zpow_le_one_of_nonpos₀ (le_of_lt (p_gt_one (p := p))) hk
      have hhy0 : (y : ℚ_[p]) ≠ 0 := Units.ne_zero y
      have hval : (y : ℚ_[p]).valuation = -k := by
        rw [Padic.norm_eq_zpow_neg_valuation hhy0] at hy
        have := zpow_right_injective₀ (p_pos (p := p)) (ne_of_gt (p_gt_one (p := p))) hy
        omega
      let m : ℕ := (-k).toNat
      have hm : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hW_eq : W_sph_diag p σ (-σ) y = W₀ σ (-σ) 1 *
          (cpowNorm p (y : ℚ_[p]) (1 / 2) *
            ∑ j ∈ Finset.range (m + 1),
              (p : ℂ) ^ (-(j : ℂ) * (σ : ℂ) - ((m - j : ℕ) : ℂ) * (-(σ : ℂ)))) := by
        rw [W_sph_diag, if_pos hy1, hW1]
        dsimp only
        rw [hval, mul_assoc]
      rw [hW_eq, ← mul_assoc, inv_mul_cancel₀ hW1_ne, one_mul, norm_mul, mul_pow,
        norm_cpowNorm hhy0, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
        hy, ← Real.rpow_intCast, ← Real.rpow_mul (le_of_lt (p_pos (p := p))),
        ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (p_pos (p := p)))]
      have hexp1 : (k : ℝ) * (1 / 2) * (2 : ℕ) = -(m : ℝ) := by
        have : (m : ℝ) = -(k : ℝ) := by exact_mod_cast hm
        linarith
      rw [hexp1]
      have hsum_real : ∑ j ∈ Finset.range (m + 1),
            (p : ℂ) ^ (-(j : ℂ) * (σ : ℂ) - ((m - j : ℕ) : ℂ) * (-(σ : ℂ))) =
          ((∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Complex.ofReal_cpow (le_of_lt (p_pos (p := p))), Complex.ofReal_natCast]
        congr 1
        have hmj : ((m - j : ℕ) : ℂ) = (m : ℂ) - (j : ℂ) := Nat.cast_sub (by omega)
        rw [hmj]; push_cast; ring
      rw [hsum_real, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (le_of_lt (p_pos (p := p))) _)]
      dsimp only [c]; rw [if_pos hk]
    · have hy1 : ¬ ‖(y : ℚ_[p])‖ ≤ 1 := by
        rw [hy, ← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ (p_gt_one (p := p))]; exact hk
      rw [W_sph_diag, if_neg hy1, mul_zero, norm_zero, zero_pow two_ne_zero]
      dsimp only [c]; rw [if_neg hk]
  let r : ℝ := (p : ℝ) ^ (-(1 - 2 * |σ|))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (p_pos (p := p)) _
  have hr_lt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (p_gt_one (p := p)) (by linarith)
  have hcm_bound : ∀ m : ℕ, c (-(m : ℤ)) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m := by
    intro m
    dsimp only [c]
    rw [if_pos (by omega)]
    have hto : (-(-(m : ℤ))).toNat = m := by simp
    rw [hto]
    have hterm_le : ∀ j ∈ Finset.range (m + 1),
        (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ) ≤ (p : ℝ) ^ ((m : ℝ) * |σ|) := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt (p_gt_one (p := p))) ?_
      have hj_le : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show j ≤ m by omega)
      have habs : |(m : ℝ) - 2 * (j : ℝ)| ≤ (m : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      calc ((m : ℝ) - 2 * (j : ℝ)) * σ ≤ |((m : ℝ) - 2 * (j : ℝ)) * σ| := le_abs_self _
        _ = |(m : ℝ) - 2 * (j : ℝ)| * |σ| := abs_mul _ _
        _ ≤ (m : ℝ) * |σ| := mul_le_mul_of_nonneg_right habs (abs_nonneg σ)
    have hsum_le : ∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ) ≤
        ((m + 1 : ℕ) : ℝ) * (p : ℝ) ^ ((m : ℝ) * |σ|) := by
      calc ∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ)
          ≤ ∑ _ ∈ Finset.range (m + 1), (p : ℝ) ^ ((m : ℝ) * |σ|) := Finset.sum_le_sum hterm_le
        _ = ((m + 1 : ℕ) : ℝ) * (p : ℝ) ^ ((m : ℝ) * |σ|) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (p : ℝ) ^ (-(m : ℝ)) *
          (∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ)) ^ 2
        ≤ (p : ℝ) ^ (-(m : ℝ)) * (((m + 1 : ℕ) : ℝ) * (p : ℝ) ^ ((m : ℝ) * |σ|)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
            Real.rpow_nonneg (le_of_lt (p_pos (p := p))) _) hsum_le 2)
            (Real.rpow_nonneg (le_of_lt (p_pos (p := p))) _)
      _ = ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m := by
          rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((m : ℝ) * |σ|)),
            ← Real.rpow_mul (le_of_lt (p_pos (p := p))),
            mul_left_comm, ← Real.rpow_add (p_pos (p := p)),
            ← Real.rpow_natCast r, ← Real.rpow_mul (le_of_lt (p_pos (p := p)))]
          congr 2; push_cast; ring
  have hcm_ge : ∀ m : ℕ, r ^ m ≤ c (-(m : ℤ)) := by
    intro m
    dsimp only [c]
    rw [if_pos (by omega)]
    have hto : (-(-(m : ℤ))).toNat = m := by simp
    rw [hto]
    have hsum_ge : (p : ℝ) ^ ((m : ℝ) * |σ|) ≤
        ∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ) := by
      by_cases hσ0 : 0 ≤ σ
      · calc (p : ℝ) ^ ((m : ℝ) * |σ|)
            = (p : ℝ) ^ (((m : ℝ) - 2 * ((0 : ℕ) : ℝ)) * σ) := by rw [abs_of_nonneg hσ0]; simp
          _ ≤ ∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ) :=
            Finset.single_le_sum (f := fun j : ℕ => (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ))
              (fun _ _ => Real.rpow_nonneg (le_of_lt (p_pos (p := p))) _)
              (Finset.mem_range.mpr (Nat.zero_lt_succ m))
      · calc (p : ℝ) ^ ((m : ℝ) * |σ|)
            = (p : ℝ) ^ (((m : ℝ) - 2 * (m : ℝ)) * σ) := by
              rw [abs_of_neg (lt_of_not_ge hσ0)]; congr 1; ring
          _ ≤ ∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ) :=
            Finset.single_le_sum (f := fun j : ℕ => (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ))
              (fun _ _ => Real.rpow_nonneg (le_of_lt (p_pos (p := p))) _)
              (Finset.mem_range.mpr (Nat.lt_succ_self m))
    calc r ^ m = (p : ℝ) ^ (-(m : ℝ)) * ((p : ℝ) ^ ((m : ℝ) * |σ|)) ^ 2 := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ ((m : ℝ) * |σ|)),
            ← Real.rpow_mul (le_of_lt (p_pos (p := p))),
            ← Real.rpow_add (p_pos (p := p)), ← Real.rpow_natCast r,
            ← Real.rpow_mul (le_of_lt (p_pos (p := p)))]
          congr 1; push_cast; ring
      _ ≤ (p : ℝ) ^ (-(m : ℝ)) *
            (∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (((m : ℝ) - 2 * (j : ℝ)) * σ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Real.rpow_nonneg (le_of_lt (p_pos (p := p))) _) hsum_ge 2)
            (Real.rpow_nonneg (le_of_lt (p_pos (p := p))) _)
  have hsum_neg : Summable (fun m : ℕ => c (-(m : ℤ))) := by
    have hdom : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m) := by
      have h1 : Summable (fun m : ℕ => (m : ℝ) ^ 2 * r ^ m) :=
        summable_pow_mul_geometric_of_norm_lt_one 2
          (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt1)
      have h2 : Summable (fun m : ℕ => (m : ℝ) * r ^ m) := by
        simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
          (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt1)
      have h3 : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_lt_one hr_pos.le hr_lt1
      have heq : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m) =
          fun m : ℕ => ((m : ℝ) ^ 2 * r ^ m + 2 * ((m : ℝ) * r ^ m)) + r ^ m := by
        ext m; push_cast; ring
      rw [heq]
      exact (h1.add (h2.mul_left 2)).add h3
    exact Summable.of_nonneg_of_le (fun m => hc_nn _) hcm_bound hdom
  have hsum_c : Summable c := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, hsum_neg⟩
    have h0 : ∀ n : ℕ, n ≠ 0 → c (n : ℤ) = 0 := fun n hn => by
      dsimp only [c]; rw [if_neg (by omega)]
    exact summable_of_ne_finset_zero (s := {0}) fun n hn => h0 n (by simpa using hn)
  rw [kirillovNormSq_of_radial hc_nn hrad hsum_c]
  have hge_tsum : ∑' m : ℕ, r ^ m ≤ ∑' k : ℤ, c k := by
    have h1 : ∑' m : ℕ, r ^ m ≤ ∑' m : ℕ, c (-(m : ℤ)) :=
      Summable.tsum_le_tsum hcm_ge (summable_geometric_of_lt_one hr_pos.le hr_lt1) hsum_neg
    have h2 : ∑' m : ℕ, c (-(m : ℤ)) ≤ ∑' k : ℤ, c k :=
      tsum_neg_nat_le_tsum_int hsum_c hc_nn
    exact le_trans h1 h2
  rwa [tsum_geometric_of_lt_one hr_pos.le hr_lt1] at hge_tsum

private lemma spherical_real_tendsto_atTop {ψ : AddChar ℚ_[p] ℂ}
    (hψ : IsUnramifiedAddChar p ψ) {W₀ : ℂ → ℂ → GL2 p → ℂ}
    (hW₀ : IsWhittakerCont p ψ (sphericalFlat p) W₀) :
    Tendsto (fun σ : ℝ => kirillovNormSq p (fun g => (W₀ σ (-σ) 1)⁻¹ * W₀ σ (-σ) g))
      (𝓝[<] (1 / 2 : ℝ)) atTop ∧
    Tendsto (fun σ : ℝ => kirillovNormSq p (fun g => (W₀ σ (-σ) 1)⁻¹ * W₀ σ (-σ) g))
      (𝓝[>] (-(1 / 2 : ℝ))) atTop := by
  have haux : ∀ (a : ℝ) (F : Filter ℝ),
      Tendsto (fun σ : ℝ => 1 - 2 * |σ|) F (𝓝[>] 0) →
      (∀ᶠ σ in F, |σ| < 1 / 2) →
      Tendsto (fun σ : ℝ => kirillovNormSq p (fun g => (W₀ σ (-σ) 1)⁻¹ * W₀ σ (-σ) g)) F atTop := by
    intro _ F htend hev
    have hden : Tendsto (fun σ : ℝ => 1 - (p : ℝ) ^ (-(1 - 2 * |σ|))) F (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ => 1 - (p : ℝ) ^ (-t)) 0 :=
          continuousAt_const.sub ((Real.continuousAt_const_rpow (p_ne_zero_real (p := p))).comp
            continuous_neg.continuousAt)
        have hcont0 : Tendsto (fun t : ℝ => 1 - (p : ℝ) ^ (-t)) (𝓝 0) (𝓝 0) := by
          simpa using hcont.tendsto
        exact hcont0.comp (tendsto_nhds_of_tendsto_nhdsWithin htend)
      · filter_upwards [hev] with σ hσ
        rw [Set.mem_Ioi, sub_pos]
        exact Real.rpow_lt_one_of_one_lt_of_neg (p_gt_one (p := p)) (by linarith)
    have hinv : Tendsto (fun σ : ℝ => (1 - (p : ℝ) ^ (-(1 - 2 * |σ|)))⁻¹) F atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    refine tendsto_atTop_mono' F ?_ hinv
    filter_upwards [hev] with σ hσ
    exact spherical_real_kirillov_lower_bound hψ hW₀ hσ
  constructor
  · refine haux (1 / 2) (𝓝[<] (1 / 2 : ℝ)) ?_ ?_
    · rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun σ : ℝ => 1 - 2 * |σ|) :=
          continuous_const.sub (continuous_const.mul continuous_abs)
        have h0 : (1 : ℝ) - 2 * |(1 / 2 : ℝ)| = 0 := by norm_num
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with σ hσ
        rw [Set.mem_Ioi, abs_of_pos hσ.1]; linarith [hσ.2]
    · filter_upwards [Ioo_mem_nhdsLT (show (-(1 / 2 : ℝ)) < 1 / 2 by norm_num)] with σ hσ
      exact abs_lt.mpr hσ
  · refine haux (-(1 / 2)) (𝓝[>] (-(1 / 2 : ℝ))) ?_ ?_
    · rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun σ : ℝ => 1 - 2 * |σ|) :=
          continuous_const.sub (continuous_const.mul continuous_abs)
        have h0 : (1 : ℝ) - 2 * |(-(1 / 2 : ℝ))| = 0 := by norm_num
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (-(1 / 2 : ℝ)) < 0 by norm_num)] with σ hσ
        rw [Set.mem_Ioi, abs_of_neg hσ.2]; linarith [hσ.1]
    · filter_upwards [Ioo_mem_nhdsGT (show (-(1 / 2 : ℝ)) < 1 / 2 by norm_num)] with σ hσ
      exact abs_lt.mpr hσ

private def hSec (p : ℕ) [Fact p.Prime] (μ ν : ℂ) (g : GL2 p) : ℂ :=
  f0 p μ ν g - (p : ℂ)⁻¹ * bigCellCoset p 0 (-1) μ ν g

private lemma exists_hSec_whittaker {ψ : AddChar ℚ_[p] ℂ} (hψ : IsUnramifiedAddChar p ψ) :
    ∃ h W_h : ℂ → ℂ → GL2 p → ℂ,
      (∀ μ ν, InPrincipalSeries p μ ν (h μ ν) ∧ ¬ IsSpherical p (h μ ν)) ∧
      (∀ g, Differentiable ℂ (fun z : ℂ × ℂ => h z.1 z.2 g)) ∧
      IsWhittakerCont p ψ h W_h ∧
      (∀ μ ν (y : ℚ_[p]ˣ), W_h μ ν (diagMat p y) = if ‖(y : ℚ_[p])‖ = 1 then 1 else 0) ∧
      (∀ μ ν, W_h μ ν 1 = 1 ∧ kirillovNormSq p (W_h μ ν) = 1) := by
  rcases exists_W_of_flatSection hψ (f0_flatSection (p := p)) with ⟨W0, hW0⟩
  have hW0_diag : ∀ μ ν (y : ℚ_[p]ˣ), W0 μ ν (diagMat p y) = W_f0_diag p μ ν y := fun μ ν y =>
    entire_pair_eq_of_re_pos (fun a b => W0 a b (diagMat p y)) (fun a b => W_f0_diag p a b y)
      (hW0.1 (diagMat p y)) (W_f0_diag_differentiable y)
      (fun a b hab => by rw [hW0.2 a b (diagMat p y) hab, jacquetWhittaker_f0_diagMat hψ]) μ ν
  let Wh : ℂ → ℂ → GL2 p → ℂ := fun μ ν g =>
    W0 μ ν g - (p : ℂ)⁻¹ * ((p : ℂ) ^ (-(ν - 1 / 2))) * W0 μ ν (g * diagMat p (pUnit p (-1)))
  refine ⟨hSec p, Wh, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    refine ⟨inPrincipalSeries_sub (f0_flatSection.1 μ ν)
        (inPrincipalSeries_smul (bigCellCoset_inPrincipalSeries 0 (-1) μ ν) _), ?_⟩
    intro hsph
    have h1 := hsph 1 (weyl p) isInK_weyl
    rw [one_mul] at h1
    have hb1 : IsBorel p (1 : GL2 p) := by simp [IsBorel]
    have hh1 : hSec p μ ν 1 = 0 := by
      simp [hSec, f0_of_isBorel μ ν hb1, bigCellCoset_of_isBorel 0 (-1) μ ν hb1]
    have hhw : hSec p μ ν (weyl p) = 1 - (p : ℂ)⁻¹ := by
      have hf0w : f0 p μ ν (weyl p) = 1 := by
        simpa [unipMat_zero] using f0_weyl_unipMat (p := p) μ ν 0
      have hbcw : bigCellCoset p 0 (-1) μ ν (weyl p) = 1 := by
        have := bigCellCoset_weyl_unipMat (p := p) 0 (-1) μ ν 0
        rw [unipMat_zero, mul_one, sub_zero, norm_zero,
          if_pos (le_of_lt (zpow_pos (p_pos (p := p)) _))] at this
        exact this
      simp [hSec, hf0w, hbcw]
    rw [hh1, hhw] at h1
    exact one_sub_p_inv_ne_zero (p := p) (by simpa [Complex.cpow_neg_one] using h1)
  · intro g
    exact (f0_differentiable g).sub
      ((differentiable_const _).mul (bigCellCoset_differentiable 0 (-1) g))
  · refine ⟨fun g => ?_, fun μ ν g hre => ?_⟩
    · have hsnd : Differentiable ℂ (fun z : ℂ × ℂ => z.2) := differentiable_snd
      have hsc : Differentiable ℂ (fun z : ℂ × ℂ => (p : ℂ)⁻¹ * (p : ℂ) ^ (-(z.2 - 1 / 2))) :=
        (differentiable_const _).mul (differentiable_p_cpow (hsnd.sub (differentiable_const _)).neg)
      exact (hW0.1 g).sub (hsc.mul (hW0.1 _))
    · dsimp only [Wh]
      rw [hW0.2 μ ν g hre, hW0.2 μ ν _ hre]
      unfold jacquetWhittaker hSec bigCellCoset
      have hfun : (fun x : ℚ_[p] =>
          (f0 p μ ν (weyl p * unipMat p x * g) -
            (p : ℂ)⁻¹ * ((p : ℂ) ^ (((-1 : ℤ) : ℂ) * (ν - 1 / 2)) *
              f0 p μ ν (weyl p * unipMat p x * g * unipMat p (-0) *
                diagMat p (pUnit p (-1))))) * ψ (-x)) =
          fun x => f0 p μ ν (weyl p * unipMat p x * g) * ψ (-x) -
            (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ν - 1 / 2)) *
              (f0 p μ ν (weyl p * unipMat p x * (g * diagMat p (pUnit p (-1)))) * ψ (-x)) := by
        ext x; simp [neg_zero, unipMat_zero, mul_assoc]; ring
      have hs1 : Integrable (fun x : ℚ_[p] => f0 p μ ν (weyl p * unipMat p x * g) * ψ (-x))
          (padicHaar p) := by
        simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
          (continuous_inPrincipalSeries_weyl_translate (f0_flatSection.1 μ ν) g)
          (integrable_f0_translate hre g) (-1)
      have hs2 : Integrable (fun x : ℚ_[p] =>
          f0 p μ ν (weyl p * unipMat p x * (g * diagMat p (pUnit p (-1)))) * ψ (-x))
          (padicHaar p) := by
        simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
          (continuous_inPrincipalSeries_weyl_translate (f0_flatSection.1 μ ν) _)
          (integrable_f0_translate hre _) (-1)
      rw [hfun, integral_sub hs1 (hs2.const_mul _), integral_const_mul]
  · intro μ ν y
    dsimp only [Wh]
    rw [diagMat_mul, hW0_diag μ ν y, hW0_diag μ ν (y * pUnit p (-1))]
    dsimp only [W_f0_diag]
    have hnorm_prod : ‖((y * pUnit p (-1) : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 ↔ ‖(y : ℚ_[p])‖ < 1 := by
      rw [Units.val_mul, norm_mul, norm_pUnit, neg_neg, zpow_one,
        ← le_div_iff₀ (p_pos (p := p)), one_div, ← zpow_neg_one,
        show (-1 : ℤ) = 0 - 1 by norm_num, ← padic_norm_lt_iff_le_pred (k := 0), zpow_zero]
    simp only [hnorm_prod]
    by_cases h1 : ‖(y : ℚ_[p])‖ = 1
    · rw [if_pos h1.le, if_neg (not_lt_of_ge h1.ge), if_pos h1, mul_zero, sub_zero,
        cpowNorm_of_norm_eq_one h1]
    · by_cases hlt : ‖(y : ℚ_[p])‖ < 1
      · rw [if_pos hlt.le, if_pos hlt, if_neg h1, Units.val_mul, cpowNorm_mul, pUnit_val,
          cpowNorm_p_zpow, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
        have hcancel : (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ν - 1 / 2)) * (p : ℂ) ^ (ν + 1 / 2) = 1 := by
          rw [← Complex.cpow_neg_one (p : ℂ), ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)),
            ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
          have : (-1 : ℂ) + -(ν - 1 / 2) + (ν + 1 / 2) = 0 := by ring
          rw [this, Complex.cpow_zero]
        calc cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) -
              (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ν - 1 / 2)) *
                (cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) * (p : ℂ) ^ (ν + 1 / 2))
            = cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) *
                (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ν - 1 / 2)) * (p : ℂ) ^ (ν + 1 / 2)) := by ring
          _ = 0 := by rw [hcancel, sub_self, mul_zero]
      · have hgt : ¬ ‖(y : ℚ_[p])‖ ≤ 1 := fun hle =>
          hlt (lt_of_le_of_ne hle h1)
        rw [if_neg hgt, if_neg hlt, if_neg h1]; ring
  · intro μ ν
    have hdiag : ∀ y : ℚ_[p]ˣ, Wh μ ν (diagMat p y) = if ‖(y : ℚ_[p])‖ = 1 then 1 else 0 := by
      intro y
      dsimp only [Wh]
      rw [diagMat_mul, hW0_diag μ ν y, hW0_diag μ ν (y * pUnit p (-1))]
      dsimp only [W_f0_diag]
      have hnorm_prod : ‖((y * pUnit p (-1) : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 ↔ ‖(y : ℚ_[p])‖ < 1 := by
        rw [Units.val_mul, norm_mul, norm_pUnit, neg_neg, zpow_one,
          ← le_div_iff₀ (p_pos (p := p)), one_div, ← zpow_neg_one,
          show (-1 : ℤ) = 0 - 1 by norm_num, ← padic_norm_lt_iff_le_pred (k := 0), zpow_zero]
      simp only [hnorm_prod]
      by_cases h1 : ‖(y : ℚ_[p])‖ = 1
      · rw [if_pos h1.le, if_neg (not_lt_of_ge h1.ge), if_pos h1, mul_zero, sub_zero,
          cpowNorm_of_norm_eq_one h1]
      · by_cases hlt : ‖(y : ℚ_[p])‖ < 1
        · rw [if_pos hlt.le, if_pos hlt, if_neg h1, Units.val_mul, cpowNorm_mul, pUnit_val,
            cpowNorm_p_zpow, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
          have hcancel : (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ν - 1 / 2)) * (p : ℂ) ^ (ν + 1 / 2) = 1 := by
            rw [← Complex.cpow_neg_one (p : ℂ), ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p)),
              ← Complex.cpow_add _ _ (p_ne_zero_complex (p := p))]
            have : (-1 : ℂ) + -(ν - 1 / 2) + (ν + 1 / 2) = 0 := by ring
            rw [this, Complex.cpow_zero]
          calc cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) -
                (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ν - 1 / 2)) *
                  (cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) * (p : ℂ) ^ (ν + 1 / 2))
              = cpowNorm p (y : ℚ_[p]) (ν + 1 / 2) *
                  (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ν - 1 / 2)) * (p : ℂ) ^ (ν + 1 / 2)) := by ring
            _ = 0 := by rw [hcancel, sub_self, mul_zero]
        · have hgt : ¬ ‖(y : ℚ_[p])‖ ≤ 1 := fun hle => hlt (lt_of_le_of_ne hle h1)
          rw [if_neg hgt, if_neg hlt, if_neg h1]; ring
    constructor
    · have h1 := hdiag 1
      rw [diagMat_one] at h1
      simpa using h1
    · let c : ℤ → ℝ := fun k => if k = 0 then 1 else 0
      have hc_nn : ∀ k, 0 ≤ c k := fun k => by dsimp [c]; split_ifs <;> norm_num
      have hrad : ∀ (k : ℤ) (y : ℚ_[p]ˣ), ‖(y : ℚ_[p])‖ = (p : ℝ) ^ k →
          ‖Wh μ ν (diagMat p y)‖ ^ 2 = c k := by
        intro k y hy
        rw [hdiag y, hy]
        have hiff : (p : ℝ) ^ k = 1 ↔ k = 0 := by
          rw [← zpow_zero (p : ℝ)]
          exact (zpow_right_injective₀ (p_pos (p := p)) (ne_of_gt (p_gt_one (p := p)))).eq_iff
        dsimp only [c]
        simp only [hiff]
        split_ifs <;> simp
      have hsum : Summable c := summable_of_ne_finset_zero (s := {0}) fun k hk => by
        dsimp [c]; rw [if_neg (by simpa using hk)]
      rw [kirillovNormSq_of_radial hc_nn hrad hsum, tsum_ite_eq]

private lemma star_p_cpow_tempered {μ ν : ℂ} (hμ : μ.re = 0) (hν : ν.re = 0) :
    starRingEnd ℂ ((p : ℂ) ^ (-(μ - ν) - 1)) = (p : ℂ) ^ (μ - ν - 1) := by
  have harg : ((p : ℂ)).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (le_of_lt (p_pos (p := p)))]
    exact ne_of_lt Real.pi_pos
  have hconj := Complex.cpow_conj (p : ℂ) (-(μ - ν) - 1) harg
  rw [Complex.conj_natCast] at hconj
  rw [← hconj]
  congr 1
  have hμs : starRingEnd ℂ μ = -μ := by
    apply Complex.ext <;> simp [hμ]
  have hνs : starRingEnd ℂ ν = -ν := by
    apply Complex.ext <;> simp [hν]
  simp [hμs, hνs]; ring

private lemma main_for_prime (p : ℕ) [Fact p.Prime] (ψ : AddChar ℚ_[p] ℂ)
    (hψ : IsUnramifiedAddChar p ψ) :
    (FlatSection p (sphericalFlat p) ∧
      (∀ μ ν, IsSpherical p (sphericalFlat p μ ν) ∧ sphericalFlat p μ ν 1 = 1) ∧
      (∀ f F₁ F₂, IsNormIntertwineCont p f F₁ → IsNormIntertwineCont p f F₂ → F₁ = F₂) ∧
      (∀ f W₁ W₂, IsWhittakerCont p ψ f W₁ → IsWhittakerCont p ψ f W₂ → W₁ = W₂) ∧
      (∃ F₀, IsNormIntertwineCont p (sphericalFlat p) F₀ ∧
        ∀ μ ν g, F₀ μ ν g =
          ((1 - (p : ℂ) ^ (-(μ - ν) - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) *
            sphericalFlat p ν μ g) ∧
      (∃ W₀, IsWhittakerCont p ψ (sphericalFlat p) W₀ ∧
        (∀ μ ν, W₀ μ ν 1 = 1 - (p : ℂ) ^ (-(μ - ν) - 1)) ∧
        (∀ μ ν : ℂ, μ.re = 0 → ν.re = 0 →
          (kirillovNormSq p (fun g => (W₀ μ ν 1)⁻¹ * W₀ μ ν g) : ℂ) =
            (((p : ℂ) + 1) / ((p : ℂ) - 1)) /
              ((1 - (p : ℂ) ^ (μ - ν - 1)) * (1 - (p : ℂ) ^ (ν - μ - 1)))) ∧
        Tendsto (fun σ : ℝ =>
          kirillovNormSq p (fun g => (W₀ σ (-σ) 1)⁻¹ * W₀ σ (-σ) g))
          (𝓝[<] (1 / 2 : ℝ)) atTop ∧
        Tendsto (fun σ : ℝ =>
          kirillovNormSq p (fun g => (W₀ σ (-σ) 1)⁻¹ * W₀ σ (-σ) g))
          (𝓝[>] (-(1 / 2 : ℝ))) atTop)) ∧
    ((∃ f₀ f₁ W₀ W₁,
        FlatSection p f₀ ∧ FlatSection p f₁ ∧
        (∀ μ ν, ¬ IsSpherical p (f₀ μ ν) ∧ ¬ IsSpherical p (f₁ μ ν)) ∧
        IsWhittakerCont p ψ f₀ W₀ ∧ IsWhittakerCont p ψ f₁ W₁ ∧
        (∀ μ ν, W₀ μ ν 1 = 1 ∧ W₁ μ ν 1 = -((p : ℂ) ^ (-(μ - ν) - 1))) ∧
        (∀ μ ν : ℂ, μ.re = 0 → ν.re = 0 →
          kirillovNormSq p (fun g => (W₀ μ ν 1)⁻¹ * W₀ μ ν g) = (p : ℝ) / ((p : ℝ) - 1) ∧
          kirillovNormSq p (fun g => (W₁ μ ν 1)⁻¹ * W₁ μ ν g) =
            (p : ℝ) ^ 2 / ((p : ℝ) - 1))) ∧
      (∃ h W_h,
        (∀ μ ν, InPrincipalSeries p μ ν (h μ ν) ∧ ¬ IsSpherical p (h μ ν)) ∧
        (∀ g, Differentiable ℂ (fun z : ℂ × ℂ => h z.1 z.2 g)) ∧
        IsWhittakerCont p ψ h W_h ∧
        (∀ μ ν (y : ℚ_[p]ˣ),
          W_h μ ν (diagMat p y) = if ‖(y : ℚ_[p])‖ = 1 then 1 else 0) ∧
        (∀ μ ν, W_h μ ν 1 = 1 ∧ kirillovNormSq p (W_h μ ν) = 1)) ∧
      (∀ w : ℂ, w ≠ 0 → w ≠ 1 → ∃ f_w W_w,
        FlatSection p f_w ∧ (∀ μ ν, ¬ IsSpherical p (f_w μ ν)) ∧
        IsWhittakerCont p ψ f_w W_w ∧
        0 < flatNormConst p f_w ∧
        (∀ μ ν, W_w μ ν 1 = w - (p : ℂ) ^ (-(μ - ν) - 1)) ∧
        (∀ μ ν : ℂ, μ.re = 0 → ν.re = 0 → W_w μ ν 1 ≠ 0 →
          (kirillovNormSq p (fun g => (W_w μ ν 1)⁻¹ * W_w μ ν g) : ℂ) =
            (flatNormConst p f_w : ℂ) /
              ((w - (p : ℂ) ^ (-(μ - ν) - 1)) *
                (starRingEnd ℂ w - (p : ℂ) ^ ((μ - ν) - 1)))))) ∧
    (∀ f, FlatSection p f →
      ∃ F G W W_refl WF,
        IsNormIntertwineCont p f F ∧
        IsNormIntertwineCont p (fun a b => F b a) G ∧
        IsWhittakerCont p ψ f W ∧
        IsWhittakerCont p ψ (conjReflFlat p f) W_refl ∧
        IsWhittakerCont p ψ (fun a b => F b a) WF ∧
        (∀ μ ν g, G ν μ g = intertwineProdScalar p (μ - ν) * f μ ν g) ∧
        (∀ μ ν, μ - ν = -1 →
          ((∀ g, F μ ν g = 0) ↔ ∃ c : ℂ, ∀ g, f μ ν g = c * sphericalFlat p μ ν g)) ∧
        ((∃ g, f 0 0 g ≠ 0) → 0 < flatNormConst p f) ∧
        (∀ μ ν : ℂ, μ.re = 0 → ν.re = 0 →
          kirillovNormSq p (W μ ν) = flatNormConst p f ∧
          (W μ ν 1 ≠ 0 →
            (kirillovNormSq p (fun g => (W μ ν 1)⁻¹ * W μ ν g) : ℂ) =
              (flatNormConst p f : ℂ) / (W μ ν 1 * W_refl (-μ) (-ν) 1))) ∧
        (∀ μ ν g, WF ν μ g =
          ((1 - (p : ℂ) ^ (μ - ν - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * W μ ν g)) := by
  rcases exists_W_of_flatSection hψ (sphericalFlat_flatSection (p := p)) with ⟨W_sph, hW_sph⟩
  have hW_sph_1 : ∀ μ ν, W_sph μ ν 1 = 1 - (p : ℂ) ^ (-(μ - ν) - 1) := fun μ ν => by
    have h := entire_pair_eq_of_re_pos (fun a b => W_sph a b (diagMat p 1))
      (fun a b => W_sph_diag p a b 1) (hW_sph.1 (diagMat p 1)) (W_sph_diag_differentiable 1)
      (fun a b hab => by rw [hW_sph.2 a b _ hab, jacquetWhittaker_sphericalFlat_diagMat hψ hab]) μ ν
    rw [diagMat_one] at h
    simpa [W_sph_diag, cpowNorm_one] using h
  rcases exists_W_of_flatSection hψ (f0_flatSection (p := p)) with ⟨W_f0, hW_f0⟩
  have hW_f0_1 : ∀ μ ν, W_f0 μ ν 1 = 1 := fun μ ν => by
    have h := entire_pair_eq_of_re_pos (fun a b => W_f0 a b (diagMat p 1))
      (fun a b => W_f0_diag p a b 1) (hW_f0.1 (diagMat p 1)) (W_f0_diag_differentiable 1)
      (fun a b hab => by rw [hW_f0.2 a b _ hab, jacquetWhittaker_f0_diagMat hψ]) μ ν
    rw [diagMat_one] at h
    simpa [W_f0_diag, cpowNorm_one] using h
  refine ⟨?_, ?_, ?_⟩
  · -- Part (A)
    refine ⟨sphericalFlat_flatSection,
      fun μ ν => ⟨sphericalFlat_isSpherical μ ν, sphericalFlat_one μ ν⟩,
      fun _ _ _ h₁ h₂ => isNormIntertwineCont_unique h₁ h₂,
      fun _ _ _ h₁ h₂ => isWhittakerCont_unique h₁ h₂,
      ⟨F_sph p, isNormIntertwineCont_sphericalFlat, fun _ _ _ => rfl⟩,
      ⟨W_sph, hW_sph, hW_sph_1, fun μ ν hμ hν => ?_, spherical_real_tendsto_atTop hψ hW_sph⟩⟩
    rw [kirillovNormSq_smul,
      flatSection_plancherel_constancy hψ sphericalFlat_flatSection hW_sph hμ hν,
      flatNormConst_sphericalFlat, hW_sph_1 μ ν, norm_inv, inv_pow,
      Complex.ofReal_mul, Complex.ofReal_inv, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, map_sub, map_one, star_p_cpow_tempered hμ hν,
      show -(μ - ν) - 1 = ν - μ - 1 by ring, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
    simp only [div_eq_mul_inv]
    ring
  · -- Part (B)
    refine ⟨?_, exists_hSec_whittaker hψ, ?_⟩
    · -- (B)(1): f₀ and f₁
      let W_f1 : ℂ → ℂ → GL2 p → ℂ := fun μ ν g => W_sph μ ν g - W_f0 μ ν g
      have hW_f1 : IsWhittakerCont p ψ (f1 p) W_f1 := by
        refine ⟨fun g => (hW_sph.1 g).sub (hW_f0.1 g), fun μ ν g hre => ?_⟩
        dsimp only [W_f1]
        rw [hW_sph.2 μ ν g hre, hW_f0.2 μ ν g hre]
        unfold jacquetWhittaker f1
        have hfun : (fun x : ℚ_[p] =>
            (sphericalFlat p μ ν (weyl p * unipMat p x * g) -
              f0 p μ ν (weyl p * unipMat p x * g)) * ψ (-x)) =
            fun x => sphericalFlat p μ ν (weyl p * unipMat p x * g) * ψ (-x) -
              f0 p μ ν (weyl p * unipMat p x * g) * ψ (-x) := by ext x; ring
        have hs1 : Integrable (fun x : ℚ_[p] =>
            sphericalFlat p μ ν (weyl p * unipMat p x * g) * ψ (-x)) (padicHaar p) := by
          simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
            (continuous_inPrincipalSeries_weyl_translate (sphericalFlat_flatSection.1 μ ν) g)
            (integrable_sphericalFlat_translate hre g) (-1)
        have hs2 : Integrable (fun x : ℚ_[p] =>
            f0 p μ ν (weyl p * unipMat p x * g) * ψ (-x)) (padicHaar p) := by
          simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
            (continuous_inPrincipalSeries_weyl_translate (f0_flatSection.1 μ ν) g)
            (integrable_f0_translate hre g) (-1)
        rw [hfun, integral_sub hs1 hs2]
      refine ⟨f0 p, f1 p, W_f0, W_f1, f0_flatSection, f1_flatSection,
        fun μ ν => ⟨f0_not_isSpherical μ ν, f1_not_isSpherical μ ν⟩,
        hW_f0, hW_f1, fun μ ν => ⟨hW_f0_1 μ ν, by dsimp [W_f1]; rw [hW_sph_1, hW_f0_1]; ring⟩,
        fun μ ν hμ hν => ?_⟩
      constructor
      · rw [kirillovNormSq_smul, hW_f0_1, inv_one, norm_one, one_pow, one_mul,
          flatSection_plancherel_constancy hψ f0_flatSection hW_f0 hμ hν, flatNormConst_f0]
      · rw [kirillovNormSq_smul, flatSection_plancherel_constancy hψ f1_flatSection hW_f1 hμ hν,
          flatNormConst_f1]
        have hW1_val : W_f1 μ ν 1 = -((p : ℂ) ^ (-(μ - ν) - 1)) := by
          dsimp [W_f1]; rw [hW_sph_1, hW_f0_1]; ring
        rw [hW1_val, norm_inv, norm_neg, norm_p_cpow]
        have hre : (-(μ - ν) - 1).re = -1 := by simp [hμ, hν]
        rw [hre, Real.rpow_neg_one, inv_inv]
        ring
    · -- (B)(3): f_w
      intro w hw0 hw1
      let fw : ℂ → ℂ → GL2 p → ℂ := fun μ ν g => sphericalFlat p μ ν g - (1 - w) * f0 p μ ν g
      let Ww : ℂ → ℂ → GL2 p → ℂ := fun μ ν g => W_sph μ ν g - (1 - w) * W_f0 μ ν g
      have hfw : FlatSection p fw := by
        refine ⟨fun μ ν => inPrincipalSeries_sub (sphericalFlat_flatSection.1 μ ν)
          (inPrincipalSeries_smul (f0_flatSection.1 μ ν) _), fun μ₁ ν₁ μ₂ ν₂ g hg => ?_⟩
        simp only [fw, sphericalFlat_flatSection.2 μ₁ ν₁ μ₂ ν₂ g hg,
          f0_flatSection.2 μ₁ ν₁ μ₂ ν₂ g hg]
      have hWw : IsWhittakerCont p ψ fw Ww := by
        refine ⟨fun g => (hW_sph.1 g).sub ((differentiable_const _).mul (hW_f0.1 g)),
          fun μ ν g hre => ?_⟩
        dsimp only [Ww]
        rw [hW_sph.2 μ ν g hre, hW_f0.2 μ ν g hre]
        unfold jacquetWhittaker fw
        have hfun : (fun x : ℚ_[p] =>
            (sphericalFlat p μ ν (weyl p * unipMat p x * g) -
              (1 - w) * f0 p μ ν (weyl p * unipMat p x * g)) * ψ (-x)) =
            fun x => sphericalFlat p μ ν (weyl p * unipMat p x * g) * ψ (-x) -
              (1 - w) * (f0 p μ ν (weyl p * unipMat p x * g) * ψ (-x)) := by ext x; ring
        have hs1 : Integrable (fun x : ℚ_[p] =>
            sphericalFlat p μ ν (weyl p * unipMat p x * g) * ψ (-x)) (padicHaar p) := by
          simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
            (continuous_inPrincipalSeries_weyl_translate (sphericalFlat_flatSection.1 μ ν) g)
            (integrable_sphericalFlat_translate hre g) (-1)
        have hs2 : Integrable (fun x : ℚ_[p] =>
            f0 p μ ν (weyl p * unipMat p x * g) * ψ (-x)) (padicHaar p) := by
          simpa only [neg_one_mul] using integrable_mul_psi_neg hψ
            (continuous_inPrincipalSeries_weyl_translate (f0_flatSection.1 μ ν) g)
            (integrable_f0_translate hre g) (-1)
        rw [hfun, integral_sub hs1 (hs2.const_mul _), integral_const_mul]
      have hfw_ns : ∀ μ ν, ¬ IsSpherical p (fw μ ν) := by
        intro μ ν hsph
        have h1 := hsph 1 (weyl p) isInK_weyl
        rw [one_mul] at h1
        have hf1 : fw μ ν 1 = 1 := by
          simp [fw, sphericalFlat_one, f0_of_isBorel (b := 1) μ ν (by simp [IsBorel])]
        have hfw_w : fw μ ν (weyl p) = w := by
          have hf0w : f0 p μ ν (weyl p) = 1 := by
            simpa [unipMat_zero] using f0_weyl_unipMat (p := p) μ ν 0
          simp [fw, sphericalFlat_on_K μ ν isInK_weyl, hf0w]
        rw [hf1, hfw_w] at h1
        exact hw1 h1
      have hfw_pos : 0 < flatNormConst p fw :=
        flatNormConst_pos_of_ne_zero hfw ⟨1, by
          simp [fw, sphericalFlat_one, f0_of_isBorel (b := 1) 0 0 (by simp [IsBorel])]⟩
      have hWw1 : ∀ μ ν, Ww μ ν 1 = w - (p : ℂ) ^ (-(μ - ν) - 1) := fun μ ν => by
        dsimp [Ww]; rw [hW_sph_1, hW_f0_1]; ring
      refine ⟨fw, Ww, hfw, hfw_ns, hWw, hfw_pos, hWw1, fun μ ν hμ hν _ => ?_⟩
      rw [kirillovNormSq_smul, flatSection_plancherel_constancy hψ hfw hWw hμ hν, hWw1,
        norm_inv, inv_pow, Complex.ofReal_mul, Complex.ofReal_inv,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub,
        star_p_cpow_tempered hμ hν, div_eq_mul_inv, mul_comm]
  · -- Part (C)
    intro f hf
    rcases exists_F_G_of_flatSection hf with ⟨F, G, hF, hG, hG_eq⟩
    rcases exists_W_of_flatSection hψ hf with ⟨W, hW⟩
    rcases exists_W_of_flatSection hψ (flatSection_conjRefl hf) with ⟨W_refl, hW_refl⟩
    let WF : ℂ → ℂ → GL2 p → ℂ := fun a b g =>
      ((1 - (p : ℂ) ^ (b - a - 1)) / (1 - (p : ℂ) ^ (-1 : ℂ))) * W b a g
    have hWF : IsWhittakerCont p ψ (fun a b => F b a) WF :=
      whittaker_F_functional_eq hψ hf hF hW
    refine ⟨F, G, W, W_refl, WF, hF, hG, hW, hW_refl, hWF, hG_eq,
      fun μ ν hμν => ker_normIntertwine_neg_one hψ hf hF hμν,
      fun hne => flatNormConst_pos_of_ne_zero hf hne,
      fun μ ν hμ hν => ?_, fun _ _ _ => rfl⟩
    have hpl := flatSection_plancherel_constancy hψ hf hW hμ hν
    refine ⟨hpl, fun _ => ?_⟩
    have hrefl : W_refl (-μ) (-ν) 1 = starRingEnd ℂ (W μ ν 1) := by
      have h := whittaker_conjRefl_one hψ hf hW hW_refl (-μ) (-ν)
      have hμs : starRingEnd ℂ (-μ) = μ := by apply Complex.ext <;> simp [hμ]
      have hνs : starRingEnd ℂ (-ν) = ν := by apply Complex.ext <;> simp [hν]
      rwa [hμs, hνs] at h
    rw [kirillovNormSq_smul, hpl, norm_inv, inv_pow, Complex.ofReal_mul, Complex.ofReal_inv,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← hrefl, div_eq_mul_inv, mul_comm]

end

end Mo256605Proof

theorem OMA.solution : type_of% @OMA.S_mo_256605.main := by
  intro p _
  exact ⟨Mo256605Proof.exists_stdPsi, fun ψ hψ => Mo256605Proof.main_for_prime p ψ hψ⟩
