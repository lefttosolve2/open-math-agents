import OMAStatements.S_mo_207503
import Mathlib

namespace OMA.S_mo_207503.Proof

open MeasureTheory TopologicalSpace Filter

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private noncomputable instance : MeasurableSpace ℚ_[3] := borel ℚ_[3]

private instance : BorelSpace ℚ_[3] := ⟨rfl⟩

private def B (n : ℕ) : Set ℚ_[3] := Metric.closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ n)

private lemma mem_B {n : ℕ} {x : ℚ_[3]} : x ∈ B n ↔ ‖x‖ ≤ (3 : ℝ) ^ n := by
  simp [B, Metric.mem_closedBall, dist_zero_right]

private lemma B_clopen (n : ℕ) : IsClopen (B n) :=
  IsUltrametricDist.isClopen_closedBall 0 (pow_pos (by norm_num : (0 : ℝ) < 3) n).ne'

private lemma B_measurable (n : ℕ) : MeasurableSet (B n) :=
  (B_clopen n).isClosed.measurableSet

private lemma B_mono {m n : ℕ} (h : m ≤ n) : B m ⊆ B n := by
  intro x hx
  rw [mem_B] at hx ⊢
  exact hx.trans (pow_le_pow_right₀ (by norm_num) h)

private lemma norm_sub_le_max (x y : ℚ_[3]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max x (-y)

private lemma norm_three : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 3))

private lemma norm_nat_le_one (m : ℕ) : ‖(m : ℚ_[3])‖ ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

private lemma nat_le_three_pow (n : ℕ) : (n : ℝ) ≤ (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith

private lemma continuous_B_ind (n : ℕ) : Continuous ((B n).indicator (fun _ => (1 : ℝ))) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ B n
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [(B_clopen n).isOpen.mem_nhds hx] with y hy
    simp [Set.indicator_of_mem hy]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(B_clopen n).isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [Set.indicator_of_notMem hy]

private def K0 : PositiveCompacts ℚ_[3] where
  carrier := B 0
  isCompact' := isCompact_closedBall 0 1
  interior_nonempty' := ⟨0, by
    rw [(B_clopen 0).isOpen.interior_eq]
    simp [B]⟩

private noncomputable def μ : Measure ℚ_[3] := Measure.addHaarMeasure K0

private instance : Measure.IsAddHaarMeasure μ :=
  Measure.isAddHaarMeasure_addHaarMeasure K0

private lemma mu_B0 : μ (B 0) = 1 :=
  Measure.addHaarMeasure_self (K₀ := K0)

private lemma norm_nat_three_coprime {m : ℕ} (h1 : 0 < m) (h2 : m < 3) :
    ‖(m : ℚ_[3])‖ = 1 := by
  interval_cases m
  · simp
  · have hne : ((2 : ℕ) : ℚ_[3]) ≠ 0 := by norm_num
    have hv : Padic.valuation ((2 : ℕ) : ℚ_[3]) = 0 := by
      rw [Padic.valuation_natCast]
      have h : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      simp [h]
    rw [Padic.norm_eq_zpow_neg_valuation hne, hv]
    simp

private lemma mu_B (n : ℕ) : μ (B n) = (3 : ENNReal) ^ n := by
  induction n with
  | zero => simpa using mu_B0
  | succ n ih =>
    let a : ℚ_[3] := (3 : ℚ_[3]) ^ (-(n + 1 : ℤ))
    have ha : ‖a‖ = (3 : ℝ) ^ (n + 1) := by
      simp only [a]
      rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, norm_inv, norm_pow, norm_three, inv_pow, inv_inv]
    have hcov : B (n + 1) = ⋃ j : Fin 3, (fun z => (j.val : ℚ_[3]) * a + z) '' B n := by
      ext x
      constructor
      · intro hx
        rw [mem_B] at hx
        let yq : ℚ_[3] := (3 : ℚ_[3]) ^ (n + 1) * x
        have hyq : ‖yq‖ ≤ 1 := by
          simp only [yq, norm_mul, norm_pow, norm_three, inv_pow]
          have h3 : ((3 : ℝ) ^ (n + 1))⁻¹ * (3 : ℝ) ^ (n + 1) = 1 :=
            inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
          calc ((3 : ℝ) ^ (n + 1))⁻¹ * ‖x‖
              ≤ ((3 : ℝ) ^ (n + 1))⁻¹ * (3 : ℝ) ^ (n + 1) := by gcongr
            _ = 1 := h3
        let y : ℤ_[3] := ⟨yq, hyq⟩
        let j : Fin 3 := ⟨(PadicInt.toZMod y).val, ZMod.val_lt _⟩
        have hspec := PadicInt.toZMod_spec y
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hspec
        have hcast : (ZMod.cast (PadicInt.toZMod y) : ℤ_[3]) = (j.val : ℤ_[3]) := by
          simp [j, ZMod.cast_eq_val]
        rw [hcast] at hspec
        rcases hspec with ⟨u, hu⟩
        have hdiff : ‖yq - (j.val : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
          have h1 : yq - (j.val : ℚ_[3]) = ((y - (j.val : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) := rfl
          rw [h1, hu, PadicInt.coe_mul, norm_mul]
          have h3c : ‖(((3 : ℕ) : ℤ_[3]) : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
            rw [PadicInt.coe_natCast]
            exact Padic.norm_p (p := 3)
          rw [h3c]
          have hu1 : ‖(u : ℚ_[3])‖ ≤ 1 := u.2
          calc (3 : ℝ)⁻¹ * ‖(u : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ * 1 := by gcongr
            _ = (3 : ℝ)⁻¹ := mul_one _
        refine Set.mem_iUnion.mpr ⟨j, x - (j.val : ℚ_[3]) * a, ?_, by ring⟩
        rw [mem_B]
        have hxa : x - (j.val : ℚ_[3]) * a = a * (yq - (j.val : ℚ_[3])) := by
          have hmul : a * (3 : ℚ_[3]) ^ (n + 1) = 1 := by
            simp only [a]
            have hne : (3 : ℚ_[3]) ≠ 0 := by norm_num
            rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
              zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hne)]
          calc x - (j.val : ℚ_[3]) * a
              = (a * (3 : ℚ_[3]) ^ (n + 1)) * x - (j.val : ℚ_[3]) * a := by rw [hmul, one_mul]
            _ = a * (yq - (j.val : ℚ_[3])) := by simp only [yq]; ring
        rw [hxa, norm_mul, ha]
        calc (3 : ℝ) ^ (n + 1) * ‖yq - (j.val : ℚ_[3])‖
            ≤ (3 : ℝ) ^ (n + 1) * (3 : ℝ)⁻¹ := by gcongr
          _ = (3 : ℝ) ^ n := by rw [pow_succ, mul_inv_cancel_right₀ (by norm_num)]
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨j, z, hz, rfl⟩
        rw [mem_B] at hz ⊢
        have hj : ‖(j.val : ℚ_[3])‖ ≤ 1 := norm_nat_le_one j.val
        have hja : ‖(j.val : ℚ_[3]) * a‖ ≤ (3 : ℝ) ^ (n + 1) := by
          rw [norm_mul, ha]
          calc ‖(j.val : ℚ_[3])‖ * (3 : ℝ) ^ (n + 1) ≤ 1 * (3 : ℝ) ^ (n + 1) := by gcongr
            _ = (3 : ℝ) ^ (n + 1) := one_mul _
        calc ‖(j.val : ℚ_[3]) * a + z‖
            ≤ max ‖(j.val : ℚ_[3]) * a‖ ‖z‖ := IsUltrametricDist.norm_add_le_max _ _
          _ ≤ (3 : ℝ) ^ (n + 1) := max_le hja (hz.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)))
    have hdisj : Pairwise (fun i j : Fin 3 =>
        Disjoint ((fun z => (i.val : ℚ_[3]) * a + z) '' B n)
          ((fun z => (j.val : ℚ_[3]) * a + z) '' B n)) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hxeq⟩
      rw [mem_B] at hz₁ hz₂
      have hdiff_eq : ((i.val : ℚ_[3]) - (j.val : ℚ_[3])) * a = z₂ - z₁ := by
        linear_combination -hxeq
      have hnorm_ij : ‖(i.val : ℚ_[3]) - (j.val : ℚ_[3])‖ = 1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · rw [norm_sub_rev]
          have : (j.val : ℚ_[3]) - (i.val : ℚ_[3]) = ((j.val - i.val : ℕ) : ℚ_[3]) := by
            rw [Nat.cast_sub hlt.le]
          rw [this]
          exact norm_nat_three_coprime (Nat.sub_pos_of_lt hlt) (by omega)
        · have : (i.val : ℚ_[3]) - (j.val : ℚ_[3]) = ((i.val - j.val : ℕ) : ℚ_[3]) := by
            rw [Nat.cast_sub hgt.le]
          rw [this]
          exact norm_nat_three_coprime (Nat.sub_pos_of_lt hgt) (by omega)
      have hLHS : ‖((i.val : ℚ_[3]) - (j.val : ℚ_[3])) * a‖ = (3 : ℝ) ^ (n + 1) := by
        rw [norm_mul, hnorm_ij, one_mul, ha]
      have hRHS : ‖z₂ - z₁‖ ≤ (3 : ℝ) ^ n := by
        calc ‖z₂ - z₁‖ ≤ max ‖z₂‖ ‖z₁‖ := norm_sub_le_max _ _
          _ ≤ (3 : ℝ) ^ n := max_le hz₂ hz₁
      rw [hdiff_eq] at hLHS
      have hlt : (3 : ℝ) ^ n < (3 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 3) n]
      linarith
    have hmeas_img : ∀ j : Fin 3, MeasurableSet ((fun z => (j.val : ℚ_[3]) * a + z) '' B n) := by
      intro j
      have : (fun z => (j.val : ℚ_[3]) * a + z) '' B n =
          (fun x => x - (j.val : ℚ_[3]) * a) ⁻¹' B n := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; simpa using hz
        · intro hx; exact ⟨x - (j.val : ℚ_[3]) * a, hx, by ring⟩
      rw [this]
      exact (B_measurable n).preimage (measurable_id.sub_const _)
    rw [hcov, measure_iUnion hdisj hmeas_img]
    have htrans : ∀ j : Fin 3, μ ((fun z => (j.val : ℚ_[3]) * a + z) '' B n) = μ (B n) := fun j => by
      have h1 : (fun z => (j.val : ℚ_[3]) * a + z) '' B n =
          (fun x => -(j.val : ℚ_[3]) * a + x) ⁻¹' B n := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; simp [hz]
        · intro hx; exact ⟨-(j.val : ℚ_[3]) * a + x, hx, by ring⟩
      rw [h1]
      exact measure_preimage_add μ (-(j.val : ℚ_[3]) * a) (B n)
    simp_rw [htrans, ih, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring

private lemma mu_B_real (n : ℕ) : (μ (B n)).toReal = (3 : ℝ) ^ n := by
  rw [mu_B]
  simp

private noncomputable def e (n : ℕ) (x : ℚ_[3]) : ℝ :=
  (3 : ℝ)⁻¹ ^ n * (B n).indicator (fun _ => (1 : ℝ)) x

private noncomputable def d (n : ℕ) (x : ℚ_[3]) : ℝ :=
  e n x - e (n + 1) x

private lemma e_continuous (n : ℕ) : Continuous (e n) :=
  continuous_const.mul (continuous_B_ind n)

private lemma d_continuous (n : ℕ) : Continuous (d n) :=
  (e_continuous n).sub (e_continuous (n + 1))

private lemma e_integrable (n : ℕ) : Integrable (e n) μ := by
  have h1 : Integrable ((B n).indicator (fun _ => (1 : ℝ))) μ := by
    rw [integrable_indicator_iff (B_measurable n)]
    exact continuousOn_const.integrableOn_compact (isCompact_closedBall 0 _)
  exact h1.const_mul _

private lemma d_integrable (n : ℕ) : Integrable (d n) μ :=
  (e_integrable n).sub (e_integrable (n + 1))

private lemma integral_e (n : ℕ) : ∫ y, e n y ∂μ = 1 := by
  unfold e
  rw [integral_const_mul, integral_indicator_const _ (B_measurable n), smul_eq_mul, mul_one,
    Measure.real, mu_B_real, inv_pow, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]

private lemma integral_d (n : ℕ) : ∫ y, d n y ∂μ = 0 := by
  unfold d
  rw [integral_sub (e_integrable n) (e_integrable (n + 1)), integral_e, integral_e, sub_self]

private lemma e_mul_e_conv (j n : ℕ) (z : ℚ_[3]) :
    ∫ y, e j (z - y) * e n y ∂μ = e (max j n) z := by
  have hcase : ∀ a b : ℕ, a ≤ b → ∀ w : ℚ_[3], ∫ y, e a (w - y) * e b y ∂μ = e b w := by
    intro a b hab w
    have hpt : ∀ y : ℚ_[3], e a (w - y) * e b y = e a (w - y) * e b w := by
      intro y
      by_cases hy : w - y ∈ B a
      · have hyb : w - y ∈ B b := B_mono hab hy
        have heq : y ∈ B b ↔ w ∈ B b := by
          simp only [mem_B] at hyb ⊢
          constructor
          · intro h1
            have : w = (w - y) + y := by ring
            rw [this]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hyb h1)
          · intro h1
            have : y = w - (w - y) := by ring
            rw [this]
            exact (norm_sub_le_max _ _).trans (max_le h1 hyb)
        by_cases hwb : w ∈ B b
        · simp [e, Set.indicator_of_mem hwb, Set.indicator_of_mem (heq.mpr hwb)]
        · simp [e, Set.indicator_of_notMem hwb, Set.indicator_of_notMem (mt heq.mp hwb)]
      · simp [e, Set.indicator_of_notMem hy]
    simp_rw [hpt]
    rw [integral_mul_const, integral_sub_left_eq_self (e a) μ w, integral_e, one_mul]
  rcases le_total j n with h | h
  · rw [max_eq_right h]; exact hcase j n h z
  · rw [max_eq_left h]
    have hsub : ∫ y, e j (z - y) * e n y ∂μ = ∫ y, e n (z - y) * e j y ∂μ := by
      have := integral_sub_left_eq_self (fun y => e n (z - y) * e j y) μ z
      simpa [mul_comm] using this
    rw [hsub]
    exact hcase n j h z

private lemma d_mul_d_conv (j n : ℕ) (z : ℚ_[3]) :
    ∫ y, d j (z - y) * d n y ∂μ = if j = n then d n z else 0 := by
  have hint : ∀ a b : ℕ, Integrable (fun y => e a (z - y) * e b y) μ := by
    intro a b
    have hcont : Continuous (fun y => e a (z - y) * e b y) :=
      ((e_continuous a).comp (continuous_const.sub continuous_id)).mul (e_continuous b)
    have hcomp : HasCompactSupport (fun y => e a (z - y) * e b y) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ b)) (fun y hy => by
        by_contra hyn
        exact hy (by simp [e, B, Set.indicator_of_notMem hyn]))
    exact hcont.integrable_of_hasCompactSupport hcomp
  have hexp : ∀ y, d j (z - y) * d n y =
      (e j (z - y) * e n y - e j (z - y) * e (n + 1) y) -
      (e (j + 1) (z - y) * e n y - e (j + 1) (z - y) * e (n + 1) y) := by
    intro y; unfold d; ring
  simp_rw [hexp]
  have h1 : Integrable (fun y => e j (z - y) * e n y - e j (z - y) * e (n + 1) y) μ :=
    (hint j n).sub (hint j (n + 1))
  have h2 : Integrable (fun y => e (j + 1) (z - y) * e n y - e (j + 1) (z - y) * e (n + 1) y) μ :=
    (hint (j + 1) n).sub (hint (j + 1) (n + 1))
  rw [integral_sub h1 h2, integral_sub (hint j n) (hint j (n + 1)),
    integral_sub (hint (j + 1) n) (hint (j + 1) (n + 1)),
    e_mul_e_conv, e_mul_e_conv, e_mul_e_conv, e_mul_e_conv]
  split_ifs with h
  · subst h
    have hm1 : max j (j + 1) = j + 1 := max_eq_right (Nat.le_succ j)
    have hm2 : max (j + 1) j = j + 1 := max_eq_left (Nat.le_succ j)
    simp only [max_self, hm1, hm2, d]
    ring
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have h1 : j + 1 ≤ n := hlt
      rw [max_eq_right (le_trans (Nat.le_succ j) h1),
        max_eq_right (le_trans (Nat.le_succ j) (le_trans h1 (Nat.le_succ n))),
        max_eq_right h1,
        max_eq_right (le_trans h1 (Nat.le_succ n))]
      ring
    · have h1 : n + 1 ≤ j := hgt
      rw [max_eq_left (le_trans (Nat.le_succ n) h1),
        max_eq_left h1,
        max_eq_left (le_trans (Nat.le_succ n) (le_trans h1 (Nat.le_succ j))),
        max_eq_left (le_trans h1 (Nat.le_succ j))]
      ring

private lemma d_eq_of_mem_B {n : ℕ} {x : ℚ_[3]} (hx : x ∈ B n) :
    d n x = (2 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ n := by
  have hx1 : x ∈ B (n + 1) := B_mono (Nat.le_succ n) hx
  simp only [d, e, Set.indicator_of_mem hx, Set.indicator_of_mem hx1, mul_one, pow_succ]
  ring

private lemma d_eq_zero_of_notMem_B {n : ℕ} {x : ℚ_[3]} (hx : x ∉ B (n + 1)) :
    d n x = 0 := by
  have hx0 : x ∉ B n := fun h => hx (B_mono (Nat.le_succ n) h)
  simp [d, e, Set.indicator_of_notMem hx0, Set.indicator_of_notMem hx]

private noncomputable def G (x : ℚ_[3]) : ℝ :=
  5 * ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * d n x

private noncomputable def H (x : ℚ_[3]) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ n * d n x

private lemma exists_mem_B (x : ℚ_[3]) : ∃ k : ℕ, x ∈ B k := by
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact ⟨k, mem_B.mpr (le_trans hk.le (nat_le_three_pow k))⟩

private lemma G_eq_on_B {k : ℕ} {x : ℚ_[3]} (hx : x ∈ B k) :
    G x = 5 * (∑ n ∈ Finset.range k, (2 : ℝ)⁻¹ ^ n * d n x) + 4 * (6 : ℝ)⁻¹ ^ k := by
  unfold G
  have htail : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ (m + k) * d (m + k) x =
      (2 / 3 : ℝ) * (6 : ℝ)⁻¹ ^ k * (6 : ℝ)⁻¹ ^ m := by
    intro m
    have hxm : x ∈ B (m + k) := B_mono (Nat.le_add_left k m) hx
    rw [d_eq_of_mem_B hxm]
    have h6 : (6 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (3 : ℝ)⁻¹ := by norm_num
    rw [h6, mul_pow, mul_pow, pow_add, pow_add]
    ring
  have hs_tail : Summable (fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + k) * d (m + k) x) := by
    simp_rw [htail]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n * d n x) :=
    (summable_nat_add_iff k).mp hs_tail
  rw [← hs.sum_add_tsum_nat_add k]
  simp_rw [htail]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private lemma H_eq_on_B {k : ℕ} {x : ℚ_[3]} (hx : x ∈ B k) :
    H x = (∑ n ∈ Finset.range k, (2 : ℝ) ^ n * d n x) + 2 * (2 / 3 : ℝ) ^ k := by
  unfold H
  have htail : ∀ m : ℕ, (2 : ℝ) ^ (m + k) * d (m + k) x =
      (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ m := by
    intro m
    have hxm : x ∈ B (m + k) := B_mono (Nat.le_add_left k m) hx
    rw [d_eq_of_mem_B hxm]
    have h23 : (2 / 3 : ℝ) = (2 : ℝ) * (3 : ℝ)⁻¹ := by norm_num
    rw [h23, mul_pow, mul_pow, pow_add, pow_add]
    ring
  have hs_tail : Summable (fun m : ℕ => (2 : ℝ) ^ (m + k) * d (m + k) x) := by
    simp_rw [htail]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable (fun n : ℕ => (2 : ℝ) ^ n * d n x) :=
    (summable_nat_add_iff k).mp hs_tail
  rw [← hs.sum_add_tsum_nat_add k]
  simp_rw [htail]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private lemma G_continuous : Continuous G := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨k, hx⟩ := exists_mem_B x
  have hc : Continuous (fun y =>
      5 * (∑ n ∈ Finset.range k, (2 : ℝ)⁻¹ ^ n * d n y) + 4 * (6 : ℝ)⁻¹ ^ k) :=
    (continuous_const.mul (continuous_finsetSum _ (fun n _ => continuous_const.mul (d_continuous n)))).add
      continuous_const
  refine hc.continuousAt.congr ?_
  filter_upwards [(B_clopen k).isOpen.mem_nhds hx] with y hy
  exact (G_eq_on_B hy).symm

private lemma H_continuous : Continuous H := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨k, hx⟩ := exists_mem_B x
  have hc : Continuous (fun y =>
      (∑ n ∈ Finset.range k, (2 : ℝ) ^ n * d n y) + 2 * (2 / 3 : ℝ) ^ k) :=
    (continuous_finsetSum _ (fun n _ => continuous_const.mul (d_continuous n))).add continuous_const
  refine hc.continuousAt.congr ?_
  filter_upwards [(B_clopen k).isOpen.mem_nhds hx] with y hy
  exact (H_eq_on_B hy).symm

private lemma test_continuous (φ : TestSpace 3) : Continuous φ.1 :=
  φ.2.1.continuous

private lemma test_integrable (φ : TestSpace 3) : Integrable φ.1 μ :=
  (test_continuous φ).integrable_of_hasCompactSupport φ.2.2

private lemma integral_G_on_B (k : ℕ) : ∫ y in B k, G y ∂μ = 4 * (2 : ℝ)⁻¹ ^ k := by
  have heq : Set.EqOn G (fun y => 5 * (∑ n ∈ Finset.range k, (2 : ℝ)⁻¹ ^ n * d n y) + 4 * (6 : ℝ)⁻¹ ^ k) (B k) :=
    fun y hy => G_eq_on_B hy
  rw [setIntegral_congr_fun (B_measurable k) heq]
  have hint_sum : IntegrableOn (fun y => 5 * ∑ n ∈ Finset.range k, (2 : ℝ)⁻¹ ^ n * d n y) (B k) μ :=
    (continuous_const.mul (continuous_finsetSum _ (fun n _ =>
      continuous_const.mul (d_continuous n)))).continuousOn.integrableOn_compact (isCompact_closedBall 0 _)
  have hint_const : IntegrableOn (fun _ : ℚ_[3] => 4 * (6 : ℝ)⁻¹ ^ k) (B k) μ :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall 0 _)
  rw [integral_add hint_sum hint_const, integral_const_mul,
    integral_finsetSum _ (fun n _ => ((d_integrable n).const_mul _).integrableOn)]
  have hzero : ∀ n ∈ Finset.range k, ∫ y in B k, (2 : ℝ)⁻¹ ^ n * d n y ∂μ = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [integral_const_mul]
    have hsupp : ∫ y in B k, d n y ∂μ = ∫ y, d n y ∂μ := by
      rw [← integral_indicator (B_measurable k)]
      congr 1; funext y
      by_cases hy : y ∈ B k
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy, d_eq_zero_of_notMem_B (fun h => hy (B_mono hn h))]
    rw [hsupp, integral_d, mul_zero]
  rw [Finset.sum_eq_zero hzero, mul_zero, zero_add, setIntegral_const, smul_eq_mul,
    Measure.real, mu_B_real]
  have h6 : (6 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (3 : ℝ)⁻¹ := by norm_num
  rw [h6, mul_pow]
  have h33 : (3 : ℝ) ^ k * (3 : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc (3 : ℝ) ^ k * (4 * ((2 : ℝ)⁻¹ ^ k * (3 : ℝ)⁻¹ ^ k))
      = ((3 : ℝ) ^ k * (3 : ℝ)⁻¹ ^ k) * (4 * (2 : ℝ)⁻¹ ^ k) := by ring
    _ = 4 * (2 : ℝ)⁻¹ ^ k := by rw [h33, one_mul]

private lemma integral_G_H_on_B {k : ℕ} {z : ℚ_[3]} (hz : z ∈ B k) :
    ∫ y in B k, G (z - y) * H y ∂μ =
      5 * (B 0).indicator (fun _ => (1 : ℝ)) z + 3 * (3 : ℝ)⁻¹ ^ k := by
  let S₁ (y : ℚ_[3]) : ℝ := 5 * ∑ j ∈ Finset.range k, (2 : ℝ)⁻¹ ^ j * d j (z - y)
  let S₂ (y : ℚ_[3]) : ℝ := ∑ n ∈ Finset.range k, (2 : ℝ) ^ n * d n y
  let c₁ : ℝ := 4 * (6 : ℝ)⁻¹ ^ k
  let c₂ : ℝ := 2 * (2 / 3 : ℝ) ^ k
  have heq : Set.EqOn (fun y => G (z - y) * H y) (fun y => (S₁ y + c₁) * (S₂ y + c₂)) (B k) := by
    intro y hy
    have hzy : z - y ∈ B k := by
      rw [mem_B] at hz hy ⊢
      exact (norm_sub_le_max _ _).trans (max_le hz hy)
    dsimp only [S₁, S₂, c₁, c₂]
    rw [G_eq_on_B hzy, H_eq_on_B hy]
  rw [setIntegral_congr_fun (B_measurable k) heq]
  have hS₁_cont : Continuous S₁ :=
    continuous_const.mul (continuous_finsetSum _ (fun j _ =>
      continuous_const.mul ((d_continuous j).comp (continuous_const.sub continuous_id))))
  have hS₂_cont : Continuous S₂ :=
    continuous_finsetSum _ (fun n _ => continuous_const.mul (d_continuous n))
  have hS₁_int : IntegrableOn (fun y => S₁ y * c₂) (B k) μ :=
    (hS₁_cont.mul continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall 0 _)
  have hS₂_int : IntegrableOn (fun y => c₁ * S₂ y) (B k) μ :=
    (continuous_const.mul hS₂_cont).continuousOn.integrableOn_compact (isCompact_closedBall 0 _)
  have hS₁₂_int : IntegrableOn (fun y => S₁ y * S₂ y) (B k) μ :=
    (hS₁_cont.mul hS₂_cont).continuousOn.integrableOn_compact (isCompact_closedBall 0 _)
  have hc_int : IntegrableOn (fun _ : ℚ_[3] => c₁ * c₂) (B k) μ :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall 0 _)
  have hexp : ∀ y, (S₁ y + c₁) * (S₂ y + c₂) =
      (S₁ y * S₂ y + S₁ y * c₂) + (c₁ * S₂ y + c₁ * c₂) := fun y => by ring
  simp_rw [hexp]
  have hA : IntegrableOn (fun y => S₁ y * S₂ y + S₁ y * c₂) (B k) μ := hS₁₂_int.add hS₁_int
  have hB : IntegrableOn (fun y => c₁ * S₂ y + c₁ * c₂) (B k) μ := hS₂_int.add hc_int
  rw [integral_add hA hB, integral_add hS₁₂_int hS₁_int, integral_add hS₂_int hc_int]
  have hcross1 : ∫ y in B k, S₁ y * c₂ ∂μ = 0 := by
    rw [integral_mul_const]
    have hS1_zero : ∫ y in B k, S₁ y ∂μ = 0 := by
      simp only [S₁]
      have hint_j : ∀ j ∈ Finset.range k,
          IntegrableOn (fun y => (2 : ℝ)⁻¹ ^ j * d j (z - y)) (B k) μ := fun j _ =>
        (continuous_const.mul ((d_continuous j).comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 _)
      rw [integral_const_mul, integral_finsetSum _ hint_j]
      have hterm : ∀ j ∈ Finset.range k, ∫ y in B k, (2 : ℝ)⁻¹ ^ j * d j (z - y) ∂μ = 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [integral_const_mul]
        have hsupp : ∫ y in B k, d j (z - y) ∂μ = ∫ y, d j (z - y) ∂μ := by
          rw [← integral_indicator (B_measurable k)]
          congr 1; funext y
          by_cases hy : y ∈ B k
          · simp [Set.indicator_of_mem hy]
          · simp only [Set.indicator_of_notMem hy]
            symm
            apply d_eq_zero_of_notMem_B
            intro hzy
            apply hy
            have hzy' : z - y ∈ B k := B_mono hj hzy
            rw [mem_B] at hz hzy' ⊢
            have : y = z - (z - y) := by ring
            rw [this]
            exact (norm_sub_le_max _ _).trans (max_le hz hzy')
        rw [hsupp, integral_sub_left_eq_self (d j) μ z, integral_d, mul_zero]
      rw [Finset.sum_eq_zero hterm, mul_zero]
    rw [hS1_zero, zero_mul]
  have hcross2 : ∫ y in B k, c₁ * S₂ y ∂μ = 0 := by
    rw [integral_const_mul]
    have hS2_zero : ∫ y in B k, S₂ y ∂μ = 0 := by
      simp only [S₂]
      rw [integral_finsetSum _ (fun n _ => ((d_integrable n).const_mul _).integrableOn)]
      have hterm : ∀ n ∈ Finset.range k, ∫ y in B k, (2 : ℝ) ^ n * d n y ∂μ = 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        rw [integral_const_mul]
        have hsupp : ∫ y in B k, d n y ∂μ = ∫ y, d n y ∂μ := by
          rw [← integral_indicator (B_measurable k)]
          congr 1; funext y
          by_cases hy : y ∈ B k
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy, d_eq_zero_of_notMem_B (fun h => hy (B_mono hn h))]
        rw [hsupp, integral_d, mul_zero]
      exact Finset.sum_eq_zero hterm
    rw [hS2_zero, mul_zero]
  have hconst : ∫ _ in B k, c₁ * c₂ ∂μ = 8 * (3 : ℝ)⁻¹ ^ k := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, mu_B_real]
    simp only [c₁, c₂]
    have h6 : (6 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (3 : ℝ)⁻¹ := by norm_num
    have h23 : (2 / 3 : ℝ) = (2 : ℝ) * (3 : ℝ)⁻¹ := by norm_num
    rw [h6, h23, mul_pow, mul_pow]
    have h22 : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have h33 : (3 : ℝ) ^ k * (3 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (3 : ℝ) ^ k * (4 * ((2 : ℝ)⁻¹ ^ k * (3 : ℝ)⁻¹ ^ k) * (2 * ((2 : ℝ) ^ k * (3 : ℝ)⁻¹ ^ k)))
        = ((3 : ℝ) ^ k * (3 : ℝ)⁻¹ ^ k) * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) * (8 * (3 : ℝ)⁻¹ ^ k) := by ring
      _ = 8 * (3 : ℝ)⁻¹ ^ k := by rw [h33, h22, one_mul, one_mul]
  have hmain : ∫ y in B k, S₁ y * S₂ y ∂μ = 5 * (e 0 z - e k z) := by
    have hprod_eq : ∀ y, S₁ y * S₂ y =
        5 * ∑ j ∈ Finset.range k, ∑ n ∈ Finset.range k,
          ((2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ n) * (d j (z - y) * d n y) := by
      intro y
      simp only [S₁, S₂, mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      ring
    simp_rw [hprod_eq]
    rw [integral_const_mul]
    congr 1
    have hint_term : ∀ j n : ℕ, IntegrableOn (fun y => ((2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ n) *
        (d j (z - y) * d n y)) (B k) μ := fun j n =>
      (continuous_const.mul (((d_continuous j).comp (continuous_const.sub continuous_id)).mul
        (d_continuous n))).continuousOn.integrableOn_compact (isCompact_closedBall 0 _)
    have hint_outer : ∀ j ∈ Finset.range k, IntegrableOn (fun y =>
        ∑ n ∈ Finset.range k, ((2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ n) * (d j (z - y) * d n y)) (B k) μ :=
      fun j _ => integrable_finsetSum _ (fun n _ => hint_term j n)
    rw [integral_finsetSum _ hint_outer]
    have hinner : ∀ j ∈ Finset.range k,
        ∫ y in B k, (∑ n ∈ Finset.range k, ((2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ n) *
          (d j (z - y) * d n y)) ∂μ = d j z := by
      intro j hj
      rw [integral_finsetSum _ (fun n _ => hint_term j n)]
      have hterm : ∀ n ∈ Finset.range k,
          ∫ y in B k, ((2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ n) * (d j (z - y) * d n y) ∂μ =
          if j = n then d n z else 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        rw [integral_const_mul]
        have hsupp : ∫ y in B k, d j (z - y) * d n y ∂μ = ∫ y, d j (z - y) * d n y ∂μ := by
          rw [← integral_indicator (B_measurable k)]
          congr 1; funext y
          by_cases hy : y ∈ B k
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy, d_eq_zero_of_notMem_B (fun h => hy (B_mono hn h))]
        rw [hsupp, d_mul_d_conv]
        split_ifs with hjn
        · subst hjn
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero j (by norm_num)), one_mul]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm]
      simp [hj]
    rw [Finset.sum_congr rfl hinner]
    clear hinner hint_outer hint_term hprod_eq hconst hcross2 hcross1 hB hA hexp hc_int hS₁₂_int hS₂_int hS₁_int
      hS₂_cont hS₁_cont heq hz S₁ S₂ c₁ c₂
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm]
      unfold d
      ring
  rw [hmain, hcross1, hcross2, hconst, add_zero, zero_add]
  simp only [e, pow_zero, one_mul, Set.indicator_of_mem hz, mul_one]
  ring

private noncomputable def distF : TestSpace 3 →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, φ.1 x ∂μ
  map_add' φ ψ := integral_add (test_integrable φ) (test_integrable ψ)
  map_smul' c φ := by simp [integral_const_mul]

private noncomputable def distG : TestSpace 3 →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, G x * φ.1 x ∂μ
  map_add' φ ψ := by
    have h1 : Integrable (fun x => G x * φ.1 x) μ :=
      (G_continuous.mul (test_continuous φ)).integrable_of_hasCompactSupport (φ.2.2.mul_left)
    have h2 : Integrable (fun x => G x * ψ.1 x) μ :=
      (G_continuous.mul (test_continuous ψ)).integrable_of_hasCompactSupport (ψ.2.2.mul_left)
    simpa [mul_add] using integral_add h1 h2
  map_smul' c φ := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have : ∀ x, G x * (c * φ.1 x) = c * (G x * φ.1 x) := fun x => by ring
    simp_rw [this]
    rw [integral_const_mul]

private noncomputable def distH : TestSpace 3 →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, H x * φ.1 x ∂μ
  map_add' φ ψ := by
    have h1 : Integrable (fun x => H x * φ.1 x) μ :=
      (H_continuous.mul (test_continuous φ)).integrable_of_hasCompactSupport (φ.2.2.mul_left)
    have h2 : Integrable (fun x => H x * ψ.1 x) μ :=
      (H_continuous.mul (test_continuous ψ)).integrable_of_hasCompactSupport (ψ.2.2.mul_left)
    simpa [mul_add] using integral_add h1 h2
  map_smul' c φ := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have : ∀ x, H x * (c * φ.1 x) = c * (H x * φ.1 x) := fun x => by ring
    simp_rw [this]
    rw [integral_const_mul]

private noncomputable def distGH : TestSpace 3 →ₗ[ℝ] ℝ where
  toFun φ := 5 * ∫ x in B 0, φ.1 x ∂μ
  map_add' φ ψ := by
    rw [← mul_add]
    congr 1
    exact integral_add (test_integrable φ).integrableOn (test_integrable ψ).integrableOn
  map_smul' c φ := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [integral_const_mul]
    ring

private lemma prod_integrable_helper (A Bfn : ℚ_[3] → ℝ) (hA : Continuous A) (hB : Continuous Bfn)
    (k : ℕ) (φ : TestSpace 3) :
    Integrable (Function.uncurry fun x y : ℚ_[3] =>
      A x * (Bfn y * (B k).indicator (fun y => φ.1 (x + y)) y)) (μ.prod μ) := by
  obtain ⟨R, hR⟩ := φ.2.2.isBounded.subset_closedBall (0 : ℚ_[3])
  let M : ℝ := max R ((3 : ℝ) ^ k)
  have hcomp : HasCompactSupport (Function.uncurry fun x y : ℚ_[3] =>
      A x * (Bfn y * (B k).indicator (fun y => φ.1 (x + y)) y)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : ℚ_[3]) M).prod (isCompact_closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ k))) ?_
    rintro ⟨x, y⟩ hxy
    simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq] at hxy
    have hy : y ∈ B k := by
      by_contra hyn
      exact hxy (by simp [Set.indicator_of_notMem hyn])
    have hx : x ∈ Metric.closedBall (0 : ℚ_[3]) M := by
      by_contra hxn
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hxn
      rw [mem_B] at hy
      have hlt : ‖y‖ < ‖x‖ := lt_of_le_of_lt hy (lt_of_le_of_lt (le_max_right R _) hxn)
      have hxy_n : ‖x + y‖ = ‖x‖ :=
        (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne').trans (max_eq_left hlt.le)
      have hnot : x + y ∉ tsupport φ.1 := fun hmem => by
        have hle : ‖x + y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        rw [hxy_n] at hle
        exact not_lt_of_ge hle (lt_of_le_of_lt (le_max_left R _) hxn)
      have h0 : φ.1 (x + y) = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hxy (by simp [Set.indicator_of_mem (mem_B.mpr hy), h0])
    exact ⟨hx, hy⟩
  have hcont : Continuous (Function.uncurry fun x y : ℚ_[3] =>
      A x * (Bfn y * (B k).indicator (fun y => φ.1 (x + y)) y)) := by
    have hind : Continuous (fun p : ℚ_[3] × ℚ_[3] =>
        (B k).indicator (fun y => φ.1 (p.1 + y)) p.2) := by
      have h1 : (fun p : ℚ_[3] × ℚ_[3] => (B k).indicator (fun y => φ.1 (p.1 + y)) p.2) =
          (fun p : ℚ_[3] × ℚ_[3] => (B k).indicator (fun _ => (1 : ℝ)) p.2 * φ.1 (p.1 + p.2)) := by
        funext p
        by_cases hp : p.2 ∈ B k
        · simp [Set.indicator_of_mem hp]
        · simp [Set.indicator_of_notMem hp]
      rw [h1]
      exact ((continuous_B_ind k).comp continuous_snd).mul
        ((test_continuous φ).comp (continuous_fst.add continuous_snd))
    exact (hA.comp continuous_fst).mul ((hB.comp continuous_snd).mul hind)
  exact hcont.integrable_of_hasCompactSupport hcomp

private lemma isConv_F_G : IsConv distF distG 0 := by
  intro φ
  have hstep : ∀ k : ℕ, distF (outerTest distG k φ) =
      (4 * (2 : ℝ)⁻¹ ^ k) * ∫ z, φ.1 z ∂μ := by
    intro k
    change ∫ x, (∫ y, G y * (B k).indicator (fun y => φ.1 (x + y)) y ∂μ) ∂μ = _
    have hint := prod_integrable_helper (fun _ => 1) G continuous_const G_continuous k φ
    have hint' : Integrable (Function.uncurry fun x y : ℚ_[3] =>
        G y * (B k).indicator (fun y => φ.1 (x + y)) y) (μ.prod μ) := by
      simpa using hint
    rw [integral_integral_swap hint']
    have hinner : ∀ y : ℚ_[3],
        ∫ x, G y * (B k).indicator (fun y => φ.1 (x + y)) y ∂μ =
        ((B k).indicator G y) * ∫ z, φ.1 z ∂μ := by
      intro y
      by_cases hy : y ∈ B k
      · simp only [Set.indicator_of_mem hy]
        rw [integral_const_mul, integral_add_right_eq_self φ.1 y]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [hinner]
    rw [integral_mul_const, integral_indicator (B_measurable k), integral_G_on_B]
  simp_rw [hstep]
  have hlim : Tendsto (fun k : ℕ => (4 * (2 : ℝ)⁻¹ ^ k) * ∫ z, φ.1 z ∂μ)
      atTop (nhds ((4 * 0) * ∫ z, φ.1 z ∂μ)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 4).mul_const _
  simpa using hlim

private lemma isConv_zero_H : IsConv (0 : TestSpace 3 →ₗ[ℝ] ℝ) distH 0 := by
  intro φ
  simp

private lemma isConv_G_H : IsConv distG distH distGH := by
  intro φ
  obtain ⟨R, hR⟩ := φ.2.2.isBounded.subset_closedBall (0 : ℚ_[3])
  obtain ⟨M, hM⟩ := exists_nat_gt (max R 0)
  have hRM : R ≤ (3 : ℝ) ^ M :=
    le_trans (le_max_left R 0) (le_trans hM.le (nat_le_three_pow M))
  have hstep : ∀ k : ℕ, M ≤ k → distG (outerTest distH k φ) =
      5 * (∫ z in B 0, φ.1 z ∂μ) + (3 * (3 : ℝ)⁻¹ ^ k) * (∫ z, φ.1 z ∂μ) := by
    intro k hk
    change ∫ x, G x * (∫ y, H y * (B k).indicator (fun y => φ.1 (x + y)) y ∂μ) ∂μ = _
    have hmul : ∀ x, G x * (∫ y, H y * (B k).indicator (fun y => φ.1 (x + y)) y ∂μ) =
        ∫ y, G x * (H y * (B k).indicator (fun y => φ.1 (x + y)) y) ∂μ :=
      fun x => (integral_const_mul _ _).symm
    simp_rw [hmul]
    have hint := prod_integrable_helper G H G_continuous H_continuous k φ
    rw [integral_integral_swap hint]
    have hshift : ∀ y : ℚ_[3],
        ∫ x, G x * (H y * (B k).indicator (fun y => φ.1 (x + y)) y) ∂μ =
        ∫ z, G (z - y) * (H y * (B k).indicator (fun _ => φ.1 z) y) ∂μ := by
      intro y
      have hind_eq : ∀ x, (B k).indicator (fun w => φ.1 (x + w)) y =
          (B k).indicator (fun _ => φ.1 (x + y)) y := fun x => by
        by_cases hy : y ∈ B k <;> simp [hy]
      simp_rw [hind_eq]
      have := integral_add_right_eq_self (μ := μ)
        (fun z => G (z - y) * (H y * (B k).indicator (fun _ => φ.1 z) y)) y
      simpa [add_sub_cancel_right] using this
    simp_rw [hshift]
    have hint2 : Integrable (Function.uncurry fun y z : ℚ_[3] =>
        G (z - y) * (H y * (B k).indicator (fun _ => φ.1 z) y)) (μ.prod μ) := by
      have hcomp : HasCompactSupport (Function.uncurry fun y z : ℚ_[3] =>
          G (z - y) * (H y * (B k).indicator (fun _ => φ.1 z) y)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ k)).prod
            (isCompact_closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ k))) ?_
        rintro ⟨y, z⟩ hyz
        simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq] at hyz
        have hy : y ∈ B k := by
          by_contra hyn; exact hyz (by simp [Set.indicator_of_notMem hyn])
        have hz : z ∈ B k := by
          by_contra hzn
          have hnot : z ∉ tsupport φ.1 := fun hmem => by
            have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
            have hle2 : R ≤ (3 : ℝ) ^ k := hRM.trans (pow_le_pow_right₀ (by norm_num) hk)
            exact hzn (mem_B.mpr (hle.trans hle2))
          exact hyz (by simp [image_eq_zero_of_notMem_tsupport hnot])
        exact ⟨hy, hz⟩
      have hcont : Continuous (Function.uncurry fun y z : ℚ_[3] =>
          G (z - y) * (H y * (B k).indicator (fun _ => φ.1 z) y)) := by
        have h1 : (Function.uncurry fun y z : ℚ_[3] =>
              G (z - y) * (H y * (B k).indicator (fun _ => φ.1 z) y)) =
            (fun p : ℚ_[3] × ℚ_[3] =>
              G (p.2 - p.1) * (H p.1 * ((B k).indicator (fun _ => (1 : ℝ)) p.1 * φ.1 p.2))) := by
          funext ⟨y, z⟩
          by_cases hy : y ∈ B k
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy]
        rw [h1]
        exact (G_continuous.comp (continuous_snd.sub continuous_fst)).mul
          ((H_continuous.comp continuous_fst).mul
            (((continuous_B_ind k).comp continuous_fst).mul
              ((test_continuous φ).comp continuous_snd)))
      exact hcont.integrable_of_hasCompactSupport hcomp
    rw [integral_integral_swap hint2]
    have hinner : ∀ z : ℚ_[3],
        ∫ y, G (z - y) * (H y * (B k).indicator (fun _ => φ.1 z) y) ∂μ =
        5 * (B 0).indicator φ.1 z + (3 * (3 : ℝ)⁻¹ ^ k) * φ.1 z := by
      intro z
      by_cases hz : z ∈ B k
      · have heq : ∀ y, G (z - y) * (H y * (B k).indicator (fun _ => φ.1 z) y) =
            ((B k).indicator (fun y => G (z - y) * H y) y) * φ.1 z := by
          intro y
          by_cases hy : y ∈ B k
          · simp [Set.indicator_of_mem hy, mul_assoc]
          · simp [Set.indicator_of_notMem hy]
        simp_rw [heq]
        rw [integral_mul_const, integral_indicator (B_measurable k), integral_G_H_on_B hz]
        by_cases hz0 : z ∈ B 0
        · simp [Set.indicator_of_mem hz0]; ring
        · simp [Set.indicator_of_notMem hz0]
      · have hnot : z ∉ tsupport φ.1 := fun hmem => by
          have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
          have hle2 : R ≤ (3 : ℝ) ^ k := hRM.trans (pow_le_pow_right₀ (by norm_num) hk)
          exact hz (mem_B.mpr (hle.trans hle2))
        have h0 : φ.1 z = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hz0 : z ∉ B 0 := fun h => hz (B_mono (Nat.zero_le k) h)
        simp [h0, Set.indicator_of_notMem hz0]
    simp_rw [hinner]
    have hint_ind : Integrable (fun z => 5 * (B 0).indicator φ.1 z) μ :=
      ((test_integrable φ).indicator (B_measurable 0)).const_mul 5
    have hint_phi : Integrable (fun z => (3 * (3 : ℝ)⁻¹ ^ k) * φ.1 z) μ :=
      (test_integrable φ).const_mul _
    rw [integral_add hint_ind hint_phi, integral_const_mul, integral_const_mul,
      integral_indicator (B_measurable 0)]
  have hlim : Tendsto (fun k : ℕ =>
      5 * (∫ z in B 0, φ.1 z ∂μ) + (3 * (3 : ℝ)⁻¹ ^ k) * (∫ z, φ.1 z ∂μ))
      atTop (nhds (5 * (∫ z in B 0, φ.1 z ∂μ) + (3 * 0) * (∫ z, φ.1 z ∂μ))) :=
    tendsto_const_nhds.add
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 3).mul_const _)
  have hlim' : Tendsto (fun k : ℕ =>
      5 * (∫ z in B 0, φ.1 z ∂μ) + (3 * (3 : ℝ)⁻¹ ^ k) * (∫ z, φ.1 z ∂μ))
      atTop (nhds (distGH φ)) := by
    simpa [distGH] using hlim
  exact hlim'.congr' (Filter.eventually_atTop.mpr ⟨M, fun k hk => (hstep k hk).symm⟩)

private lemma isConv_F_GH : IsConv distF distGH ((5 : ℝ) • distF) := by
  intro φ
  have hstep : ∀ k : ℕ, distF (outerTest distGH k φ) = ((5 : ℝ) • distF) φ := by
    intro k
    rw [LinearMap.smul_apply, smul_eq_mul]
    change ∫ x, (5 * ∫ y in B 0, (B k).indicator (fun y => φ.1 (x + y)) y ∂μ) ∂μ =
      5 * ∫ z, φ.1 z ∂μ
    have hinner : ∀ x, ∫ y in B 0, (B k).indicator (fun y => φ.1 (x + y)) y ∂μ =
        ∫ y, (B 0).indicator (fun y => φ.1 (x + y)) y ∂μ := by
      intro x
      rw [← integral_indicator (B_measurable 0)]
      congr 1; funext y
      by_cases hy0 : y ∈ B 0
      · simp [Set.indicator_of_mem hy0, Set.indicator_of_mem (B_mono (Nat.zero_le k) hy0)]
      · simp [Set.indicator_of_notMem hy0]
    simp_rw [hinner]
    rw [integral_const_mul]
    congr 1
    have hint := prod_integrable_helper (fun _ => 1) (fun _ => 1) continuous_const continuous_const 0 φ
    have hint' : Integrable (Function.uncurry fun x y : ℚ_[3] =>
        (B 0).indicator (fun y => φ.1 (x + y)) y) (μ.prod μ) := by
      simpa using hint
    rw [integral_integral_swap hint']
    have hinner2 : ∀ y : ℚ_[3],
        ∫ x, (B 0).indicator (fun y => φ.1 (x + y)) y ∂μ =
        ((B 0).indicator (fun _ => (1 : ℝ)) y) * ∫ z, φ.1 z ∂μ := by
      intro y
      by_cases hy : y ∈ B 0
      · simp only [Set.indicator_of_mem hy, one_mul]
        exact integral_add_right_eq_self φ.1 y
      · simp [Set.indicator_of_notMem hy]
    simp_rw [hinner2]
    rw [integral_mul_const, integral_indicator_const _ (B_measurable 0), smul_eq_mul, mul_one,
      Measure.real, mu_B_real]
    simp
  simp_rw [hstep]
  exact tendsto_const_nhds

private lemma main_proof :
    ¬ (∀ (p : ℕ) [Fact p.Prime]
        (f g h fg gh fgh₁ fgh₂ : TestSpace p →ₗ[ℝ] ℝ),
        IsConv f g fg → IsConv fg h fgh₁ →
        IsConv g h gh → IsConv f gh fgh₂ →
        fgh₁ = fgh₂) := by
  intro hall
  have heq : (0 : TestSpace 3 →ₗ[ℝ] ℝ) = (5 : ℝ) • distF :=
    hall 3 distF distG distH 0 distGH 0 ((5 : ℝ) • distF)
      isConv_F_G isConv_zero_H isConv_G_H isConv_F_GH
  let φ₀ : TestSpace 3 :=
    ⟨(B 0).indicator (fun _ => (1 : ℝ)), by
      refine ⟨?_, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
        Set.support_indicator_subset⟩
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      by_cases hy : y ∈ B 0
      · filter_upwards [(B_clopen 0).isOpen.mem_nhds hy] with z hz
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hz]
      · filter_upwards [(B_clopen 0).isClosed.isOpen_compl.mem_nhds hy] with z hz
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hz]⟩
  have hval := congrArg (fun T : TestSpace 3 →ₗ[ℝ] ℝ => T φ₀) heq
  have hRHS : ((5 : ℝ) • distF) φ₀ = 5 := by
    rw [LinearMap.smul_apply, smul_eq_mul]
    change 5 * ∫ x, (B 0).indicator (fun _ => (1 : ℝ)) x ∂μ = 5
    rw [integral_indicator_const _ (B_measurable 0), smul_eq_mul, mul_one,
      Measure.real, mu_B_real]
    norm_num
  rw [hRHS] at hval
  norm_num at hval

end OMA.S_mo_207503.Proof

theorem OMA.solution : type_of% @OMA.S_mo_207503.main :=
  OMA.S_mo_207503.Proof.main_proof
