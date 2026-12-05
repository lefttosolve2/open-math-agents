import OMAStatements.S_mo_284613
import Mathlib

-- Problem: Existence of finite-measure A with fourier(1_A) in cap_{q>1} L^q and 1_A not L^p multiplier
-- Upstream: formal-conjectures statements/mo-284613.lean:0
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA_mo_284613_Proof

open MeasureTheory Filter OMA.S_mo_284613
open scoped FourierTransform ENNReal NNReal

-- Section 1: Measure-preserving linear isometry between Space 1 and R

private noncomputable def e1 : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
    rfl

private lemma e1_mp : MeasurePreserving e1 volume volume :=
  e1.measurePreserving

private lemma e1_symm_mp : MeasurePreserving e1.symm volume volume :=
  e1.symm.measurePreserving

private lemma inner_e1 (x y : Space 1) : inner ℝ x y = e1 x * e1 y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]
  rfl

-- Section 2: Complex exponential e(t) = exp(2 * pi * t * I)

private noncomputable def eExp (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma fourierChar_smul_eq (t : ℝ) (z : ℂ) :
    (Real.fourierChar t) • z = eExp t * z := by
  change ((Real.fourierChar t : Circle) : ℂ) * z = eExp t * z
  rw [Real.fourierChar_apply]
  rfl

private lemma eExp_add (a b : ℝ) : eExp (a + b) = eExp a * eExp b := by
  simp only [eExp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eExp_sub (a b : ℝ) : eExp (a - b) = eExp a * eExp (-b) := by
  rw [sub_eq_add_neg, eExp_add]

private lemma norm_eExp (t : ℝ) : ‖eExp t‖ = 1 := by
  simpa [eExp] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma re_eExp (t : ℝ) : (eExp t).re = Real.cos (2 * Real.pi * t) := by
  simpa [eExp] using Complex.exp_ofReal_mul_I_re (2 * Real.pi * t)

private lemma eExp_int (k : ℤ) : eExp (k : ℝ) = 1 := by
  simp only [eExp]
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma eExp_continuous : Continuous eExp := by
  unfold eExp
  fun_prop

-- Section 3: Rudin-Shapiro sequence and L^infty bound

private def rsPQ : ℕ → ℕ → ℝ × ℝ
  | 0, j => if j = 0 then (1, 1) else (0, 0)
  | m + 1, j =>
      if j < 2 ^ m then ((rsPQ m j).1, (rsPQ m j).1)
      else if j < 2 ^ (m + 1) then ((rsPQ m (j - 2 ^ m)).2, -(rsPQ m (j - 2 ^ m)).2)
      else (0, 0)

private def rsP (m j : ℕ) : ℝ := (rsPQ m j).1

private def rsQ (m j : ℕ) : ℝ := (rsPQ m j).2

private lemma rsPQ_pm_one (m : ℕ) :
    (∀ j < 2 ^ m, rsP m j = 1 ∨ rsP m j = -1) ∧
    (∀ j < 2 ^ m, rsQ m j = 1 ∨ rsQ m j = -1) := by
  induction m with
  | zero =>
    constructor
    · intro j hj
      have hj0 : j = 0 := by omega
      simp [rsP, rsPQ, hj0]
    · intro j hj
      have hj0 : j = 0 := by omega
      simp [rsQ, rsPQ, hj0]
  | succ m ih =>
    constructor
    · intro j hj
      simp only [rsP, rsPQ]
      by_cases h1 : j < 2 ^ m
      · simp only [h1, ↓reduceIte]; exact ih.1 j h1
      · simp only [h1, ↓reduceIte, hj]
        exact ih.2 (j - 2 ^ m) (by rw [pow_succ] at hj; omega)
    · intro j hj
      simp only [rsQ, rsPQ]
      by_cases h1 : j < 2 ^ m
      · simp only [h1, ↓reduceIte]; exact ih.1 j h1
      · simp only [h1, ↓reduceIte, hj]
        rcases ih.2 (j - 2 ^ m) (by rw [pow_succ] at hj; omega) with h | h
        · right; dsimp only [rsQ] at h; rw [h]
        · left; dsimp only [rsQ] at h; rw [h]; ring

private lemma abs_rsP_le_one (m j : ℕ) (hj : j < 2 ^ m) : |rsP m j| = 1 := by
  rcases (rsPQ_pm_one m).1 j hj with h | h <;> simp [h]

private noncomputable def rsPolyP (m : ℕ) (y : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (2 ^ m), (rsP m j : ℂ) * eExp (-(j : ℝ) * y)

private noncomputable def rsPolyQ (m : ℕ) (y : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (2 ^ m), (rsQ m j : ℂ) * eExp (-(j : ℝ) * y)

private lemma rsPoly_step (m : ℕ) (y : ℝ) :
    rsPolyP (m + 1) y = rsPolyP m y + eExp (-((2 ^ m : ℕ) : ℝ) * y) * rsPolyQ m y ∧
    rsPolyQ (m + 1) y = rsPolyP m y - eExp (-((2 ^ m : ℕ) : ℝ) * y) * rsPolyQ m y := by
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
  constructor
  · unfold rsPolyP rsPolyQ
    rw [hpow, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j < 2 ^ m := Finset.mem_range.mp hj
      simp [rsP, rsPQ, hj']
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j < 2 ^ m := Finset.mem_range.mp hj
      have hnot : ¬ (2 ^ m + j < 2 ^ m) := by omega
      have hlt : 2 ^ m + j < 2 ^ (m + 1) := by rw [hpow]; omega
      have hsub : 2 ^ m + j - 2 ^ m = j := by omega
      simp only [rsP, rsQ, rsPQ, hnot, ↓reduceIte, hlt, hsub]
      have hexp : eExp (-(((2 ^ m + j : ℕ) : ℝ) * y)) =
          eExp (-((2 ^ m : ℕ) : ℝ) * y) * eExp (-(j : ℝ) * y) := by
        rw [← eExp_add]
        congr 1
        push_cast; ring
      have heq1 : -((2 ^ m + j : ℕ) : ℝ) * y = -(((2 ^ m + j : ℕ) : ℝ) * y) := by ring
      rw [heq1, hexp]
      ring
  · unfold rsPolyP rsPolyQ
    rw [hpow, Finset.sum_range_add, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j < 2 ^ m := Finset.mem_range.mp hj
      simp [rsP, rsQ, rsPQ, hj']
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j < 2 ^ m := Finset.mem_range.mp hj
      have hnot : ¬ (2 ^ m + j < 2 ^ m) := by omega
      have hlt : 2 ^ m + j < 2 ^ (m + 1) := by rw [hpow]; omega
      have hsub : 2 ^ m + j - 2 ^ m = j := by omega
      simp only [rsQ, rsPQ, hnot, ↓reduceIte, hlt, hsub, Complex.ofReal_neg]
      have hexp : eExp (-(((2 ^ m + j : ℕ) : ℝ) * y)) =
          eExp (-((2 ^ m : ℕ) : ℝ) * y) * eExp (-(j : ℝ) * y) := by
        rw [← eExp_add]
        congr 1
        push_cast; ring
      have heq1 : -((2 ^ m + j : ℕ) : ℝ) * y = -(((2 ^ m + j : ℕ) : ℝ) * y) := by ring
      rw [heq1, hexp]
      ring

private lemma complex_parallelogram (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a + b‖ ^ 2 = Complex.normSq (a + b) := (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖a - b‖ ^ 2 = Complex.normSq (a - b) := (Complex.normSq_eq_norm_sq _).symm
  have h3 : ‖a‖ ^ 2 = Complex.normSq a := (Complex.normSq_eq_norm_sq _).symm
  have h4 : ‖b‖ ^ 2 = Complex.normSq b := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, h3, h4]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma rsPoly_sq_sum (m : ℕ) (y : ℝ) :
    ‖rsPolyP m y‖ ^ 2 + ‖rsPolyQ m y‖ ^ 2 = (2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero =>
    simp [rsPolyP, rsPolyQ, rsP, rsQ, rsPQ, eExp]
    norm_num
  | succ m ih =>
    rcases rsPoly_step m y with ⟨hp, hq⟩
    rw [hp, hq, complex_parallelogram, norm_mul, norm_eExp, one_mul, ih, pow_succ]
    ring

private lemma rsPolyP_pow4_le (m : ℕ) (y : ℝ) :
    ‖rsPolyP m y‖ ^ 4 ≤ (2 : ℝ) ^ (2 * m + 2) := by
  have hsq : ‖rsPolyP m y‖ ^ 2 ≤ (2 : ℝ) ^ (m + 1) := by
    have h1 := rsPoly_sq_sum m y
    have h2 : 0 ≤ ‖rsPolyQ m y‖ ^ 2 := sq_nonneg _
    linarith
  have hpow : (‖rsPolyP m y‖ ^ 2) ^ 2 ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hsq 2
  have h4 : (‖rsPolyP m y‖ ^ 2) ^ 2 = ‖rsPolyP m y‖ ^ 4 := by ring
  have h2m : ((2 : ℝ) ^ (m + 1)) ^ 2 = (2 : ℝ) ^ (2 * m + 2) := by
    rw [← pow_mul]
    congr 1
    omega
  linarith

private noncomputable def rsSgn (m : ℕ) : ℝ :=
  if ((Finset.range (2 ^ m)).filter (fun j => rsP m j = -1)).card ≤
      ((Finset.range (2 ^ m)).filter (fun j => rsP m j = 1)).card then 1 else -1

private noncomputable def Eset (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter (fun j => rsP m j = rsSgn m)

private lemma rsSgn_pm (m : ℕ) : rsSgn m = 1 ∨ rsSgn m = -1 := by
  unfold rsSgn
  split_ifs <;> simp

private lemma norm_rsSgn (m : ℕ) : ‖(rsSgn m : ℂ)‖ = 1 := by
  rcases rsSgn_pm m with h | h <;> simp [h]

private lemma Eset_card_ge (m : ℕ) : 2 ^ m ≤ 2 * (Eset m).card := by
  let S1 := (Finset.range (2 ^ m)).filter (fun j => rsP m j = 1)
  let S2 := (Finset.range (2 ^ m)).filter (fun j => rsP m j = -1)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 : rsP m j = 1 := (Finset.mem_filter.mp hj1).2
    have h2 : rsP m j = -1 := (Finset.mem_filter.mp hj2).2
    linarith
  have hunion : S1 ∪ S2 = Finset.range (2 ^ m) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hj
      rcases (rsPQ_pm_one m).1 j (Finset.mem_range.mp hj) with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, h⟩
  have hsum : S1.card + S2.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  unfold Eset rsSgn
  split_ifs with h
  · change S2.card ≤ S1.card at h
    change 2 ^ m ≤ 2 * S1.card
    omega
  · change ¬ (S2.card ≤ S1.card) at h
    change 2 ^ m ≤ 2 * S2.card
    omega

private lemma Eset_mem_lt {m j : ℕ} (hj : j ∈ Eset m) : j < 2 ^ m :=
  Finset.mem_range.mp (Finset.mem_filter.mp hj).1

private lemma Eset_mul_eq_one {m j : ℕ} (hj : j ∈ Eset m) : rsSgn m * rsP m j = 1 := by
  have h := (Finset.mem_filter.mp hj).2
  rw [h]
  rcases rsSgn_pm m with hs | hs <;> simp [hs]

-- Section 4: The 1D multi-scale interval set A1

private def L (m : ℕ) : ℕ := 4 ^ m

private noncomputable def rRad (m : ℕ) : ℝ := 1 / (2 : ℝ) ^ (m ^ 2 + 2)

private lemma rRad_pos (m : ℕ) : 0 < rRad m := by
  unfold rRad
  positivity

private lemma rRad_le_eighth {m : ℕ} (hm : 1 ≤ m) : rRad m ≤ 1 / 8 := by
  unfold rRad
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (m ^ 2 + 2) := by
    have h1 : 3 ≤ m ^ 2 + 2 := by nlinarith
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (m ^ 2 + 2) := pow_le_pow_right₀ (by norm_num) h1
  exact one_div_le_one_div_of_le (by norm_num) hpow

private def Ival (m j : ℕ) : Set ℝ :=
  Set.Icc (((L m + j : ℕ) : ℝ) - rRad m) (((L m + j : ℕ) : ℝ) + rRad m)

private lemma measurableSet_Ival (m j : ℕ) : MeasurableSet (Ival m j) :=
  measurableSet_Icc

private lemma volume_Ival (m j : ℕ) : volume (Ival m j) = ENNReal.ofReal (2 * rRad m) := by
  unfold Ival
  rw [Real.volume_Icc]
  congr 1
  ring

private def blockSet (m : ℕ) : Set ℝ :=
  ⋃ j ∈ Eset m, Ival m j

private lemma measurableSet_blockSet (m : ℕ) : MeasurableSet (blockSet m) :=
  Finset.measurableSet_biUnion _ (fun j _ => measurableSet_Ival m j)

private def A1 : Set ℝ :=
  ⋃ m : ℕ, blockSet (m + 1)

private lemma measurableSet_A1 : MeasurableSet A1 :=
  MeasurableSet.iUnion (fun m => measurableSet_blockSet (m + 1))

private lemma centers_ne {m1 m2 j1 j2 : ℕ} (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hj1 : j1 < 2 ^ m1) (hj2 : j2 < 2 ^ m2) (hne : (m1, j1) ≠ (m2, j2)) :
    L m1 + j1 ≠ L m2 + j2 := by
  have hlt : ∀ a b ja jb : ℕ, 1 ≤ a → a < b → ja < 2 ^ a → L a + ja < L b + jb := by
    intro a b ja jb _ hab hja
    have h2le4 : 2 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by norm_num) a
    have h4step : 4 ^ (a + 1) ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    have h4a : 4 ^ (a + 1) = 4 * 4 ^ a := by rw [pow_succ]; ring
    have h4pos : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by norm_num)
    simp only [L]
    omega
  rcases lt_trichotomy m1 m2 with h | rfl | h
  · exact ne_of_lt (hlt m1 m2 j1 j2 hm1 h hj1)
  · intro heq
    apply hne
    have : j1 = j2 := by omega
    rw [this]
  · exact ne_of_gt (hlt m2 m1 j2 j1 hm2 h hj2)

private lemma dist_from_other_center {m1 m2 j1 j2 : ℕ} (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hj1 : j1 < 2 ^ m1) (hj2 : j2 < 2 ^ m2) (hne : (m1, j1) ≠ (m2, j2))
    {v : ℝ} (hv : v ∈ Ival m1 j1) :
    (1 / 2 : ℝ) ≤ |v - ((L m2 + j2 : ℕ) : ℝ)| := by
  have hcne : L m1 + j1 ≠ L m2 + j2 := centers_ne hm1 hm2 hj1 hj2 hne
  have hcdist : (1 : ℝ) ≤ |((L m1 + j1 : ℕ) : ℝ) - ((L m2 + j2 : ℕ) : ℝ)| := by
    have hdiff : ((L m1 + j1 : ℕ) : ℤ) ≠ ((L m2 + j2 : ℕ) : ℤ) := by omega
    have h1 : (1 : ℤ) ≤ |((L m1 + j1 : ℕ) : ℤ) - ((L m2 + j2 : ℕ) : ℤ)| := by
      rcases lt_or_gt_of_ne hdiff with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have h1r : (1 : ℝ) ≤ (|((L m1 + j1 : ℕ) : ℤ) - ((L m2 + j2 : ℕ) : ℤ)| : ℝ) := by
      exact_mod_cast h1
    simpa [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using h1r
  have hv1 : ((L m1 + j1 : ℕ) : ℝ) - rRad m1 ≤ v := hv.1
  have hv2 : v ≤ ((L m1 + j1 : ℕ) : ℝ) + rRad m1 := hv.2
  have hr : rRad m1 ≤ 1 / 8 := rRad_le_eighth hm1
  have hvdist : |v - ((L m1 + j1 : ℕ) : ℝ)| ≤ 1 / 8 := by
    rw [abs_le]
    constructor <;> linarith
  have htri : |((L m1 + j1 : ℕ) : ℝ) - ((L m2 + j2 : ℕ) : ℝ)| ≤
      |((L m1 + j1 : ℕ) : ℝ) - v| + |v - ((L m2 + j2 : ℕ) : ℝ)| := by
    have := abs_add_le (((L m1 + j1 : ℕ) : ℝ) - v) (v - ((L m2 + j2 : ℕ) : ℝ))
    simpa [sub_add_sub_cancel] using this
  rw [abs_sub_comm (((L m1 + j1 : ℕ) : ℝ)) v] at htri
  linarith

private lemma pairwiseDisjoint_Ival_in_block (m : ℕ) (hm : 1 ≤ m) :
    (Eset m : Set ℕ).PairwiseDisjoint (Ival m) := by
  intro j1 hj1 j2 hj2 hne
  change Disjoint (Ival m j1) (Ival m j2)
  rw [Set.disjoint_left]
  intro v hv1 hv2
  have hdist := dist_from_other_center hm hm (Eset_mem_lt hj1) (Eset_mem_lt hj2)
    (fun h => hne (Prod.mk.inj h).2) hv1
  have hr := rRad_le_eighth hm
  have hv2' : |v - ((L m + j2 : ℕ) : ℝ)| ≤ 1 / 8 := by
    rw [abs_le]; constructor <;> linarith [hv2.1, hv2.2]
  linarith

private lemma pairwiseDisjoint_blockSet :
    Pairwise (Function.onFun Disjoint (fun m : ℕ => blockSet (m + 1))) := by
  intro m1 m2 hne
  change Disjoint (blockSet (m1 + 1)) (blockSet (m2 + 1))
  rw [Set.disjoint_left]
  intro v hv1 hv2
  simp only [blockSet, Set.mem_iUnion] at hv1 hv2
  rcases hv1 with ⟨j1, hj1, hv1⟩
  rcases hv2 with ⟨j2, hj2, hv2⟩
  have hdist := dist_from_other_center (by omega) (by omega)
    (Eset_mem_lt hj1) (Eset_mem_lt hj2)
    (fun h => hne (by have := (Prod.mk.inj h).1; omega)) hv1
  have hr := rRad_le_eighth (m := m2 + 1) (by omega)
  have hv2' : |v - ((L (m2 + 1) + j2 : ℕ) : ℝ)| ≤ 1 / 8 := by
    rw [abs_le]; constructor <;> linarith [hv2.1, hv2.2]
  linarith

private lemma block_measure_le (m : ℕ) :
    volume (blockSet (m + 1)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
  have h1 : volume (blockSet (m + 1)) ≤ ∑ j ∈ Eset (m + 1), volume (Ival (m + 1) j) :=
    measure_biUnion_finset_le (Eset (m + 1)) (Ival (m + 1))
  have h2 : (∑ j ∈ Eset (m + 1), volume (Ival (m + 1) j)) =
      ((Eset (m + 1)).card : ℝ≥0∞) * ENNReal.ofReal (2 * rRad (m + 1)) := by
    simp [volume_Ival]
  have hcard : (Eset (m + 1)).card ≤ 2 ^ (m + 1) := by
    calc (Eset (m + 1)).card ≤ (Finset.range (2 ^ (m + 1))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ (m + 1) := Finset.card_range _
  have hreal : ((Eset (m + 1)).card : ℝ) * (2 * rRad (m + 1)) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    have hc : ((Eset (m + 1)).card : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hcard
    have hstep : ((Eset (m + 1)).card : ℝ) * (2 * rRad (m + 1)) ≤
        (2 : ℝ) ^ (m + 1) * (2 * rRad (m + 1)) :=
      mul_le_mul_of_nonneg_right hc (by positivity [rRad_pos (m + 1)])
    have hexp : (m + 1) ^ 2 + 2 = (m + 2) + (m ^ 2 + m + 1) := by ring
    have hcalc : (2 : ℝ) ^ (m + 1) * (2 * rRad (m + 1)) = (1 / 2 : ℝ) ^ (m ^ 2 + m + 1) := by
      unfold rRad
      rw [hexp, pow_add (2 : ℝ) (m + 2), one_div, one_div, inv_pow]
      have hne : (2 : ℝ) ^ (m + 2) ≠ 0 := by positivity
      have h2m : (2 : ℝ) ^ (m + 1) * 2 = (2 : ℝ) ^ (m + 2) := (pow_succ (2 : ℝ) (m + 1)).symm
      rw [← mul_assoc, h2m]
      field_simp [hne]
    have hpowle : (1 / 2 : ℝ) ^ (m ^ 2 + m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    linarith
  calc volume (blockSet (m + 1))
      ≤ ((Eset (m + 1)).card : ℝ≥0∞) * ENNReal.ofReal (2 * rRad (m + 1)) := by rw [← h2]; exact h1
    _ = ENNReal.ofReal (((Eset (m + 1)).card : ℝ) * (2 * rRad (m + 1))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := ENNReal.ofReal_le_ofReal hreal

private lemma volume_A1_le_one : volume A1 ≤ 1 := by
  have h1 : volume A1 ≤ ∑' m : ℕ, volume (blockSet (m + 1)) := measure_iUnion_le _
  have h2 : (∑' m : ℕ, volume (blockSet (m + 1))) ≤
      ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) :=
    ENNReal.tsum_le_tsum block_measure_le
  have hsum : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) := by
    have := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
    refine this.congr ?_
    intro m; rw [pow_succ']
  have htsum : (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1))) =
      ENNReal.ofReal (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum).symm
  have hval : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
    have heq : (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) = fun m => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      ext m; rw [pow_succ']
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [htsum, hval, ENNReal.ofReal_one] at h2
  exact le_trans h1 h2

private lemma volume_A1_lt_top : volume A1 < ⊤ :=
  lt_of_le_of_lt volume_A1_le_one ENNReal.one_lt_top

-- Section 5: 1D kernel of A1 and MemLp for all q > 1

private noncomputable def K1 (ξ : ℝ) : ℂ :=
  ∫ v in A1, eExp (-(v * ξ))

private noncomputable def Kival (c r_val ξ : ℝ) : ℂ :=
  ∫ v in Set.Icc (c - r_val) (c + r_val), eExp (-(v * ξ))

private lemma kernel_preimage_eq (w : Space 1) :
    kernel (e1 ⁻¹' A1) w = K1 (e1 w) := by
  change ∫ v : Space 1, Real.fourierChar (-(inner ℝ v w : ℝ)) •
      (e1 ⁻¹' A1).indicator (fun _ => (1 : ℂ)) v = K1 (e1 w)
  have hfun : (fun v : Space 1 => Real.fourierChar (-(inner ℝ v w : ℝ)) •
      (e1 ⁻¹' A1).indicator (fun _ => (1 : ℂ)) v) =
      (fun u : ℝ => A1.indicator (fun t => eExp (-(t * e1 w))) u) ∘ e1 := by
    ext v
    simp only [Function.comp_apply, inner_e1, Set.indicator]
    by_cases hv : e1 v ∈ A1
    · have hv' : v ∈ e1 ⁻¹' A1 := hv
      simp [hv, hv', fourierChar_smul_eq]
    · have hv' : v ∉ e1 ⁻¹' A1 := hv
      simp [hv, hv']
  rw [hfun]
  have hint := e1_mp.integral_comp e1.toHomeomorph.measurableEmbedding
    (fun u : ℝ => A1.indicator (fun t => eExp (-(t * e1 w))) u)
  change (∫ v : Space 1, A1.indicator (fun t => eExp (-(t * e1 w))) (e1 v)) = K1 (e1 w)
  rw [hint, integral_indicator measurableSet_A1]
  rfl

private lemma Kival_norm_le_two_r {c r_val : ℝ} (hr : 0 < r_val) (ξ : ℝ) :
    ‖Kival c r_val ξ‖ ≤ 2 * r_val := by
  unfold Kival
  have h1 := norm_setIntegral_le_of_norm_le_const (f := fun v : ℝ => eExp (-(v * ξ)))
    (s := Set.Icc (c - r_val) (c + r_val))
    (C := 1) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (fun v _ => by rw [norm_eExp])
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
  linarith

private lemma Kival_norm_le_inv {c r_val ξ : ℝ} (hr : 0 < r_val) (hξ : ξ ≠ 0) :
    ‖Kival c r_val ξ‖ ≤ 1 / |ξ| := by
  unfold Kival
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : c - r_val ≤ c + r_val)]
  let α : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  have hα_ne : α ≠ 0 := by
    intro h
    simp only [α, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false] at h
    rcases h with (h2 | hpi) | h0
    · norm_num at h2
    · exact Real.pi_ne_zero hpi
    · exact hξ h0
  have hderiv : ∀ v ∈ Set.uIcc (c - r_val) (c + r_val),
      HasDerivAt (fun t : ℝ => eExp (-(t * ξ)) / α) (eExp (-(v * ξ))) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ => (((2 * Real.pi * -(t * ξ) : ℝ) : ℂ) * Complex.I)) α v := by
      have heq : (fun t : ℝ => (((2 * Real.pi * -(t * ξ) : ℝ) : ℂ) * Complex.I)) =
          fun t : ℝ => (t : ℂ) * α := by
        ext t; simp only [α]; push_cast; ring
      rw [heq]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).mul_const α
    have h2 : HasDerivAt (fun t : ℝ => eExp (-(t * ξ))) (eExp (-(v * ξ)) * α) v :=
      (Complex.hasDerivAt_exp _).comp v h1
    have h3 := h2.div_const α
    simpa [mul_div_cancel_right₀ _ hα_ne] using h3
  have hint : IntervalIntegrable (fun v : ℝ => eExp (-(v * ξ))) volume (c - r_val) (c + r_val) :=
    (eExp_continuous.comp (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, norm_div]
  have hnum : ‖eExp (-((c + r_val) * ξ)) - eExp (-((c - r_val) * ξ))‖ ≤ 2 := by
    calc ‖eExp (-((c + r_val) * ξ)) - eExp (-((c - r_val) * ξ))‖
        ≤ ‖eExp (-((c + r_val) * ξ))‖ + ‖eExp (-((c - r_val) * ξ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eExp, norm_eExp]; norm_num
  have hden : ‖α‖ = 2 * Real.pi * |ξ| := by
    simp only [α, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  rw [hden]
  have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  calc ‖eExp (-((c + r_val) * ξ)) - eExp (-((c - r_val) * ξ))‖ / (2 * Real.pi * |ξ|)
      ≤ 2 / (2 * Real.pi * |ξ|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * |ξ|) := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hξ_pos]
    _ ≤ 1 / |ξ| := one_div_le_one_div_of_le hξ_pos (by nlinarith)

private lemma Kival_continuous (c r_val : ℝ) : Continuous (Kival c r_val) := by
  have heq : Kival c r_val =
      VectorFourier.fourierIntegral Real.fourierChar volume
        (LinearMap.mul ℝ ℝ) ((Set.Icc (c - r_val) (c + r_val)).indicator (fun _ => (1 : ℂ))) := by
    ext ξ
    simp only [Kival, VectorFourier.fourierIntegral, LinearMap.mul_apply']
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro v
    by_cases hv : v ∈ Set.Icc (c - r_val) (c + r_val)
    · simp [hv, fourierChar_smul_eq]
    · simp [hv]
  rw [heq]
  apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
  · fun_prop
  · exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      measurableSet_Icc

private lemma K1_continuous : Continuous K1 := by
  have heq : K1 =
      VectorFourier.fourierIntegral Real.fourierChar volume
        (LinearMap.mul ℝ ℝ) (A1.indicator (fun _ => (1 : ℂ))) := by
    ext ξ
    simp only [K1, VectorFourier.fourierIntegral, LinearMap.mul_apply']
    rw [← integral_indicator measurableSet_A1]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro v
    by_cases hv : v ∈ A1
    · simp [hv, fourierChar_smul_eq]
    · simp [hv]
  rw [heq]
  apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
  · fun_prop
  · exact (integrableOn_const volume_A1_lt_top.ne).integrable_indicator measurableSet_A1

private lemma eLpNorm_Kival_le {c r_val q : ℝ} (hr : 0 < r_val) (hq : 1 < q) :
    eLpNorm (Kival c r_val) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((2 + 2 / (q - 1)) ^ (1 / q) * (2 * r_val) ^ (1 - 1 / q)) := by
  have hq_pos : 0 < q := by linarith
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have hq_neTop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_neTop, ENNReal.toReal_ofReal (le_of_lt hq_pos)]
  let M : ℝ := 1 / (2 * r_val)
  have hM_pos : 0 < M := by unfold M; positivity
  have hunion : (Set.univ : Set ℝ) ⊆ Set.Icc (-M) M ∪ (Set.Iio (-M) ∪ Set.Ioi M) := by
    intro ξ _
    by_cases h1 : ξ < -M
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : M < ξ
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨by linarith, by linarith⟩
  have hsplit :
      (∫⁻ ξ : ℝ, ‖Kival c r_val ξ‖ₑ ^ q ∂volume) ≤
      (∫⁻ ξ in Set.Icc (-M) M, ‖Kival c r_val ξ‖ₑ ^ q ∂volume) +
      (∫⁻ ξ in Set.Iio (-M), ‖Kival c r_val ξ‖ₑ ^ q ∂volume) +
      (∫⁻ ξ in Set.Ioi M, ‖Kival c r_val ξ‖ₑ ^ q ∂volume) := by
    calc (∫⁻ ξ : ℝ, ‖Kival c r_val ξ‖ₑ ^ q ∂volume)
        = ∫⁻ ξ in Set.univ, ‖Kival c r_val ξ‖ₑ ^ q ∂volume := by simp
      _ ≤ ∫⁻ ξ in Set.Icc (-M) M ∪ (Set.Iio (-M) ∪ Set.Ioi M),
            ‖Kival c r_val ξ‖ₑ ^ q ∂volume := lintegral_mono_set hunion
      _ ≤ (∫⁻ ξ in Set.Icc (-M) M, ‖Kival c r_val ξ‖ₑ ^ q ∂volume) +
          (∫⁻ ξ in Set.Iio (-M) ∪ Set.Ioi M, ‖Kival c r_val ξ‖ₑ ^ q ∂volume) :=
            lintegral_union_le _ _ _
      _ ≤ (∫⁻ ξ in Set.Icc (-M) M, ‖Kival c r_val ξ‖ₑ ^ q ∂volume) +
          ((∫⁻ ξ in Set.Iio (-M), ‖Kival c r_val ξ‖ₑ ^ q ∂volume) +
           (∫⁻ ξ in Set.Ioi M, ‖Kival c r_val ξ‖ₑ ^ q ∂volume)) := by
            gcongr
            exact lintegral_union_le _ _ _
      _ = _ := by rw [add_assoc]
  have hmid :
      (∫⁻ ξ in Set.Icc (-M) M, ‖Kival c r_val ξ‖ₑ ^ q ∂volume) ≤
      ENNReal.ofReal (2 * (2 * r_val) ^ (q - 1)) := by
    calc (∫⁻ ξ in Set.Icc (-M) M, ‖Kival c r_val ξ‖ₑ ^ q ∂volume)
        ≤ ∫⁻ _ξ in Set.Icc (-M) M, ENNReal.ofReal ((2 * r_val) ^ q) ∂volume := by
          refine lintegral_mono (fun ξ => ?_)
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hq_pos)]
          refine ENNReal.rpow_le_rpow ?_ (le_of_lt hq_pos)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (Kival_norm_le_two_r hr ξ)
      _ = ENNReal.ofReal ((2 * r_val) ^ q) * volume (Set.Icc (-M) M) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (2 * (2 * r_val) ^ (q - 1)) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsub : M - (-M) = 2 * (2 * r_val)⁻¹ := by simp only [M, one_div]; ring
          rw [hsub, Real.rpow_sub (by positivity : (0 : ℝ) < 2 * r_val), Real.rpow_one, div_eq_mul_inv]
          ring
  have htail_val :
      (∫⁻ ξ in Set.Ioi M, ENNReal.ofReal (ξ ^ (-q)) ∂volume) =
      ENNReal.ofReal ((2 * r_val) ^ (q - 1) / (q - 1)) := by
    have hint : IntegrableOn (fun t : ℝ => t ^ (-q)) (Set.Ioi M) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hM_pos
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi M)] (fun t : ℝ => t ^ (-q)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (le_of_lt (lt_trans hM_pos ht)) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
        integral_Ioi_rpow_of_lt (by linarith) hM_pos]
    congr 1
    have hMpow : M ^ (-q + 1) = (2 * r_val) ^ (q - 1) := by
      simp only [M, one_div]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1; ring
    rw [hMpow]
    have hne : q - 1 ≠ 0 := by linarith
    have hden : -q + 1 = -(q - 1) := by ring
    rw [hden]
    field_simp [hne]
  have hright :
      (∫⁻ ξ in Set.Ioi M, ‖Kival c r_val ξ‖ₑ ^ q ∂volume) ≤
      ENNReal.ofReal ((2 * r_val) ^ (q - 1) / (q - 1)) := by
    rw [← htail_val]
    refine setLIntegral_mono' measurableSet_Ioi ?_
    intro ξ hξ
    have hξ_pos : 0 < ξ := lt_trans hM_pos hξ
    have hinv : ‖Kival c r_val ξ‖ ≤ ξ ^ (-1 : ℝ) := by
      have := Kival_norm_le_inv (c := c) hr (ne_of_gt hξ_pos)
      rwa [abs_of_pos hξ_pos, one_div, ← Real.rpow_neg_one] at this
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hq_pos)]
    apply ENNReal.ofReal_le_ofReal
    calc ‖Kival c r_val ξ‖ ^ q
        ≤ (ξ ^ (-1 : ℝ)) ^ q := Real.rpow_le_rpow (norm_nonneg _) hinv (le_of_lt hq_pos)
      _ = ξ ^ (-q) := by rw [← Real.rpow_mul (le_of_lt hξ_pos)]; congr 1; ring
  have hleft :
      (∫⁻ ξ in Set.Iio (-M), ‖Kival c r_val ξ‖ₑ ^ q ∂volume) ≤
      ENNReal.ofReal ((2 * r_val) ^ (q - 1) / (q - 1)) := by
    have hbound : (∫⁻ ξ in Set.Iio (-M), ‖Kival c r_val ξ‖ₑ ^ q ∂volume) ≤
        ∫⁻ ξ in Set.Iio (-M), ENNReal.ofReal ((-ξ) ^ (-q)) ∂volume := by
      refine setLIntegral_mono' measurableSet_Iio ?_
      intro ξ hξ
      have hξ_neg : ξ < 0 := lt_trans hξ (by linarith)
      have hneg_pos : 0 < -ξ := by linarith
      have hinv : ‖Kival c r_val ξ‖ ≤ (-ξ) ^ (-1 : ℝ) := by
        have := Kival_norm_le_inv (c := c) hr (ne_of_lt hξ_neg)
        rwa [abs_of_neg hξ_neg, one_div, ← Real.rpow_neg_one] at this
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hq_pos)]
      apply ENNReal.ofReal_le_ofReal
      calc ‖Kival c r_val ξ‖ ^ q
          ≤ ((-ξ) ^ (-1 : ℝ)) ^ q := Real.rpow_le_rpow (norm_nonneg _) hinv (le_of_lt hq_pos)
        _ = (-ξ) ^ (-q) := by rw [← Real.rpow_mul (le_of_lt hneg_pos)]; congr 1; ring
    have hchg : (∫⁻ ξ in Set.Iio (-M), ENNReal.ofReal ((-ξ) ^ (-q)) ∂volume) =
        ∫⁻ ξ in Set.Ioi M, ENNReal.ofReal (ξ ^ (-q)) ∂volume := by
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi M = Set.Iio (-M) := by
        ext x; simp [lt_neg]
      have hmp := (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x : ℝ => ENNReal.ofReal (x ^ (-q))) (Set.Ioi M)
      simpa [hpre] using hmp
    rw [hchg, htail_val] at hbound
    exact hbound
  have hsum_le :
      (∫⁻ ξ : ℝ, ‖Kival c r_val ξ‖ₑ ^ q ∂volume) ≤
      ENNReal.ofReal ((2 + 2 / (q - 1)) * (2 * r_val) ^ (q - 1)) := by
    have hadd :
        ENNReal.ofReal (2 * (2 * r_val) ^ (q - 1)) +
        ENNReal.ofReal ((2 * r_val) ^ (q - 1) / (q - 1)) +
        ENNReal.ofReal ((2 * r_val) ^ (q - 1) / (q - 1)) =
        ENNReal.ofReal ((2 + 2 / (q - 1)) * (2 * r_val) ^ (q - 1)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [← hadd]
    exact le_trans hsplit (add_le_add (add_le_add hmid hleft) hright)
  have hpow := ENNReal.rpow_le_rpow hsum_le (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * r_val)] at hpow
  have hexp : (q - 1) * (1 / q) = 1 - 1 / q := by
    field_simp [ne_of_gt hq_pos]
  rwa [hexp] at hpow

private lemma K1_eq_tsum (ξ : ℝ) :
    K1 ξ = ∑' m : ℕ, ∑ j ∈ Eset (m + 1), Kival ((L (m + 1) + j : ℕ) : ℝ) (rRad (m + 1)) ξ := by
  unfold K1 A1
  have hintA : IntegrableOn (fun v : ℝ => eExp (-(v * ξ))) (⋃ m : ℕ, blockSet (m + 1)) volume := by
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const volume_A1_lt_top.ne)
      (eExp_continuous.comp (by fun_prop)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun v => by rw [norm_eExp])
  rw [MeasureTheory.integral_iUnion (fun m => measurableSet_blockSet (m + 1))
      pairwiseDisjoint_blockSet hintA]
  congr 1
  ext m
  unfold blockSet
  rw [MeasureTheory.integral_biUnion_finset (Eset (m + 1))
      (fun j _ => measurableSet_Ival (m + 1) j)
      (pairwiseDisjoint_Ival_in_block (m + 1) (by omega))
      (fun j _ => by
        refine Integrable.mono' (g := fun _ => (1 : ℝ))
          (integrableOn_const (by rw [volume_Ival]; exact ENNReal.ofReal_lt_top.ne))
          (eExp_continuous.comp (by fun_prop)).aestronglyMeasurable
          (Filter.Eventually.of_forall (fun v => by rw [norm_eExp])))]
  rfl

private lemma summable_block_Lq_bound {q : ℝ} (hq : 1 < q) :
    Summable (fun m : ℕ =>
      (2 : ℝ) ^ (m + 1) * ((2 + 2 / (q - 1)) ^ (1 / q) * (2 * rRad (m + 1)) ^ (1 - 1 / q))) := by
  let δ : ℝ := 1 - 1 / q
  have hδ_pos : 0 < δ := by
    have : 1 / q < 1 := (div_lt_one (by linarith)).mpr hq
    linarith
  have hq1 : 0 < q - 1 := by linarith
  let Cq : ℝ := (2 + 2 / (q - 1)) ^ (1 / q)
  have hCq_nonneg : 0 ≤ Cq := by positivity
  let M0 : ℕ := Nat.ceil (2 / δ) + 1
  rw [← summable_nat_add_iff M0]
  refine Summable.of_nonneg_of_le (fun m => by
    have := rRad_pos (m + M0 + 1)
    positivity) ?_
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left Cq)
  intro m
  let k : ℕ := m + M0
  have hk_ge : 2 / δ < (k + 1 : ℝ) := by
    have h1 := Nat.le_ceil (2 / δ)
    have h2 : (M0 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : M0 ≤ k + 1)
    simp only [M0, Nat.cast_add, Nat.cast_one] at h2
    linarith
  have hkδ : 2 ≤ (k + 1 : ℝ) * δ := by
    have := mul_lt_mul_of_pos_right hk_ge hδ_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at this
    linarith
  have hr_eq : 2 * rRad (k + 1) = (2 : ℝ) ^ (-(((k + 1) ^ 2 + 1 : ℕ) : ℝ)) := by
    unfold rRad
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hexp : (k + 1) ^ 2 + 2 = ((k + 1) ^ 2 + 1) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp
  have hterm :
      (2 : ℝ) ^ (k + 1) * (2 * rRad (k + 1)) ^ δ ≤ (1 / 2 : ℝ) ^ m := by
    rw [hr_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) (k + 1),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp_le : ((k + 1 : ℕ) : ℝ) + -(((k + 1) ^ 2 + 1 : ℕ) : ℝ) * δ ≤ -(m : ℝ) := by
      have hk1 : 0 ≤ (k + 1 : ℝ) := by positivity
      have hsq : (2 : ℝ) * (k + 1 : ℝ) ≤ ((k + 1 : ℝ) ^ 2 + 1) * δ := by
        nlinarith [hkδ]
      have hmk : (m : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : m ≤ k + 1)
      push_cast
      linarith
    calc (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) + -(((k + 1) ^ 2 + 1 : ℕ) : ℝ) * δ)
        ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (1 / 2 : ℝ) ^ m := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  calc (2 : ℝ) ^ (k + 1) * (Cq * (2 * rRad (k + 1)) ^ δ)
      = Cq * ((2 : ℝ) ^ (k + 1) * (2 * rRad (k + 1)) ^ δ) := by ring
    _ ≤ Cq * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hterm hCq_nonneg

private lemma memLp_K1 {q : ℝ} (hq : 1 < q) : MemLp K1 (ENNReal.ofReal q) volume := by
  have hq_pos : 0 < q := by linarith
  have hq_ge1 : (1 : ENNReal) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_of_lt hq)
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have hq_neTop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨K1_continuous.aestronglyMeasurable, ?_⟩
  let B : ℕ → ℝ → ℂ := fun m ξ =>
    ∑ j ∈ Eset (m + 1), Kival ((L (m + 1) + j : ℕ) : ℝ) (rRad (m + 1)) ξ
  have hB_cont : ∀ m, Continuous (B m) := fun m =>
    continuous_finsetSum _ (fun j _ => Kival_continuous _ _)
  have hB_norm_summable : ∀ ξ : ℝ, Summable (fun m : ℕ => ‖B m ξ‖) := by
    intro ξ
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ))
    intro m
    calc ‖B m ξ‖
        ≤ ∑ j ∈ Eset (m + 1), ‖Kival ((L (m + 1) + j : ℕ) : ℝ) (rRad (m + 1)) ξ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Eset (m + 1), (2 * rRad (m + 1)) :=
          Finset.sum_le_sum (fun j _ => Kival_norm_le_two_r (rRad_pos _) ξ)
      _ = ((Eset (m + 1)).card : ℝ) * (2 * rRad (m + 1)) := by simp
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          have hcard : (Eset (m + 1)).card ≤ 2 ^ (m + 1) := by
            calc (Eset (m + 1)).card ≤ (Finset.range (2 ^ (m + 1))).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ = 2 ^ (m + 1) := Finset.card_range _
          have hc : ((Eset (m + 1)).card : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hcard
          have hstep : ((Eset (m + 1)).card : ℝ) * (2 * rRad (m + 1)) ≤
              (2 : ℝ) ^ (m + 1) * (2 * rRad (m + 1)) :=
            mul_le_mul_of_nonneg_right hc (by positivity [rRad_pos (m + 1)])
          have hexp : (m + 1) ^ 2 + 2 = (m + 2) + (m ^ 2 + m + 1) := by ring
          have hcalc : (2 : ℝ) ^ (m + 1) * (2 * rRad (m + 1)) = (1 / 2 : ℝ) ^ (m ^ 2 + m + 1) := by
            unfold rRad
            rw [hexp, pow_add (2 : ℝ) (m + 2), one_div, one_div, inv_pow]
            have hne : (2 : ℝ) ^ (m + 2) ≠ 0 := by positivity
            have h2m : (2 : ℝ) ^ (m + 1) * 2 = (2 : ℝ) ^ (m + 2) := (pow_succ (2 : ℝ) (m + 1)).symm
            rw [← mul_assoc, h2m]
            field_simp [hne]
          have hpowle : (1 / 2 : ℝ) ^ (m ^ 2 + m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
          rw [← pow_succ']
          linarith
  have hB_eLp : ∀ m : ℕ,
      eLpNorm (fun ξ => ‖B m ξ‖) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (m + 1) *
        ((2 + 2 / (q - 1)) ^ (1 / q) * (2 * rRad (m + 1)) ^ (1 - 1 / q))) := by
    intro m
    have heq : eLpNorm (fun ξ => ‖B m ξ‖) (ENNReal.ofReal q) volume =
        eLpNorm (B m) (ENNReal.ofReal q) volume := eLpNorm_norm (B m)
    rw [heq]
    have hfin : eLpNorm (B m) (ENNReal.ofReal q) volume ≤
        ∑ j ∈ Eset (m + 1),
          eLpNorm (Kival ((L (m + 1) + j : ℕ) : ℝ) (rRad (m + 1))) (ENNReal.ofReal q) volume := by
      have := eLpNorm_sum_le (μ := volume) (s := Eset (m + 1))
        (f := fun j ξ => Kival ((L (m + 1) + j : ℕ) : ℝ) (rRad (m + 1)) ξ)
        (fun j _ => (Kival_continuous _ _).aestronglyMeasurable) hq_ge1
      have hBeq : B m = ∑ j ∈ Eset (m + 1),
          (fun ξ => Kival ((L (m + 1) + j : ℕ) : ℝ) (rRad (m + 1)) ξ) := by
        ext ξ
        simp [B]
      rw [hBeq]
      exact this
    let term_m : ℝ := (2 + 2 / (q - 1)) ^ (1 / q) * (2 * rRad (m + 1)) ^ (1 - 1 / q)
    have hcard : (Eset (m + 1)).card ≤ 2 ^ (m + 1) := by
      calc (Eset (m + 1)).card ≤ (Finset.range (2 ^ (m + 1))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (m + 1) := Finset.card_range _
    calc eLpNorm (B m) (ENNReal.ofReal q) volume
        ≤ ∑ _j ∈ Eset (m + 1), ENNReal.ofReal term_m :=
          le_trans hfin (Finset.sum_le_sum (fun j _ => eLpNorm_Kival_le (rRad_pos _) hq))
      _ = ((Eset (m + 1)).card : ℝ≥0∞) * ENNReal.ofReal term_m := by simp
      _ ≤ ((2 ^ (m + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal term_m := by
          gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * term_m) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          push_cast
          rfl
  let S : ℕ → ℝ → ℝ := fun N ξ => ∑ m ∈ Finset.range N, ‖B m ξ‖
  have hS_meas : ∀ N, Measurable (fun ξ => ‖S N ξ‖ₑ ^ q) := by
    intro N
    have hcont : Continuous (S N) := continuous_finsetSum _ (fun m _ => (hB_cont m).norm)
    exact (hcont.measurable.enorm).pow_const q
  have hS_mono : Monotone (fun N ξ => ‖S N ξ‖ₑ ^ q) := by
    intro N1 N2 hle ξ
    refine ENNReal.rpow_le_rpow ?_ (le_of_lt hq_pos)
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hnn1 : 0 ≤ S N1 ξ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hnn2 : 0 ≤ S N2 ξ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
      (fun _ _ _ => norm_nonneg _)
  have hK1_le_iSup : ∀ ξ : ℝ, ‖K1 ξ‖ₑ ^ q ≤ ⨆ N : ℕ, ‖S N ξ‖ₑ ^ q := by
    intro ξ
    have hnorm : ‖K1 ξ‖ ≤ ∑' m : ℕ, ‖B m ξ‖ := by
      rw [K1_eq_tsum ξ]
      exact norm_tsum_le_tsum_norm (hB_norm_summable ξ)
    have h1 : ‖K1 ξ‖ₑ ≤ ⨆ N : ℕ, ‖S N ξ‖ₑ := by
      calc ‖K1 ξ‖ₑ = ENNReal.ofReal ‖K1 ξ‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (∑' m : ℕ, ‖B m ξ‖) := ENNReal.ofReal_le_ofReal hnorm
        _ = ∑' m : ℕ, ENNReal.ofReal ‖B m ξ‖ :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hB_norm_summable ξ)
        _ = ⨆ N : ℕ, ∑ m ∈ Finset.range N, ENNReal.ofReal ‖B m ξ‖ := ENNReal.tsum_eq_iSup_nat
        _ = ⨆ N : ℕ, ‖S N ξ‖ₑ := by
            congr 1; ext N
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
                ← ofReal_norm,
                Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    calc ‖K1 ξ‖ₑ ^ q
        ≤ (⨆ N : ℕ, ‖S N ξ‖ₑ) ^ q := ENNReal.rpow_le_rpow h1 (le_of_lt hq_pos)
      _ ≤ ⨆ N : ℕ, ‖S N ξ‖ₑ ^ q := by
          have hsub : (⨆ N : ℕ, ‖S N ξ‖ₑ) ≤ (⨆ N : ℕ, ‖S N ξ‖ₑ ^ q) ^ (1 / q) := by
            refine iSup_le (fun N => ?_)
            have hle : ‖S N ξ‖ₑ ^ q ≤ ⨆ k : ℕ, ‖S k ξ‖ₑ ^ q := le_iSup (fun k => ‖S k ξ‖ₑ ^ q) N
            have hpow := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ 1 / q)
            rwa [← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hq_pos), ENNReal.rpow_one] at hpow
          have hpow := ENNReal.rpow_le_rpow hsub (le_of_lt hq_pos)
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq_pos), ENNReal.rpow_one] at hpow
  let Btot : ℝ≥0∞ := ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (m + 1) *
    ((2 + 2 / (q - 1)) ^ (1 / q) * (2 * rRad (m + 1)) ^ (1 - 1 / q)))
  have hBtot_lt_top : Btot < ⊤ := by
    unfold Btot
    have hq1 : 0 < q - 1 := by linarith
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by
          have := rRad_pos (m + 1)
          positivity) (summable_block_Lq_bound hq)]
    exact ENNReal.ofReal_lt_top
  have hS_eLp : ∀ N : ℕ, eLpNorm (S N) (ENNReal.ofReal q) volume ≤ Btot := by
    intro N
    have hsum := eLpNorm_sum_le (μ := volume) (s := Finset.range N) (f := fun m ξ => ‖B m ξ‖)
      (fun m _ => (hB_cont m).norm.aestronglyMeasurable) hq_ge1
    have hSeq : S N = ∑ m ∈ Finset.range N, (fun ξ => ‖B m ξ‖) := by
      ext ξ
      simp [S]
    calc eLpNorm (S N) (ENNReal.ofReal q) volume
        = eLpNorm (∑ m ∈ Finset.range N, (fun ξ => ‖B m ξ‖)) (ENNReal.ofReal q) volume := by rw [hSeq]
      _ ≤ ∑ m ∈ Finset.range N, eLpNorm (fun ξ => ‖B m ξ‖) (ENNReal.ofReal q) volume := hsum
      _ ≤ ∑ m ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ (m + 1) *
            ((2 + 2 / (q - 1)) ^ (1 / q) * (2 * rRad (m + 1)) ^ (1 - 1 / q))) :=
          Finset.sum_le_sum (fun m _ => hB_eLp m)
      _ ≤ Btot := ENNReal.sum_le_tsum (Finset.range N)
  have hlint : (∫⁻ ξ : ℝ, ‖K1 ξ‖ₑ ^ q ∂volume) ≤ Btot ^ q := by
    calc (∫⁻ ξ : ℝ, ‖K1 ξ‖ₑ ^ q ∂volume)
        ≤ ∫⁻ ξ : ℝ, (⨆ N : ℕ, ‖S N ξ‖ₑ ^ q) ∂volume := lintegral_mono hK1_le_iSup
      _ = ⨆ N : ℕ, ∫⁻ ξ : ℝ, ‖S N ξ‖ₑ ^ q ∂volume := lintegral_iSup hS_meas hS_mono
      _ ≤ Btot ^ q := by
          refine iSup_le (fun N => ?_)
          have hN := hS_eLp N
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_neTop,
              ENNReal.toReal_ofReal (le_of_lt hq_pos)] at hN
          have hpow := ENNReal.rpow_le_rpow hN (le_of_lt hq_pos)
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq_pos), ENNReal.rpow_one] at hpow
          exact hpow
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_neTop,
      ENNReal.toReal_ofReal (le_of_lt hq_pos)]
  calc (∫⁻ ξ : ℝ, ‖K1 ξ‖ₑ ^ q ∂volume) ^ (1 / q)
      ≤ (Btot ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hlint (by positivity)
    _ = Btot := by rw [← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hq_pos), ENNReal.rpow_one]
    _ < ⊤ := hBtot_lt_top

-- Section 6: Tent function and explicit Fejer Fourier transform

private noncomputable def tent (W y : ℝ) : ℝ := max 0 (1 - |y| / W)

private lemma tent_continuous (W : ℝ) : Continuous (tent W) := by
  unfold tent
  fun_prop

private lemma tent_nonneg (W y : ℝ) : 0 ≤ tent W y := le_max_left _ _

private lemma tent_le_one {W : ℝ} (hW : 0 < W) (y : ℝ) : tent W y ≤ 1 := by
  unfold tent
  refine max_le (by norm_num) ?_
  have : 0 ≤ |y| / W := by positivity
  linarith

private lemma tent_eq_zero_of_abs_ge {W y : ℝ} (hW : 0 < W) (hy : W ≤ |y|) :
    tent W y = 0 := by
  unfold tent
  apply max_eq_left
  have : 1 ≤ |y| / W := (one_le_div hW).mpr hy
  linarith

private lemma tent_hasCompactSupport {W : ℝ} (hW : 0 < W) : HasCompactSupport (tent W) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -W) (b := W)) ?_
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  have hge : W ≤ |y| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hy (tent_eq_zero_of_abs_ge hW hge)

private noncomputable def tentHat (W ξ : ℝ) : ℂ :=
  ∫ y : ℝ, (tent W y : ℂ) * eExp (ξ * y)

private lemma tentHat_zero {W : ℝ} (hW : 0 < W) : tentHat W 0 = (W : ℂ) := by
  unfold tentHat
  have hsupp : Function.support (fun y : ℝ => (tent W y : ℂ) * eExp (0 * y)) ⊆ Set.Icc (-W) W := by
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnot
    have hge : W ≤ |y| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hy (by simp [tent_eq_zero_of_abs_ge hW hge])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-W) W)
      (fun y hy => by
        by_contra hne
        exact hy (hsupp (Function.mem_support.mpr hne))),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -W ≤ W)]
  have heq : (fun y : ℝ => (tent W y : ℂ) * eExp (0 * y)) = fun y => ((tent W y : ℝ) : ℂ) := by
    ext y; simp [eExp]
  rw [heq, intervalIntegral.integral_ofReal]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := -W) (b := 0) (c := W)
      ((tent_continuous W).intervalIntegrable _ _)
      ((tent_continuous W).intervalIntegrable _ _)]
  have hleft : ∫ y in (-W)..0, tent W y = W / 2 := by
    have hcongr : Set.EqOn (tent W) (fun y => 1 + y / W) (Set.uIcc (-W) 0) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      unfold tent
      rw [abs_of_nonpos hy.2, max_eq_right]
      · ring
      · have : -y / W ≤ 1 := (div_le_one hW).mpr (by linarith [hy.1])
        linarith
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ y ∈ Set.uIcc (-W) 0,
        HasDerivAt (fun t => t + t ^ 2 / (2 * W)) (1 + y / W) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * W)) (2 * y / (2 * W)) y := by
        simpa using ((hasDerivAt_pow 2 y).div_const (2 * W))
      have h2 := (hasDerivAt_id y).add h1
      have hsimp : 1 + 2 * y / (2 * W) = 1 + y / W := by field_simp [ne_of_gt hW]
      rwa [hsimp] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => 1 + x / W)).intervalIntegrable (-W) 0)]
    field_simp [ne_of_gt hW]
    ring
  have hright : ∫ y in (0 : ℝ)..W, tent W y = W / 2 := by
    have hcongr : Set.EqOn (tent W) (fun y => 1 - y / W) (Set.uIcc 0 W) := by
      intro y hy
      rw [Set.uIcc_of_le (le_of_lt hW)] at hy
      unfold tent
      rw [abs_of_nonneg hy.1, max_eq_right]
      have : y / W ≤ 1 := (div_le_one hW).mpr hy.2
      linarith
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) W,
        HasDerivAt (fun t => t - t ^ 2 / (2 * W)) (1 - y / W) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * W)) (2 * y / (2 * W)) y := by
        simpa using ((hasDerivAt_pow 2 y).div_const (2 * W))
      have h2 := (hasDerivAt_id y).sub h1
      have hsimp : 1 - 2 * y / (2 * W) = 1 - y / W := by field_simp [ne_of_gt hW]
      rwa [hsimp] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => 1 - x / W)).intervalIntegrable 0 W)]
    field_simp [ne_of_gt hW]
    ring
  linarith

private lemma tentHat_ne_zero {W ξ : ℝ} (hW : 0 < W) (hξ : ξ ≠ 0) :
    tentHat W ξ = (((1 - Real.cos (2 * Real.pi * W * ξ)) / (2 * Real.pi ^ 2 * W * ξ ^ 2) : ℝ) : ℂ) := by
  unfold tentHat
  have hsupp : ∀ y ∉ Set.Icc (-W) W, (tent W y : ℂ) * eExp (ξ * y) = 0 := by
    intro y hy
    have hge : W ≤ |y| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [tent_eq_zero_of_abs_ge hW hge]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -W ≤ W)]
  have hcont_tot : Continuous (fun y : ℝ => (tent W y : ℂ) * eExp (ξ * y)) :=
    (Complex.continuous_ofReal.comp (tent_continuous W)).mul (eExp_continuous.comp (by fun_prop))
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := -W) (b := 0) (c := W)
      (hcont_tot.intervalIntegrable _ _) (hcont_tot.intervalIntegrable _ _)]
  let c : ℂ := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    intro h
    simp only [c, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false] at h
    rcases h with (h2 | hpi) | h0
    · norm_num at h2
    · exact Real.pi_ne_zero hpi
    · exact hξ h0
  have hW_cne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hW)
  have hexp_deriv : ∀ y : ℝ, HasDerivAt (fun t : ℝ => eExp (ξ * t)) (eExp (ξ * y) * c) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (((2 * Real.pi * (ξ * t) : ℝ) : ℂ) * Complex.I)) c y := by
      have heq : (fun t : ℝ => (((2 * Real.pi * (ξ * t) : ℝ) : ℂ) * Complex.I)) =
          fun t : ℝ => (t : ℂ) * c := by
        ext t; simp only [c]; push_cast; ring
      rw [heq]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const c
    exact (Complex.hasDerivAt_exp _).comp y h1
  have hleft :
      ∫ y in (-W)..0, (tent W y : ℂ) * eExp (ξ * y) =
      1 / c - (1 - eExp (-(ξ * W))) / ((W : ℂ) * c ^ 2) := by
    have hcongr : Set.EqOn (fun y => (tent W y : ℂ) * eExp (ξ * y))
        (fun y => ((1 + y / W : ℝ) : ℂ) * eExp (ξ * y)) (Set.uIcc (-W) 0) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      dsimp only
      congr 1
      unfold tent
      rw [abs_of_nonpos hy.2, max_eq_right]
      · congr 1; ring
      · have : -y / W ≤ 1 := (div_le_one hW).mpr (by linarith [hy.1])
        linarith
    rw [intervalIntegral.integral_congr hcongr]
    let Fl : ℝ → ℂ := fun t => (((1 + (t : ℂ) / (W : ℂ)) / c - 1 / ((W : ℂ) * c ^ 2)) * eExp (ξ * t))
    have hd : ∀ y ∈ Set.uIcc (-W) 0,
        HasDerivAt Fl (((1 + y / W : ℝ) : ℂ) * eExp (ξ * y)) y := by
      intro y _
      have ha : HasDerivAt (fun t : ℝ => (1 + (t : ℂ) / (W : ℂ)) / c - 1 / ((W : ℂ) * c ^ 2))
          ((1 / (W : ℂ)) / c) y := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) / (W : ℂ)) (1 / (W : ℂ)) y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).div_const (W : ℂ)
        have h2 := ((h1.const_add (1 : ℂ)).div_const c).sub_const (1 / ((W : ℂ) * c ^ 2))
        exact h2
      have hprod := ha.mul (hexp_deriv y)
      have hsimp :
          ((1 / (W : ℂ)) / c) * eExp (ξ * y) +
          ((1 + (y : ℂ) / (W : ℂ)) / c - 1 / ((W : ℂ) * c ^ 2)) * (eExp (ξ * y) * c) =
          ((1 + y / W : ℝ) : ℂ) * eExp (ξ * y) := by
        push_cast
        field_simp [hc_ne, hW_cne]
        ring
      rwa [hsimp] at hprod
    have hint : IntervalIntegrable (fun y : ℝ => ((1 + y / W : ℝ) : ℂ) * eExp (ξ * y)) volume (-W) 0 :=
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (eExp_continuous.comp (by fun_prop))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [Fl, Complex.ofReal_zero, Complex.ofReal_neg, mul_zero, zero_div, add_zero,
      eExp, zero_mul, Complex.exp_zero, mul_one]
    have hdiv : -(W : ℂ) / (W : ℂ) = -1 := by field_simp [hW_cne]
    rw [hdiv]
    have hneg : ξ * -W = -(ξ * W) := by ring
    rw [hneg]
    field_simp [hc_ne, hW_cne]
    ring
  have hright :
      ∫ y in (0 : ℝ)..W, (tent W y : ℂ) * eExp (ξ * y) =
      (eExp (ξ * W) - 1) / ((W : ℂ) * c ^ 2) - 1 / c := by
    have hcongr : Set.EqOn (fun y => (tent W y : ℂ) * eExp (ξ * y))
        (fun y => ((1 - y / W : ℝ) : ℂ) * eExp (ξ * y)) (Set.uIcc 0 W) := by
      intro y hy
      rw [Set.uIcc_of_le (le_of_lt hW)] at hy
      dsimp only
      congr 1
      unfold tent
      rw [abs_of_nonneg hy.1, max_eq_right]
      have : y / W ≤ 1 := (div_le_one hW).mpr hy.2
      linarith
    rw [intervalIntegral.integral_congr hcongr]
    let Fr : ℝ → ℂ := fun t => (((1 - (t : ℂ) / (W : ℂ)) / c + 1 / ((W : ℂ) * c ^ 2)) * eExp (ξ * t))
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) W,
        HasDerivAt Fr (((1 - y / W : ℝ) : ℂ) * eExp (ξ * y)) y := by
      intro y _
      have ha : HasDerivAt (fun t : ℝ => (1 - (t : ℂ) / (W : ℂ)) / c + 1 / ((W : ℂ) * c ^ 2))
          ((-(1 / (W : ℂ))) / c) y := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) / (W : ℂ)) (1 / (W : ℂ)) y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).div_const (W : ℂ)
        have h2 := ((h1.const_sub (1 : ℂ)).div_const c).add_const (1 / ((W : ℂ) * c ^ 2))
        exact h2
      have hprod := ha.mul (hexp_deriv y)
      have hsimp :
          ((-(1 / (W : ℂ))) / c) * eExp (ξ * y) +
          ((1 - (y : ℂ) / (W : ℂ)) / c + 1 / ((W : ℂ) * c ^ 2)) * (eExp (ξ * y) * c) =
          ((1 - y / W : ℝ) : ℂ) * eExp (ξ * y) := by
        push_cast
        field_simp [hc_ne, hW_cne]
        ring
      rwa [hsimp] at hprod
    have hint : IntervalIntegrable (fun y : ℝ => ((1 - y / W : ℝ) : ℂ) * eExp (ξ * y)) volume 0 W :=
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (eExp_continuous.comp (by fun_prop))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [Fr, Complex.ofReal_zero, mul_zero, zero_div, sub_zero,
      eExp, zero_mul, Complex.exp_zero, mul_one]
    have hdiv : (W : ℂ) / (W : ℂ) = 1 := div_self hW_cne
    rw [hdiv]
    field_simp [hc_ne, hW_cne]
    ring
  rw [hleft, hright]
  have hcos : eExp (ξ * W) + eExp (-(ξ * W)) = ((2 * Real.cos (2 * Real.pi * W * ξ) : ℝ) : ℂ) := by
    simp only [eExp]
    let θ : ℝ := 2 * Real.pi * W * ξ
    have ha : ((2 * Real.pi * (ξ * W) : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    have hb : ((2 * Real.pi * -(ξ * W) : ℝ) : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos]
    simp only [θ, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hcsq : c ^ 2 = -((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) := by
    simp only [c, mul_pow, Complex.I_sq]
    push_cast; ring
  have hcomb :
      (1 / c - (1 - eExp (-(ξ * W))) / ((W : ℂ) * c ^ 2)) +
      ((eExp (ξ * W) - 1) / ((W : ℂ) * c ^ 2) - 1 / c) =
      (eExp (ξ * W) + eExp (-(ξ * W)) - 2) / ((W : ℂ) * c ^ 2) := by
    field_simp [hc_ne, hW_cne]
    ring
  rw [hcomb, hcos, hcsq]
  have hden_ne : ((2 * Real.pi ^ 2 * W * ξ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  push_cast
  field_simp [hW_cne, hden_ne]
  ring

private lemma tentHat_real {W : ℝ} (hW : 0 < W) (ξ : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ tentHat W ξ = (t : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    exact ⟨W, le_of_lt hW, tentHat_zero hW⟩
  · refine ⟨(1 - Real.cos (2 * Real.pi * W * ξ)) / (2 * Real.pi ^ 2 * W * ξ ^ 2), ?_,
      tentHat_ne_zero hW hξ⟩
    exact div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * W * ξ)]) (by positivity)

private lemma tentHat_norm_le {W ξ : ℝ} (hW : 0 < W) (hξ : 1 / 2 ≤ |ξ|) :
    ‖tentHat W ξ‖ ≤ 1 / W := by
  have hξ_ne : ξ ≠ 0 := by
    intro h0; subst h0; norm_num at hξ
  rw [tentHat_ne_zero hW hξ_ne, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ (1 - Real.cos (2 * Real.pi * W * ξ)) / (2 * Real.pi ^ 2 * W * ξ ^ 2) :=
    div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * W * ξ)]) (by positivity)
  rw [abs_of_nonneg hnonneg]
  have hnum : 1 - Real.cos (2 * Real.pi * W * ξ) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * W * ξ)]
  have hξsq : 1 / 4 ≤ ξ ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden : 2 * W ≤ 2 * Real.pi ^ 2 * W * ξ ^ 2 := by
    have : 1 ≤ Real.pi ^ 2 * ξ ^ 2 := by nlinarith
    nlinarith
  calc (1 - Real.cos (2 * Real.pi * W * ξ)) / (2 * Real.pi ^ 2 * W * ξ ^ 2)
      ≤ 2 / (2 * Real.pi ^ 2 * W * ξ ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 2 / (2 * W) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 1 / W := by field_simp [ne_of_gt hW]

private lemma sin_ge_half_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 4) :
    u / 2 ≤ Real.sin u := by
  let h : ℝ → ℝ := fun t => Real.sin t - t / 2
  have hmono : MonotoneOn h (Set.Icc 0 (Real.pi / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 4))
    · exact (by unfold h; fun_prop : Continuous h).continuousOn
    · exact (by unfold h; fun_prop : Differentiable ℝ h).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt h (Real.cos t - 1 / 2) t := by
        have h1 : HasDerivAt (fun s : ℝ => Real.sin s - s / 2) (Real.cos t - 1 / 2) t :=
          (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).div_const 2)
        exact h1
      rw [hd.deriv]
      have hcos : Real.cos (Real.pi / 3) ≤ Real.cos t :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨le_of_lt ht.1, by linarith [ht.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (by linarith [ht.2, Real.pi_pos])
      rw [Real.cos_pi_div_three] at hcos
      linarith
  have hle := hmono ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨hu0, hu1⟩ hu0
  simp only [h, Real.sin_zero, zero_div, sub_self] at hle
  linarith

private lemma tentHat_re_ge {W ξ : ℝ} (hW : 0 < W) (hξ : |ξ| ≤ 1 / (4 * W)) :
    W / 4 ≤ (tentHat W ξ).re := by
  by_cases h0 : ξ = 0
  · subst h0
    rw [tentHat_zero hW, Complex.ofReal_re]
    linarith
  · rw [tentHat_ne_zero hW h0, Complex.ofReal_re]
    let u : ℝ := Real.pi * W * |ξ|
    have hu_pos : 0 < u := by
      have : 0 < |ξ| := abs_pos.mpr h0
      unfold u; positivity
    have hu_le : u ≤ Real.pi / 4 := by
      unfold u
      have := mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ Real.pi * W)
      have hrhs : Real.pi * W * (1 / (4 * W)) = Real.pi / 4 := by field_simp [ne_of_gt hW]
      linarith
    have hsin : u / 2 ≤ Real.sin u := sin_ge_half_mul (le_of_lt hu_pos) hu_le
    have h1mc : 1 - Real.cos (2 * Real.pi * W * ξ) = 2 * Real.sin u ^ 2 := by
      have habs : Real.cos (2 * Real.pi * W * ξ) = Real.cos (2 * u) := by
        unfold u
        rcases le_or_gt 0 ξ with h | h
        · rw [abs_of_nonneg h]; congr 1; ring
        · rw [abs_of_neg h, show 2 * (Real.pi * W * -ξ) = -(2 * Real.pi * W * ξ) by ring,
              Real.cos_neg]
      rw [habs, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq u]
    rw [h1mc]
    have hden_eq : 2 * Real.pi ^ 2 * W * ξ ^ 2 = 2 * u ^ 2 / W := by
      unfold u
      rw [mul_pow, mul_pow, sq_abs]
      field_simp [ne_of_gt hW]
    rw [hden_eq]
    have hsq : u ^ 2 / 4 ≤ Real.sin u ^ 2 := by nlinarith
    have h2u_pos : 0 < 2 * u ^ 2 / W := by positivity
    rw [le_div_iff₀ h2u_pos]
    have : W / 4 * (2 * u ^ 2 / W) = 2 * (u ^ 2 / 4) := by field_simp [ne_of_gt hW]
    linarith

private lemma tentHat_continuous {W : ℝ} (hW : 0 < W) : Continuous (tentHat W) := by
  have heq : tentHat W =
      (VectorFourier.fourierIntegral Real.fourierChar volume (LinearMap.mul ℝ ℝ)
        (fun y : ℝ => (tent W y : ℂ))) ∘ (fun ξ : ℝ => -ξ) := by
    ext ξ
    simp only [Function.comp_apply, tentHat, VectorFourier.fourierIntegral, LinearMap.mul_apply']
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro y
    dsimp only
    rw [fourierChar_smul_eq]
    have hmul : -(y * -ξ) = ξ * y := by ring
    rw [hmul, mul_comm]
  rw [heq]
  have htent_int : Integrable (fun y : ℝ => (tent W y : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (tent_continuous W)).integrable_of_hasCompactSupport
      ((tent_hasCompactSupport hW).comp_left Complex.ofReal_zero)
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) htent_int).comp continuous_neg

private lemma tentHat_norm_le_W {W : ℝ} (hW : 0 < W) (ξ : ℝ) : ‖tentHat W ξ‖ ≤ W := by
  unfold tentHat
  have h1 : ‖∫ y : ℝ, (tent W y : ℂ) * eExp (ξ * y)‖ ≤
      ∫ y : ℝ, ‖(tent W y : ℂ) * eExp (ξ * y)‖ :=
    norm_integral_le_integral_norm _
  have h2 : (fun y : ℝ => ‖(tent W y : ℂ) * eExp (ξ * y)‖) = tent W := by
    ext y
    rw [norm_mul, norm_eExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tent_nonneg W y)]
  rw [h2] at h1
  have h3 : ∫ y : ℝ, tent W y = W := by
    have h0 := congrArg Complex.re (tentHat_zero hW)
    unfold tentHat at h0
    have hfun : (fun y : ℝ => (tent W y : ℂ) * eExp (0 * y)) = fun y : ℝ => (tent W y : ℂ) := by
      ext y; simp [eExp]
    rw [hfun] at h0
    have hint : Integrable (fun y : ℝ => (tent W y : ℂ)) volume :=
      (Complex.continuous_ofReal.comp (tent_continuous W)).integrable_of_hasCompactSupport
        ((tent_hasCompactSupport hW).comp_left Complex.ofReal_zero)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint] at h0
    simpa using h0
  linarith

-- Section 7: Test functions g_m and L^4 lower/upper bounds

private noncomputable def Wnat (m : ℕ) : ℕ := 2 ^ (m ^ 2)

private lemma Wnat_mul_rRad (m : ℕ) : ((Wnat m : ℝ)) * rRad m = 1 / 4 := by
  unfold Wnat rRad
  push_cast
  rw [pow_add]
  have hne : (2 : ℝ) ^ (m ^ 2) ≠ 0 := by positivity
  field_simp [hne]
  norm_num

private noncomputable def g1 (m : ℕ) (y : ℝ) : ℂ :=
  (tent (Wnat m : ℝ) y : ℂ) * (rsSgn m : ℂ) * eExp (-(L m : ℝ) * y) * rsPolyP m y

private lemma g1_continuous (m : ℕ) : Continuous (g1 m) := by
  unfold g1 rsPolyP
  have h1 : Continuous (fun y : ℝ => (tent (Wnat m : ℝ) y : ℂ)) :=
    Complex.continuous_ofReal.comp (tent_continuous _)
  have h2 : Continuous (fun y : ℝ => eExp (-(L m : ℝ) * y)) :=
    eExp_continuous.comp (by fun_prop)
  have h3 : Continuous (fun y : ℝ => ∑ j ∈ Finset.range (2 ^ m),
      (rsP m j : ℂ) * eExp (-(j : ℝ) * y)) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (eExp_continuous.comp (by fun_prop)))
  exact ((h1.mul continuous_const).mul h2).mul h3

private lemma g1_hasCompactSupport (m : ℕ) : HasCompactSupport (g1 m) := by
  have hW : (0 : ℝ) < (Wnat m : ℝ) := by unfold Wnat; positivity
  unfold g1
  exact ((((tent_hasCompactSupport hW).comp_left Complex.ofReal_zero).mul_right).mul_right).mul_right

private lemma eLpNorm_g1_pow4_le (m : ℕ) :
    (∫⁻ y : ℝ, ‖g1 m y‖ₑ ^ (4 : ℝ) ∂volume) ≤
      ENNReal.ofReal (2 * (Wnat m : ℝ) * (2 : ℝ) ^ (2 * m + 2)) := by
  have hW : (0 : ℝ) < (Wnat m : ℝ) := by unfold Wnat; positivity
  have hsupp : ∀ y ∉ Set.Icc (-(Wnat m : ℝ)) (Wnat m : ℝ), ‖g1 m y‖ₑ ^ (4 : ℝ) = 0 := by
    intro y hy
    have hge : (Wnat m : ℝ) ≤ |y| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [g1, tent_eq_zero_of_abs_ge hW hge]
  rw [← setLIntegral_eq_of_support_subset (s := Set.Icc (-(Wnat m : ℝ)) (Wnat m : ℝ)) (by
        intro y hy
        by_contra hnot
        exact hy (hsupp y hnot))]
  calc (∫⁻ y in Set.Icc (-(Wnat m : ℝ)) (Wnat m : ℝ), ‖g1 m y‖ₑ ^ (4 : ℝ) ∂volume)
      ≤ ∫⁻ _y in Set.Icc (-(Wnat m : ℝ)) (Wnat m : ℝ),
          ENNReal.ofReal ((2 : ℝ) ^ (2 * m + 2)) ∂volume := by
        refine lintegral_mono (fun y => ?_)
        rw [← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g1 m y)) (by norm_num : (0 : ℝ) ≤ 4)]
        apply ENNReal.ofReal_le_ofReal
        have hnorm : ‖g1 m y‖ ≤ ‖rsPolyP m y‖ := by
          have hsgn : |rsSgn m| = 1 := by rcases rsSgn_pm m with h | h <;> simp [h]
          simp only [g1, norm_mul, norm_eExp, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _), hsgn]
          exact mul_le_of_le_one_left (norm_nonneg _) (tent_le_one hW y)
        have h4 : ‖g1 m y‖ ^ (4 : ℝ) = ‖g1 m y‖ ^ (4 : ℕ) := Real.rpow_natCast _ 4
        rw [h4]
        calc ‖g1 m y‖ ^ 4 ≤ ‖rsPolyP m y‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
          _ ≤ (2 : ℝ) ^ (2 * m + 2) := rsPolyP_pow4_le m y
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * m + 2)) * volume (Set.Icc (-(Wnat m : ℝ)) (Wnat m : ℝ)) :=
        setLIntegral_const _ _
    _ = ENNReal.ofReal (2 * (Wnat m : ℝ) * (2 : ℝ) ^ (2 * m + 2)) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private noncomputable def H1 (m : ℕ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, g1 m y * K1 (x - y)

private lemma convolve_preimage_eq (m : ℕ) (x : Space 1) :
    convolve (kernel (e1 ⁻¹' A1)) (g1 m ∘ e1) x = H1 m (e1 x) := by
  unfold convolve H1
  have hfun : (fun y : Space 1 => (g1 m ∘ e1) y * kernel (e1 ⁻¹' A1) (x - y)) =
      (fun u : ℝ => g1 m u * K1 (e1 x - u)) ∘ e1 := by
    ext y
    simp only [Function.comp_apply, kernel_preimage_eq, map_sub]
  rw [hfun]
  exact e1_mp.integral_comp e1.toHomeomorph.measurableEmbedding (fun u : ℝ => g1 m u * K1 (e1 x - u))

private lemma g1_fourier_eval (m : ℕ) (v : ℝ) :
    (∫ y : ℝ, g1 m y * eExp (v * y)) =
      ∑ j ∈ Finset.range (2 ^ m),
        ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat (Wnat m : ℝ) (v - ((L m + j : ℕ) : ℝ)) := by
  have hW : (0 : ℝ) < (Wnat m : ℝ) := by unfold Wnat; positivity
  have hterm_int : ∀ j ∈ Finset.range (2 ^ m),
      Integrable (fun y : ℝ =>
        ((rsSgn m * rsP m j : ℝ) : ℂ) * ((tent (Wnat m : ℝ) y : ℂ) *
          eExp ((v - ((L m + j : ℕ) : ℝ)) * y))) volume := by
    intro j _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact continuous_const.mul ((Complex.continuous_ofReal.comp (tent_continuous _)).mul
        (eExp_continuous.comp (by fun_prop)))
    · exact (((tent_hasCompactSupport hW).comp_left Complex.ofReal_zero).mul_right).mul_left
  have hfun : (fun y : ℝ => g1 m y * eExp (v * y)) =
      fun y : ℝ => ∑ j ∈ Finset.range (2 ^ m),
        ((rsSgn m * rsP m j : ℝ) : ℂ) * ((tent (Wnat m : ℝ) y : ℂ) *
          eExp ((v - ((L m + j : ℕ) : ℝ)) * y)) := by
    ext y
    simp only [g1, rsPolyP, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hexp : eExp (-(L m : ℝ) * y) * eExp (-(j : ℝ) * y) * eExp (v * y) =
        eExp ((v - ((L m + j : ℕ) : ℝ)) * y) := by
      rw [← eExp_add, ← eExp_add]
      congr 1; push_cast; ring
    rw [Complex.ofReal_mul]
    calc (tent (Wnat m : ℝ) y : ℂ) * (rsSgn m : ℂ) * eExp (-(L m : ℝ) * y) *
          ((rsP m j : ℂ) * eExp (-(j : ℝ) * y)) * eExp (v * y)
        = (rsSgn m : ℂ) * (rsP m j : ℂ) * ((tent (Wnat m : ℝ) y : ℂ) *
            (eExp (-(L m : ℝ) * y) * eExp (-(j : ℝ) * y) * eExp (v * y))) := by ring
      _ = (rsSgn m : ℂ) * (rsP m j : ℂ) * ((tent (Wnat m : ℝ) y : ℂ) *
            eExp ((v - ((L m + j : ℕ) : ℝ)) * y)) := by rw [hexp]
  rw [hfun, integral_finsetSum _ hterm_int]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [integral_const_mul]
  rfl

private lemma H1_fubini (m : ℕ) (x : ℝ) :
    H1 m x = ∫ v in A1, eExp (-(v * x)) *
      (∑ j ∈ Finset.range (2 ^ m),
        ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat (Wnat m : ℝ) (v - ((L m + j : ℕ) : ℝ))) := by
  unfold H1 K1
  have hg_int : Integrable (g1 m) volume :=
    (g1_continuous m).integrable_of_hasCompactSupport (g1_hasCompactSupport m)
  have hA_int : Integrable (A1.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const volume_A1_lt_top.ne).integrable_indicator measurableSet_A1
  let F : ℝ → ℝ → ℂ := fun y v => g1 m y * A1.indicator (fun t => eExp (-(t * (x - y)))) v
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => g1 m p.1) (volume.prod volume) :=
        ((g1_continuous m).comp continuous_fst).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          A1.indicator (fun t => eExp (-(t * (x - p.1)))) p.2) (volume.prod volume) := by
        have heq : (fun p : ℝ × ℝ => A1.indicator (fun t => eExp (-(t * (x - p.1)))) p.2) =
            (Set.univ ×ˢ A1).indicator (fun p : ℝ × ℝ => eExp (-(p.2 * (x - p.1)))) := by
          ext ⟨y, v⟩
          by_cases hv : v ∈ A1 <;> simp [hv]
        rw [heq]
        exact (eExp_continuous.comp (by fun_prop)).aestronglyMeasurable.indicator
          (MeasurableSet.univ.prod measurableSet_A1)
      exact h1.mul h2
    refine Integrable.mono' (hg_int.norm.mul_prod hA_int) hmeas (Filter.Eventually.of_forall ?_)
    intro ⟨y, v⟩
    simp only [Function.uncurry, F, norm_mul]
    by_cases hv : v ∈ A1
    · simp [hv, norm_eExp]
    · simp [hv]
  have h1 : (∫ y : ℝ, g1 m y * ∫ v in A1, eExp (-(v * (x - y)))) =
      ∫ y : ℝ, ∫ v : ℝ, F y v := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro y
    dsimp only
    rw [← integral_indicator measurableSet_A1, ← integral_const_mul]
  rw [h1, integral_integral_swap hF_int]
  have h2 : (∫ v : ℝ, ∫ y : ℝ, F y v) =
      ∫ v in A1, eExp (-(v * x)) * (∫ y : ℝ, g1 m y * eExp (v * y)) := by
    rw [← integral_indicator measurableSet_A1]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro v
    dsimp only
    by_cases hv : v ∈ A1
    · simp only [F, hv, Set.indicator_of_mem]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro y
      dsimp only
      have hexp : eExp (-(v * (x - y))) = eExp (-(v * x)) * eExp (v * y) := by
        rw [← eExp_add]; congr 1; ring
      rw [hexp]; ring
    · simp [F, hv]
  rw [h2]
  refine setIntegral_congr_fun measurableSet_A1 ?_
  intro v _
  dsimp only
  rw [g1_fourier_eval m v]

private lemma H1_lower_on_good_x {m : ℕ} (hm : 4 ≤ m) {k : ℕ} (hk : k < 2 ^ (m ^ 2 - 4))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / (16 * (2 : ℝ) ^ m)) :
    (2 : ℝ) ^ m / 64 ≤ ‖H1 m ((k : ℝ) + t)‖ := by
  let x : ℝ := (k : ℝ) + t
  let W : ℝ := (Wnat m : ℝ)
  have hW_pos : 0 < W := by unfold W Wnat; positivity
  have hm1 : 1 ≤ m := by omega
  have hW_ge : (16 : ℝ) ≤ W := by
    unfold W Wnat
    have h1 : 4 ≤ m ^ 2 := by nlinarith
    have h2 : 2 ^ 4 ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by norm_num) h1
    have h2r : ((2 ^ 4 : ℕ) : ℝ) ≤ ((2 ^ (m ^ 2) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2r ⊢
    linarith
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le : x ≤ W / 8 := by
    have hk_le : (k : ℝ) < (2 : ℝ) ^ (m ^ 2 - 4) := by exact_mod_cast hk
    have hW16 : (2 : ℝ) ^ (m ^ 2 - 4) = W / 16 := by
      unfold W Wnat
      push_cast
      have hsub : m ^ 2 = (m ^ 2 - 4) + 4 := by
        have : 4 ≤ m ^ 2 := by nlinarith
        omega
      conv_rhs => rw [hsub, pow_add]
      norm_num
    have ht_le : t ≤ 1 := by
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have : 1 / (16 * (2 : ℝ) ^ m) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    linarith
  let Ftot : ℝ → ℂ := fun v => eExp (-(v * x)) *
    (∑ j ∈ Finset.range (2 ^ m),
      ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat W (v - ((L m + j : ℕ) : ℝ)))
  have hFtot_cont : Continuous Ftot := by
    unfold Ftot
    refine (eExp_continuous.comp (by fun_prop)).mul (continuous_finsetSum _ (fun j _ => ?_))
    exact continuous_const.mul ((tentHat_continuous hW_pos).comp (by fun_prop))
  have hFtot_bdd : ∀ v : ℝ, ‖Ftot v‖ ≤ (2 : ℝ) ^ m * W := by
    intro v
    simp only [Ftot, norm_mul, norm_eExp, one_mul]
    calc ‖∑ j ∈ Finset.range (2 ^ m),
            ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat W (v - ((L m + j : ℕ) : ℝ))‖
        ≤ ∑ j ∈ Finset.range (2 ^ m),
            ‖((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat W (v - ((L m + j : ℕ) : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (2 ^ m), W := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              (by rcases rsSgn_pm m with h | h <;> simp [h] : |rsSgn m| = 1),
              abs_rsP_le_one m j (Finset.mem_range.mp hj), one_mul, one_mul]
          exact tentHat_norm_le_W hW_pos _
      _ = (2 : ℝ) ^ m * W := by simp
  have hFtot_intA : IntegrableOn Ftot A1 volume :=
    Integrable.mono' (integrableOn_const volume_A1_lt_top.ne)
      hFtot_cont.aestronglyMeasurable (Filter.Eventually.of_forall hFtot_bdd)
  -- Split A1 into blockSet m and A1 \ blockSet m
  have hsub_block : blockSet m ⊆ A1 := by
    intro v hv
    simp only [A1, Set.mem_iUnion]
    exact ⟨m - 1, by rwa [show m - 1 + 1 = m by omega]⟩
  have hA_split : A1 = blockSet m ∪ (A1 \ blockSet m) :=
    (Set.union_sdiff_cancel hsub_block).symm
  have hH_split : H1 m x = (∫ v in blockSet m, Ftot v) + (∫ v in A1 \ blockSet m, Ftot v) := by
    rw [H1_fubini m x]
    change ∫ v in A1, Ftot v = _
    conv_lhs => rw [hA_split]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (measurableSet_A1.diff (measurableSet_blockSet m))
      (hFtot_intA.mono_set hsub_block) (hFtot_intA.mono_set Set.sdiff_subset)
  -- Bound the integral over A1 \ blockSet m
  have herr_out : ‖∫ v in A1 \ blockSet m, Ftot v‖ ≤ (2 : ℝ) ^ m / W := by
    have hpt : ∀ v ∈ A1 \ blockSet m, ‖Ftot v‖ ≤ (2 : ℝ) ^ m / W := by
      intro v hv
      rcases hv with ⟨hvA, hvnot⟩
      simp only [A1, Set.mem_iUnion, blockSet] at hvA
      rcases hvA with ⟨m', j', hj', hvI⟩
      have hm'_ne : m' + 1 ≠ m := by
        intro heq
        apply hvnot
        rw [← heq]
        exact Set.mem_biUnion hj' hvI
      simp only [Ftot, norm_mul, norm_eExp, one_mul]
      calc ‖∑ j ∈ Finset.range (2 ^ m),
              ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat W (v - ((L m + j : ℕ) : ℝ))‖
          ≤ ∑ j ∈ Finset.range (2 ^ m),
              ‖((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat W (v - ((L m + j : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (2 ^ m), (1 / W) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                (by rcases rsSgn_pm m with h | h <;> simp [h] : |rsSgn m| = 1),
                abs_rsP_le_one m j (Finset.mem_range.mp hj), one_mul, one_mul]
            refine tentHat_norm_le hW_pos ?_
            exact dist_from_other_center (by omega) hm1 (Eset_mem_lt hj')
              (Finset.mem_range.mp hj) (fun h => hm'_ne (Prod.mk.inj h).1) hvI
        _ = (2 : ℝ) ^ m / W := by simp [div_eq_mul_inv]
    have hvol_le : (volume (A1 \ blockSet m)).toReal ≤ 1 := by
      have h1 : volume (A1 \ blockSet m) ≤ 1 :=
        le_trans (measure_mono Set.sdiff_subset) volume_A1_le_one
      have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
      simpa using h2
    have hbd := norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) volume_A1_lt_top) hpt
    rw [Measure.real] at hbd
    calc ‖∫ v in A1 \ blockSet m, Ftot v‖
        ≤ ((2 : ℝ) ^ m / W) * (volume (A1 \ blockSet m)).toReal := hbd
      _ ≤ ((2 : ℝ) ^ m / W) * 1 := mul_le_mul_of_nonneg_left hvol_le (by positivity)
      _ = (2 : ℝ) ^ m / W := mul_one _
  -- Decompose integral over blockSet m into diagonal main term + off-diagonal error
  let Fmain : ℕ → ℝ → ℂ := fun j v =>
    eExp (-(v * x)) * (((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat W (v - ((L m + j : ℕ) : ℝ)))
  let Foff : ℕ → ℝ → ℂ := fun j' v =>
    eExp (-(v * x)) * (∑ j ∈ (Finset.range (2 ^ m)).erase j',
      ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat W (v - ((L m + j : ℕ) : ℝ)))
  have hblock_eq :
      (∫ v in blockSet m, Ftot v) =
      (∑ j' ∈ Eset m, ∫ v in Ival m j', Fmain j' v) +
      (∑ j' ∈ Eset m, ∫ v in Ival m j', Foff j' v) := by
    unfold blockSet
    rw [MeasureTheory.integral_biUnion_finset (Eset m)
        (fun j _ => measurableSet_Ival m j)
        (pairwiseDisjoint_Ival_in_block m hm1)
        (fun j _ => hFtot_intA.mono_set (le_trans (Set.subset_biUnion_of_mem (by assumption)) hsub_block)),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j' hj'
    have hj'_mem : j' ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr (Eset_mem_lt hj')
    have hsplit_v : ∀ v : ℝ, Ftot v = Fmain j' v + Foff j' v := by
      intro v
      simp only [Ftot, Fmain, Foff, ← mul_add]
      congr 1
      exact (Finset.add_sum_erase _ _ hj'_mem).symm
    have hmain_int : IntegrableOn (Fmain j') (Ival m j') volume := by
      have hcont : Continuous (Fmain j') := by
        unfold Fmain
        exact (eExp_continuous.comp (by fun_prop)).mul
          (continuous_const.mul ((tentHat_continuous hW_pos).comp (by fun_prop)))
      exact hcont.integrableOn_Icc
    have hoff_int : IntegrableOn (Foff j') (Ival m j') volume := by
      have heq : Foff j' = fun v => Ftot v - Fmain j' v := by
        ext v; rw [hsplit_v v]; ring
      rw [heq]
      exact (hFtot_intA.mono_set (le_trans (Set.subset_biUnion_of_mem hj') hsub_block)).sub hmain_int
    rw [← integral_add hmain_int hoff_int]
    refine setIntegral_congr_fun (measurableSet_Ival m j') (fun v _ => hsplit_v v)
  -- Bound the off-diagonal sum inside blockSet m
  have herr_in : ‖∑ j' ∈ Eset m, ∫ v in Ival m j', Foff j' v‖ ≤ (2 : ℝ) ^ m / W := by
    have hstep : ∀ j' ∈ Eset m,
        ‖∫ v in Ival m j', Foff j' v‖ ≤ ((2 : ℝ) ^ m / W) * (2 * rRad m) := by
      intro j' hj'
      have hpt : ∀ v ∈ Ival m j', ‖Foff j' v‖ ≤ (2 : ℝ) ^ m / W := by
        intro v hv
        simp only [Foff, norm_mul, norm_eExp, one_mul]
        calc ‖∑ j ∈ (Finset.range (2 ^ m)).erase j',
                ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat W (v - ((L m + j : ℕ) : ℝ))‖
            ≤ ∑ j ∈ (Finset.range (2 ^ m)).erase j',
                ‖((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat W (v - ((L m + j : ℕ) : ℝ))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _j ∈ (Finset.range (2 ^ m)).erase j', (1 / W) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hjne : j ≠ j' := (Finset.mem_erase.mp hj).1
              have hjlt : j < 2 ^ m := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                  (by rcases rsSgn_pm m with h | h <;> simp [h] : |rsSgn m| = 1),
                  abs_rsP_le_one m j hjlt, one_mul, one_mul]
              refine tentHat_norm_le hW_pos ?_
              exact dist_from_other_center hm1 hm1 (Eset_mem_lt hj') hjlt
                (fun h => hjne (Prod.mk.inj h).2.symm) hv
          _ ≤ (2 : ℝ) ^ m / W := by
              rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
              have hcle : ((Finset.range (2 ^ m)).erase j').card ≤ 2 ^ m := by
                calc ((Finset.range (2 ^ m)).erase j').card ≤ (Finset.range (2 ^ m)).card :=
                      Finset.card_le_card (Finset.erase_subset _ _)
                  _ = 2 ^ m := Finset.card_range _
              have hcr : (((Finset.range (2 ^ m)).erase j').card : ℝ) ≤ (2 : ℝ) ^ m := by
                exact_mod_cast hcle
              calc (((Finset.range (2 ^ m)).erase j').card : ℝ) * (1 * W⁻¹)
                  ≤ (2 : ℝ) ^ m * (1 * W⁻¹) := mul_le_mul_of_nonneg_right hcr (by positivity)
                _ = (2 : ℝ) ^ m / W := by ring
      have hbd := norm_setIntegral_le_of_norm_le_const
        (by rw [volume_Ival]; exact ENNReal.ofReal_lt_top) hpt
      rw [Measure.real, volume_Ival, ENNReal.toReal_ofReal (by positivity [rRad_pos m])] at hbd
      linarith
    have hvol_block : ((Eset m).card : ℝ) * (2 * rRad m) ≤ 1 := by
      have h1 : volume (blockSet m) ≤ 1 :=
        le_trans (measure_mono hsub_block) volume_A1_le_one
      have h2 : volume (blockSet m) = ∑ j ∈ Eset m, volume (Ival m j) :=
        measure_biUnion_finset (pairwiseDisjoint_Ival_in_block m hm1)
          (fun j _ => measurableSet_Ival m j)
      rw [h2] at h1
      simp only [volume_Ival, Finset.sum_const, nsmul_eq_mul] at h1
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1
    calc ‖∑ j' ∈ Eset m, ∫ v in Ival m j', Foff j' v‖
        ≤ ∑ j' ∈ Eset m, ‖∫ v in Ival m j', Foff j' v‖ := norm_sum_le _ _
      _ ≤ ∑ _j' ∈ Eset m, (((2 : ℝ) ^ m / W) * (2 * rRad m)) := Finset.sum_le_sum hstep
      _ = ((2 : ℝ) ^ m / W) * (((Eset m).card : ℝ) * (2 * rRad m)) := by simp; ring
      _ ≤ ((2 : ℝ) ^ m / W) * 1 := mul_le_mul_of_nonneg_left hvol_block (by positivity)
      _ = (2 : ℝ) ^ m / W := mul_one _
  -- Lower bound the real part of eExp (L m * x) * main sum
  have hmain_re :
      (2 : ℝ) ^ m / 32 ≤
        (eExp ((L m : ℝ) * x) * ∑ j' ∈ Eset m, ∫ v in Ival m j', Fmain j' v).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    have hterm_re : ∀ j' ∈ Eset m,
        (1 / 16 : ℝ) ≤ (eExp ((L m : ℝ) * x) * ∫ v in Ival m j', Fmain j' v).re := by
      intro j' hj'
      rw [← integral_const_mul]
      have hcont_f : Continuous (fun v : ℝ => eExp ((L m : ℝ) * x) * Fmain j' v) := by
        unfold Fmain
        exact continuous_const.mul ((eExp_continuous.comp (by fun_prop)).mul
          (continuous_const.mul ((tentHat_continuous hW_pos).comp (by fun_prop))))
      have hint_f : IntegrableOn (fun v : ℝ => eExp ((L m : ℝ) * x) * Fmain j' v)
          (Ival m j') volume := hcont_f.integrableOn_Icc
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_f]
      have hpt_re : ∀ v ∈ Ival m j',
          W / 8 ≤ (eExp ((L m : ℝ) * x) * Fmain j' v).re := by
        intro v hv
        let u : ℝ := v - ((L m + j' : ℕ) : ℝ)
        have hu_abs : |u| ≤ rRad m := by
          rw [abs_le]
          constructor <;> linarith [hv.1, hv.2]
        have hu_W : |u| ≤ 1 / (4 * W) := by
          have hWr := Wnat_mul_rRad m
          have hr_eq : rRad m = 1 / (4 * W) := by
            have : W * rRad m = 1 / 4 := hWr
            field_simp [ne_of_gt hW_pos] at this ⊢
            linarith
          linarith
        have hthat_ge : W / 4 ≤ (tentHat W u).re := tentHat_re_ge hW_pos hu_W
        obtain ⟨th, hth_nn, hth_eq⟩ := tentHat_real hW_pos u
        have hth_ge : W / 4 ≤ th := by rwa [hth_eq, Complex.ofReal_re] at hthat_ge
        have hexp_simp : eExp ((L m : ℝ) * x) * eExp (-(v * x)) =
            eExp (-((j' : ℝ) * t + u * x)) := by
          rw [← eExp_add]
          have hdecomp :
              (L m : ℝ) * x + -(v * x) =
              -((j' : ℝ) * t + u * x) + ((-((j' * k : ℕ) : ℤ) : ℤ) : ℝ) := by
            simp only [u, x]
            push_cast
            ring
          rw [hdecomp, eExp_add, eExp_int, mul_one]
        have hprod_eq : eExp ((L m : ℝ) * x) * Fmain j' v =
            eExp (-((j' : ℝ) * t + u * x)) * (th : ℂ) := by
          simp only [Fmain, Eset_mul_eq_one hj', Complex.ofReal_one, one_mul]
          rw [← mul_assoc, hexp_simp]
          exact congrArg (eExp _ * ·) hth_eq
        rw [hprod_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            re_eExp]
        have harg_abs : |2 * Real.pi * -((j' : ℝ) * t + u * x)| ≤ Real.pi / 3 := by
          have hjt : |(j' : ℝ) * t| ≤ 1 / 16 := by
            rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0)]
            have hj'r : (j' : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast le_of_lt (Eset_mem_lt hj')
            calc (j' : ℝ) * t ≤ (2 : ℝ) ^ m * (1 / (16 * (2 : ℝ) ^ m)) :=
                  mul_le_mul hj'r (le_of_lt ht1) ht0 (by positivity)
              _ = 1 / 16 := by
                  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
                  field_simp [hne]
          have hux : |u * x| ≤ 1 / 32 := by
            rw [abs_mul, abs_of_nonneg hx_nonneg]
            calc |u| * x ≤ (1 / (4 * W)) * (W / 8) :=
                  mul_le_mul hu_W hx_le hx_nonneg (by positivity)
              _ = 1 / 32 := by field_simp [ne_of_gt hW_pos]; norm_num
          have hsum_abs : |-((j' : ℝ) * t + u * x)| ≤ 1 / 6 := by
            rw [abs_neg]
            have := abs_add_le ((j' : ℝ) * t) (u * x)
            linarith
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          nlinarith [Real.pi_pos]
        have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * -((j' : ℝ) * t + u * x)) := by
          have h1 : Real.cos (Real.pi / 3) ≤
              Real.cos |2 * Real.pi * -((j' : ℝ) * t + u * x)| :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, by linarith [harg_abs, Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              harg_abs
          rw [Real.cos_abs, Real.cos_pi_div_three] at h1
          exact h1
        nlinarith
      have hconst_int : IntegrableOn (fun _ : ℝ => W / 8) (Ival m j') volume :=
        integrableOn_const (by rw [volume_Ival]; exact ENNReal.ofReal_lt_top.ne)
      have hmono := setIntegral_mono_on hconst_int (Complex.reCLM.integrable_comp hint_f)
        (measurableSet_Ival m j') hpt_re
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_Ival,
          ENNReal.toReal_ofReal (by positivity [rRad_pos m])] at hmono
      have hWr := Wnat_mul_rRad m
      have hval : 2 * rRad m * (W / 8) = 1 / 16 := by
        have : W * rRad m = 1 / 4 := hWr
        linarith
      linarith
    have hsum_ge : ((Eset m).card : ℝ) * (1 / 16) ≤
        ∑ j' ∈ Eset m, (eExp ((L m : ℝ) * x) * ∫ v in Ival m j', Fmain j' v).re := by
      calc ((Eset m).card : ℝ) * (1 / 16)
          = ∑ _j' ∈ Eset m, (1 / 16 : ℝ) := by simp
        _ ≤ ∑ j' ∈ Eset m, (eExp ((L m : ℝ) * x) * ∫ v in Ival m j', Fmain j' v).re :=
            Finset.sum_le_sum hterm_re
    have hcard_r : (2 : ℝ) ^ m ≤ 2 * ((Eset m).card : ℝ) := by exact_mod_cast Eset_card_ge m
    linarith
  -- Combine main term and errors
  have herr_small : 2 * ((2 : ℝ) ^ m / W) ≤ (2 : ℝ) ^ m / 64 := by
    have hW_ge128 : (128 : ℝ) ≤ W := by
      unfold W Wnat
      have h1 : 7 ≤ m ^ 2 := by nlinarith
      have h2 : 2 ^ 7 ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by norm_num) h1
      have h2r : ((2 ^ 7 : ℕ) : ℝ) ≤ ((2 ^ (m ^ 2) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h2r ⊢
      linarith
    have hinv : 1 / W ≤ 1 / 128 := one_div_le_one_div_of_le (by norm_num) hW_ge128
    have h2mp : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    have : (2 : ℝ) ^ m * (1 / W) ≤ (2 : ℝ) ^ m * (1 / 128) :=
      mul_le_mul_of_nonneg_left hinv h2mp
    have hrew : (2 : ℝ) ^ m / W = (2 : ℝ) ^ m * (1 / W) := by ring
    linarith
  have hnorm_eq : ‖H1 m x‖ = ‖eExp ((L m : ℝ) * x) * H1 m x‖ := by
    rw [norm_mul, norm_eExp, one_mul]
  rw [hnorm_eq]
  have hre_le : (eExp ((L m : ℝ) * x) * H1 m x).re ≤ ‖eExp ((L m : ℝ) * x) * H1 m x‖ :=
    Complex.re_le_norm _
  have hre_decomp :
      (eExp ((L m : ℝ) * x) * H1 m x).re =
      (eExp ((L m : ℝ) * x) * ∑ j' ∈ Eset m, ∫ v in Ival m j', Fmain j' v).re +
      (eExp ((L m : ℝ) * x) * ∑ j' ∈ Eset m, ∫ v in Ival m j', Foff j' v).re +
      (eExp ((L m : ℝ) * x) * ∫ v in A1 \ blockSet m, Ftot v).re := by
    rw [hH_split, hblock_eq, mul_add, mul_add, Complex.add_re, Complex.add_re]
  have he1_re : -((2 : ℝ) ^ m / W) ≤
      (eExp ((L m : ℝ) * x) * ∑ j' ∈ Eset m, ∫ v in Ival m j', Foff j' v).re := by
    have h1 := Complex.abs_re_le_norm
      (eExp ((L m : ℝ) * x) * ∑ j' ∈ Eset m, ∫ v in Ival m j', Foff j' v)
    rw [norm_mul, norm_eExp, one_mul] at h1
    have h2 := neg_abs_le (eExp ((L m : ℝ) * x) * ∑ j' ∈ Eset m, ∫ v in Ival m j', Foff j' v).re
    linarith
  have he2_re : -((2 : ℝ) ^ m / W) ≤
      (eExp ((L m : ℝ) * x) * ∫ v in A1 \ blockSet m, Ftot v).re := by
    have h1 := Complex.abs_re_le_norm
      (eExp ((L m : ℝ) * x) * ∫ v in A1 \ blockSet m, Ftot v)
    rw [norm_mul, norm_eExp, one_mul] at h1
    have h2 := neg_abs_le (eExp ((L m : ℝ) * x) * ∫ v in A1 \ blockSet m, Ftot v).re
    linarith
  linarith

private lemma eLpNorm_H1_pow4_ge {m : ℕ} (hm : 4 ≤ m) :
    ENNReal.ofReal ((Wnat m : ℝ) * (2 : ℝ) ^ (3 * m) / ((64 : ℝ) ^ 4 * 256)) ≤
      ∫⁻ x : ℝ, ‖H1 m x‖ₑ ^ (4 : ℝ) ∂volume := by
  let Kcount : ℕ := 2 ^ (m ^ 2 - 4)
  let δ : ℝ := 1 / (16 * (2 : ℝ) ^ m)
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_lt1 : δ < 1 := by
    unfold δ
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    exact (div_lt_one (by positivity)).mpr (by linarith)
  let J : ℕ → Set ℝ := fun k => Set.Ico (k : ℝ) ((k : ℝ) + δ)
  let U : Set ℝ := ⋃ k ∈ Finset.range Kcount, J k
  have hdisj : (Finset.range Kcount : Set ℕ).PairwiseDisjoint J := by
    intro k1 _ k2 _ hne
    change Disjoint (J k1) (J k2)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with h | h
    · have hle : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast h
      linarith [hx1.2, hx2.1]
    · have hle : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast h
      linarith [hx2.2, hx1.1]
  have hvolU : volume U = ENNReal.ofReal ((Kcount : ℝ) * δ) := by
    unfold U
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
    simp only [J, Real.volume_Ico, add_sub_cancel_left, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hKδ : (Kcount : ℝ) * δ = (Wnat m : ℝ) / (256 * (2 : ℝ) ^ m) := by
    unfold Kcount δ Wnat
    push_cast
    have hsub : m ^ 2 = (m ^ 2 - 4) + 4 := by
      have : 4 ≤ m ^ 2 := by nlinarith
      omega
    conv_rhs => rw [hsub, pow_add]
    have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hne]
    norm_num
  have hpt : ∀ x ∈ U, ENNReal.ofReal (((2 : ℝ) ^ m / 64) ^ 4) ≤ ‖H1 m x‖ₑ ^ (4 : ℝ) := by
    intro x hx
    simp only [U, Set.mem_iUnion] at hx
    rcases hx with ⟨k, hk, hxJ⟩
    have hk_lt : k < Kcount := Finset.mem_range.mp hk
    let t : ℝ := x - (k : ℝ)
    have ht0 : 0 ≤ t := by linarith [hxJ.1]
    have ht1 : t < δ := by linarith [hxJ.2]
    have hx_eq : x = (k : ℝ) + t := by simp only [t]; ring
    have hlow := H1_lower_on_good_x hm hk_lt ht0 ht1
    rw [← hx_eq] at hlow
    rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (H1 m x)) (by norm_num : (0 : ℝ) ≤ 4),
        show ‖H1 m x‖ ^ (4 : ℝ) = ‖H1 m x‖ ^ (4 : ℕ) from Real.rpow_natCast _ 4]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hlow 4)
  have hmeasU : MeasurableSet U := Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ico)
  calc ENNReal.ofReal ((Wnat m : ℝ) * (2 : ℝ) ^ (3 * m) / ((64 : ℝ) ^ 4 * 256))
      = ENNReal.ofReal (((2 : ℝ) ^ m / 64) ^ 4) * ENNReal.ofReal ((Kcount : ℝ) * δ) := by
        rw [hKδ, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : ((2 : ℝ) ^ m) ^ 4 = (2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ m := by
          rw [← pow_mul, ← pow_add]
          congr 1; omega
        rw [div_pow, hpow]
        have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hne]
    _ = ∫⁻ _x in U, ENNReal.ofReal (((2 : ℝ) ^ m / 64) ^ 4) ∂volume := by
        rw [setLIntegral_const, hvolU]
    _ ≤ ∫⁻ x in U, ‖H1 m x‖ₑ ^ (4 : ℝ) ∂volume := setLIntegral_mono' hmeasU hpt
    _ ≤ ∫⁻ x : ℝ, ‖H1 m x‖ₑ ^ (4 : ℝ) ∂volume := setLIntegral_le_lintegral U _

-- Section 8: Main theorem assembly

private theorem main_proof :
    ∃ n : ℕ, 0 < n ∧ ∃ A : Set (Space n),
      MeasurableSet A ∧ volume A < ⊤ ∧
      (∀ q : ℝ, 1 < q → MemLp (kernel A) (ENNReal.ofReal q)) ∧
      ∃ p : ℝ, 1 < p ∧ ∀ C : NNReal, ∃ g : Space n → ℂ,
        Continuous g ∧ HasCompactSupport g ∧
        (C : ENNReal) * eLpNorm g (ENNReal.ofReal p) <
          eLpNorm (convolve (kernel A) g) (ENNReal.ofReal p) := by
  refine ⟨1, by norm_num, e1 ⁻¹' A1, measurableSet_A1.preimage e1.continuous.measurable, ?_, ?_,
    4, by norm_num, ?_⟩
  · rw [e1_mp.measure_preimage measurableSet_A1.nullMeasurableSet]
    exact volume_A1_lt_top
  · intro q hq
    have hK1 := memLp_K1 hq
    have heq : kernel (e1 ⁻¹' A1) = K1 ∘ e1 := by
      ext w; exact kernel_preimage_eq w
    rw [heq]
    exact hK1.comp_measurePreserving e1_mp
  · intro C
    let m : ℕ := max 4 (Nat.ceil (8 * (64 : ℝ) ^ 4 * 256 * ((C : ℝ) ^ 4)) + 1)
    have hm4 : 4 ≤ m := le_max_left _ _
    refine ⟨g1 m ∘ e1, (g1_continuous m).comp e1.continuous,
      (g1_hasCompactSupport m).comp_homeomorph e1.toHomeomorph, ?_⟩
    have hg_eLp : eLpNorm (g1 m ∘ e1) (ENNReal.ofReal 4) volume =
        eLpNorm (g1 m) (ENNReal.ofReal 4) volume :=
      eLpNorm_comp_measurePreserving (g1_continuous m).aestronglyMeasurable e1_mp
    have hconv_eq : convolve (kernel (e1 ⁻¹' A1)) (g1 m ∘ e1) = H1 m ∘ e1 := by
      ext x; exact convolve_preimage_eq m x
    have hH_meas : AEStronglyMeasurable (H1 m) volume := by
      have hcont : Continuous (H1 m) := by
        -- H1 m x = ∫ v in A1, eExp (-(v * x)) * gHat(v) is continuous by dominated convergence / Fourier
        have hF_eq : H1 m = VectorFourier.fourierIntegral Real.fourierChar volume
            (LinearMap.mul ℝ ℝ) (A1.indicator (fun v =>
              ∑ j ∈ Finset.range (2 ^ m),
                ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat (Wnat m : ℝ) (v - ((L m + j : ℕ) : ℝ)))) := by
          ext x
          rw [H1_fubini m x]
          simp only [VectorFourier.fourierIntegral, LinearMap.mul_apply']
          rw [← integral_indicator measurableSet_A1]
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro v
          by_cases hv : v ∈ A1
          · simp [hv, fourierChar_smul_eq]
          · simp [hv]
        rw [hF_eq]
        apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
        have hW : (0 : ℝ) < (Wnat m : ℝ) := by unfold Wnat; positivity
        have hcont_sum : Continuous (fun v : ℝ =>
            ∑ j ∈ Finset.range (2 ^ m),
              ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat (Wnat m : ℝ) (v - ((L m + j : ℕ) : ℝ))) :=
          continuous_finsetSum _ (fun j _ =>
            continuous_const.mul ((tentHat_continuous hW).comp (by fun_prop)))
        refine Integrable.mono' (g := A1.indicator (fun _ => (2 : ℝ) ^ m * (Wnat m : ℝ)))
          ((integrableOn_const volume_A1_lt_top.ne).integrable_indicator measurableSet_A1)
          (hcont_sum.aestronglyMeasurable.indicator measurableSet_A1)
          (Filter.Eventually.of_forall ?_)
        intro v
        by_cases hv : v ∈ A1
        · simp only [hv, Set.indicator_of_mem]
          calc ‖∑ j ∈ Finset.range (2 ^ m),
                  ((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat (Wnat m : ℝ) (v - ((L m + j : ℕ) : ℝ))‖
              ≤ ∑ j ∈ Finset.range (2 ^ m),
                  ‖((rsSgn m * rsP m j : ℝ) : ℂ) * tentHat (Wnat m : ℝ) (v - ((L m + j : ℕ) : ℝ))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _j ∈ Finset.range (2 ^ m), (Wnat m : ℝ) := by
                refine Finset.sum_le_sum (fun j hj => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                    (by rcases rsSgn_pm m with h | h <;> simp [h] : |rsSgn m| = 1),
                    abs_rsP_le_one m j (Finset.mem_range.mp hj), one_mul, one_mul]
                exact tentHat_norm_le_W hW _
            _ = (2 : ℝ) ^ m * (Wnat m : ℝ) := by simp
        · simp [hv]
      exact hcont.aestronglyMeasurable
    have hH_eLp : eLpNorm (convolve (kernel (e1 ⁻¹' A1)) (g1 m ∘ e1)) (ENNReal.ofReal 4) volume =
        eLpNorm (H1 m) (ENNReal.ofReal 4) volume := by
      rw [hconv_eq]
      exact eLpNorm_comp_measurePreserving hH_meas e1_mp
    rw [hg_eLp, hH_eLp,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by norm_num)]
    have hC_rew : (C : ENNReal) = (ENNReal.ofReal ((C : ℝ) ^ 4)) ^ (1 / 4 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ (C : ℝ) ^ 4)
            (by norm_num : (0 : ℝ) ≤ 1 / 4),
          ← Real.rpow_natCast (C : ℝ) 4, ← Real.rpow_mul (NNReal.coe_nonneg C)]
      norm_num
    have hstrict :
        ENNReal.ofReal ((C : ℝ) ^ 4 * (2 * (Wnat m : ℝ) * (2 : ℝ) ^ (2 * m + 2))) <
        ENNReal.ofReal ((Wnat m : ℝ) * (2 : ℝ) ^ (3 * m) / ((64 : ℝ) ^ 4 * 256)) := by
      apply ENNReal.ofReal_lt_ofReal_iff (by unfold Wnat; positivity) |>.mpr
      have hm_gt : 8 * (64 : ℝ) ^ 4 * 256 * ((C : ℝ) ^ 4) < (2 : ℝ) ^ m := by
        have h1 : 8 * (64 : ℝ) ^ 4 * 256 * ((C : ℝ) ^ 4) < (m : ℝ) := by
          have hceil := Nat.le_ceil (8 * (64 : ℝ) ^ 4 * 256 * ((C : ℝ) ^ 4))
          have hmle : Nat.ceil (8 * (64 : ℝ) ^ 4 * 256 * ((C : ℝ) ^ 4)) + 1 ≤ m := le_max_right _ _
          have hmr : ((Nat.ceil (8 * (64 : ℝ) ^ 4 * 256 * ((C : ℝ) ^ 4)) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast hmle
          push_cast at hmr
          linarith
        have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
        linarith
      have hW_pos : (0 : ℝ) < (Wnat m : ℝ) := by unfold Wnat; positivity
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
      have h2m2 : (2 : ℝ) ^ (2 * m + 2) = 4 * (2 : ℝ) ^ (2 * m) := by
        rw [pow_add]; norm_num; ring
      have h3m : (2 : ℝ) ^ (3 * m) = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ m := by
        rw [← pow_add]; congr 1; omega
      rw [h2m2, h3m]
      have hmul := mul_lt_mul_of_pos_left hm_gt (mul_pos hW_pos h2m_pos)
      have hden : (0 : ℝ) < (64 : ℝ) ^ 4 * 256 := by norm_num
      rw [lt_div_iff₀ hden]
      linarith
    calc (C : ENNReal) * (∫⁻ y : ℝ, ‖g1 m y‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / 4 : ℝ)
        ≤ (C : ENNReal) * (ENNReal.ofReal (2 * (Wnat m : ℝ) * (2 : ℝ) ^ (2 * m + 2))) ^ (1 / 4 : ℝ) := by
          have hle := ENNReal.rpow_le_rpow (eLpNorm_g1_pow4_le m) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          gcongr
      _ = (ENNReal.ofReal ((C : ℝ) ^ 4 * (2 * (Wnat m : ℝ) * (2 : ℝ) ^ (2 * m + 2)))) ^ (1 / 4 : ℝ) := by
          rw [hC_rew, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ← ENNReal.ofReal_mul (by positivity)]
      _ < (ENNReal.ofReal ((Wnat m : ℝ) * (2 : ℝ) ^ (3 * m) / ((64 : ℝ) ^ 4 * 256))) ^ (1 / 4 : ℝ) :=
          ENNReal.rpow_lt_rpow hstrict (by norm_num)
      _ ≤ (∫⁻ x : ℝ, ‖H1 m x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / 4 : ℝ) :=
          ENNReal.rpow_le_rpow (eLpNorm_H1_pow4_ge hm4) (by norm_num)

end OMA_mo_284613_Proof

theorem OMA.solution : type_of% @OMA.S_mo_284613.main :=
  OMA_mo_284613_Proof.main_proof
