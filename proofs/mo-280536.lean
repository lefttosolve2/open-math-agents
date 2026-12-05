import OMAStatements.S_mo_280536
import Mathlib

-- Sign change gives a zero in the open interval.
lemma OMA_ivt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (h : f a * f b < 0) : ∃ z ∈ Set.Ioo a b, f z = 0 := by
  rcases lt_or_gt_of_ne (show f a ≠ 0 by intro h0; simp [h0] at h) with ha | ha
  · have hb : 0 < f b := by
      by_contra hb
      linarith [mul_nonneg_of_nonpos_of_nonpos ha.le (not_lt.mp hb)]
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hab.le hf ⟨ha, hb⟩
    exact ⟨z, hz, hz0⟩
  · have hb : f b < 0 := by
      by_contra hb
      linarith [mul_nonneg ha.le (not_lt.mp hb)]
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hab.le hf ⟨hb, ha⟩
    exact ⟨z, hz, hz0⟩

-- Alternating signs at N + 1 increasing nodes give N distinct zeros.
lemma OMA_many_zeros (N : ℕ) (s : ℕ → ℝ) (hs : StrictMono s) (f : ℝ → ℝ) (I : Set ℝ)
    (hI : ∀ j, j < N → Set.Icc (s j) (s (j + 1)) ⊆ I) (hf : ContinuousOn f I)
    (hsign : ∀ j, j ≤ N → 0 < (-1 : ℝ) ^ j * f (s j)) :
    (N : ℕ∞) ≤ {t ∈ I | f t = 0}.encard := by
  have key : ∀ j, ∃ z, j < N → z ∈ Set.Ioo (s j) (s (j + 1)) ∧ f z = 0 := by
    intro j
    by_cases hj : j < N
    · have h1 := hsign j hj.le
      have h2 := hsign (j + 1) hj
      have hmul : f (s j) * f (s (j + 1)) < 0 := by
        have h3 := mul_pos h1 h2
        have hu : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
          rw [← mul_pow]; simp
        have h4 : (-1 : ℝ) ^ j * f (s j) * ((-1 : ℝ) ^ (j + 1) * f (s (j + 1)))
            = -(f (s j) * f (s (j + 1))) := by
          rw [pow_succ]
          linear_combination (-(f (s j) * f (s (j + 1)))) * hu
        linarith
      obtain ⟨z, hz, hz0⟩ := OMA_ivt_zero (hs (Nat.lt_succ_self j)) (hf.mono (hI j hj)) hmul
      exact ⟨z, fun _ => ⟨hz, hz0⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose z hz using key
  have hlt : ∀ i j, i < j → j < N → z i < z j := by
    intro i j hij hj
    have h1 := (hz i (hij.trans hj)).1.2
    have h2 := (hz j hj).1.1
    have h3 : s (i + 1) ≤ s j := hs.monotone hij
    linarith
  have hinj : Set.InjOn z (Finset.range N : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hlt i j h hj).ne
    · exact h
    · exact absurd hij (hlt j i h hi).ne'
  have hsub : ((Finset.range N).image z : Set ℝ) ⊆ {t ∈ I | f t = 0} := by
    intro t ht
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    exact ⟨hI j hj (Set.Ioo_subset_Icc_self (hz j hj).1), (hz j hj).2⟩
  calc (N : ℕ∞) = (((Finset.range N).image z).card : ℕ∞) := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ = ((Finset.range N).image z : Set ℝ).encard :=
        (Set.encard_coe_eq_coe_finsetCard _).symm
    _ ≤ _ := Set.encard_le_encard hsub

-- Tail of a sequence that shrinks by a factor 4 at each step.
lemma OMA_tail_bound (ε : ℕ → ℝ) (hpos : ∀ k, 0 < ε k) (hdec : ∀ k, ε (k + 1) ≤ ε k / 4)
    (n : ℕ) : Summable (fun j => ε (n + j)) ∧ ∑' j, ε (n + j) ≤ 4 / 3 * ε n := by
  have key : ∀ m, ∑ i ∈ Finset.range m, ε (n + i) + 4 / 3 * ε (n + m) ≤ 4 / 3 * ε n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 := hdec (n + m)
      rw [← add_assoc]
      linarith
  have hb : ∀ m, ∑ i ∈ Finset.range m, ε (n + i) ≤ 4 / 3 * ε n := by
    intro m
    have h1 := key m
    have h2 := hpos (n + m)
    linarith
  exact ⟨summable_of_sum_range_le (fun j => (hpos _).le) hb,
    Real.tsum_le_of_sum_range_le (fun j => (hpos _).le) hb⟩

-- Interpolation polynomial with values (-1)^j at the nodes (j+1)/(N+2).
noncomputable def OMA_Q (N : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.range (N + 1)) (fun j : ℕ => ((j : ℝ) + 1) / ((N : ℝ) + 2))
    (fun j : ℕ => (-1 : ℝ) ^ j)

lemma OMA_Q_eval (N j : ℕ) (hj : j ≤ N) :
    (OMA_Q N).eval (((j : ℝ) + 1) / ((N : ℝ) + 2)) = (-1 : ℝ) ^ j := by
  have hN : ((N : ℝ) + 2) ≠ 0 := by positivity
  have hinj : Set.InjOn (fun j : ℕ => ((j : ℝ) + 1) / ((N : ℝ) + 2))
      (Finset.range (N + 1) : Set ℕ) := by
    intro x _ y _ hxy
    have h1 : (x : ℝ) + 1 = (y : ℝ) + 1 := (div_left_inj' hN).mp hxy
    have h2 : (x : ℝ) = y := by linarith
    exact_mod_cast h2
  exact Lagrange.eval_interpolate_at_node (fun j : ℕ => (-1 : ℝ) ^ j) hinj
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

-- Block endpoints.
noncomputable def OMA_B (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => OMA_B a k + 1 + (OMA_Q (a (4 * OMA_B a k))).natDegree

lemma OMA_B_succ (a : ℕ → ℕ) (k : ℕ) :
    OMA_B a (k + 1) = OMA_B a k + 1 + (OMA_Q (a (4 * OMA_B a k))).natDegree := by
  rw [OMA_B]

-- Budgets.
noncomputable def OMA_E (S μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => OMA_E S μ k * (min 1 (μ k / (S k + 1)) / 4)

lemma OMA_E_succ (S μ : ℕ → ℝ) (k : ℕ) :
    OMA_E S μ (k + 1) = OMA_E S μ k * (min 1 (μ k / (S k + 1)) / 4) := by
  rw [OMA_E]

lemma OMA_E_pos (S μ : ℕ → ℝ) (hS : ∀ k, 0 ≤ S k) (hμ : ∀ k, 0 < μ k) :
    ∀ k, 0 < OMA_E S μ k := by
  intro k
  induction k with
  | zero => rw [OMA_E]; exact one_pos
  | succ k ih =>
    rw [OMA_E_succ]
    exact mul_pos ih (div_pos (lt_min one_pos (div_pos (hμ k) (by linarith [hS k])))
      (by norm_num))

lemma OMA_E_dec (S μ : ℕ → ℝ) (hS : ∀ k, 0 ≤ S k) (hμ : ∀ k, 0 < μ k) (k : ℕ) :
    OMA_E S μ (k + 1) ≤ OMA_E S μ k / 4 := by
  rw [OMA_E_succ]
  have h1 : min 1 (μ k / (S k + 1)) ≤ 1 := min_le_left _ _
  have h2 := mul_le_mul_of_nonneg_left h1 (OMA_E_pos S μ hS hμ k).le
  linarith

lemma OMA_E_dec2 (S μ : ℕ → ℝ) (hS : ∀ k, 0 ≤ S k) (hμ : ∀ k, 0 < μ k) (k : ℕ) :
    OMA_E S μ (k + 1) ≤ OMA_E S μ k * (μ k / (S k + 1)) / 4 := by
  rw [OMA_E_succ]
  have h1 : min 1 (μ k / (S k + 1)) ≤ μ k / (S k + 1) := min_le_right _ _
  have h2 := mul_le_mul_of_nonneg_left h1 (OMA_E_pos S μ hS hμ k).le
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_280536.main := by
  intro a
  let P : ℕ → Polynomial ℝ := fun k =>
    Polynomial.X ^ (OMA_B a k + 1) * OMA_Q (a (4 * OMA_B a k))
  let S : ℕ → ℝ := fun k => ∑ j ∈ (P k).support, |(P k).coeff j|
  let μ : ℕ → ℝ := fun k => (1 / ((a (4 * OMA_B a k) : ℝ) + 2)) ^ (OMA_B a k + 1)
  have hS : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hμ : ∀ k, 0 < μ k := fun k => by
    show 0 < (1 / ((a (4 * OMA_B a k) : ℝ) + 2)) ^ (OMA_B a k + 1)
    positivity
  have hε := OMA_E_pos S μ hS hμ
  have hS1 : ∀ k, 0 < S k + 1 := fun k => by linarith [hS k]
  have hc : ∀ k, 0 < OMA_E S μ k / (S k + 1) := fun k => div_pos (hε k) (hS1 k)
  refine ⟨OMA_B a, OMA_E S μ, fun k => OMA_E S μ k / (S k + 1) * μ k / 2,
    fun k => Polynomial.C (OMA_E S μ k / (S k + 1)) * P k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    rw [OMA_B_succ]
    omega
  · intro k
    exact ⟨hε k, div_pos (mul_pos (hc k) (hμ k)) (by norm_num)⟩
  · intro k j hj
    rw [Polynomial.mem_support_iff] at hj
    have hj' : OMA_E S μ k / (S k + 1) *
        (Polynomial.X ^ (OMA_B a k + 1) * OMA_Q (a (4 * OMA_B a k))).coeff j ≠ 0 := by
      rw [← Polynomial.coeff_C_mul]; exact hj
    rw [Polynomial.coeff_X_pow_mul'] at hj'
    by_cases h : OMA_B a k + 1 ≤ j
    · refine ⟨by omega, ?_⟩
      rw [if_pos h] at hj'
      by_contra hlt
      have hlt := not_le.mp hlt
      apply hj'
      have h0 : (OMA_Q (a (4 * OMA_B a k))).coeff (j - (OMA_B a k + 1)) = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have h1 := OMA_B_succ a k
        omega
      rw [h0, mul_zero]
    · rw [if_neg h, mul_zero] at hj'
      exact absurd rfl hj'
  · intro k
    have hsub : (Polynomial.C (OMA_E S μ k / (S k + 1)) * P k).support ⊆ (P k).support := by
      intro j hj
      rw [Polynomial.mem_support_iff] at hj ⊢
      rw [Polynomial.coeff_C_mul] at hj
      exact right_ne_zero_of_mul hj
    calc ∑ j ∈ (Polynomial.C (OMA_E S μ k / (S k + 1)) * P k).support,
          |(Polynomial.C (OMA_E S μ k / (S k + 1)) * P k).coeff j|
        ≤ ∑ j ∈ (P k).support, |(Polynomial.C (OMA_E S μ k / (S k + 1)) * P k).coeff j| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = OMA_E S μ k / (S k + 1) * S k := by
          show _ = OMA_E S μ k / (S k + 1) * ∑ j ∈ (P k).support, |(P k).coeff j|
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Polynomial.coeff_C_mul, abs_mul, abs_of_pos (hc k)]
      _ ≤ OMA_E S μ k := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (hS1 k)]
          nlinarith [hε k, hS k]
  · intro k r hr hrb
    have hNpos : (0 : ℝ) < (a (4 * OMA_B a k) : ℝ) + 2 := by positivity
    let s : ℕ → ℝ := fun j => ((j : ℝ) + 1) / ((a (4 * OMA_B a k) : ℝ) + 2)
    have hs : StrictMono s := by
      apply strictMono_nat_of_lt_succ
      intro j
      show ((j : ℝ) + 1) / ((a (4 * OMA_B a k) : ℝ) + 2)
        < (((j + 1 : ℕ) : ℝ) + 1) / ((a (4 * OMA_B a k) : ℝ) + 2)
      apply div_lt_div_of_pos_right _ hNpos
      push_cast
      linarith
    have hmem : ∀ j, j ≤ a (4 * OMA_B a k) → s j ∈ Set.Ioo (0 : ℝ) 1 := by
      intro j hj
      constructor
      · show 0 < ((j : ℝ) + 1) / ((a (4 * OMA_B a k) : ℝ) + 2)
        positivity
      · show ((j : ℝ) + 1) / ((a (4 * OMA_B a k) : ℝ) + 2) < 1
        rw [div_lt_one hNpos]
        have h1 : (j : ℝ) ≤ (a (4 * OMA_B a k) : ℝ) := by exact_mod_cast hj
        linarith
    have hI : ∀ j, j < a (4 * OMA_B a k) → Set.Icc (s j) (s (j + 1)) ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro j hj t ht
      exact ⟨lt_of_lt_of_le (hmem j hj.le).1 ht.1, lt_of_le_of_lt ht.2 (hmem (j + 1) hj).2⟩
    have hcont : ContinuousOn
        (fun t => (Polynomial.C (OMA_E S μ k / (S k + 1)) * P k).eval t + r t)
        (Set.Ioo 0 1) :=
      (Polynomial.continuous _).continuousOn.add hr
    have hsign : ∀ j, j ≤ a (4 * OMA_B a k) → 0 < (-1 : ℝ) ^ j *
        ((Polynomial.C (OMA_E S μ k / (S k + 1)) * P k).eval (s j) + r (s j)) := by
      intro j hj
      have hev : (Polynomial.C (OMA_E S μ k / (S k + 1)) * P k).eval (s j)
          = OMA_E S μ k / (S k + 1) * ((s j) ^ (OMA_B a k + 1) * (-1 : ℝ) ^ j) := by
        show (Polynomial.C (OMA_E S μ k / (S k + 1)) *
          (Polynomial.X ^ (OMA_B a k + 1) * OMA_Q (a (4 * OMA_B a k)))).eval (s j) = _
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X]
        show _ * (_ * (OMA_Q (a (4 * OMA_B a k))).eval
          (((j : ℝ) + 1) / ((a (4 * OMA_B a k) : ℝ) + 2))) = _
        rw [OMA_Q_eval _ j hj]
      have hu : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
        rw [← mul_pow]; simp
      have hr1 := hrb (s j) (hmem j hj)
      have hr2 : -|r (s j)| ≤ (-1 : ℝ) ^ j * r (s j) := by
        have h1 : |(-1 : ℝ) ^ j * r (s j)| = |r (s j)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [← h1]
        exact neg_abs_le _
      have hpow : μ k ≤ (s j) ^ (OMA_B a k + 1) := by
        show (1 / ((a (4 * OMA_B a k) : ℝ) + 2)) ^ (OMA_B a k + 1)
          ≤ (((j : ℝ) + 1) / ((a (4 * OMA_B a k) : ℝ) + 2)) ^ (OMA_B a k + 1)
        apply pow_le_pow_left₀ (by positivity)
        apply div_le_div_of_nonneg_right _ hNpos.le
        have h1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      rw [hev]
      have h3 : (-1 : ℝ) ^ j * (OMA_E S μ k / (S k + 1) *
            ((s j) ^ (OMA_B a k + 1) * (-1 : ℝ) ^ j) + r (s j))
          = OMA_E S μ k / (S k + 1) * (s j) ^ (OMA_B a k + 1) + (-1 : ℝ) ^ j * r (s j) := by
        linear_combination (OMA_E S μ k / (S k + 1) * (s j) ^ (OMA_B a k + 1)) * hu
      rw [h3]
      have h4 : OMA_E S μ k / (S k + 1) * μ k
          ≤ OMA_E S μ k / (S k + 1) * (s j) ^ (OMA_B a k + 1) :=
        mul_le_mul_of_nonneg_left hpow (hc k).le
      have h5 : 0 < OMA_E S μ k / (S k + 1) * μ k := mul_pos (hc k) (hμ k)
      have h6 : |r (s j)| ≤ OMA_E S μ k / (S k + 1) * μ k / 2 := hr1
      linarith
    exact OMA_many_zeros (a (4 * OMA_B a k)) s hs _ _ hI hcont hsign
  · have h1 := (OMA_tail_bound (OMA_E S μ) hε (OMA_E_dec S μ hS hμ) 0).1
    simpa using h1
  · intro n
    have h1 := (OMA_tail_bound (OMA_E S μ) hε (OMA_E_dec S μ hS hμ) (n + 1)).2
    have h2 := OMA_E_dec2 S μ hS hμ n
    have h3 : 0 < OMA_E S μ n * (μ n / (S n + 1)) :=
      mul_pos (hε n) (div_pos (hμ n) (hS1 n))
    have h4 : OMA_E S μ n / (S n + 1) * μ n / 2 = OMA_E S μ n * (μ n / (S n + 1)) / 2 := by
      ring
    show ∑' j, OMA_E S μ (n + 1 + j) < OMA_E S μ n / (S n + 1) * μ n / 2
    rw [h4]
    linarith
