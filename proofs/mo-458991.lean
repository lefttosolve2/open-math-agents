import OMAStatements.S_mo_458991
import Mathlib

namespace OMA.P_mo_458991

open Filter Topology Set Complex

private noncomputable def hSeq (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant

private lemma inv_one_add_sub_geom (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x)⁻¹ - ∑ j ∈ Finset.range M, (-x) ^ j = (-x) ^ M / (1 + x) := by
  have h1x : (1 : ℝ) + x ≠ 0 := by linarith
  have hgeom : (∑ j ∈ Finset.range M, (-x) ^ j) * (1 + x) = 1 - (-x) ^ M := by
    have := geom_sum_mul (-x) M
    linarith
  field_simp [h1x]
  linarith

private lemma pow_inv_one_add_expansion (m M : ℕ) :
    ∃ (b : ℕ → ℝ) (C : ℝ),
      0 ≤ C ∧ b 0 = 1 ∧ b 1 = -(m : ℝ) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
        |(1 + x)⁻¹ ^ m - ∑ j ∈ Finset.range M, b j * x ^ j| ≤ C * x ^ M := by
  induction m with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0, 1, by positivity, by simp, by simp, ?_⟩
    intro x hx0 hx1
    cases M with
    | zero => simp
    | succ M' =>
      rw [Finset.sum_eq_single 0]
      · simp; positivity
      · intro j _ hj; simp [hj]
      · intro h; simp at h
  | succ m ih =>
    obtain ⟨b, C, hC, hb0, hb1, hbound⟩ := ih
    let b' : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1), b i * (-1 : ℝ) ^ (j - i)
    let Bsum : ℝ := ∑ i ∈ Finset.range M, |b i|
    let C' : ℝ := C + Bsum + Bsum * (M : ℝ)
    refine ⟨b', C', ?_, ?_, ?_, ?_⟩
    · have hB0 : 0 ≤ Bsum := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      positivity
    · simp [b', hb0]
    · simp [b', Finset.sum_range_succ, hb0, hb1]
    · intro x hx0 hx1
      have h1x_ge : (1 : ℝ) ≤ 1 + x := by linarith
      have h1x_pos : (0 : ℝ) < 1 + x := by linarith
      have hinv_le : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1x_ge
      have hinv_nonneg : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr h1x_pos.le
      have hx_le1 : x ≤ 1 := by linarith
      set A := ∑ i ∈ Finset.range M, b i * x ^ i
      set G := ∑ k ∈ Finset.range M, (-x) ^ k
      have hA_abs : |A| ≤ Bsum := by
        calc |A| ≤ ∑ i ∈ Finset.range M, |b i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range M, |b i| := by
              apply Finset.sum_le_sum; intro i _
              rw [abs_mul, abs_pow, abs_of_nonneg hx0]
              exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0 hx_le1)
      have hE1 : |(1 + x)⁻¹ - G| ≤ x ^ M := by
        rw [inv_one_add_sub_geom M hx0, abs_div, abs_pow, abs_neg, abs_of_nonneg hx0,
          abs_of_pos h1x_pos]
        exact div_le_self (pow_nonneg hx0 M) h1x_ge
      have hEm : |(1 + x)⁻¹ ^ m - A| ≤ C * x ^ M := hbound x hx0 hx1
      -- Split A * G into terms of degree < M and degree >= M
      have hAG : A * G = ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range M,
          b i * (-1 : ℝ) ^ k * x ^ (i + k) := by
        simp only [A, G, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro k _
        rw [neg_eq_neg_one_mul, mul_pow, pow_add]; ring
      have hsplit : A * G - ∑ j ∈ Finset.range M, b' j * x ^ j =
          ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => M ≤ p.1 + p.2),
            b p.1 * (-1 : ℝ) ^ p.2 * x ^ (p.1 + p.2) := by
        have hlow : ∑ j ∈ Finset.range M, b' j * x ^ j =
            ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M),
              b p.1 * (-1 : ℝ) ^ p.2 * x ^ (p.1 + p.2) := by
          have h1 : ∑ j ∈ Finset.range M, b' j * x ^ j =
              ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range (j + 1),
                b i * (-1 : ℝ) ^ (j - i) * x ^ j := by
            apply Finset.sum_congr rfl; intro j _
            simp only [b', Finset.sum_mul]
          rw [h1, Finset.sum_sigma']
          apply Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => (p.2, p.1 - p.2))
          · intro ⟨j, i⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          · intro ⟨j₁, i₁⟩ hp₁ ⟨j₂, i₂⟩ hp₂ heq
            simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
            simp only [Prod.mk.injEq] at heq
            have hj : j₁ = j₂ := by omega
            subst hj
            have hi : i₁ = i₂ := heq.1
            subst hi; rfl
          · intro ⟨i, k⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine ⟨⟨i + k, i⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range]; omega
            · simp
          · intro ⟨j, i⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            have hji : i + (j - i) = j := by omega
            rw [hji]
        have hfull : A * G =
            ∑ p ∈ Finset.range M ×ˢ Finset.range M, b p.1 * (-1 : ℝ) ^ p.2 * x ^ (p.1 + p.2) := by
          rw [hAG, Finset.sum_product]
        rw [hfull, hlow]
        have hpart := Finset.sum_filter_add_sum_filter_not
          (s := Finset.range M ×ˢ Finset.range M) (p := fun p : ℕ × ℕ => p.1 + p.2 < M)
          (f := fun p : ℕ × ℕ => b p.1 * (-1 : ℝ) ^ p.2 * x ^ (p.1 + p.2))
        have hnot : (Finset.range M ×ˢ Finset.range M).filter (fun p : ℕ × ℕ => ¬ p.1 + p.2 < M) =
            (Finset.range M ×ˢ Finset.range M).filter (fun p : ℕ × ℕ => M ≤ p.1 + p.2) := by
          ext p; simp [not_lt]
        rw [hnot] at hpart
        linarith
      have htail : |A * G - ∑ j ∈ Finset.range M, b' j * x ^ j| ≤ Bsum * (M : ℝ) * x ^ M := by
        rw [hsplit]
        calc |∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => M ≤ p.1 + p.2),
                b p.1 * (-1 : ℝ) ^ p.2 * x ^ (p.1 + p.2)|
            ≤ ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => M ≤ p.1 + p.2),
                |b p.1 * (-1 : ℝ) ^ p.2 * x ^ (p.1 + p.2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => M ≤ p.1 + p.2),
                |b p.1| * x ^ M := by
              apply Finset.sum_le_sum; intro p hp
              have hMle : M ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
                abs_pow, abs_of_nonneg hx0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx_le1 hMle) (abs_nonneg _)
          _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M, |b p.1| * x ^ M :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx0 M))
          _ = Bsum * (M : ℝ) * x ^ M := by
              rw [Finset.sum_product]
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Bsum]
              rw [Finset.sum_mul, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _; ring
      have hdecomp : (1 + x)⁻¹ ^ (m + 1) - ∑ j ∈ Finset.range M, b' j * x ^ j =
          ((1 + x)⁻¹ ^ m - A) * (1 + x)⁻¹ + A * ((1 + x)⁻¹ - G) +
          (A * G - ∑ j ∈ Finset.range M, b' j * x ^ j) := by
        rw [pow_succ]; ring
      rw [hdecomp]
      calc |((1 + x)⁻¹ ^ m - A) * (1 + x)⁻¹ + A * ((1 + x)⁻¹ - G) +
              (A * G - ∑ j ∈ Finset.range M, b' j * x ^ j)|
          ≤ |((1 + x)⁻¹ ^ m - A) * (1 + x)⁻¹ + A * ((1 + x)⁻¹ - G)| +
              |A * G - ∑ j ∈ Finset.range M, b' j * x ^ j| := abs_add_le _ _
        _ ≤ |((1 + x)⁻¹ ^ m - A) * (1 + x)⁻¹| + |A * ((1 + x)⁻¹ - G)| +
              |A * G - ∑ j ∈ Finset.range M, b' j * x ^ j| := by
              linarith [abs_add_le (((1 + x)⁻¹ ^ m - A) * (1 + x)⁻¹) (A * ((1 + x)⁻¹ - G))]
        _ ≤ C * x ^ M + Bsum * x ^ M + Bsum * (M : ℝ) * x ^ M := by
              have h1 : |((1 + x)⁻¹ ^ m - A) * (1 + x)⁻¹| ≤ C * x ^ M := by
                rw [abs_mul, abs_of_nonneg hinv_nonneg]
                calc |(1 + x)⁻¹ ^ m - A| * (1 + x)⁻¹
                    ≤ |(1 + x)⁻¹ ^ m - A| * 1 := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)
                  _ = |(1 + x)⁻¹ ^ m - A| := mul_one _
                  _ ≤ C * x ^ M := hEm
              have h2 : |A * ((1 + x)⁻¹ - G)| ≤ Bsum * x ^ M := by
                rw [abs_mul]
                exact mul_le_mul hA_abs hE1 (abs_nonneg _)
                  (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
              linarith
        _ = C' * x ^ M := by simp only [C']; ring

private lemma log_one_add_expansion (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1 / 2) :
    |Real.log (1 + x) - ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)| ≤
      x ^ (M + 1) := by
  let f : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (j + 1) / (j + 1 : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivWithinAt f ((-t) ^ M / (1 + t)) (Set.Icc 0 x) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log h1t
    have hsum : HasDerivAt
        (fun s => ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * s ^ (j + 1) / (j + 1 : ℝ))
        (∑ j ∈ Finset.range M, (-t) ^ j) t := by
      have hterm : ∀ j ∈ Finset.range M,
          HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ j * s ^ (j + 1) / (j + 1 : ℝ)) ((-t) ^ j) t := by
        intro j _
        have hp : HasDerivAt (fun s : ℝ => s ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * t ^ j) t := by
          simpa using hasDerivAt_pow (j + 1) t
        have hmul := (hp.const_mul ((-1 : ℝ) ^ j)).div_const (j + 1 : ℝ)
        have hval : (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * t ^ j) / (j + 1 : ℝ) = (-t) ^ j := by
          have hne : (j + 1 : ℝ) ≠ 0 := by positivity
          push_cast
          rw [neg_eq_neg_one_mul t, mul_pow]
          field_simp [hne]
        rw [hval] at hmul
        exact hmul
      simpa using HasDerivAt.fun_sum hterm
    have hsub := hlog.sub hsum
    have heq : 1 / (1 + t) - ∑ j ∈ Finset.range M, (-t) ^ j = (-t) ^ M / (1 + t) := by
      rw [one_div]; exact inv_one_add_sub_geom M ht0
    rw [heq] at hsub
    exact hsub.hasDerivWithinAt
  have hnorm : ∀ t ∈ Set.Icc (0 : ℝ) x, ‖(-t) ^ M / (1 + t)‖ ≤ x ^ M := by
    intro t ht
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg ht.1,
      abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t)]
    calc t ^ M / (1 + t) ≤ t ^ M := div_le_self (pow_nonneg ht.1 M) (by linarith [ht.1])
      _ ≤ x ^ M := pow_le_pow_left₀ ht.1 ht.2 M
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => hderiv t ht) hnorm (convex_Icc 0 x)
    (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0)
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0] at hmv
  rw [pow_succ]
  exact hmv

private lemma hSeq_diff {n : ℕ} (hn : 1 ≤ n) :
    hSeq n - hSeq (n + 1) =
      Real.log (1 + (n : ℝ)⁻¹) - (n : ℝ)⁻¹ * (1 + (n : ℝ)⁻¹)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : (1 + (n : ℝ)⁻¹) = ((n : ℝ) + 1) / (n : ℝ) := by field_simp
  have h2 : (n : ℝ)⁻¹ * (1 + (n : ℝ)⁻¹)⁻¹ = ((n : ℝ) + 1)⁻¹ := by field_simp
  simp only [hSeq, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    Rat.cast_one, Nat.cast_add, Nat.cast_one]
  rw [h2, h1, Real.log_div hn1_pos.ne' hn_pos.ne']
  ring

private lemma inv_pow_telescope {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    ((k : ℝ)⁻¹) ^ (N + 1) ≤ ((k - 1 : ℕ) : ℝ)⁻¹ ^ N - ((k : ℝ)⁻¹) ^ N := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hpow_diff : ((k - 1 : ℕ) : ℝ) ^ (N - 1) ≤ (k : ℝ) ^ N - ((k - 1 : ℕ) : ℝ) ^ N := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hgeom := geom_sum₂_mul (k : ℝ) ((k - 1 : ℕ) : ℝ) (M + 1)
    have hdiff : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by rw [hsub_cast]; ring
    rw [hdiff, mul_one] at hgeom
    rw [← hgeom]
    have hmem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
    have hterm : ((k - 1 : ℕ) : ℝ) ^ M = (k : ℝ) ^ 0 * ((k - 1 : ℕ) : ℝ) ^ (M + 1 - 1 - 0) := by
      simp
    rw [hterm]
    exact Finset.single_le_sum (f := fun i => (k : ℝ) ^ i * ((k - 1 : ℕ) : ℝ) ^ (M + 1 - 1 - i))
      (fun i _ => by positivity) hmem
  have h1 : ((k : ℝ)⁻¹) ^ (N + 1) ≤ 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ N) := by
    rw [inv_pow, one_div]
    apply inv_anti₀ (by positivity)
    rw [pow_succ']
    have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by rw [hsub_cast]; linarith
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have h2 : 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ N) ≤
      ((k - 1 : ℕ) : ℝ)⁻¹ ^ N - ((k : ℝ)⁻¹) ^ N := by
    rw [inv_pow, inv_pow]
    have hne1 : ((k - 1 : ℕ) : ℝ) ^ N ≠ 0 := by positivity
    have hne2 : (k : ℝ) ^ N ≠ 0 := by positivity
    rw [inv_sub_inv hne1 hne2]
    have hnum : ((k - 1 : ℕ) : ℝ) ^ (N - 1) / (((k - 1 : ℕ) : ℝ) ^ N * (k : ℝ) ^ N) =
        1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ N) := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ']
      field_simp [hk1_pos.ne', hk_pos.ne']
    rw [← hnum]
    exact div_le_div_of_nonneg_right hpow_diff (by positivity)
  exact h1.trans h2

private lemma hSeq_asymp (N : ℕ) (hN : 1 ≤ N) :
    ∃ (c : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ c 0 = 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        |hSeq n - ∑ m ∈ Finset.range N, c m * ((n : ℝ)⁻¹) ^ m| ≤ C * ((n : ℝ)⁻¹) ^ N := by
  -- Step 1: Inductively cancel coefficients of x^2, ..., x^N in d(n) - d(n + 1)
  have hcancel : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∃ (c : ℕ → ℝ) (r : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ c 0 = 0 ∧
        (∀ j ≤ k, r j = 0) ∧
        ∀ n : ℕ, 2 ≤ n →
          |(hSeq n - ∑ m ∈ Finset.range k, c m * ((n : ℝ)⁻¹) ^ m) -
           (hSeq (n + 1) - ∑ m ∈ Finset.range k, c m * ((n + 1 : ℝ)⁻¹) ^ m) -
           ∑ j ∈ Finset.range (N + 1), r j * ((n : ℝ)⁻¹) ^ j| ≤ C * ((n : ℝ)⁻¹) ^ (N + 1) := by
    intro k hk1 hkN
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        -- Base case k + 1 = 1: c = 0, expand log(1 + x) - x / (1 + x)
        let r : ℕ → ℝ := fun j =>
          if j ≤ 1 then 0 else (-1 : ℝ) ^ (j - 1) * (1 / (j : ℝ) - 1)
        refine ⟨fun _ => 0, r, 2, by norm_num, rfl, ?_, ?_⟩
        · intro j hj; simp [r, hj]
        · intro n hn
          set x := (n : ℝ)⁻¹
          have hx0 : 0 ≤ x := by positivity
          have hx1 : x ≤ 1 / 2 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)
          have h1 := log_one_add_expansion N hx0 hx1
          have h2 : |x * (1 + x)⁻¹ - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1)| ≤
              x ^ (N + 1) := by
            have hinv := inv_one_add_sub_geom N hx0
            have hmul : x * (1 + x)⁻¹ - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) =
                x * ((-x) ^ N / (1 + x)) := by
              rw [← hinv, mul_sub, Finset.mul_sum]
              congr 1; apply Finset.sum_congr rfl; intro j _
              rw [neg_eq_neg_one_mul, mul_pow, pow_succ']; ring
            rw [hmul, abs_mul, abs_of_nonneg hx0, abs_div, abs_pow, abs_neg, abs_of_nonneg hx0,
              abs_of_pos (by linarith : (0 : ℝ) < 1 + x)]
            calc x * (x ^ N / (1 + x)) ≤ x * x ^ N :=
                    mul_le_mul_of_nonneg_left (div_le_self (pow_nonneg hx0 N) (by linarith)) hx0
              _ = x ^ (N + 1) := (pow_succ' x N).symm
          have hsum_eq : ∑ j ∈ Finset.range (N + 1), r j * x ^ j =
              (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)) -
              (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1)) := by
            rw [Finset.sum_range_succ', ← Finset.sum_sub_distrib]
            simp only [r, Nat.zero_le, ↓reduceIte, zero_mul, add_zero]
            apply Finset.sum_congr rfl; intro j _
            cases j with
            | zero => simp
            | succ j' =>
              simp only [show ¬(j' + 1 + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
              push_cast; ring
          simp only [zero_mul, Finset.sum_const_zero, sub_zero]
          rw [hSeq_diff (by omega), hsum_eq]
          have htri : (Real.log (1 + x) - x * (1 + x)⁻¹) -
              ((∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)) -
               (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1))) =
              (Real.log (1 + x) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)) -
              (x * (1 + x)⁻¹ - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1)) := by ring
          rw [htri]
          calc |(Real.log (1 + x) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)) -
                (x * (1 + x)⁻¹ - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1))|
              ≤ |Real.log (1 + x) - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)| +
                |x * (1 + x)⁻¹ - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ (j + 1)| :=
                  abs_sub _ _
            _ ≤ x ^ (N + 1) + x ^ (N + 1) := add_le_add h1 h2
            _ = 2 * x ^ (N + 1) := by ring
      · -- Inductive step k → k + 1 with 1 ≤ k < N
        have hk_ge1 : 1 ≤ k := by omega
        obtain ⟨c, r, C, hC, hc0, hr0, hstep⟩ := ih hk_ge1 (by omega)
        obtain ⟨b, Cb, hCb, hb0, hb1, hb_exp⟩ := pow_inv_one_add_expansion k (N + 1 - k)
        set ck : ℝ := r (k + 1) / (k : ℝ)
        let c' : ℕ → ℝ := fun m => if m = k then ck else c m
        let r' : ℕ → ℝ := fun j =>
          if j ≤ k then r j else r j + ck * b (j - k)
        refine ⟨c', r', C + |ck| * Cb, by positivity, ?_, ?_, ?_⟩
        · simp [c', show (0 : ℕ) ≠ k by omega, hc0]
        · intro j hj
          by_cases hjk : j ≤ k
          · simp [r', hjk, hr0 j hjk]
          · have hjeq : j = k + 1 := by omega
            subst hjeq
            simp only [r', show ¬(k + 1 ≤ k) by omega, ↓reduceIte, Nat.add_sub_cancel_left, hb1, ck]
            have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hkne]; ring
        · intro n hn
          set x := (n : ℝ)⁻¹
          have hx0 : 0 ≤ x := by positivity
          have hx1 : x ≤ 1 / 2 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)
          have hn1_eq : ((n + 1 : ℕ) : ℝ)⁻¹ = x * (1 + x)⁻¹ := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            simp only [x, Nat.cast_add, Nat.cast_one]
            field_simp [hn_pos.ne']
          have hsum_c' : ∀ y : ℝ, ∑ m ∈ Finset.range (k + 1), c' m * y ^ m =
              (∑ m ∈ Finset.range k, c m * y ^ m) + ck * y ^ k := by
            intro y
            rw [Finset.sum_range_succ]
            simp only [c', ↓reduceIte]
            congr 1
            apply Finset.sum_congr rfl; intro m hm
            have hmk : m ≠ k := ne_of_lt (Finset.mem_range.mp hm)
            simp [hmk]
          have hdiff_k : x ^ k - (x * (1 + x)⁻¹) ^ k =
              x ^ k * (1 - (1 + x)⁻¹ ^ k) := by rw [mul_pow]; ring
          have hpoly_k : ∑ j ∈ Finset.range (N + 1), (r' j - r j) * x ^ j =
              ck * (x ^ k * ((∑ j ∈ Finset.range (N + 1 - k), b j * x ^ j) - 1)) := by
            have h1 : ∑ j ∈ Finset.range (N + 1), (r' j - r j) * x ^ j =
                ∑ j ∈ Finset.Ico (k + 1) (N + 1), ck * b (j - k) * x ^ j := by
              have hsplit := Finset.sum_range_add_sum_Ico
                (f := fun j => (r' j - r j) * x ^ j) (show k + 1 ≤ N + 1 by omega)
              rw [← hsplit]
              have hzero : ∑ j ∈ Finset.range (k + 1), (r' j - r j) * x ^ j = 0 := by
                apply Finset.sum_eq_zero; intro j hj
                have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                simp [r', hjk]
              rw [hzero, zero_add]
              apply Finset.sum_congr rfl; intro j hj
              have hjk : ¬ j ≤ k := by have := (Finset.mem_Ico.mp hj).1; omega
              simp [r', hjk]
            rw [h1]
            have h2 : ∑ j ∈ Finset.range (N + 1 - k), b j * x ^ j =
                1 + ∑ j ∈ Finset.Ico 1 (N + 1 - k), b j * x ^ j := by
              have hpos : 1 ≤ N + 1 - k := by omega
              rw [← Finset.sum_range_add_sum_Ico (f := fun j => b j * x ^ j) hpos]
              simp [hb0]
            rw [h2, add_sub_cancel_left, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_bij (fun j _ => j - k)
            · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
            · intro j hj
              simp only [Finset.mem_Ico] at hj
              refine ⟨j + k, ?_, by omega⟩
              simp only [Finset.mem_Ico]; omega
            · intro j hj
              simp only [Finset.mem_Ico] at hj
              have hpow : x ^ j = x ^ k * x ^ (j - k) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]; ring
          have hrem_b : |ck * (x ^ k * ((1 + x)⁻¹ ^ k -
              ∑ j ∈ Finset.range (N + 1 - k), b j * x ^ j))| ≤ |ck| * Cb * x ^ (N + 1) := by
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hx0]
            have hb := hb_exp x hx0 hx1
            have hpow : x ^ k * x ^ (N + 1 - k) = x ^ (N + 1) := by
              rw [← pow_add]; congr 1; omega
            calc |ck| * (x ^ k * |(1 + x)⁻¹ ^ k - ∑ j ∈ Finset.range (N + 1 - k), b j * x ^ j|)
                ≤ |ck| * (x ^ k * (Cb * x ^ (N + 1 - k))) := by
                    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hx0 k)
              _ = |ck| * Cb * (x ^ k * x ^ (N + 1 - k)) := by ring
              _ = |ck| * Cb * x ^ (N + 1) := by rw [hpow]
          have hgoal_eq :
              (hSeq n - ∑ m ∈ Finset.range (k + 1), c' m * x ^ m) -
              (hSeq (n + 1) - ∑ m ∈ Finset.range (k + 1), c' m * ((n + 1 : ℕ) : ℝ)⁻¹ ^ m) -
              ∑ j ∈ Finset.range (N + 1), r' j * x ^ j =
              ((hSeq n - ∑ m ∈ Finset.range k, c m * x ^ m) -
               (hSeq (n + 1) - ∑ m ∈ Finset.range k, c m * ((n + 1 : ℕ) : ℝ)⁻¹ ^ m) -
               ∑ j ∈ Finset.range (N + 1), r j * x ^ j) +
              ck * (x ^ k * ((1 + x)⁻¹ ^ k - ∑ j ∈ Finset.range (N + 1 - k), b j * x ^ j)) := by
            rw [hsum_c' x, hsum_c' ((n + 1 : ℕ) : ℝ)⁻¹]
            have hsub_r : ∑ j ∈ Finset.range (N + 1), r' j * x ^ j -
                ∑ j ∈ Finset.range (N + 1), r j * x ^ j =
                ∑ j ∈ Finset.range (N + 1), (r' j - r j) * x ^ j := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
            have h1 := hpoly_k
            rw [← hsub_r] at h1
            rw [hn1_eq, mul_pow]
            linarith
          have hn1_cast : ((n + 1 : ℝ)⁻¹) = ((n + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rfl
          simp only [hn1_cast]
          rw [hgoal_eq]
          calc |((hSeq n - ∑ m ∈ Finset.range k, c m * x ^ m) -
                 (hSeq (n + 1) - ∑ m ∈ Finset.range k, c m * ((n + 1 : ℕ) : ℝ)⁻¹ ^ m) -
                 ∑ j ∈ Finset.range (N + 1), r j * x ^ j) +
                ck * (x ^ k * ((1 + x)⁻¹ ^ k - ∑ j ∈ Finset.range (N + 1 - k), b j * x ^ j))|
              ≤ |(hSeq n - ∑ m ∈ Finset.range k, c m * x ^ m) -
                 (hSeq (n + 1) - ∑ m ∈ Finset.range k, c m * ((n + 1 : ℕ) : ℝ)⁻¹ ^ m) -
                 ∑ j ∈ Finset.range (N + 1), r j * x ^ j| +
                |ck * (x ^ k * ((1 + x)⁻¹ ^ k - ∑ j ∈ Finset.range (N + 1 - k), b j * x ^ j))| :=
                  abs_add_le _ _
            _ ≤ C * x ^ (N + 1) + |ck| * Cb * x ^ (N + 1) := by
                  have hs := hstep n hn
                  simp only [hn1_cast] at hs
                  exact add_le_add hs hrem_b
            _ = (C + |ck| * Cb) * x ^ (N + 1) := by ring
  -- Step 2: Apply hcancel at k = N and telescope!
  obtain ⟨c, r, C, hC, hc0, hr0, hstep⟩ := hcancel N hN (le_refl N)
  let d : ℕ → ℝ := fun n => hSeq n - ∑ m ∈ Finset.range N, c m * ((n : ℝ)⁻¹) ^ m
  have hd_step : ∀ k : ℕ, 2 ≤ k → |d k - d (k + 1)| ≤ C * ((k : ℝ)⁻¹) ^ (N + 1) := by
    intro k hk
    have h0 : ∑ j ∈ Finset.range (N + 1), r j * ((k : ℝ)⁻¹) ^ j = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      rw [hr0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul]
    have hs := hstep k hk
    rw [h0, sub_zero] at hs
    simpa only [d, Nat.cast_add, Nat.cast_one] using hs
  have hd_tendsto : Tendsto d atTop (𝓝 0) := by
    have hh : Tendsto hSeq atTop (𝓝 0) := by
      have h1 := Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
      change Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant)
        atTop (𝓝 0)
      simpa only [sub_self] using h1
    have hsum : Tendsto (fun n : ℕ => ∑ m ∈ Finset.range N, c m * ((n : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
      have hterm : ∀ m ∈ Finset.range N,
          Tendsto (fun n : ℕ => c m * ((n : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
        intro m _
        cases m with
        | zero => simp [hc0]
        | succ m' =>
          have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have hpow : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) ^ (m' + 1)) atTop (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero m')] using hinv.pow (m' + 1)
          simpa using hpow.const_mul (c (m' + 1))
      simpa using tendsto_finsetSum (Finset.range N) hterm
    simpa [d] using hh.sub hsum
  have hd_bound_ge2 : ∀ n : ℕ, 2 ≤ n → |d n| ≤ C * 2 ^ N * ((n : ℝ)⁻¹) ^ N := by
    intro n hn
    have hfin : ∀ M : ℕ, n ≤ M → |d n - d M| ≤ C * ((n - 1 : ℕ) : ℝ)⁻¹ ^ N := by
      intro M hM
      have htel : d n - d M = ∑ k ∈ Finset.Ico n M, (d k - d (k + 1)) := by
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ M' hM' ih =>
          rw [Finset.sum_Ico_succ_top hM', ← ih]; ring
      rw [htel]
      clear htel
      calc |∑ k ∈ Finset.Ico n M, (d k - d (k + 1))|
          ≤ ∑ k ∈ Finset.Ico n M, |d k - d (k + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico n M, C * ((k : ℝ)⁻¹) ^ (N + 1) := by
            apply Finset.sum_le_sum; intro k hk
            exact hd_step k (le_trans hn (Finset.mem_Ico.mp hk).1)
        _ ≤ ∑ k ∈ Finset.Ico n M, C * (((k - 1 : ℕ) : ℝ)⁻¹ ^ N - ((k : ℝ)⁻¹) ^ N) := by
            apply Finset.sum_le_sum; intro k hk
            exact mul_le_mul_of_nonneg_left
              (inv_pow_telescope (le_trans hn (Finset.mem_Ico.mp hk).1) hN) hC
        _ = C * (((n - 1 : ℕ) : ℝ)⁻¹ ^ N - ((M - 1 : ℕ) : ℝ)⁻¹ ^ N) := by
            rw [← Finset.mul_sum]
            congr 1
            induction M, hM using Nat.le_induction with
            | base => simp
            | succ M' hM' ih =>
              rw [Finset.sum_Ico_succ_top hM', ih, Nat.add_sub_cancel]
              ring
        _ ≤ C * ((n - 1 : ℕ) : ℝ)⁻¹ ^ N := by
            apply mul_le_mul_of_nonneg_left _ hC
            linarith [pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (M - 1))) N]
    have hlim : Tendsto (fun M : ℕ => |d n - d M|) atTop (𝓝 |d n|) := by
      have := (tendsto_const_nhds (x := d n)).sub hd_tendsto
      simpa using this.abs
    have hle1 : |d n| ≤ C * ((n - 1 : ℕ) : ℝ)⁻¹ ^ N :=
      le_of_tendsto hlim (eventually_atTop.mpr ⟨n, hfin⟩)
    have h2n : ((n - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (n : ℝ)⁻¹ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [inv_le_iff_one_le_mul₀' hn1_pos]
      have : ((n - 1 : ℕ) : ℝ) * (2 * (n : ℝ)⁻¹) = (2 * (n : ℝ) - 2) / (n : ℝ) := by
        rw [hcast]; field_simp [hn_pos.ne']
      rw [this, one_le_div hn_pos]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc |d n| ≤ C * ((n - 1 : ℕ) : ℝ)⁻¹ ^ N := hle1
      _ ≤ C * (2 * (n : ℝ)⁻¹) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2n N) hC
      _ = C * 2 ^ N * ((n : ℝ)⁻¹) ^ N := by rw [mul_pow]; ring
  refine ⟨c, max (C * 2 ^ N) |d 1|, by positivity, hc0, ?_⟩
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    simp [d]
  · exact (hd_bound_ge2 n (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma norm_exp_sub_sum_le (N : ℕ) (w : ℂ) :
    ‖Complex.exp w - ∑ j ∈ Finset.range N, w ^ j / (Nat.factorial j : ℂ)‖ ≤
      Real.exp ‖w‖ * ‖w‖ ^ N := by
  have hsum : HasSum (fun j : ℕ => w ^ j / (Nat.factorial j : ℂ)) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) w).hasSum
  have htail : HasSum (fun k : ℕ => w ^ (k + N) / (Nat.factorial (k + N) : ℂ))
      (Complex.exp w - ∑ j ∈ Finset.range N, w ^ j / (Nat.factorial j : ℂ)) := by
    have := (hasSum_nat_add_iff' N).mpr hsum
    simpa [add_comm] using this
  have hmaj : Summable (fun k : ℕ => ‖w‖ ^ k / (Nat.factorial k : ℝ) * ‖w‖ ^ N) :=
    (Real.summable_pow_div_factorial ‖w‖).mul_right (‖w‖ ^ N)
  have hle : ∀ k : ℕ, ‖w ^ (k + N) / (Nat.factorial (k + N) : ℂ)‖ ≤
      ‖w‖ ^ k / (Nat.factorial k : ℝ) * ‖w‖ ^ N := by
    intro k
    rw [norm_div, norm_pow, Complex.norm_natCast, pow_add]
    have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + N) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k N)
    calc ‖w‖ ^ k * ‖w‖ ^ N / (Nat.factorial (k + N) : ℝ)
        ≤ ‖w‖ ^ k * ‖w‖ ^ N / (Nat.factorial k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
      _ = ‖w‖ ^ k / (Nat.factorial k : ℝ) * ‖w‖ ^ N := by ring
  have hnorm_le : ‖Complex.exp w - ∑ j ∈ Finset.range N, w ^ j / (Nat.factorial j : ℂ)‖ ≤
      ∑' k : ℕ, ‖w‖ ^ k / (Nat.factorial k : ℝ) * ‖w‖ ^ N := by
    rw [← htail.tsum_eq]
    exact norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle) |>.trans
      (Summable.tsum_le_tsum hle (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hmaj)
  calc ‖Complex.exp w - ∑ j ∈ Finset.range N, w ^ j / (Nat.factorial j : ℂ)‖
      ≤ ∑' k : ℕ, ‖w‖ ^ k / (Nat.factorial k : ℝ) * ‖w‖ ^ N := hnorm_le
    _ = (∑' k : ℕ, ‖w‖ ^ k / (Nat.factorial k : ℝ)) * ‖w‖ ^ N := tsum_mul_right
    _ = Real.exp ‖w‖ * ‖w‖ ^ N := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma exp_hSeq_poly_asymp (N : ℕ) (hN : 1 ≤ N) :
    ∃ P : ℕ → Polynomial ℂ, P 0 = 1 ∧
      ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ, 1 ≤ n →
          ‖Complex.exp (-z * (hSeq n : ℂ)) -
            ∑ k ∈ Finset.range N, (P k).eval z * ((n : ℂ)⁻¹) ^ k‖ ≤ C * ((n : ℝ)⁻¹) ^ N := by
  obtain ⟨c, Ch, hCh, hc0, hhasymp⟩ := hSeq_asymp N hN
  -- Also get O(1/n) bound on hSeq n
  obtain ⟨_, Ch1, hCh1, hc10, hhasymp1⟩ := hSeq_asymp 1 (le_refl 1)
  have hh_O1 : ∀ n : ℕ, 1 ≤ n → |hSeq n| ≤ Ch1 * (n : ℝ)⁻¹ := by
    intro n hn
    have h := hhasymp1 n hn
    simpa [hc10] using h
  -- Build polynomial in X (representing 1/n) with coefficients in Polynomial ℂ (variable z)
  let Qpoly : Polynomial (Polynomial ℂ) :=
    ∑ m ∈ Finset.range N, Polynomial.C (Polynomial.C (c m : ℂ)) * Polynomial.X ^ m
  let Tpoly : Polynomial (Polynomial ℂ) :=
    ∑ j ∈ Finset.range N,
      Polynomial.C ((-Polynomial.X) ^ j * Polynomial.C ((Nat.factorial j : ℂ)⁻¹)) * Qpoly ^ j
  let P : ℕ → Polynomial ℂ := fun k => Tpoly.coeff k
  have hQ0 : Qpoly.coeff 0 = 0 := by
    simp only [Qpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero; intro m _
    cases m with
    | zero => simp [hc0]
    | succ m' => simp
  have hP0 : P 0 = 1 := by
    simp only [P, Tpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hQpow0 : (Qpoly ^ (j' + 1)).coeff 0 = 0 := by
        rw [pow_succ, Polynomial.mul_coeff_zero, hQ0, mul_zero]
      rw [hQpow0, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  refine ⟨P, hP0, ?_⟩
  intro R hR
  set Qsum : ℝ := ∑ m ∈ Finset.range N, |c m|
  have hQsum_nonneg : 0 ≤ Qsum := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set M0 : ℝ := max Ch1 Qsum
  have hM0 : 0 ≤ M0 := le_trans hCh1 (le_max_left _ _)
  -- Bound for high-degree terms of Tpoly
  set D := max N (Tpoly.natDegree + 1)
  have heval_bound : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖(P k).eval z‖ ≤ B := by
    intro k
    refine ⟨∑ i ∈ Finset.range ((P k).natDegree + 1), ‖(P k).coeff i‖ * R ^ i,
      Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
    intro z hz
    rw [Polynomial.eval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range ((P k).natDegree + 1), (P k).coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range ((P k).natDegree + 1), ‖(P k).coeff i * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range ((P k).natDegree + 1), ‖(P k).coeff i‖ * R ^ i := by
          apply Finset.sum_le_sum; intro i _
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz i) (norm_nonneg _)
  choose B hB0 hB using heval_bound
  set C1 : ℝ := Real.exp (R * Ch1) * (R * Ch1) ^ N
  set C2 : ℝ := ∑ j ∈ Finset.range N, R ^ j / (Nat.factorial j : ℝ) * ((j : ℝ) * M0 ^ (j - 1) * Ch)
  set C3 : ℝ := ∑ k ∈ Finset.Ico N D, B k
  refine ⟨C1 + C2 + C3, ?_, ?_⟩
  · have hC1 : 0 ≤ C1 := by positivity
    have hC2 : 0 ≤ C2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have hC3 : 0 ≤ C3 := Finset.sum_nonneg (fun k _ => hB0 k)
    linarith
  · intro z hz n hn
    set x : ℝ := (n : ℝ)⁻¹
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    set s : ℝ := ∑ m ∈ Finset.range N, c m * x ^ m
    have hs_abs : |s| ≤ Qsum := by
      calc |s| ≤ ∑ m ∈ Finset.range N, |c m * x ^ m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range N, |c m| := by
            apply Finset.sum_le_sum; intro m _
            rw [abs_mul, abs_pow, abs_of_nonneg hx0]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0 hx1)
    have hh_abs : |hSeq n| ≤ Ch1 :=
      (hh_O1 n hn).trans (mul_le_of_le_one_right hCh1 hx1)
    -- Bound 1: exp(-z * hSeq n) - ∑ j < N, (-z * hSeq n)^j / j!
    have hterm1 : ‖Complex.exp (-z * (hSeq n : ℂ)) -
        ∑ j ∈ Finset.range N, (-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ)‖ ≤ C1 * x ^ N := by
      have h1 := norm_exp_sub_sum_le N (-z * (hSeq n : ℂ))
      have hwn : ‖-z * (hSeq n : ℂ)‖ ≤ R * Ch1 * x := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        calc ‖z‖ * |hSeq n| ≤ R * (Ch1 * x) :=
              mul_le_mul hz (hh_O1 n hn) (abs_nonneg _) hR
          _ = R * Ch1 * x := by ring
      have hwn1 : ‖-z * (hSeq n : ℂ)‖ ≤ R * Ch1 :=
        hwn.trans (mul_le_of_le_one_right (by positivity) hx1)
      calc ‖Complex.exp (-z * (hSeq n : ℂ)) -
              ∑ j ∈ Finset.range N, (-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ)‖
          ≤ Real.exp ‖-z * (hSeq n : ℂ)‖ * ‖-z * (hSeq n : ℂ)‖ ^ N := h1
        _ ≤ Real.exp (R * Ch1) * (R * Ch1 * x) ^ N :=
            mul_le_mul (Real.exp_le_exp.mpr hwn1) (pow_le_pow_left₀ (norm_nonneg _) hwn N)
              (by positivity) (by positivity)
        _ = C1 * x ^ N := by simp only [C1, mul_pow]; ring
    -- Bound 2: replacing hSeq n with s inside the truncated exponential sum
    have hterm2 : ‖(∑ j ∈ Finset.range N, (-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ)) -
        (∑ j ∈ Finset.range N, (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ))‖ ≤ C2 * x ^ N := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ j ∈ Finset.range N,
              ((-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ) -
               (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ))‖
          ≤ ∑ j ∈ Finset.range N,
              ‖(-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ) -
               (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N,
              R ^ j / (Nat.factorial j : ℝ) * ((j : ℝ) * M0 ^ (j - 1) * Ch) * x ^ N := by
            apply Finset.sum_le_sum; intro j _
            rw [← sub_div, mul_pow, mul_pow, ← mul_sub, norm_div, norm_mul, norm_pow, norm_neg,
              Complex.norm_natCast]
            have hpow_diff : ‖((hSeq n : ℂ) ^ j - (s : ℂ) ^ j)‖ ≤
                (j : ℝ) * M0 ^ (j - 1) * Ch * x ^ N := by
              rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
                Complex.norm_real, Real.norm_eq_abs]
              cases j with
              | zero => simp
              | succ j' =>
                rw [← geom_sum₂_mul (hSeq n) s (j' + 1), abs_mul]
                have hgs : |∑ i ∈ Finset.range (j' + 1), hSeq n ^ i * s ^ (j' + 1 - 1 - i)| ≤
                    ((j' + 1 : ℕ) : ℝ) * M0 ^ j' := by
                  calc |∑ i ∈ Finset.range (j' + 1), hSeq n ^ i * s ^ (j' + 1 - 1 - i)|
                      ≤ ∑ i ∈ Finset.range (j' + 1), |hSeq n ^ i * s ^ (j' + 1 - 1 - i)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _i ∈ Finset.range (j' + 1), M0 ^ j' := by
                        apply Finset.sum_le_sum; intro i hi
                        have hi' : i ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                        rw [abs_mul, abs_pow, abs_pow]
                        calc |hSeq n| ^ i * |s| ^ (j' - i)
                            ≤ M0 ^ i * M0 ^ (j' - i) :=
                              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hh_abs.trans (le_max_left _ _)) i)
                                (pow_le_pow_left₀ (abs_nonneg _) (hs_abs.trans (le_max_right _ _)) _)
                                (by positivity) (by positivity)
                          _ = M0 ^ j' := by rw [← pow_add]; congr 1; omega
                    _ = ((j' + 1 : ℕ) : ℝ) * M0 ^ j' := by simp
                simp only [Nat.add_sub_cancel]
                calc |∑ i ∈ Finset.range (j' + 1), hSeq n ^ i * s ^ (j' + 1 - 1 - i)| * |hSeq n - s|
                    ≤ ((j' + 1 : ℕ) : ℝ) * M0 ^ j' * (Ch * x ^ N) :=
                      mul_le_mul hgs (hhasymp n hn) (abs_nonneg _) (by positivity)
                  _ = ((j' + 1 : ℕ) : ℝ) * M0 ^ j' * Ch * x ^ N := by ring
            calc ‖z‖ ^ j * ‖(hSeq n : ℂ) ^ j - (s : ℂ) ^ j‖ / (Nat.factorial j : ℝ)
                ≤ R ^ j * ((j : ℝ) * M0 ^ (j - 1) * Ch * x ^ N) / (Nat.factorial j : ℝ) := by
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz j) hpow_diff
                    (norm_nonneg _) (by positivity)
              _ = R ^ j / (Nat.factorial j : ℝ) * ((j : ℝ) * M0 ^ (j - 1) * Ch) * x ^ N := by ring
        _ = C2 * x ^ N := by rw [← Finset.sum_mul]
    -- Bound 3: identity ∑ j < N, (-z * s)^j / j! = ∑ k < D, (P k).eval z * (1/n)^k, drop k ≥ N
    have hpoly_eval : ∑ j ∈ Finset.range N, (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ) =
        ∑ k ∈ Finset.range D, (P k).eval z * ((n : ℂ)⁻¹) ^ k := by
      let evZ : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom z
      have hQev : (Qpoly.map evZ).eval ((n : ℂ)⁻¹) = (s : ℂ) := by
        simp only [Qpoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, evZ,
          Polynomial.coe_evalRingHom, s, x]
        push_cast
        apply Finset.sum_congr rfl; intro m _
        simp
      have hTev : (Tpoly.map evZ).eval ((n : ℂ)⁻¹) =
          ∑ j ∈ Finset.range N, (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ) := by
        simp only [Tpoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg, hQev, evZ,
          Polynomial.coe_evalRingHom, map_mul, map_pow, map_neg, Polynomial.eval_X]
        apply Finset.sum_congr rfl; intro j _
        rw [mul_pow, div_eq_mul_inv]; ring
      rw [← hTev, Polynomial.eval_eq_sum_range' (n := D)]
      · apply Finset.sum_congr rfl; intro k _
        simp [P, evZ]
      · exact lt_of_le_of_lt (Polynomial.natDegree_map_le (f := evZ) (p := Tpoly))
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right N _))
    have hterm3 : ‖(∑ j ∈ Finset.range N, (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ)) -
        (∑ k ∈ Finset.range N, (P k).eval z * ((n : ℂ)⁻¹) ^ k)‖ ≤ C3 * x ^ N := by
      rw [hpoly_eval, ← Finset.sum_range_add_sum_Ico (f := fun k => (P k).eval z * ((n : ℂ)⁻¹) ^ k)
        (le_max_left N _), add_sub_cancel_left]
      calc ‖∑ k ∈ Finset.Ico N D, (P k).eval z * ((n : ℂ)⁻¹) ^ k‖
          ≤ ∑ k ∈ Finset.Ico N D, ‖(P k).eval z * ((n : ℂ)⁻¹) ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico N D, B k * x ^ N := by
            apply Finset.sum_le_sum; intro k hk
            have hkN : N ≤ k := (Finset.mem_Ico.mp hk).1
            rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
            exact mul_le_mul (hB k z hz) (pow_le_pow_of_le_one hx0 hx1 hkN)
              (by positivity) (hB0 k)
        _ = C3 * x ^ N := by rw [← Finset.sum_mul]
    have htri1 := norm_add_le
      ((Complex.exp (-z * (hSeq n : ℂ)) -
          ∑ j ∈ Finset.range N, (-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ)) +
       ((∑ j ∈ Finset.range N, (-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ)) -
          ∑ j ∈ Finset.range N, (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ)))
      ((∑ j ∈ Finset.range N, (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ)) -
          ∑ k ∈ Finset.range N, (P k).eval z * ((n : ℂ)⁻¹) ^ k)
    have htri2 := norm_add_le
      (Complex.exp (-z * (hSeq n : ℂ)) -
          ∑ j ∈ Finset.range N, (-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ))
      ((∑ j ∈ Finset.range N, (-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ)) -
          ∑ j ∈ Finset.range N, (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ))
    have heq_sub : Complex.exp (-z * (hSeq n : ℂ)) -
        ∑ k ∈ Finset.range N, (P k).eval z * ((n : ℂ)⁻¹) ^ k =
        (Complex.exp (-z * (hSeq n : ℂ)) -
            ∑ j ∈ Finset.range N, (-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ)) +
        ((∑ j ∈ Finset.range N, (-z * (hSeq n : ℂ)) ^ j / (Nat.factorial j : ℂ)) -
            ∑ j ∈ Finset.range N, (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ)) +
        ((∑ j ∈ Finset.range N, (-z * (s : ℂ)) ^ j / (Nat.factorial j : ℂ)) -
            ∑ k ∈ Finset.range N, (P k).eval z * ((n : ℂ)⁻¹) ^ k) := by ring
    rw [heq_sub]
    linarith

-- Step 4: Meromorphic continuation on each half-plane Re(z) > 1 - N and gluing!

private lemma meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  by_cases hs : s = 1
  · subst hs
    refine ⟨2, ?_⟩
    have heq : (fun z : ℂ => (z - 1) ^ 2 • riemannZeta z) =
        (fun z : ℂ => (z - 1) + (z - 1) ^ 2 * riemannZeta₀ z) := by
      ext z
      by_cases hz : z = 1
      · simp [hz]
      · simp only [smul_eq_mul, riemannZeta_eq_inv_sub_add hz]
        have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
        field_simp [hne]
    rw [heq]
    have hdiff : Differentiable ℂ (fun z : ℂ => (z - 1) + (z - 1) ^ 2 * riemannZeta₀ z) :=
      (differentiable_id.sub_const 1).add
        (((differentiable_id.sub_const 1).pow 2).mul differentiable_riemannZeta₀)
    exact hdiff.analyticAt 1
  · exact (analyticOn_riemannZeta s hs).meromorphicAt

private lemma isOpen_compl_poles :
    IsOpen ({z : ℂ | ∃ k : ℕ, z = 1 - (k : ℂ)}ᶜ) := by
  rw [Metric.isOpen_iff]
  intro w hw
  by_cases him : w.im = 0
  · let S : Finset ℕ := Finset.range (Nat.ceil (max 0 (2 - w.re)) + 2)
    have hSne : S.Nonempty := ⟨0, by simp [S]⟩
    let f : ℕ → ℝ := fun k => ‖w - (1 - (k : ℂ))‖
    let T : Finset ℝ := S.image f
    have hTne : T.Nonempty := hSne.image f
    set δ₀ : ℝ := T.min' hTne
    have hδ₀ : 0 < δ₀ := by
      obtain ⟨k, _, heq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
      change 0 < T.min' hTne
      rw [← heq]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hw ⟨k, h⟩))
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun y hy ⟨k, hk⟩ => ?_⟩
    have hy' : ‖w - y‖ < min δ₀ 1 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    by_cases hkS : k ∈ S
    · have hle : δ₀ ≤ f k := Finset.min'_le T (f k) (Finset.mem_image_of_mem f hkS)
      simp only [f, ← hk] at hle
      linarith [min_le_left δ₀ 1]
    · have hkge : Nat.ceil (max 0 (2 - w.re)) + 2 ≤ k := by
        simp only [S, Finset.mem_range, not_lt] at hkS; exact hkS
      have hre : 1 ≤ |(w - y).re| := by
        rw [hk]; simp only [sub_re, one_re, natCast_re]
        have h1 : max 0 (2 - w.re) ≤ (Nat.ceil (max 0 (2 - w.re)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (max 0 (2 - w.re)) + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkge
        have h3 : 2 - w.re ≤ (k : ℝ) := by linarith [le_max_right (0 : ℝ) (2 - w.re)]
        rw [abs_of_nonneg (by linarith)]; linarith
      linarith [hre.trans (Complex.abs_re_le_norm (w - y)), min_le_right δ₀ 1]
  · refine ⟨|w.im|, abs_pos.mpr him, fun y hy ⟨k, hk⟩ => ?_⟩
    have hy' : ‖w - y‖ < |w.im| := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have : |(w - y).im| = |w.im| := by rw [hk]; simp
    linarith [this ▸ Complex.abs_im_le_norm (w - y)]

private lemma isPreconnected_halfPlane_diff_poles (a : ℝ) :
    IsPreconnected ({z : ℂ | a < z.re} \ {z : ℂ | ∃ k : ℕ, z = 1 - (k : ℂ)}) := by
  set U : Set ℂ := {z : ℂ | a < z.re} \ {z : ℂ | ∃ k : ℕ, z = 1 - (k : ℂ)}
  let z₀ : ℂ := ((max (a + 2) 2 : ℝ) : ℂ)
  have hz₀U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_left (a + 2) 2]
    · rintro ⟨k, hk⟩
      have hre := congrArg Complex.re hk
      simp only [z₀, ofReal_re, sub_re, one_re, natCast_re] at hre
      have : (2 : ℝ) ≤ max (a + 2) 2 := le_max_right _ _
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
  have seg_in : ∀ p q : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • p + t • q ∈ U) →
      JoinedIn U p q := by
    intro p q hseg
    refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • p + (t : ℝ) • q, by fun_prop⟩,
      by simp, by simp⟩, fun t => hseg t.1 t.2⟩
  have join_im_ne_zero : ∀ w : ℂ, w ∈ U → w.im ≠ 0 → JoinedIn U w z₀ := by
    intro w hw hwim
    set M : ℝ := max (max (a + 2) 2) (w.re + 1)
    let w₁ : ℂ := (M : ℂ) + (w.im : ℂ) * Complex.I
    let w₂ : ℂ := (M : ℂ)
    have hM_a : a < M := by linarith [le_max_left (a + 2) 2, le_max_left (max (a + 2) 2) (w.re + 1)]
    have hM_2 : 2 ≤ M := le_trans (le_max_right (a + 2) 2) (le_max_left _ _)
    have hM_w : w.re ≤ M := by linarith [le_max_right (max (a + 2) 2) (w.re + 1)]
    have hwa : a < w.re := hw.1
    have h1 : JoinedIn U w w₁ := by
      apply seg_in; intro t ht
      refine ⟨?_, ?_⟩
      · show a < ((1 - t) • w + t • w₁).re
        simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
          sub_zero, w₁, I_re, mul_zero, add_zero]
        nlinarith [hwa, hM_a, ht.1, ht.2]
      · rintro ⟨k, hk⟩
        have him := congrArg Complex.im hk
        simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, w₁,
          I_im, mul_one, zero_add, sub_im, one_im, natCast_im, sub_zero] at him
        have : w.im = 0 := by linarith
        exact hwim this
    have h2 : JoinedIn U w₁ w₂ := by
      apply seg_in; intro t ht
      refine ⟨?_, ?_⟩
      · show a < ((1 - t) • w₁ + t • w₂).re
        simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
          sub_zero, w₁, w₂, I_re, mul_zero, add_zero]
        nlinarith [hM_a]
      · rintro ⟨k, hk⟩
        have hre := congrArg Complex.re hk
        simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, w₁, w₂,
          I_re, mul_zero, add_zero, sub_re, one_re, natCast_re] at hre
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
    have h3 : JoinedIn U w₂ z₀ := by
      apply seg_in; intro t ht
      have hle : max (a + 2) 2 ≤ M := le_max_left _ _
      refine ⟨?_, ?_⟩
      · show a < ((1 - t) • w₂ + t • z₀).re
        simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
          sub_zero, w₂, z₀]
        nlinarith [le_max_left (a + 2) 2, ht.1, ht.2]
      · rintro ⟨k, hk⟩
        have hre := congrArg Complex.re hk
        simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, w₂, z₀,
          sub_re, one_re, natCast_re] at hre
        have : (2 : ℝ) ≤ max (a + 2) 2 := le_max_right _ _
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [ht.1, ht.2]
    exact (h1.trans h2).trans h3
  have hpath : IsPathConnected U := by
    refine ⟨z₀, hz₀U, ?_⟩
    intro w hw
    symm
    have hwa : a < w.re := hw.1
    by_cases hwim : w.im = 0
    · have hwI : w + Complex.I ∈ U := by
        refine ⟨?_, ?_⟩
        · simpa using hwa
        · rintro ⟨k, hk⟩
          have him := congrArg Complex.im hk
          simp [hwim] at him
      have hup : JoinedIn U w (w + Complex.I) := by
        apply seg_in; intro t ht
        by_cases ht0 : t = 0
        · subst ht0; simpa using hw
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          refine ⟨?_, ?_⟩
          · show a < ((1 - t) • w + t • (w + Complex.I)).re
            simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
              sub_zero, I_re, add_zero]
            nlinarith [hwa]
          · rintro ⟨k, hk⟩
            have him := congrArg Complex.im hk
            simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
              I_im, hwim, mul_zero, sub_im, one_im, natCast_im, sub_zero] at him
            linarith
      exact hup.trans (join_im_ne_zero (w + Complex.I) hwI (by simp [hwim]))
    · exact join_im_ne_zero w hw hwim
  exact hpath.isConnected.isPreconnected

private lemma exp_harmonic_factor (z : ℂ) (n : ℕ) :
    Complex.exp (-z * ((harmonic (n + 1) : ℚ) : ℂ)) =
      Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ)) *
        ((n + 1 : ℂ) ^ (-z)) *
        Complex.exp (-z * (hSeq (n + 1) : ℂ)) := by
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hne : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hcpow : (n + 1 : ℂ) ^ (-z) = Complex.exp (-z * (Real.log (n + 1 : ℕ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hne,
      show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hpos.le]
    ring_nf
  rw [hcpow, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [hSeq, Nat.cast_add, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_ratCast]
  ring

theorem main_proof : type_of% @OMA.S_mo_458991.main := by
  -- For each N ≥ 2, choose polynomials P N with P N 0 = 1 and uniform remainder bounds
  have hex : ∀ N : ℕ, ∃ P : ℕ → Polynomial ℂ, P 0 = 1 ∧
      ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ, 1 ≤ n →
          ‖Complex.exp (-z * (hSeq n : ℂ)) -
            ∑ k ∈ Finset.range (max 2 N), (P k).eval z * ((n : ℂ)⁻¹) ^ k‖ ≤
            C * ((n : ℝ)⁻¹) ^ (max 2 N) := by
    intro N
    exact exp_hSeq_poly_asymp (max 2 N) (by omega)
  choose P hP0 hPbound using hex
  let M : ℕ → ℕ := fun N => max 2 N
  let remTerm : ℕ → ℕ → ℂ → ℂ := fun N n z =>
    Complex.exp (-z * ((harmonic (n + 1) : ℚ) : ℂ)) -
      Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ)) *
        ∑ k ∈ Finset.range (M N), (P N k).eval z / (n + 1 : ℂ) ^ (z + (k : ℂ))
  let remSum : ℕ → ℂ → ℂ := fun N z => ∑' n : ℕ, remTerm N n z
  let FN : ℕ → ℂ → ℂ := fun N z =>
    Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ)) *
      (∑ k ∈ Finset.range (M N), (P N k).eval z * riemannZeta (z + (k : ℂ))) +
      remSum N z
  -- Key norm bound on remTerm N n z on bounded sets inside Re(z) > 1 - M N
  have hremTerm_eq : ∀ N n z,
      remTerm N n z =
        Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ)) *
          ((n + 1 : ℂ) ^ (-z)) *
          (Complex.exp (-z * (hSeq (n + 1) : ℂ)) -
            ∑ k ∈ Finset.range (M N), (P N k).eval z * (((n + 1 : ℕ) : ℂ)⁻¹) ^ k) := by
    intro N n z
    simp only [remTerm]
    rw [exp_harmonic_factor z n, mul_sub, mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    have hne : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [Complex.cpow_add _ _ hne, Complex.cpow_natCast, div_eq_mul_inv, mul_inv,
      Complex.cpow_neg, inv_pow]
    push_cast; ring
  have hrem_diff : ∀ N : ℕ,
      DifferentiableOn ℂ (remSum N) {z : ℂ | 1 - (M N : ℝ) < z.re} := by
    intro N z₀ hz₀
    have hz₀' : 1 - (M N : ℝ) < z₀.re := hz₀
    set ε : ℝ := (z₀.re - (1 - (M N : ℝ))) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    set Uball : Set ℂ := Metric.ball z₀ ε
    have hUopen : IsOpen Uball := Metric.isOpen_ball
    have hz₀U : z₀ ∈ Uball := Metric.mem_ball_self hε
    set R : ℝ := ‖z₀‖ + ε
    have hR : 0 ≤ R := by positivity
    obtain ⟨C, hC, hCbound⟩ := hPbound N R hR
    let u : ℕ → ℝ := fun n =>
      Real.exp (R * |Real.eulerMascheroniConstant|) * C * ((n + 1 : ℝ) ^ (-(1 + ε)))
    have hu_sum : Summable u := by
      have h1 : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(1 + ε)))) := by
        have hnat := Real.summable_nat_rpow_inv.mpr (show 1 < 1 + ε by linarith)
        have hshift := (summable_nat_add_iff 1).mpr hnat
        refine hshift.congr (fun n => ?_)
        rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
      exact h1.mul_left _
    have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (remTerm N n) Uball := by
      intro n
      have h1 : Differentiable ℂ (fun z : ℂ => Complex.exp (-z * ((harmonic (n + 1) : ℚ) : ℂ))) :=
        ((differentiable_id.neg).mul_const _).cexp
      have h2 : Differentiable ℂ (fun z : ℂ =>
          Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ)) *
            ∑ k ∈ Finset.range (M N), (P N k).eval z / (n + 1 : ℂ) ^ (z + (k : ℂ))) := by
        apply Differentiable.mul
        · exact ((differentiable_id.neg).mul_const _).cexp
        · apply Differentiable.fun_sum; intro k _
          apply Differentiable.div
          · exact (P N k).differentiable
          · have hre_pos : 0 < (n + 1 : ℂ).re := by
              simp only [add_re, natCast_re, one_re]; positivity
            intro z
            exact (differentiableAt_const (n + 1 : ℂ)).cpow (differentiableAt_id.add_const _)
              (Or.inl hre_pos)
          · intro z
            exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_add_one_ne_zero n))
      exact (h1.sub h2).differentiableOn
    have hterm_le : ∀ (n : ℕ) (z : ℂ), z ∈ Uball → ‖remTerm N n z‖ ≤ u n := by
      intro n z hz
      have hlt : ‖z - z₀‖ < ε := by simpa [Uball, Metric.mem_ball, dist_eq_norm] using hz
      have hzR : ‖z‖ ≤ R := by
        have := norm_sub_norm_le z z₀; linarith
      have hd : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have hzre : 1 - (M N : ℝ) + ε ≤ z.re := by
        have hε_eq : 2 * ε = z₀.re - (1 - (M N : ℝ)) := by dsimp only [ε]; ring
        linarith [(abs_le.mp hd).1]
      rw [hremTerm_eq N n z, norm_mul, norm_mul]
      have hexp_le : ‖Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ))‖ ≤
          Real.exp (R * |Real.eulerMascheroniConstant|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (-z * (Real.eulerMascheroniConstant : ℂ)).re =
            -z.re * Real.eulerMascheroniConstant := by simp
        rw [hre]
        calc -z.re * Real.eulerMascheroniConstant
            ≤ |-z.re * Real.eulerMascheroniConstant| := le_abs_self _
          _ = |z.re| * |Real.eulerMascheroniConstant| := by rw [abs_mul, abs_neg]
          _ ≤ ‖z‖ * |Real.eulerMascheroniConstant| :=
              mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _)
          _ ≤ R * |Real.eulerMascheroniConstant| :=
              mul_le_mul_of_nonneg_right hzR (abs_nonneg _)
      have hcpow_norm : ‖(n + 1 : ℂ) ^ (-z)‖ = (n + 1 : ℝ) ^ (-z.re) := by
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
      have htail := hCbound z hzR (n + 1) (Nat.succ_pos n)
      have hpow_comb : (n + 1 : ℝ) ^ (-z.re) * (((n + 1 : ℕ) : ℝ)⁻¹) ^ (M N) ≤
          (n + 1 : ℝ) ^ (-(1 + ε)) := by
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [Nat.cast_add, Nat.cast_one, inv_pow, ← Real.rpow_natCast,
          ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
        exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      rw [hcpow_norm]
      calc ‖Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ))‖ * (n + 1 : ℝ) ^ (-z.re) *
              ‖Complex.exp (-z * (hSeq (n + 1) : ℂ)) -
                ∑ k ∈ Finset.range (M N), (P N k).eval z * (((n + 1 : ℕ) : ℂ)⁻¹) ^ k‖
          ≤ Real.exp (R * |Real.eulerMascheroniConstant|) * (n + 1 : ℝ) ^ (-z.re) *
              (C * (((n + 1 : ℕ) : ℝ)⁻¹) ^ (M N)) := by
            apply mul_le_mul _ htail (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = Real.exp (R * |Real.eulerMascheroniConstant|) * C *
              ((n + 1 : ℝ) ^ (-z.re) * (((n + 1 : ℕ) : ℝ)⁻¹) ^ (M N)) := by ring
        _ ≤ Real.exp (R * |Real.eulerMascheroniConstant|) * C * (n + 1 : ℝ) ^ (-(1 + ε)) :=
            mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    have hdiff_ball := differentiableOn_tsum_of_summable_norm hu_sum hterm_diff hUopen hterm_le
    exact (hdiff_ball.differentiableAt (hUopen.mem_nhds hz₀U)).differentiableWithinAt
  -- For Re(z) > 1, FN N z agrees with ∑' n, exp(-z * H_{n+1})
  have hFN_eq_tsum : ∀ N : ℕ, ∀ z : ℂ, 1 < z.re →
      FN N z = ∑' n : ℕ, Complex.exp (-z * ((harmonic (n + 1) : ℚ) : ℂ)) := by
    intro N z hz
    have hzeta_sum : ∀ k : ℕ,
        Summable (fun n : ℕ => (P N k).eval z / (n + 1 : ℂ) ^ (z + (k : ℂ))) := by
      intro k
      have hre : 1 < (z + (k : ℂ)).re := by
        simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hs := Complex.summable_one_div_nat_cpow.mpr hre
      have hs1 := (summable_nat_add_iff 1).mpr hs
      refine (hs1.mul_left ((P N k).eval z)).congr (fun n => ?_)
      push_cast; ring
    have hsub_sum : Summable (fun n : ℕ =>
        Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ)) *
          ∑ k ∈ Finset.range (M N), (P N k).eval z / (n + 1 : ℂ) ^ (z + (k : ℂ))) :=
      (summable_sum (fun k _ => hzeta_sum k)).mul_left _
    have hrem_sum : Summable (fun n : ℕ => remTerm N n z) := by
      set R := ‖z‖
      obtain ⟨C, hC, hCbound⟩ := hPbound N R (norm_nonneg z)
      have hmaj : Summable (fun n : ℕ =>
          ‖Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ))‖ * C *
            ((n + 1 : ℝ) ^ (-z.re))) := by
        have hs := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hz)
        refine (hs.mul_left (‖Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ))‖ * C)).congr
          (fun n => ?_)
        rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
      apply Summable.of_norm_bounded hmaj
      intro n
      rw [hremTerm_eq N n z, norm_mul, norm_mul]
      have hcpow_norm : ‖(n + 1 : ℂ) ^ (-z)‖ = (n + 1 : ℝ) ^ (-z.re) := by
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
      rw [hcpow_norm]
      have htail := hCbound z (le_refl _) (n + 1) (Nat.succ_pos n)
      have hpow1 : (((n + 1 : ℕ) : ℝ)⁻¹) ^ (M N) ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n))
      calc ‖Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ))‖ * (n + 1 : ℝ) ^ (-z.re) *
              ‖Complex.exp (-z * (hSeq (n + 1) : ℂ)) -
                ∑ k ∈ Finset.range (M N), (P N k).eval z * (((n + 1 : ℕ) : ℂ)⁻¹) ^ k‖
          ≤ ‖Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ))‖ * (n + 1 : ℝ) ^ (-z.re) *
              (C * 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact htail.trans (mul_le_mul_of_nonneg_left hpow1 hC)
        _ = ‖Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ))‖ * C * (n + 1 : ℝ) ^ (-z.re) := by
            ring
    have hmain_eq : ∑ k ∈ Finset.range (M N), (P N k).eval z * riemannZeta (z + (k : ℂ)) =
        ∑' n : ℕ, ∑ k ∈ Finset.range (M N), (P N k).eval z / (n + 1 : ℂ) ^ (z + (k : ℂ)) := by
      rw [Summable.tsum_finsetSum (fun k _ => hzeta_sum k)]
      apply Finset.sum_congr rfl; intro k _
      have hre : 1 < (z + (k : ℂ)).re := by
        simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, ← tsum_mul_left]
      congr 1; ext n; ring
    simp only [FN, remSum, hmain_eq, ← tsum_mul_left]
    rw [← hsub_sum.tsum_add hrem_sum]
    congr 1; ext n; simp [remTerm]
  -- FN N is differentiable on U_N = {Re z > 1 - M N} \ {1 - k} and meromorphic on {Re z > 1 - M N}
  let poles : Set ℂ := {z : ℂ | ∃ k : ℕ, z = 1 - (k : ℂ)}
  have hFN_diff : ∀ N : ℕ,
      DifferentiableOn ℂ (FN N) ({z : ℂ | 1 - (M N : ℝ) < z.re} \ poles) := by
    intro N z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ =>
        Complex.exp (-w * (Real.eulerMascheroniConstant : ℂ)) *
          ∑ k ∈ Finset.range (M N), (P N k).eval w * riemannZeta (w + (k : ℂ))) z := by
      apply DifferentiableAt.mul
      · exact ((differentiableAt_id.neg).mul_const _).cexp
      · apply DifferentiableAt.fun_sum; intro k _
        apply DifferentiableAt.mul ((P N k).differentiable z)
        have hne1 : z + (k : ℂ) ≠ 1 := by
          intro h; exact hz.2 ⟨k, eq_sub_of_add_eq h⟩
        exact (differentiableAt_riemannZeta hne1).comp z (differentiableAt_id.add_const _)
    have h2 : DifferentiableAt ℂ (remSum N) z :=
      (hrem_diff N).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1)
    exact (h1.add h2).differentiableWithinAt
  have hFN_mero : ∀ N : ℕ, MeromorphicOn (FN N) {z : ℂ | 1 - (M N : ℝ) < z.re} := by
    intro N z hz
    have h1 : MeromorphicAt (fun w : ℂ =>
        Complex.exp (-w * (Real.eulerMascheroniConstant : ℂ)) *
          ∑ k ∈ Finset.range (M N), (P N k).eval w * riemannZeta (w + (k : ℂ))) z := by
      apply MeromorphicAt.mul
      · exact (((differentiable_id.neg).mul_const _).cexp.analyticAt z).meromorphicAt
      · apply MeromorphicAt.fun_sum; intro k _
        apply MeromorphicAt.mul ((P N k).differentiable.analyticAt z).meromorphicAt
        have hg : AnalyticAt ℂ (fun w : ℂ => w + (k : ℂ)) z :=
          (differentiable_id.add_const (k : ℂ)).analyticAt z
        exact MeromorphicAt.comp_analyticAt (f := riemannZeta) (g := fun w : ℂ => w + (k : ℂ))
          (meromorphicAt_riemannZeta (z + (k : ℂ))) hg
    have h2 : MeromorphicAt (remSum N) z :=
      ((hrem_diff N).analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)).meromorphicAt
    exact h1.add h2
  -- Identity theorem: FN N₁ and FN N₂ agree on their common domain minus poles!
  have hFN_agree : ∀ N₁ N₂ : ℕ, ∀ z : ℂ,
      1 - (M N₁ : ℝ) < z.re → 1 - (M N₂ : ℝ) < z.re → z ∉ poles → FN N₁ z = FN N₂ z := by
    intro N₁ N₂ z hz1 hz2 hzp
    set a : ℝ := max (1 - (M N₁ : ℝ)) (1 - (M N₂ : ℝ))
    set W : Set ℂ := {w : ℂ | a < w.re} \ poles
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff (isOpen_compl_iff.mp isOpen_compl_poles)
    have hW1 : W ⊆ {w : ℂ | 1 - (M N₁ : ℝ) < w.re} \ poles := by
      intro w hw; have hw1 : a < w.re := hw.1
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hw1, hw.2⟩
    have hW2 : W ⊆ {w : ℂ | 1 - (M N₂ : ℝ) < w.re} \ poles := by
      intro w hw; have hw1 : a < w.re := hw.1
      exact ⟨lt_of_le_of_lt (le_max_right _ _) hw1, hw.2⟩
    have han1 : AnalyticOnNhd ℂ (FN N₁) W := ((hFN_diff N₁).mono hW1).analyticOnNhd hW_open
    have han2 : AnalyticOnNhd ℂ (FN N₂) W := ((hFN_diff N₂).mono hW2).analyticOnNhd hW_open
    have hconn : IsPreconnected W := isPreconnected_halfPlane_diff_poles a
    let w₀ : ℂ := ((max (a + 2) 2 : ℝ) : ℂ)
    have hw₀W : w₀ ∈ W := by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, w₀, ofReal_re]; linarith [le_max_left (a + 2) 2]
      · rintro ⟨k, hk⟩
        have hre := congrArg Complex.re hk
        simp only [w₀, ofReal_re, sub_re, one_re, natCast_re] at hre
        linarith [le_max_right (a + 2) 2, Nat.cast_nonneg (α := ℝ) k]
    have hev : FN N₁ =ᶠ[𝓝 w₀] FN N₂ := by
      have hopen : IsOpen {w : ℂ | (1 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem : w₀ ∈ {w : ℂ | (1 : ℝ) < w.re} := by
        simp only [Set.mem_ofPred_eq, w₀, ofReal_re]; linarith [le_max_right (a + 2) 2]
      filter_upwards [hopen.mem_nhds hmem] with w hw
      rw [hFN_eq_tsum N₁ w hw, hFN_eq_tsum N₂ w hw]
    exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn hw₀W hev ⟨max_lt hz1 hz2, hzp⟩
  -- Define global F by gluing FN
  let idxOf : ℂ → ℕ := fun z => Nat.ceil (2 - z.re)
  let F : ℂ → ℂ := fun z => FN (idxOf z) z
  have hidx_lt : ∀ z : ℂ, 1 - (M (idxOf z) : ℝ) < z.re := by
    intro z
    have h1 : 2 - z.re ≤ (idxOf z : ℝ) := Nat.le_ceil _
    have h2 : (idxOf z : ℝ) ≤ (M (idxOf z) : ℝ) := by exact_mod_cast le_max_right 2 (idxOf z)
    linarith
  have hF_local : ∀ z₀ : ℂ,
      ∃ N₀ : ℕ, 1 - (M N₀ : ℝ) < z₀.re ∧
        F =ᶠ[𝓝[≠] z₀] FN N₀ := by
    intro z₀
    set N₀ := Nat.ceil (3 - z₀.re)
    have hz₀_lt : 1 - (M N₀ : ℝ) < z₀.re := by
      have h1 : 3 - z₀.re ≤ (N₀ : ℝ) := Nat.le_ceil _
      have h2 : (N₀ : ℝ) ≤ (M N₀ : ℝ) := by exact_mod_cast le_max_right 2 N₀
      linarith
    refine ⟨N₀, hz₀_lt, ?_⟩
    set δ₁ : ℝ := min (1 / 2) ((z₀.re - (1 - (M N₀ : ℝ))) / 2)
    have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (by linarith)
    have hdist_poles : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧
        ∀ z : ℂ, 0 < ‖z - z₀‖ → ‖z - z₀‖ < δ → z ∉ poles := by
      by_cases hzp : z₀ ∈ poles
      · obtain ⟨k₀, rfl⟩ := hzp
        refine ⟨δ₁, hδ₁, le_refl _, fun z hpos hlt ⟨k, hk⟩ => ?_⟩
        rw [hk] at hpos hlt
        have hne : k ≠ k₀ := by
          intro heq; subst heq; simp at hpos
        have hge1 : (1 : ℝ) ≤ ‖(1 - (k : ℂ)) - (1 - (k₀ : ℂ))‖ := by
          have : (1 - (k : ℂ)) - (1 - (k₀ : ℂ)) = (((k₀ : ℤ) - (k : ℤ) : ℤ) : ℂ) := by
            push_cast; ring
          rw [this, Complex.norm_intCast]
          have hsub_ne : (k₀ : ℤ) - (k : ℤ) ≠ 0 :=
            sub_ne_zero.mpr (by exact_mod_cast hne.symm)
          have h1 : (1 : ℤ) ≤ |(k₀ : ℤ) - (k : ℤ)| := Int.one_le_abs hsub_ne
          exact_mod_cast h1
        have : δ₁ ≤ 1 / 2 := min_le_left _ _
        linarith
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_compl_poles z₀ hzp
        refine ⟨min r δ₁, lt_min hr hδ₁, min_le_right _ _, fun z _ hlt => ?_⟩
        exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hlt (min_le_left _ _))
    obtain ⟨δ, hδ, hδ_le, hno_poles⟩ := hdist_poles
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun z hz hne => ?_⟩
    have hnorm_lt : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using hz
    have hnorm_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hz_np : z ∉ poles := hno_poles z hnorm_pos hnorm_lt
    have hz_re : 1 - (M N₀ : ℝ) < z.re := by
      have hd := Complex.abs_re_le_norm (z - z₀)
      have hδ2 : δ ≤ (z₀.re - (1 - (M N₀ : ℝ))) / 2 := hδ_le.trans (min_le_right _ _)
      simp only [Complex.sub_re] at hd
      linarith [(abs_le.mp hd).1]
    exact hFN_agree (idxOf z) N₀ z (hidx_lt z) hz_re hz_np
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · -- 1. MeromorphicOn F Set.univ
    intro z₀ _
    obtain ⟨N₀, hz₀_lt, hev⟩ := hF_local z₀
    exact (hFN_mero N₀ z₀ hz₀_lt).congr hev.symm
  · -- 2. DifferentiableOn ℂ F (Set.univ \ poles)
    intro z₀ hz₀
    obtain ⟨N₀, hz₀_lt, hev⟩ := hF_local z₀
    have hFz₀ : F z₀ = FN N₀ z₀ := hFN_agree (idxOf z₀) N₀ z₀ (hidx_lt z₀) hz₀_lt hz₀.2
    have hev_nhds : F =ᶠ[𝓝 z₀] FN N₀ := by
      filter_upwards [eventually_nhdsWithin_iff.mp hev] with z hz
      by_cases h : z = z₀
      · subst h; exact hFz₀
      · exact hz h
    have hdiff_FN : DifferentiableAt ℂ (FN N₀) z₀ := by
      have hdiff1 : DifferentiableAt ℂ (fun w : ℂ =>
          Complex.exp (-w * (Real.eulerMascheroniConstant : ℂ)) *
            ∑ k ∈ Finset.range (M N₀), (P N₀ k).eval w * riemannZeta (w + (k : ℂ))) z₀ := by
        apply DifferentiableAt.mul
        · exact ((differentiableAt_id.neg).mul_const _).cexp
        · apply DifferentiableAt.fun_sum; intro k _
          apply DifferentiableAt.mul ((P N₀ k).differentiable z₀)
          have hne1 : z₀ + (k : ℂ) ≠ 1 := fun h => hz₀.2 ⟨k, eq_sub_of_add_eq h⟩
          exact (differentiableAt_riemannZeta hne1).comp z₀ (differentiableAt_id.add_const _)
      have hdiff2 : DifferentiableAt ℂ (remSum N₀) z₀ :=
        (hrem_diff N₀).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀_lt)
      exact hdiff1.add hdiff2
    exact (hdiff_FN.congr_of_eventuallyEq hev_nhds).differentiableWithinAt
  · -- 3. Agreement with series for 1 < z.re
    intro z hz
    exact hFN_eq_tsum (idxOf z) z hz
  · -- 4. Residue at z = 1 equals exp(-γ)
    obtain ⟨N₀, h1_lt, hev⟩ := hF_local 1
    have hcongr : (fun z : ℂ => (z - 1) * F z) =ᶠ[𝓝[≠] 1] (fun z : ℂ => (z - 1) * FN N₀ z) := by
      filter_upwards [hev] with z hz; rw [hz]
    refine Filter.Tendsto.congr' hcongr.symm ?_
    have hM0_ge2 : 2 ≤ M N₀ := le_max_left 2 N₀
    have hsplit : ∀ z : ℂ, (z - 1) * FN N₀ z =
        Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ)) *
          ((z - 1) * riemannZeta z +
           (z - 1) * ∑ k ∈ Finset.Ico 1 (M N₀), (P N₀ k).eval z * riemannZeta (z + (k : ℂ))) +
        (z - 1) * remSum N₀ z := by
      intro z
      simp only [FN]
      rw [← Finset.sum_range_add_sum_Ico
        (f := fun k => (P N₀ k).eval z * riemannZeta (z + (k : ℂ))) (by omega : 1 ≤ M N₀)]
      simp only [Finset.sum_range_one, hP0 N₀, Polynomial.eval_one, one_mul, Nat.cast_zero,
        add_zero]
      ring
    simp_rw [hsplit]
    have hsub : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 1) (𝓝 0) := by
      have hcont : ContinuousAt (fun z : ℂ => z - 1) 1 := (continuous_id.sub continuous_const).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hterm_exp : Tendsto (fun z : ℂ => Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ)))
        (𝓝[≠] 1) (𝓝 (Complex.exp (-(Real.eulerMascheroniConstant : ℂ)))) := by
      have hcont : ContinuousAt (fun z : ℂ => Complex.exp (-z * (Real.eulerMascheroniConstant : ℂ))) 1 :=
        (((continuous_id.neg).mul continuous_const).cexp).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hterm_z1 : Tendsto (fun z : ℂ => (z - 1) * riemannZeta z) (𝓝[≠] 1) (𝓝 1) :=
      riemannZeta_residue_one
    have hterm_rest : Tendsto (fun z : ℂ =>
        (z - 1) * ∑ k ∈ Finset.Ico 1 (M N₀), (P N₀ k).eval z * riemannZeta (z + (k : ℂ)))
        (𝓝[≠] 1) (𝓝 0) := by
      have hdiff : DifferentiableAt ℂ (fun z : ℂ =>
          ∑ k ∈ Finset.Ico 1 (M N₀), (P N₀ k).eval z * riemannZeta (z + (k : ℂ))) 1 := by
        apply DifferentiableAt.fun_sum; intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        apply DifferentiableAt.mul ((P N₀ k).differentiable 1)
        have hne1 : (1 : ℂ) + (k : ℂ) ≠ 1 := by
          intro h
          have : (k : ℂ) = 0 := by linear_combination h
          exact (Nat.cast_ne_zero.mpr (by omega)) this
        exact (differentiableAt_riemannZeta hne1).comp 1 (differentiableAt_id.add_const _)
      simpa using hsub.mul (hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hterm_rem : Tendsto (fun z : ℂ => (z - 1) * remSum N₀ z) (𝓝[≠] 1) (𝓝 0) := by
      have hcont : ContinuousAt (remSum N₀) 1 :=
        ((hrem_diff N₀).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1_lt)).continuousAt
      simpa using hsub.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    have hcomb := (hterm_exp.mul (hterm_z1.add hterm_rest)).add hterm_rem
    simpa using hcomb

end OMA.P_mo_458991

theorem OMA.solution : type_of% @OMA.S_mo_458991.main :=
  OMA.P_mo_458991.main_proof
