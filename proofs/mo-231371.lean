import OMAStatements.S_mo_231371

open OMA.S_mo_231371

namespace OMA.P_mo_231371

-- ============================================================================
-- Section 1: Part 1 — Vaughan's Identity (Type I + Type II Decomposition)
-- ============================================================================

private theorem sum_Icc_dvd_eq_of_ge {n M : ℕ} (hn : 1 ≤ n) (hM : n ≤ M) (f : ℕ → ℂ) :
    (∑ d ∈ Finset.Icc 1 M, if d ∣ n then f d else 0) =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ n then f d else 0 := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) ?_
  intro d hd hnot
  simp only [Finset.mem_Icc] at hd hnot
  have hgt : n < d := by omega
  have hndvd : ¬ d ∣ n := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  simp [hndvd]

private theorem sum_Icc_split_dvd {n U : ℕ} (hn : 1 ≤ n) (f : ℕ → ℂ) :
    (∑ d ∈ Finset.Icc 1 n, if d ∣ n then f d else 0) =
      (∑ d ∈ Finset.Icc 1 U, if d ∣ n then f d else 0) +
      (∑ d ∈ Finset.Icc (U + 1) n, if d ∣ n then f d else 0) := by
  by_cases hUn : U ≤ n
  · have hunion : Finset.Icc 1 U ∪ Finset.Icc (U + 1) n = Finset.Icc 1 n := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Icc (U + 1) n) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← hunion, Finset.sum_union hdisj]
  · have hemp : Finset.Icc (U + 1) n = ∅ := by
      ext d; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, add_zero]
    exact (sum_Icc_dvd_eq_of_ge hn (by omega) f).symm

private theorem dvd_mul_iff_dvd_div {d l n : ℕ} (hd : 1 ≤ d) :
    d * l ∣ n ↔ d ∣ n ∧ l ∣ (n / d) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨l * k, by rw [hk, mul_assoc]⟩, ⟨k, ?_⟩⟩
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  · rintro ⟨⟨m, rfl⟩, ⟨k, hk⟩⟩
    rw [Nat.mul_div_cancel_left _ (by omega)] at hk
    exact ⟨k, by rw [hk, mul_assoc]⟩

private theorem part1_vaughan (Λ μ L : ℕ → ℂ) (U V n : ℕ)
    (hμ : ∀ m, 1 ≤ m → (∑ d ∈ Finset.Icc 1 m, if d ∣ m then μ d else 0) =
      if m = 1 then 1 else 0)
    (hL : ∀ m, 1 ≤ m → (∑ d ∈ Finset.Icc 1 m, if d ∣ m then Λ d else 0) = L m)
    (_hU : 1 ≤ U) (hV : 1 ≤ V) (hVn : V < n) :
    Λ n =
      (∑ d ∈ Finset.Icc 1 U, if d ∣ n then μ d * L (n / d) else 0) -
      (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 V,
        if d * l ∣ n then μ d * Λ l else 0) +
      (∑ d ∈ Finset.Icc (U + 1) n, ∑ l ∈ Finset.Icc (V + 1) n,
        if d * l ∣ n then μ d * Λ l else 0) := by
  have hn : 1 ≤ n := by omega
  -- Step 1: Full double sum over (d, l) ∈ [1, n] × [1, n] equals Λ n
  have hfull : (∑ d ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
      if d * l ∣ n then μ d * Λ l else 0) = Λ n := by
    rw [Finset.sum_comm]
    have hinner : ∀ l ∈ Finset.Icc 1 n,
        (∑ d ∈ Finset.Icc 1 n, if d * l ∣ n then μ d * Λ l else 0) =
          if l = n then Λ n else 0 := by
      intro l hl
      simp only [Finset.mem_Icc] at hl
      by_cases hln : l ∣ n
      · have hq : 1 ≤ n / l := Nat.div_pos (Nat.le_of_dvd (by omega) hln) (by omega)
        have hqle : n / l ≤ n := Nat.div_le_self n l
        have heq1 : (∑ d ∈ Finset.Icc 1 n, if d * l ∣ n then μ d * Λ l else 0) =
            (∑ d ∈ Finset.Icc 1 n, if d ∣ (n / l) then μ d else 0) * Λ l := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hiff : d * l ∣ n ↔ d ∣ (n / l) := by
            rw [mul_comm, dvd_mul_iff_dvd_div (by omega)]
            exact ⟨fun h => h.2, fun h => ⟨hln, h⟩⟩
          by_cases h : d ∣ (n / l)
          · simp [hiff.mpr h, h]
          · simp [mt hiff.mp h, h]
        rw [heq1, sum_Icc_dvd_eq_of_ge hq hqle, hμ (n / l) hq]
        by_cases hdiv1 : n / l = 1
        · have heql : l = n := by
            obtain ⟨k, hk⟩ := hln
            rw [hk, Nat.mul_div_cancel_left _ (by omega)] at hdiv1
            rw [hdiv1, mul_one] at hk
            exact hk.symm
          rw [if_pos hdiv1, one_mul, if_pos heql, heql]
        · have hne : l ≠ n := by
            intro h; subst h; rw [Nat.div_self (by omega)] at hdiv1; exact hdiv1 rfl
          simp [hdiv1, hne]
      · have hne : l ≠ n := fun h => hln (h ▸ dvd_refl n)
        have hzero : ∀ d ∈ Finset.Icc 1 n, (if d * l ∣ n then μ d * Λ l else 0) = 0 := by
          intro d _
          have hnd : ¬ d * l ∣ n := fun h => hln (dvd_trans (dvd_mul_left l d) h)
          simp [hnd]
        rw [Finset.sum_eq_zero hzero]
        simp [hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.Icc 1 n) n (fun _ => Λ n)]
    simp [hn]
  -- Step 2: Term 1 equals ∑_{d ≤ U} ∑_{l ≤ n} [d * l ∣ n] μ d * Λ l
  have hterm1 : (∑ d ∈ Finset.Icc 1 U, if d ∣ n then μ d * L (n / d) else 0) =
      ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 n,
        if d * l ∣ n then μ d * Λ l else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    by_cases hdn : d ∣ n
    · have hq : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega)
      have hqle : n / d ≤ n := Nat.div_le_self n d
      rw [if_pos hdn, ← hL (n / d) hq, ← sum_Icc_dvd_eq_of_ge hq hqle, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hiff : d * l ∣ n ↔ l ∣ (n / d) := by
        rw [dvd_mul_iff_dvd_div (by omega)]
        exact ⟨fun h => h.2, fun h => ⟨hdn, h⟩⟩
      by_cases h : l ∣ (n / d)
      · simp [hiff.mpr h, h]
      · simp [mt hiff.mp h, h]
    · rw [if_neg hdn]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      have hnd : ¬ d * l ∣ n := fun h => hdn (dvd_trans (dvd_mul_right d l) h)
      simp [hnd]
  -- Step 3: For l ∈ [1, V], full sum over d ∈ [1, n] vanishes since V < n
  have hvanish : (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 V,
      if d * l ∣ n then μ d * Λ l else 0) +
      (∑ d ∈ Finset.Icc (U + 1) n, ∑ l ∈ Finset.Icc 1 V,
        if d * l ∣ n then μ d * Λ l else 0) = 0 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc (U + 1) n), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l hl => ?_
    simp only [Finset.mem_Icc] at hl
    by_cases hln : l ∣ n
    · have hq : 1 ≤ n / l := Nat.div_pos (Nat.le_of_dvd (by omega) hln) (by omega)
      have hqle : n / l ≤ n := Nat.div_le_self n l
      have hne1 : n / l ≠ 1 := by
        intro h1
        obtain ⟨k, hk⟩ := hln
        rw [hk, Nat.mul_div_cancel_left _ (by omega)] at h1
        rw [h1, mul_one] at hk
        omega
      have hrew : ∀ (s : Finset ℕ),
          (∑ d ∈ s, if d * l ∣ n then μ d * Λ l else 0) =
          (∑ d ∈ s, if d ∣ (n / l) then μ d else 0) * Λ l := by
        intro s
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hiff : d * l ∣ n ↔ d ∣ (n / l) := by
          rw [mul_comm, dvd_mul_iff_dvd_div (by omega)]
          exact ⟨fun h => h.2, fun h => ⟨hln, h⟩⟩
        by_cases h : d ∣ (n / l)
        · simp [hiff.mpr h, h]
        · simp [mt hiff.mp h, h]
      rw [hrew, hrew, ← add_mul]
      have hsplit : (∑ d ∈ Finset.Icc 1 U, if d ∣ (n / l) then μ d else 0) +
          (∑ d ∈ Finset.Icc (U + 1) n, if d ∣ (n / l) then μ d else 0) =
          ∑ d ∈ Finset.Icc 1 (n / l), if d ∣ (n / l) then μ d else 0 := by
        have h1 := sum_Icc_split_dvd (U := U) hq (fun d => μ d)
        rw [h1]
        congr 1
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hqle) ?_
        intro d hd hnot
        simp only [Finset.mem_Icc] at hd hnot
        have hgt : n / l < d := by omega
        have hnd : ¬ d ∣ (n / l) := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
        simp [hnd]
      rw [hsplit, hμ (n / l) hq, if_neg hne1, zero_mul]
    · have h0 : ∀ (s : Finset ℕ), (∑ d ∈ s, if d * l ∣ n then μ d * Λ l else 0) = 0 := by
        intro s
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnd : ¬ d * l ∣ n := fun h => hln (dvd_trans (dvd_mul_left l d) h)
        simp [hnd]
      rw [h0, h0, add_zero]
  -- Step 4: Split full double sum over d ∈ [1, U] ∪ [U+1, n] and l ∈ [1, V] ∪ [V+1, n]
  have hsplit_d : (∑ d ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
      if d * l ∣ n then μ d * Λ l else 0) =
      (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 n,
        if d * l ∣ n then μ d * Λ l else 0) +
      (∑ d ∈ Finset.Icc (U + 1) n, ∑ l ∈ Finset.Icc 1 n,
        if d * l ∣ n then μ d * Λ l else 0) := by
    have hrew : ∀ (s : Finset ℕ),
        (∑ d ∈ s, ∑ l ∈ Finset.Icc 1 n, if d * l ∣ n then μ d * Λ l else 0) =
        ∑ d ∈ s, if d ∣ n then (∑ l ∈ Finset.Icc 1 n, if d * l ∣ n then μ d * Λ l else 0) else 0 := by
      intro s
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hdn : d ∣ n
      · simp [hdn]
      · simp only [hdn, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hnd : ¬ d * l ∣ n := fun h => hdn (dvd_trans (dvd_mul_right d l) h)
        simp [hnd]
    rw [hrew, hrew, hrew]
    exact sum_Icc_split_dvd hn _
  have hsplit_l : (∑ d ∈ Finset.Icc (U + 1) n, ∑ l ∈ Finset.Icc 1 n,
      if d * l ∣ n then μ d * Λ l else 0) =
      (∑ d ∈ Finset.Icc (U + 1) n, ∑ l ∈ Finset.Icc 1 V,
        if d * l ∣ n then μ d * Λ l else 0) +
      (∑ d ∈ Finset.Icc (U + 1) n, ∑ l ∈ Finset.Icc (V + 1) n,
        if d * l ∣ n then μ d * Λ l else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hunion : Finset.Icc 1 V ∪ Finset.Icc (V + 1) n = Finset.Icc 1 n := by
      ext l; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 V) (Finset.Icc (V + 1) n) := by
      rw [Finset.disjoint_left]
      intro l h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← hunion, Finset.sum_union hdisj]
  rw [← hfull, hsplit_d, hsplit_l, hterm1]
  have hneg : (∑ d ∈ Finset.Icc (U + 1) n, ∑ l ∈ Finset.Icc 1 V,
      if d * l ∣ n then μ d * Λ l else 0) =
      -(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 V,
        if d * l ∣ n then μ d * Λ l else 0) := eq_neg_of_add_eq_zero_right hvanish
  rw [hneg]
  ring

-- ============================================================================
-- Section 2: Character Identities & Orthogonality
-- ============================================================================

private theorem eChar_zero : eChar 0 = 1 := by
  simp [eChar]

private theorem eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  simp only [eChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eChar_conj (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  simp only [eChar, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  simp only [eChar]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  simp only [eChar]
  have heq : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem continuous_eChar_mul (c : ℝ) : Continuous (fun β : ℝ => eChar (c * β)) := by
  simp only [eChar]
  have h : Continuous (fun β : ℝ => ((2 * Real.pi * (c * β) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul
      continuous_const
  exact Complex.continuous_exp.comp h

private theorem integral_eChar_int (k : ℤ) :
    (∫ β in (0 : ℝ)..1, eChar ((k : ℝ) * β)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eChar_zero]
  · simp only [hk, ↓reduceIte]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hcoeff : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I ≠ 0 := by
      apply mul_ne_zero
      · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkR)
      · exact Complex.I_ne_zero
    let F : ℝ → ℂ := fun β => eChar ((k : ℝ) * β) / (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I)
    have hderiv : ∀ β ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (eChar ((k : ℝ) * β)) β := by
      intro β _
      have hlin : HasDerivAt (fun t : ℝ => ((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) β := by
        have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * ((k : ℝ) * t)) (2 * Real.pi * (k : ℝ)) β := by
          have h0 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) β := by
            simpa using (hasDerivAt_id β).const_mul (k : ℝ)
          exact h0.const_mul (2 * Real.pi)
        have h2 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ))
            ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) β := h1.ofReal_comp
        simpa using h2.mul_const Complex.I
      have hexp : HasDerivAt (fun t : ℝ => eChar ((k : ℝ) * t))
          (eChar ((k : ℝ) * β) * (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I)) β := by
        simpa [eChar] using hlin.cexp
      have hdiv := hexp.div_const (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I)
      exact hdiv.congr_deriv (mul_div_cancel_right₀ _ hcoeff)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((continuous_eChar_mul (k : ℝ)).intervalIntegrable 0 1)]
    simp only [F, mul_one, mul_zero, eChar_int, eChar_zero, sub_self]

-- ============================================================================
-- Section 3: Part 2 — Circle-Method / Fourier Convolution Identity
-- ============================================================================

private theorem part2_convolution (Λ : ℕ → ℝ) (w X : ℕ) (α : ℝ) :
    expSumT Λ w X α =
      ∫ β in (0 : ℝ)..1,
        expSumS Λ X (α + β) * starRingEnd ℂ (expSumS Λ (X + w) β) *
          eChar ((w : ℝ) * β) := by
  have hexpand : ∀ β : ℝ,
      expSumS Λ X (α + β) * starRingEnd ℂ (expSumS Λ (X + w) β) * eChar ((w : ℝ) * β) =
        ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 (X + w),
          ((Λ n * Λ m : ℝ) : ℂ) * eChar ((n : ℝ) * α) *
            eChar ((((n : ℤ) + (w : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
    intro β
    simp only [expSumS, map_sum, map_mul, Complex.conj_ofReal, eChar_conj]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmul : (n : ℝ) * (α + β) = (n : ℝ) * α + (n : ℝ) * β := by ring
    have hphase : eChar ((n : ℝ) * β) * eChar (-((m : ℝ) * β)) * eChar ((w : ℝ) * β) =
        eChar ((((n : ℤ) + (w : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
      rw [← eChar_add, ← eChar_add]
      congr 1; push_cast; ring
    rw [hmul, eChar_add]
    calc ((Λ n : ℂ) * (eChar ((n : ℝ) * α) * eChar ((n : ℝ) * β))) *
          ((Λ m : ℂ) * eChar (-((m : ℝ) * β))) * eChar ((w : ℝ) * β)
        = ((Λ n * Λ m : ℝ) : ℂ) * eChar ((n : ℝ) * α) *
          (eChar ((n : ℝ) * β) * eChar (-((m : ℝ) * β)) * eChar ((w : ℝ) * β)) := by
            push_cast; ring
      _ = ((Λ n * Λ m : ℝ) : ℂ) * eChar ((n : ℝ) * α) *
          eChar ((((n : ℤ) + (w : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by rw [hphase]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul, integral_eChar_int]
      simp only [Finset.mem_Icc] at hn
      have hnw_mem : n + w ∈ Finset.Icc 1 (X + w) := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (n + w)]
      · have h0 : (n : ℤ) + (w : ℤ) - ((n + w : ℕ) : ℤ) = 0 := by push_cast; ring
        rw [if_pos h0, mul_one]
      · intro m _ hne
        have h0 : (n : ℤ) + (w : ℤ) - (m : ℤ) ≠ 0 := by
          intro h; apply hne; omega
        simp [h0]
      · intro hnot; exact absurd hnw_mem hnot
    · intro m _
      exact (continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable _ _
  · intro n _
    refine (continuous_finsetSum _ fun m _ =>
      continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable _ _

-- ============================================================================
-- Section 4: Part 3 — Davenport's Geometric Exponential Sum Bound
-- ============================================================================

private theorem norm_eChar_sub_one (α : ℝ) :
    ‖eChar α - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
  have hfactor : eChar α - 1 = eChar (α / 2) * (eChar (α / 2) - eChar (-(α / 2))) := by
    rw [mul_sub, ← eChar_add, ← eChar_add]
    have h1 : α / 2 + α / 2 = α := by ring
    have h2 : α / 2 + -(α / 2) = 0 := by ring
    rw [h1, h2, eChar_zero]
  have hsin : eChar (α / 2) - eChar (-(α / 2)) = (2 * Real.sin (Real.pi * α) : ℝ) * Complex.I := by
    simp only [eChar]
    have h1 : 2 * Real.pi * (α / 2) = Real.pi * α := by ring
    have h2 : 2 * Real.pi * -(α / 2) = -(Real.pi * α) := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfactor, hsin, norm_mul, norm_eChar, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem geom_sum_eChar (N : ℕ) (α : ℝ) :
    (eChar α - 1) * (∑ n ∈ Finset.Icc 1 N, eChar ((n : ℝ) * α)) =
      eChar (((N + 1 : ℕ) : ℝ) * α) - eChar α := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have hstep : eChar α * eChar (((k + 1 : ℕ) : ℝ) * α) = eChar (((k + 2 : ℕ) : ℝ) * α) := by
      rw [← eChar_add]
      congr 1; push_cast; ring
    have h1 : (eChar α - 1) * eChar (((k + 1 : ℕ) : ℝ) * α) =
        eChar (((k + 2 : ℕ) : ℝ) * α) - eChar (((k + 1 : ℕ) : ℝ) * α) := by
      rw [sub_mul, one_mul, hstep]
    rw [h1]
    ring

private theorem part3_davenport_geom (N : ℕ) (α : ℝ) (hsin : Real.sin (Real.pi * α) ≠ 0) :
    ‖∑ n ∈ Finset.Icc 1 N, eChar ((n : ℝ) * α)‖ ≤
      min (N : ℝ) (1 / |Real.sin (Real.pi * α)|) := by
  refine le_min ?_ ?_
  · calc ‖∑ n ∈ Finset.Icc 1 N, eChar ((n : ℝ) * α)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖eChar ((n : ℝ) * α)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_congr rfl fun n _ => norm_eChar _
      _ = (N : ℝ) := by simp
  · have hpos : 0 < |Real.sin (Real.pi * α)| := abs_pos.mpr hsin
    have hprod : 2 * |Real.sin (Real.pi * α)| * ‖∑ n ∈ Finset.Icc 1 N, eChar ((n : ℝ) * α)‖ ≤ 2 := by
      rw [← norm_eChar_sub_one α, ← norm_mul, geom_sum_eChar]
      calc ‖eChar (((N + 1 : ℕ) : ℝ) * α) - eChar α‖
          ≤ ‖eChar (((N + 1 : ℕ) : ℝ) * α)‖ + ‖eChar α‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_eChar, norm_eChar]
        _ = 2 := by norm_num
    rw [le_div_iff₀ hpos]
    linarith

-- ============================================================================
-- Section 5: Part 4 — Cauchy–Schwarz & Exact L² Parseval Identity for T_w
-- ============================================================================

private theorem part4_cs_parseval (Λ : ℕ → ℝ) (w X : ℕ) (α : ℝ) :
    ‖expSumT Λ w X α‖ ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 X, Λ n ^ 2) * (∑ n ∈ Finset.Icc 1 X, Λ (n + w) ^ 2) ∧
    (∫ β in (0 : ℝ)..1, ‖expSumT Λ w X β‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 X, (Λ n * Λ (n + w)) ^ 2 := by
  constructor
  · have h1 : ‖expSumT Λ w X α‖ ≤ ∑ n ∈ Finset.Icc 1 X, |Λ n| * |Λ (n + w)| := by
      calc ‖expSumT Λ w X α‖
          ≤ ∑ n ∈ Finset.Icc 1 X, ‖((Λ n * Λ (n + w) : ℝ) : ℂ) * eChar ((n : ℝ) * α)‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 1 X, |Λ n| * |Λ (n + w)| := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hsq : ‖expSumT Λ w X α‖ ^ 2 ≤ (∑ n ∈ Finset.Icc 1 X, |Λ n| * |Λ (n + w)|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 X)
      (fun n => |Λ n|) (fun n => |Λ (n + w)|)
    simp only [sq_abs] at hcs
    exact le_trans hsq hcs
  · -- Cast integral to ℂ and apply character orthogonality
    apply Complex.ofReal_injective
    have hcast : ((∫ β in (0 : ℝ)..1, ‖expSumT Λ w X β‖ ^ 2 : ℝ) : ℂ) =
        ∫ β in (0 : ℝ)..1, ((‖expSumT Λ w X β‖ ^ 2 : ℝ) : ℂ) := by
      exact (intervalIntegral.integral_ofReal).symm
    rw [hcast]
    have hnorm_sq : ∀ β : ℝ, ((‖expSumT Λ w X β‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
          ((Λ n * Λ (n + w) * (Λ m * Λ (m + w)) : ℝ) : ℂ) *
            eChar ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
      intro β
      have hmc : ((‖expSumT Λ w X β‖ ^ 2 : ℝ) : ℂ) =
          expSumT Λ w X β * starRingEnd ℂ (expSumT Λ w X β) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmc]
      simp only [expSumT, map_sum, map_mul, Complex.conj_ofReal, eChar_conj]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      have hphase : eChar ((n : ℝ) * β) * eChar (-((m : ℝ) * β)) =
          eChar ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
        rw [← eChar_add]
        congr 1; push_cast; ring
      calc (((Λ n * Λ (n + w) : ℝ) : ℂ) * eChar ((n : ℝ) * β)) *
            (((Λ m * Λ (m + w) : ℝ) : ℂ) * eChar (-((m : ℝ) * β)))
          = ((Λ n * Λ (n + w) * (Λ m * Λ (m + w)) : ℝ) : ℂ) *
            (eChar ((n : ℝ) * β) * eChar (-((m : ℝ) * β))) := by
              push_cast; ring
        _ = ((Λ n * Λ (n + w) * (Λ m * Λ (m + w)) : ℝ) : ℂ) *
            eChar ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by rw [hphase]
    simp_rw [hnorm_sq]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp only [intervalIntegral.integral_const_mul, integral_eChar_int]
        rw [Finset.sum_eq_single n]
        · simp [sq]
        · intro m _ hne
          have h0 : (n : ℤ) - (m : ℤ) ≠ 0 := by intro h; apply hne; omega
          simp [h0]
        · intro hnot; exact absurd hn hnot
      · intro m _
        exact (continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable _ _
    · intro n _
      refine (continuous_finsetSum _ fun m _ =>
        continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable _ _

end OMA.P_mo_231371

theorem OMA.solution : type_of% @OMA.S_mo_231371.main :=
  ⟨OMA.P_mo_231371.part1_vaughan,
   OMA.P_mo_231371.part2_convolution,
   OMA.P_mo_231371.part3_davenport_geom,
   OMA.P_mo_231371.part4_cs_parseval⟩
