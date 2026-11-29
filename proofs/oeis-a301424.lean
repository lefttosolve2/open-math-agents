import OMAStatements.S_oeis_a301424
import Mathlib

/-!
# Proof of OEIS A301424

We establish the generating function for A301424 (the sum of positive coefficients of the
mean Girard-Waring polynomials for `m = 7` data) via formal power series and the multinomial
expansion of logarithmic derivatives, working for general `m ≥ 1` and instantiating at `m = 7`.
-/

namespace OMA.A301424Proof

open PowerSeries OMA.S_oeis_a301424

/-- The positive magnitude of `meanCoeff m k μ`, obtained by dropping the sign `(-1)^(k + count μ)`. -/
def absCoeff (m k : ℕ) (μ : Fin m → ℕ) : ℚ :=
  (k : ℚ) / (m : ℚ) *
    (((count μ - 1).factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ)) *
      ∏ i, ((m.choose (i.val + 1) : ℕ) : ℚ) ^ μ i

lemma meanCoeff_eq_sign_mul_absCoeff (m k : ℕ) (μ : Fin m → ℕ) :
    meanCoeff m k μ = (-1) ^ (k + count μ) * absCoeff m k μ := by
  unfold meanCoeff absCoeff
  ring

lemma absCoeff_pos {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (μ : Fin m → ℕ) :
    0 < absCoeff m k μ := by
  unfold absCoeff
  have hkm : (0 : ℚ) < (k : ℚ) / (m : ℚ) := by positivity
  have hfac : (0 : ℚ) < ((count μ - 1).factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ) := by
    apply div_pos
    · exact Nat.cast_pos.mpr (Nat.factorial_pos _)
    · exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hbin : (0 : ℚ) < ∏ i : Fin m, ((m.choose (i.val + 1) : ℕ) : ℚ) ^ μ i := by
    apply Finset.prod_pos
    intro i _
    have hch : 0 < m.choose (i.val + 1) := Nat.choose_pos (by omega)
    exact pow_pos (Nat.cast_pos.mpr hch) _
  exact mul_pos (mul_pos hkm hfac) hbin

lemma two_mul_a {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    2 * a m k = (∑ μ ∈ monomials m k, absCoeff m k μ) + (∑ μ ∈ monomials m k, meanCoeff m k μ) := by
  unfold a
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have habs : 0 < absCoeff m k μ := absCoeff_pos hm hk μ
  rw [meanCoeff_eq_sign_mul_absCoeff]
  rcases Nat.even_or_odd (k + count μ) with he | ho
  · rw [he.neg_one_pow, one_mul, if_pos habs]
    ring
  · rw [ho.neg_one_pow, neg_one_mul]
    have hneg : ¬ (0 < -absCoeff m k μ) := by linarith
    rw [if_neg hneg]
    ring

/-- The polynomial power series `∑ i : Fin m, c i * X ^ (i + 1)`. -/
noncomputable def P {m : ℕ} (c : Fin m → ℚ) : ℚ⟦X⟧ :=
  ∑ i : Fin m, C (c i) * X ^ (i.val + 1)

/-- The formal logarithmic series `∑_{r ≥ 1} (P c)^r / r`. -/
noncomputable def L {m : ℕ} (c : Fin m → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => ∑ r ∈ Finset.Icc 1 k, (1 / (r : ℚ)) * coeff k ((P c) ^ r)

lemma count_le_weight {m : ℕ} (μ : Fin m → ℕ) : count μ ≤ weight μ := by
  unfold count weight
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.le_mul_of_pos_left (μ i) (Nat.succ_pos i.val)

lemma entry_le_weight {m : ℕ} (μ : Fin m → ℕ) (i : Fin m) : μ i ≤ weight μ := by
  have h1 : μ i ≤ (i.val + 1) * μ i := Nat.le_mul_of_pos_left (μ i) (Nat.succ_pos i.val)
  have h2 : (i.val + 1) * μ i ≤ weight μ :=
    Finset.single_le_sum (f := fun j : Fin m => (j.val + 1) * μ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

lemma mem_monomials_iff {m k : ℕ} {μ : Fin m → ℕ} :
    μ ∈ monomials m k ↔ weight μ = k := by
  unfold monomials
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hw i
  have := entry_le_weight μ i
  omega

lemma count_eq_zero_iff {m : ℕ} {μ : Fin m → ℕ} : count μ = 0 ↔ μ = 0 := by
  unfold count
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    exact h i (Finset.mem_univ i)
  · intro h i _
    simp [h]

lemma coeff_mul_X_pow (f : ℚ⟦X⟧) (d k : ℕ) :
    coeff k (f * X ^ d) = if d ≤ k then coeff (k - d) f else 0 := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc]
    cases k with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_X]
    | succ k =>
      simp only [PowerSeries.coeff_succ_mul_X, ih, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

lemma coeff_P_pow {m : ℕ} (c : Fin m → ℚ) (r k : ℕ) :
    coeff k ((P c) ^ r) =
      ∑ μ ∈ (monomials m k).filter (fun μ => count μ = r),
        ((r.factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ)) * ∏ i, (c i) ^ (μ i) := by
  induction r generalizing k with
  | zero =>
    rw [pow_zero]
    by_cases hk : k = 0
    · subst hk
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one]
      have hfilt : (monomials m 0).filter (fun μ => count μ = 0) = {0} := by
        ext μ
        simp only [Finset.mem_filter, mem_monomials_iff, count_eq_zero_iff, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨by simp [weight], rfl⟩
      rw [hfilt, Finset.sum_singleton]
      norm_num
    · rw [PowerSeries.coeff_one, if_neg hk]
      have hfilt : (monomials m k).filter (fun μ => count μ = 0) = ∅ := by
        ext μ
        simp only [Finset.mem_filter, mem_monomials_iff, count_eq_zero_iff, Finset.notMem_empty,
          iff_false, not_and]
        intro hw h0
        subst h0
        simp [weight] at hw
        exact hk hw.symm
      rw [hfilt, Finset.sum_empty]
  | succ r ih =>
    rw [pow_succ]
    nth_rw 2 [P]
    rw [Finset.mul_sum, map_sum]
    have hterm : ∀ i : Fin m,
        coeff k ((P c) ^ r * (C (c i) * X ^ (i.val + 1))) =
          if i.val + 1 ≤ k then c i * coeff (k - (i.val + 1)) ((P c) ^ r) else 0 := by
      intro i
      rw [show (P c) ^ r * (C (c i) * X ^ (i.val + 1)) = (C (c i) * (P c) ^ r) * X ^ (i.val + 1)
        by ring, coeff_mul_X_pow]
      split_ifs
      · rw [PowerSeries.coeff_C_mul]
      · rfl
    simp_rw [hterm, ih]
    have hrhs :
        ∑ μ ∈ (monomials m k).filter (fun μ => count μ = r + 1),
          (((r + 1).factorial : ℚ) / ∏ j, ((μ j).factorial : ℚ)) * ∏ j, (c j) ^ (μ j) =
        ∑ i : Fin m,
          ∑ μ ∈ ((monomials m k).filter (fun μ => count μ = r + 1)).filter (fun μ => 0 < μ i),
            ((μ i : ℚ) * (r.factorial : ℚ) / ∏ j, ((μ j).factorial : ℚ)) *
              ∏ j, (c j) ^ (μ j) := by
      have hstep :
          ∑ μ ∈ (monomials m k).filter (fun μ => count μ = r + 1),
            (((r + 1).factorial : ℚ) / ∏ j, ((μ j).factorial : ℚ)) * ∏ j, (c j) ^ (μ j) =
          ∑ μ ∈ (monomials m k).filter (fun μ => count μ = r + 1),
            ∑ i : Fin m,
              ((μ i : ℚ) * (r.factorial : ℚ) / ∏ j, ((μ j).factorial : ℚ)) *
                ∏ j, (c j) ^ (μ j) := by
        refine Finset.sum_congr rfl fun μ hμ => ?_
        have hcnt : count μ = r + 1 := (Finset.mem_filter.mp hμ).2
        have hsum : (∑ i : Fin m, (μ i : ℚ)) = (r + 1 : ℚ) := by
          rw [← Nat.cast_sum]
          exact_mod_cast hcnt
        rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, hsum, Nat.factorial_succ]
        push_cast
        ring
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ _ => ?_
      by_cases h0 : 0 < μ i
      · rw [if_pos h0]
      · have hzero : μ i = 0 := by omega
        rw [if_neg h0, hzero]
        simp
    rw [hrhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hle : i.val + 1 ≤ k
    · rw [if_pos hle, Finset.mul_sum]
      refine Finset.sum_nbij (fun ν => Function.update ν i (ν i + 1)) ?_ ?_ ?_ ?_
      · intro ν hν
        simp only [Finset.mem_filter, mem_monomials_iff] at hν ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · unfold weight
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hw' : weight ν = (i.val + 1) * ν i + ∑ j ∈ Finset.univ.erase i, (j.val + 1) * ν j := by
            unfold weight
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have herase :
              ∑ j ∈ Finset.univ.erase i, (j.val + 1) * Function.update ν i (ν i + 1) j =
              ∑ j ∈ Finset.univ.erase i, (j.val + 1) * ν j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [Function.update_self, herase, Nat.mul_succ]
          omega
        · unfold count
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hc' : count ν = ν i + ∑ j ∈ Finset.univ.erase i, ν j := by
            unfold count
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have herase :
              ∑ j ∈ Finset.univ.erase i, Function.update ν i (ν i + 1) j =
              ∑ j ∈ Finset.univ.erase i, ν j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [Function.update_self, herase]
          omega
        · rw [Function.update_self]
          exact Nat.succ_pos _
      · intro ν₁ _ ν₂ _ heq
        ext j
        by_cases hj : j = i
        · subst hj
          have := congrFun heq j
          simp only [Function.update_self] at this
          omega
        · have := congrFun heq j
          simpa [Function.update_of_ne hj] using this
      · intro μ hμ
        simp only [Finset.mem_coe, Finset.mem_filter, mem_monomials_iff] at hμ
        refine ⟨Function.update μ i (μ i - 1), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, mem_monomials_iff]
          constructor
          · unfold weight
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hw' : weight μ = (i.val + 1) * μ i + ∑ j ∈ Finset.univ.erase i, (j.val + 1) * μ j := by
              unfold weight
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have herase :
                ∑ j ∈ Finset.univ.erase i, (j.val + 1) * Function.update μ i (μ i - 1) j =
                ∑ j ∈ Finset.univ.erase i, (j.val + 1) * μ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [Function.update_self, herase]
            have hmul : (i.val + 1) * (μ i - 1) + (i.val + 1) = (i.val + 1) * μ i := by
              cases hmi : μ i with
              | zero => omega
              | succ t => simp [Nat.mul_succ]
            omega
          · unfold count
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hc' : count μ = μ i + ∑ j ∈ Finset.univ.erase i, μ j := by
              unfold count
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have herase :
                ∑ j ∈ Finset.univ.erase i, Function.update μ i (μ i - 1) j =
                ∑ j ∈ Finset.univ.erase i, μ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [Function.update_self, herase]
            omega
        · ext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self]
            omega
          · simp [Function.update_of_ne hj]
      · intro ν _
        have hfac :
            ∏ j : Fin m, (((Function.update ν i (ν i + 1) j).factorial : ℚ)) =
            ((ν i + 1 : ℕ) : ℚ) * ∏ j : Fin m, ((ν j).factorial : ℚ) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun j => ((ν j).factorial : ℚ)) (Finset.mem_univ i)]
          have herase :
              ∏ j ∈ Finset.univ.erase i, (((Function.update ν i (ν i + 1) j).factorial : ℚ)) =
              ∏ j ∈ Finset.univ.erase i, ((ν j).factorial : ℚ) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [Function.update_self, herase, Nat.factorial_succ]
          push_cast
          ring
        have hpow :
            ∏ j : Fin m, (c j) ^ (Function.update ν i (ν i + 1) j) =
            c i * ∏ j : Fin m, (c j) ^ (ν j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun j => (c j) ^ (ν j)) (Finset.mem_univ i)]
          have herase :
              ∏ j ∈ Finset.univ.erase i, (c j) ^ (Function.update ν i (ν i + 1) j) =
              ∏ j ∈ Finset.univ.erase i, (c j) ^ (ν j) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [Function.update_self, herase, pow_succ']
          ring
        have hne : ((ν i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [hfac, hpow, Function.update_self]
        field_simp [hne]
    · rw [if_neg hle]
      symm
      apply Finset.sum_eq_zero
      intro μ hμ
      simp only [Finset.mem_filter, mem_monomials_iff] at hμ
      have hge : (i.val + 1) * μ i ≤ weight μ :=
        Finset.single_le_sum (f := fun j : Fin m => (j.val + 1) * μ j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hpos : 1 ≤ μ i := hμ.2
      have hle' : i.val + 1 ≤ (i.val + 1) * μ i := Nat.le_mul_of_pos_right _ hpos
      omega

lemma coeff_P_pow_eq_zero_of_lt {m : ℕ} (c : Fin m → ℚ) {r k : ℕ} (hkr : k < r) :
    coeff k ((P c) ^ r) = 0 := by
  rw [coeff_P_pow]
  apply Finset.sum_eq_zero
  intro μ hμ
  simp only [Finset.mem_filter, mem_monomials_iff] at hμ
  have := count_le_weight μ
  omega

lemma mul_coeff_L {m : ℕ} (c : Fin m → ℚ) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℚ) * coeff k (L c) =
      ∑ μ ∈ monomials m k,
        (k : ℚ) * (((count μ - 1).factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ)) *
          ∏ i, (c i) ^ (μ i) := by
  simp only [L, PowerSeries.coeff_mk, Finset.mul_sum]
  have hmaps : ∀ μ ∈ monomials m k, count μ ∈ Finset.Icc 1 k := by
    intro μ hμ
    rw [mem_monomials_iff] at hμ
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hc
      have hc0 : count μ = 0 := by omega
      rw [count_eq_zero_iff] at hc0
      subst hc0
      simp [weight] at hμ
      omega
    · have := count_le_weight μ
      omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [coeff_P_pow, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hrc : count μ = r := (Finset.mem_filter.mp hμ).2
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
  rw [hrc, hfac]
  field_simp [hrne]

/-- Formal derivative of a power series in `ℚ⟦X⟧`. -/
noncomputable def D (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f

lemma D_add (f g : ℚ⟦X⟧) : D (f + g) = D f + D g := by
  ext n
  simp [D, map_add, mul_add]

lemma D_sub (f g : ℚ⟦X⟧) : D (f - g) = D f - D g := by
  ext n
  simp [D, map_sub, mul_sub]

lemma D_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    ext n
    simp [D]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D_add, ih]

lemma D_C (a : ℚ) : D (C a) = 0 := by
  ext n
  simp [D]

lemma D_C_mul (a : ℚ) (f : ℚ⟦X⟧) : D (C a * f) = C a * D f := by
  ext n
  simp only [D, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  ring

lemma D_X : D (X : ℚ⟦X⟧) = 1 := by
  ext n
  cases n with
  | zero => simp [D, PowerSeries.coeff_X]
  | succ n => simp [D, PowerSeries.coeff_X]

lemma D_mul (f g : ℚ⟦X⟧) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul]
  have h1 :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        ((p.1 : ℚ) + (p.2 : ℚ)) * coeff p.1 f * coeff p.2 g =
      ((n + 1 : ℕ) : ℚ) *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), coeff p.1 f * coeff p.2 g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hsumQ : (p.1 : ℚ) + (p.2 : ℚ) = ((n + 1 : ℕ) : ℚ) := by exact_mod_cast hsum
    rw [hsumQ]
    ring
  rw [← h1]
  have hsplit :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        ((p.1 : ℚ) + (p.2 : ℚ)) * coeff p.1 f * coeff p.2 g =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), (p.1 : ℚ) * coeff p.1 f * coeff p.2 g) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        coeff p.1 f * ((p.2 : ℚ) * coeff p.2 g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsplit]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (a : ℚ) * coeff a f * coeff b g),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => ((a + 1 : ℕ) : ℚ) * coeff (a + 1) f * coeff b g),
      Finset.sum_range_succ']
    simp [Nat.succ_sub_succ_eq_sub]
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a f * ((b : ℚ) * coeff b g)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a f * (((b + 1 : ℕ) : ℚ) * coeff (b + 1) g)),
      Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    rw [hsub]

lemma D_pow (f : ℚ⟦X⟧) (r : ℕ) : D (f ^ r) = C (r : ℚ) * f ^ (r - 1) * D f := by
  induction r with
  | zero =>
    rw [pow_zero, show (1 : ℚ⟦X⟧) = C 1 from rfl, D_C]
    simp
  | succ r ih =>
    cases r with
    | zero =>
      simp [pow_one]
    | succ r =>
      rw [pow_succ, D_mul, ih]
      have hsub : r + 1 - 1 = r := rfl
      rw [hsub, Nat.add_sub_cancel]
      rw [show C ((r + 1 + 1 : ℕ) : ℚ) = C ((r + 1 : ℕ) : ℚ) + 1 by push_cast; rw [map_add, map_one]]
      rw [pow_succ]
      ring

lemma one_sub_P_mul_D_L {m : ℕ} (c : Fin m → ℚ) :
    (1 - P c) * D (L c) = D (P c) := by
  ext n
  set N := n + 1 with hN
  set L_N : ℚ⟦X⟧ := ∑ r ∈ Finset.Icc 1 N, C (1 / (r : ℚ)) * (P c) ^ r
  have hcoeff_L : ∀ k ≤ N, coeff k (L c) = coeff k L_N := by
    intro k hk
    simp only [L, L_N, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hk) ?_
    intro r hr hnot
    simp only [Finset.mem_Icc] at hr hnot
    have hkr : k < r := by omega
    rw [coeff_P_pow_eq_zero_of_lt c hkr, mul_zero]
  have hcoeff_DL : ∀ j ≤ n, coeff j (D (L c)) = coeff j (D L_N) := by
    intro j hj
    simp only [D, PowerSeries.coeff_mk]
    rw [hcoeff_L (j + 1) (by omega)]
  have hmul_eq : coeff n ((1 - P c) * D (L c)) = coeff n ((1 - P c) * D L_N) := by
    simp only [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p.2 ≤ n := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      omega
    rw [hcoeff_DL p.2 hp2]
  rw [hmul_eq]
  have hDLN : D L_N = (∑ j ∈ Finset.range N, (P c) ^ j) * D (P c) := by
    rw [D_sum]
    have hterm :
        ∑ r ∈ Finset.Icc 1 N, D (C (1 / (r : ℚ)) * (P c) ^ r) =
        ∑ r ∈ Finset.Icc 1 N, (P c) ^ (r - 1) * D (P c) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [D_C_mul, D_pow]
      have hcancel : C (1 / (r : ℚ)) * C (r : ℚ) = 1 := by
        rw [← map_mul, one_div_mul_cancel hrne, map_one]
      calc C (1 / (r : ℚ)) * (C (r : ℚ) * (P c) ^ (r - 1) * D (P c))
          = (C (1 / (r : ℚ)) * C (r : ℚ)) * ((P c) ^ (r - 1) * D (P c)) := by ring
        _ = (P c) ^ (r - 1) * D (P c) := by rw [hcancel, one_mul]
    rw [hterm, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_nbij (fun r => r - 1) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
      dsimp only at heq
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨j + 1, by simp; omega, Nat.add_sub_cancel j 1⟩
    · intro r _
      rfl
  have hgeom : (1 - P c) * ∑ j ∈ Finset.range N, (P c) ^ j = 1 - (P c) ^ N := by
    have := geom_sum_mul_neg (P c) N
    rw [mul_comm]
    exact this
  rw [hDLN, ← mul_assoc, hgeom, sub_mul, one_mul, map_sub]
  have hzero : coeff n ((P c) ^ N * D (P c)) = 0 := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hp1 : p.1 < N := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      omega
    rw [coeff_P_pow_eq_zero_of_lt c hp1, zero_mul]
  rw [hzero, sub_zero]

lemma P_choice1 (m : ℕ) :
    P (fun i : Fin m => ((m.choose (i.val + 1) : ℕ) : ℚ)) = (1 + X) ^ m - 1 := by
  have hbin : (1 + X : ℚ⟦X⟧) ^ m = ∑ k ∈ Finset.range (m + 1), C ((m.choose k : ℕ) : ℚ) * X ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm]
    simp [map_natCast]
  rw [hbin, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, mul_one, add_sub_cancel_right]
  rw [P, Fin.sum_univ_eq_sum_range (fun k => C ((m.choose (k + 1) : ℕ) : ℚ) * X ^ (k + 1))]

lemma P_choice2 (m : ℕ) :
    P (fun i : Fin m => (-1 : ℚ) ^ i.val * ((m.choose (i.val + 1) : ℕ) : ℚ)) =
      1 - (1 - X) ^ m := by
  have hbin : (1 - X : ℚ⟦X⟧) ^ m =
      ∑ k ∈ Finset.range (m + 1), C ((-1 : ℚ) ^ k * ((m.choose k : ℕ) : ℚ)) * X ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hbin, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, map_one, pow_zero]
  rw [sub_add_cancel_right, ← Finset.sum_neg_distrib, P,
    Fin.sum_univ_eq_sum_range (fun k => C ((-1 : ℚ) ^ k * ((m.choose (k + 1) : ℕ) : ℚ)) * X ^ (k + 1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (-1 : ℚ) ^ (k + 1) = -((-1 : ℚ) ^ k) by rw [pow_succ]; ring, neg_mul, map_neg, neg_mul,
    neg_neg]

lemma sign_prod_eq {m k : ℕ} {μ : Fin m → ℕ} (hμ : weight μ = k) :
    (∏ i : Fin m, ((-1 : ℚ) ^ i.val) ^ (μ i)) = (-1 : ℚ) ^ (k + count μ) := by
  have h1 : (∏ i : Fin m, ((-1 : ℚ) ^ i.val) ^ (μ i)) = (-1 : ℚ) ^ (∑ i : Fin m, i.val * μ i) := by
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [h1]
  have hw : weight μ = (∑ i : Fin m, i.val * μ i) + count μ := by
    unfold weight count
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hk : k + count μ = (∑ i : Fin m, i.val * μ i) + 2 * count μ := by omega
  rw [hk, pow_add, pow_mul]
  norm_num

lemma S_abs_eq {m : ℕ} (hm : 0 < m) :
    (2 - (1 + X) ^ m) * (PowerSeries.mk fun n => ∑ μ ∈ monomials m (n + 1), absCoeff m (n + 1) μ) =
      (1 + X) ^ (m - 1) := by
  let c₁ : Fin m → ℚ := fun i => ((m.choose (i.val + 1) : ℕ) : ℚ)
  let S_abs : ℚ⟦X⟧ := PowerSeries.mk fun n => ∑ μ ∈ monomials m (n + 1), absCoeff m (n + 1) μ
  have hDL : D (L c₁) = C (m : ℚ) * S_abs := by
    ext n
    simp only [D, S_abs, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    rw [mul_coeff_L c₁ (Nat.succ_pos n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold absCoeff c₁
    have hmne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hmne]
  have hP : P c₁ = (1 + X) ^ m - 1 := P_choice1 m
  have hDP : D (P c₁) = C (m : ℚ) * (1 + X) ^ (m - 1) := by
    rw [hP, D_sub, D_pow, D_add, show (1 : ℚ⟦X⟧) = C 1 from rfl, D_C, D_X, zero_add, mul_one,
      sub_zero]
  have hid := one_sub_P_mul_D_L c₁
  rw [hDL, hDP, hP] at hid
  have h1sub : (1 : ℚ⟦X⟧) - ((1 + X) ^ m - 1) = 2 - (1 + X) ^ m := by ring
  rw [h1sub] at hid
  have hCne : C (m : ℚ) ≠ (0 : ℚ⟦X⟧) := by
    intro h
    have := congrArg (coeff 0) h
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C, map_zero] at this
    exact Nat.cast_ne_zero.mpr (by omega) this
  apply mul_left_cancel₀ hCne
  calc C (m : ℚ) * ((2 - (1 + X) ^ m) * S_abs)
      = (2 - (1 + X) ^ m) * (C (m : ℚ) * S_abs) := by ring
    _ = C (m : ℚ) * (1 + X) ^ (m - 1) := hid

lemma S_sig_eq {m : ℕ} (hm : 0 < m) :
    (1 - X) * (PowerSeries.mk fun n => ∑ μ ∈ monomials m (n + 1), meanCoeff m (n + 1) μ) = 1 := by
  let c₂ : Fin m → ℚ := fun i => (-1 : ℚ) ^ i.val * ((m.choose (i.val + 1) : ℕ) : ℚ)
  let S_sig : ℚ⟦X⟧ := PowerSeries.mk fun n => ∑ μ ∈ monomials m (n + 1), meanCoeff m (n + 1) μ
  have hDL : D (L c₂) = C (m : ℚ) * S_sig := by
    ext n
    simp only [D, S_sig, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    rw [mul_coeff_L c₂ (Nat.succ_pos n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hw : weight μ = n + 1 := mem_monomials_iff.mp hμ
    have hprod : ∏ i : Fin m, (c₂ i) ^ (μ i) =
        (-1 : ℚ) ^ (n + 1 + count μ) * ∏ i : Fin m, ((m.choose (i.val + 1) : ℕ) : ℚ) ^ (μ i) := by
      simp only [c₂, mul_pow, Finset.prod_mul_distrib]
      rw [sign_prod_eq hw]
    rw [hprod]
    unfold meanCoeff
    have hmne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hmne]
  have hP : P c₂ = 1 - (1 - X) ^ m := P_choice2 m
  have hDP : D (P c₂) = C (m : ℚ) * (1 - X) ^ (m - 1) := by
    rw [hP, D_sub, D_pow, D_sub, show (1 : ℚ⟦X⟧) = C 1 from rfl, D_C, D_X]
    ring
  have hid := one_sub_P_mul_D_L c₂
  rw [hDL, hDP, hP] at hid
  have h1sub : (1 : ℚ⟦X⟧) - (1 - (1 - X) ^ m) = (1 - X) ^ m := by ring
  rw [h1sub] at hid
  have hCne : C (m : ℚ) ≠ (0 : ℚ⟦X⟧) := by
    intro h
    have := congrArg (coeff 0) h
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C, map_zero] at this
    exact Nat.cast_ne_zero.mpr (by omega) this
  have hpow : (1 - X) ^ m * S_sig = (1 - X) ^ (m - 1) := by
    apply mul_left_cancel₀ hCne
    calc C (m : ℚ) * ((1 - X) ^ m * S_sig)
        = (1 - X) ^ m * (C (m : ℚ) * S_sig) := by ring
      _ = C (m : ℚ) * (1 - X) ^ (m - 1) := hid
  have h1xne : ((1 - X : ℚ⟦X⟧) ^ (m - 1)) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℚ)) h
    simp [map_pow, map_sub, PowerSeries.constantCoeff_X] at this
  apply mul_left_cancel₀ h1xne
  have hm_eq : m = (m - 1) + 1 := by omega
  calc (1 - X) ^ (m - 1) * ((1 - X) * S_sig)
      = (1 - X) ^ ((m - 1) + 1) * S_sig := by rw [pow_succ]; ring
    _ = (1 - X) ^ m * S_sig := by rw [← hm_eq]
    _ = (1 - X) ^ (m - 1) * 1 := by rw [hpow, mul_one]

lemma gf_general {m : ℕ} (hm : 0 < m) :
    (PowerSeries.mk (fun n => a m (n + 1)) : ℚ⟦X⟧) * ((1 - X) * (2 - (1 + X) ^ m)) =
      -X * (1 + X) ^ (m - 1) + 1 := by
  let S_abs : ℚ⟦X⟧ := PowerSeries.mk fun n => ∑ μ ∈ monomials m (n + 1), absCoeff m (n + 1) μ
  let S_sig : ℚ⟦X⟧ := PowerSeries.mk fun n => ∑ μ ∈ monomials m (n + 1), meanCoeff m (n + 1) μ
  have h2a : (2 : ℚ⟦X⟧) * PowerSeries.mk (fun n => a m (n + 1)) = S_abs + S_sig := by
    ext n
    simp only [S_abs, S_sig, map_add, PowerSeries.coeff_mk]
    rw [show (2 : ℚ⟦X⟧) = C 2 by rw [map_ofNat], PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact two_mul_a hm (Nat.succ_pos n)
  have h1 := S_abs_eq hm
  have h2 := S_sig_eq hm
  have hm_eq : m = (m - 1) + 1 := by omega
  have h2ne : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℚ)) h
    rw [map_ofNat, map_zero] at this
    norm_num at this
  apply mul_left_cancel₀ h2ne
  calc (2 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => a m (n + 1)) * ((1 - X) * (2 - (1 + X) ^ m)))
      = ((2 : ℚ⟦X⟧) * PowerSeries.mk (fun n => a m (n + 1))) * ((1 - X) * (2 - (1 + X) ^ m)) := by
        ring
    _ = (S_abs + S_sig) * ((1 - X) * (2 - (1 + X) ^ m)) := by rw [h2a]
    _ = (1 - X) * ((2 - (1 + X) ^ m) * S_abs) + (2 - (1 + X) ^ m) * ((1 - X) * S_sig) := by ring
    _ = (1 - X) * (1 + X) ^ (m - 1) + (2 - (1 + X) ^ m) * 1 := by rw [h1, h2]
    _ = (1 - X) * (1 + X) ^ (m - 1) + (2 - (1 + X) ^ ((m - 1) + 1)) := by rw [← hm_eq, mul_one]
    _ = 2 * (-X * (1 + X) ^ (m - 1) + 1) := by rw [pow_succ]; ring

lemma denom_eq :
    (X ^ 2 * (X ^ 6 + 6 * X ^ 5 + 14 * X ^ 4 + 14 * X ^ 3 - 14 * X - 14) - 8 * X + 1 : ℚ⟦X⟧) =
      (1 - X) * (2 - (1 + X) ^ 7) := by
  ring

lemma gf_seven :
    (PowerSeries.mk (fun n => a 7 (n + 1)) : ℚ⟦X⟧) *
        (X ^ 2 * (X ^ 6 + 6 * X ^ 5 + 14 * X ^ 4 + 14 * X ^ 3 - 14 * X - 14) - 8 * X + 1) =
      -X * (X + 1) ^ 6 + 1 := by
  rw [denom_eq]
  have h := gf_general (m := 7) (by omega)
  simpa [add_comm] using h

end OMA.A301424Proof

open OMA.A301424Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a301424.main :=
  ⟨gf_seven, denom_eq⟩
