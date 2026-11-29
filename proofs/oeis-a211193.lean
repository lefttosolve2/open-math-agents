import OMAStatements.S_oeis_a211193
import Mathlib

/-!
# Proof of OEIS A211193 (Tebni's congruence)

For `a(n) = n! [x^n] exp((1 + x)^(1 + x) - 1)` and `n > 1`, we show `a(n) ≡ 1 (mod n)`
by proving:
1. `(1 + x)^(1 + x) = (1 + x) * exp(x * log(1 + x))`,
2. Stirling integrality: `m! / j! * [x^m] log(1 + x)^j ∈ ℤ`,
3. `(k - 1)! * [x^k] (1 + x)^(1 + x) ∈ ℤ` for all `k ≥ 1`,
4. `(k - 1)! * [x^k] exp(H) ∈ ℤ` for all `k ≥ 1`, where `H = (1 + x)^(1 + x) - 1 - x`,
   via the wreath-product divisibility `e! * a!^e ∣ (a * e)!` and finite-product induction,
5. Expanding `egf = exp(H) * exp(x)` yields `a(n) = 1 + n * k` for some `k : ℤ`.
-/

namespace OMA.A211193Proof

open PowerSeries OMA.S_oeis_a211193

private def invOneAddX : ℚ⟦X⟧ := mk fun n => (-1 : ℚ) ^ n

private lemma exists_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ x ∈ s, ∃ z : ℤ, f x = z) : ∃ z : ℤ, ∑ x ∈ s, f x = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨z1, hz1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨z2, hz2⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact ⟨z1 + z2, by simp [Finset.sum_insert ha, hz1, hz2]⟩

private lemma constantCoeff_subst_exp {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1 := by
  have hsub : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hsub]
  rw [finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro d hd
    rw [coeff_zero_eq_constantCoeff, map_pow, hf, zero_pow hd, smul_zero]

private lemma derivative_subst_exp {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    d⁄dX ℚ ((exp ℚ).subst f) = (exp ℚ).subst f * d⁄dX ℚ f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp]

private lemma exp_subst_mul_neg {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    (exp ℚ).subst f * (exp ℚ).subst (-f) = 1 := by
  have hnf : constantCoeff (-f) = 0 := by simp [hf]
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_subst_exp hf, derivative_subst_exp hnf,
      map_neg, derivative_one]
    simp only [smul_eq_mul]
    ring
  · rw [map_mul, constantCoeff_subst_exp hf, constantCoeff_subst_exp hnf, map_one, mul_one]

private lemma exp_subst_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f + g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hnf : constantCoeff (-f) = 0 := by simp [hf]
  have hng : constantCoeff (-g) = 0 := by simp [hg]
  have h1 : (exp ℚ).subst (f + g) * (exp ℚ).subst (-f) * (exp ℚ).subst (-g) = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, Derivation.leibniz,
        derivative_subst_exp hfg, derivative_subst_exp hnf, derivative_subst_exp hng,
        map_add, map_neg, map_neg, derivative_one]
      simp only [smul_eq_mul]
      ring
    · rw [map_mul, map_mul, constantCoeff_subst_exp hfg, constantCoeff_subst_exp hnf,
        constantCoeff_subst_exp hng, map_one, mul_one, mul_one]
  calc (exp ℚ).subst (f + g)
      = ((exp ℚ).subst (f + g) * (exp ℚ).subst (-f) * (exp ℚ).subst (-g)) *
          ((exp ℚ).subst f * (exp ℚ).subst g) := by
        calc (exp ℚ).subst (f + g)
            = (exp ℚ).subst (f + g) * ((exp ℚ).subst f * (exp ℚ).subst (-f)) *
                ((exp ℚ).subst g * (exp ℚ).subst (-g)) := by
              rw [exp_subst_mul_neg hf, exp_subst_mul_neg hg, mul_one, mul_one]
          _ = ((exp ℚ).subst (f + g) * (exp ℚ).subst (-f) * (exp ℚ).subst (-g)) *
                ((exp ℚ).subst f * (exp ℚ).subst g) := by ring
    _ = (exp ℚ).subst f * (exp ℚ).subst g := by rw [h1, one_mul]

private lemma constantCoeff_logOnePlus : constantCoeff logOnePlus = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, logOnePlus, coeff_mk]
  simp

private lemma derivative_logOnePlus : d⁄dX ℚ logOnePlus = invOneAddX := by
  ext n
  rw [coeff_derivative, logOnePlus, invOneAddX, coeff_mk, coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hne]
  rw [pow_succ, pow_succ]
  ring

private lemma one_add_X_mul_invOneAddX : (1 + X : ℚ⟦X⟧) * invOneAddX = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_one]
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X,
      zero_mul, add_zero, invOneAddX, constantCoeff_mk]
    simp
  | succ n =>
    simp [invOneAddX, coeff_succ_X_mul, pow_succ]

private lemma exp_subst_logOnePlus : (exp ℚ).subst logOnePlus = 1 + X := by
  have hl : constantCoeff logOnePlus = 0 := constantCoeff_logOnePlus
  have hnl : constantCoeff (-logOnePlus) = 0 := by simp [hl]
  have h1 : (1 + X : ℚ⟦X⟧) * (exp ℚ).subst (-logOnePlus) = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, map_add, derivative_one, derivative_X, zero_add,
        derivative_subst_exp hnl, map_neg, derivative_logOnePlus]
      simp only [smul_eq_mul]
      have : (1 + X : ℚ⟦X⟧) * ((exp ℚ).subst (-logOnePlus) * -invOneAddX) +
          (exp ℚ).subst (-logOnePlus) * 1 =
          (1 - (1 + X) * invOneAddX) * (exp ℚ).subst (-logOnePlus) := by ring
      rw [this, one_add_X_mul_invOneAddX, sub_self, zero_mul]
    · rw [map_mul, map_add, map_one, constantCoeff_X, add_zero, one_mul,
        constantCoeff_subst_exp hnl]
  calc (exp ℚ).subst logOnePlus
      = 1 * (exp ℚ).subst logOnePlus := (one_mul _).symm
    _ = ((1 + X) * (exp ℚ).subst (-logOnePlus)) * (exp ℚ).subst logOnePlus := by rw [h1]
    _ = (1 + X) * ((exp ℚ).subst logOnePlus * (exp ℚ).subst (-logOnePlus)) := by ring
    _ = 1 + X := by rw [exp_subst_mul_neg hl, mul_one]

private lemma powSelf_eq :
    powSelf = (1 + X) * (exp ℚ).subst (X * logOnePlus) := by
  have h1 : (1 + X) * logOnePlus = logOnePlus + X * logOnePlus := by ring
  have hX : constantCoeff (X * logOnePlus) = 0 := by simp
  rw [powSelf, h1, exp_subst_add constantCoeff_logOnePlus hX, exp_subst_logOnePlus]

private lemma stirling_int (j m : ℕ) :
    ∃ z : ℤ, (m.factorial : ℚ) / (j.factorial : ℚ) * coeff m (logOnePlus ^ j) = z := by
  induction j generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨1, by simp⟩
    | succ m => exact ⟨0, by simp [coeff_one]⟩
  | succ j ih =>
    cases m with
    | zero =>
      refine ⟨0, ?_⟩
      rw [coeff_zero_eq_constantCoeff, map_pow, constantCoeff_logOnePlus,
        zero_pow (Nat.succ_ne_zero j)]
      simp
    | succ m =>
      have hderiv : d⁄dX ℚ (logOnePlus ^ (j + 1)) =
          ((j + 1 : ℕ) : ℚ⟦X⟧) * logOnePlus ^ j * invOneAddX := by
        rw [derivative_pow, Nat.add_sub_cancel, derivative_logOnePlus]
      have hcoeff : coeff (m + 1) (logOnePlus ^ (j + 1)) * ((m : ℚ) + 1) =
          ((j : ℚ) + 1) * coeff m (logOnePlus ^ j * invOneAddX) := by
        have h := congrArg (coeff m) hderiv
        rw [coeff_derivative] at h
        rw [h, mul_assoc, show ((j + 1 : ℕ) : ℚ⟦X⟧) = C ((j + 1 : ℕ) : ℚ) by simp, coeff_C_mul]
        push_cast
        ring
      have hrewrite :
          ((m + 1).factorial : ℚ) / ((j + 1).factorial : ℚ) *
            coeff (m + 1) (logOnePlus ^ (j + 1)) =
          (m.factorial : ℚ) / (j.factorial : ℚ) * coeff m (logOnePlus ^ j * invOneAddX) := by
        have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
        have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
        have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        have hstep :
            ((m : ℚ) + 1) * (m.factorial : ℚ) / (((j : ℚ) + 1) * (j.factorial : ℚ)) *
              coeff (m + 1) (logOnePlus ^ (j + 1)) =
            (m.factorial : ℚ) / (((j : ℚ) + 1) * (j.factorial : ℚ)) *
              (coeff (m + 1) (logOnePlus ^ (j + 1)) * ((m : ℚ) + 1)) := by ring
        rw [hstep, hcoeff]
        field_simp
      rw [hrewrite, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      apply exists_int_sum
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      obtain ⟨zi, hzi⟩ := ih i
      have hdvd : i.factorial ∣ m.factorial := Nat.factorial_dvd_factorial him
      set q : ℕ := m.factorial / i.factorial
      have hq : (m.factorial : ℚ) = (q : ℚ) * (i.factorial : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      refine ⟨(q : ℤ) * zi * (-1 : ℤ) ^ (m - i), ?_⟩
      rw [invOneAddX, coeff_mk, hq]
      have : (q : ℚ) * (i.factorial : ℚ) / (j.factorial : ℚ) *
          (coeff i (logOnePlus ^ j) * (-1 : ℚ) ^ (m - i)) =
          (q : ℚ) *
          ((i.factorial : ℚ) / (j.factorial : ℚ) * coeff i (logOnePlus ^ j)) *
          (-1 : ℚ) ^ (m - i) := by ring
      rw [this, hzi]
      push_cast
      ring

private lemma coeff_exp_subst_X_mul_logOnePlus (n : ℕ) :
    coeff n ((exp ℚ).subst (X * logOnePlus)) =
    ∑ j ∈ Finset.range (n + 1),
      (1 / (j.factorial : ℚ)) * coeff (n - j) (logOnePlus ^ j) := by
  have hsub : HasSubst (X * logOnePlus) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, mul_pow,
      coeff_X_pow_mul']
    simp [hjn]
  · intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    apply hj
    rw [mul_pow, coeff_X_pow_mul']
    have hnot : ¬ j ≤ n := by omega
    simp [hnot]

private lemma exp_subst_X_mul_log_int_all (m : ℕ) :
    ∃ z : ℤ, (m.factorial : ℚ) * coeff m ((exp ℚ).subst (X * logOnePlus)) = z := by
  rw [coeff_exp_subst_X_mul_logOnePlus, Finset.mul_sum]
  apply exists_int_sum
  intro j hj
  have hdvd : (m - j).factorial ∣ m.factorial := Nat.factorial_dvd_factorial (Nat.sub_le m j)
  set q : ℕ := m.factorial / (m - j).factorial
  have hq : (m.factorial : ℚ) = (q : ℚ) * ((m - j).factorial : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  obtain ⟨z, hz⟩ := stirling_int j (m - j)
  refine ⟨(q : ℤ) * z, ?_⟩
  rw [hq]
  have : (q : ℚ) * ((m - j).factorial : ℚ) *
      (1 / (j.factorial : ℚ) * coeff (m - j) (logOnePlus ^ j)) =
      (q : ℚ) *
      (((m - j).factorial : ℚ) / (j.factorial : ℚ) * coeff (m - j) (logOnePlus ^ j)) := by ring
  rw [this, hz]
  push_cast
  ring

private lemma exp_subst_X_mul_log_int_pred (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℤ, ((k - 1).factorial : ℚ) * coeff k ((exp ℚ).subst (X * logOnePlus)) = z := by
  rw [coeff_exp_subst_X_mul_logOnePlus, Finset.mul_sum]
  apply exists_int_sum
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases eq_or_ne j 0 with rfl | hj0
  · refine ⟨0, ?_⟩
    have hk0 : k ≠ 0 := by omega
    simp [coeff_one, hk0]
  · have hle : k - j ≤ k - 1 := by omega
    have hdvd : (k - j).factorial ∣ (k - 1).factorial := Nat.factorial_dvd_factorial hle
    set q : ℕ := (k - 1).factorial / (k - j).factorial
    have hq : ((k - 1).factorial : ℚ) = (q : ℚ) * ((k - j).factorial : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    obtain ⟨z, hz⟩ := stirling_int j (k - j)
    refine ⟨(q : ℤ) * z, ?_⟩
    rw [hq]
    have : (q : ℚ) * ((k - j).factorial : ℚ) *
        (1 / (j.factorial : ℚ) * coeff (k - j) (logOnePlus ^ j)) =
        (q : ℚ) *
        (((k - j).factorial : ℚ) / (j.factorial : ℚ) * coeff (k - j) (logOnePlus ^ j)) := by ring
    rw [this, hz]
    push_cast
    ring

private lemma powSelf_int_pred (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℤ, ((k - 1).factorial : ℚ) * coeff k powSelf = z := by
  rw [powSelf_eq, add_mul, one_mul, map_add]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, coeff_succ_X_mul, mul_add]
  obtain ⟨z1, hz1⟩ := exp_subst_X_mul_log_int_pred (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hz1
  obtain ⟨z2, hz2⟩ := exp_subst_X_mul_log_int_all m
  exact ⟨z1 + z2, by rw [hz1, hz2]; push_cast; ring⟩

private lemma constantCoeff_powSelf : constantCoeff powSelf = 1 := by
  rw [powSelf]
  exact constantCoeff_subst_exp (by simp [constantCoeff_logOnePlus])

private lemma coeff_one_powSelf : coeff 1 powSelf = 1 := by
  rw [powSelf_eq, add_mul, one_mul, map_add, coeff_succ_X_mul,
    coeff_exp_subst_X_mul_logOnePlus, coeff_exp_subst_X_mul_logOnePlus]
  simp [Finset.sum_range_succ, coeff_one, coeff_zero_eq_constantCoeff, constantCoeff_logOnePlus]

private lemma wreath_dvd (a e : ℕ) (ha : 1 ≤ a) :
    e.factorial * a.factorial ^ e ∣ (a * e).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : (a - 1).factorial * (a * e).factorial ∣ (a - 1 + a * e).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add (a - 1) (a * e)
    have h2 : a * (e + 1) = (a - 1 + a * e) + 1 := by
      have : a * (e + 1) = a * e + a := by ring
      omega
    have h3 : (a * (e + 1)).factorial = a * (e + 1) * (a - 1 + a * e).factorial := by
      rw [h2, Nat.factorial_succ]
    have h4 : (e + 1).factorial * a.factorial ^ (e + 1) =
        a * (e + 1) * ((a - 1).factorial * (e.factorial * a.factorial ^ e)) := by
      have haf : a.factorial = a * (a - 1).factorial := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
        rw [show (a - 1) + 1 = a by omega]
      rw [Nat.factorial_succ, pow_succ, haf]
      ring
    rw [h3, h4]
    refine mul_dvd_mul_left (a * (e + 1)) ?_
    exact dvd_trans (mul_dvd_mul_left (a - 1).factorial ih) h1

private lemma coeff_pow_eq_of_coeff_eq_le {f g : ℚ⟦X⟧} {k : ℕ}
    (hfg : ∀ i ≤ k, coeff i f = coeff i g) (d : ℕ) :
    ∀ i ≤ k, coeff i (f ^ d) = coeff i (g ^ d) := by
  induction d with
  | zero => intros; simp
  | succ d ih =>
    intro i hi
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : j ≤ k := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hi
    have hj2 : i - j ≤ k := le_trans (Nat.sub_le i j) hi
    rw [ih j hj1, hfg (i - j) hj2]

private lemma coeff_exp_subst_eq_of_coeff_eq_le {f g : ℚ⟦X⟧} {k : ℕ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hfg : ∀ i ≤ k, coeff i f = coeff i g) :
    coeff k ((exp ℚ).subst f) = coeff k ((exp ℚ).subst g) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  refine finsum_congr fun d => ?_
  rw [coeff_pow_eq_of_coeff_eq_le hfg d k le_rfl]

private lemma coeff_exp_subst_C_mul_X_pow (r : ℚ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    coeff n ((exp ℚ).subst (C r * X ^ m)) =
    if m ∣ n then r ^ (n / m) / ((n / m).factorial : ℚ) else 0 := by
  have hsub : HasSubst (C r * X ^ m) := by
    apply HasSubst.of_constantCoeff_zero'
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  rw [coeff_subst' hsub]
  have hterm : ∀ d : ℕ,
      coeff d (exp ℚ) • coeff n ((C r * X ^ m) ^ d) =
      if n = m * d then r ^ d / (d.factorial : ℚ) else 0 := by
    intro d
    rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
      mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  split_ifs with hdvd
  · rw [finsum_eq_single _ (n / m)]
    · rw [if_pos (Nat.mul_div_cancel' hdvd).symm]
    · intro d hd
      rw [if_neg]
      intro heq
      apply hd
      have : d = n / m := by
        rw [heq, Nat.mul_div_cancel_left d (by omega)]
      exact this
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg]
    intro heq
    exact hdvd ⟨d, heq⟩

private lemma exp_subst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf : ∀ x ∈ s, constantCoeff (f x) = 0) :
    (exp ℚ).subst (∑ x ∈ s, f x) = ∏ x ∈ s, (exp ℚ).subst (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    ext n
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero' (by simp))]
    cases n with
    | zero =>
      rw [finsum_eq_single _ 0]
      · simp [coeff_exp]
      · intro d hd; simp [zero_pow hd]
    | succ n =>
      rw [coeff_one, if_neg (Nat.succ_ne_zero n)]
      rw [finsum_eq_zero_of_forall_eq_zero]
      intro d
      cases d with
      | zero => simp [coeff_one]
      | succ d => simp [zero_pow (Nat.succ_ne_zero d)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : constantCoeff (f a) = 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : constantCoeff (∑ x ∈ s, f x) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [exp_subst_add ha0 hs0, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private lemma pred_int_mul {P Q : ℚ⟦X⟧}
    (hP0 : constantCoeff P = 1) (hQ0 : constantCoeff Q = 1)
    (hP : ∀ n, 1 ≤ n → ∃ z : ℤ, ((n - 1).factorial : ℚ) * coeff n P = z)
    (hQ : ∀ n, 1 ≤ n → ∃ z : ℤ, ((n - 1).factorial : ℚ) * coeff n Q = z) :
    ∀ n, 1 ≤ n → ∃ z : ℤ, ((n - 1).factorial : ℚ) * coeff n (P * Q) = z := by
  intro n hn
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply exists_int_sum
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨z, hz⟩ := hQ n hn
    refine ⟨z, ?_⟩
    rw [Nat.sub_zero, coeff_zero_eq_constantCoeff, hP0, one_mul, hz]
  · by_cases hin' : i = n
    · subst hin'
      obtain ⟨z, hz⟩ := hP i hn
      refine ⟨z, ?_⟩
      rw [Nat.sub_self, coeff_zero_eq_constantCoeff, hQ0, mul_one, hz]
    · have hi1 : 1 ≤ i := by omega
      have hni1 : 1 ≤ n - i := by omega
      obtain ⟨z1, hz1⟩ := hP i hi1
      obtain ⟨z2, hz2⟩ := hQ (n - i) hni1
      have hdvd1 : (i - 1).factorial * (n - i - 1).factorial ∣
          ((i - 1) + (n - i - 1)).factorial :=
        Nat.factorial_mul_factorial_dvd_factorial_add (i - 1) (n - i - 1)
      have hdvd2 : ((i - 1) + (n - i - 1)).factorial ∣ (n - 1).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hdvd : (i - 1).factorial * (n - i - 1).factorial ∣ (n - 1).factorial :=
        dvd_trans hdvd1 hdvd2
      set q : ℕ := (n - 1).factorial / ((i - 1).factorial * (n - i - 1).factorial)
      have hq : ((n - 1).factorial : ℚ) =
          (q : ℚ) * (((i - 1).factorial : ℚ) * ((n - i - 1).factorial : ℚ)) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      refine ⟨(q : ℤ) * z1 * z2, ?_⟩
      rw [hq]
      have : (q : ℚ) * (((i - 1).factorial : ℚ) * ((n - i - 1).factorial : ℚ)) *
          (coeff i P * coeff (n - i) Q) =
          (q : ℚ) * (((i - 1).factorial : ℚ) * coeff i P) *
          (((n - i - 1).factorial : ℚ) * coeff (n - i) Q) := by ring
      rw [this, hz1, hz2]
      push_cast
      ring

private lemma pred_int_single_factor (m : ℕ) (hm : 2 ≤ m) (c : ℤ) :
    ∀ n, 1 ≤ n →
      ∃ z : ℤ, ((n - 1).factorial : ℚ) *
        coeff n ((exp ℚ).subst (C ((c : ℚ) / ((m - 1).factorial : ℚ)) * X ^ m)) = z := by
  intro n hn
  rw [coeff_exp_subst_C_mul_X_pow _ m (by omega) n]
  split_ifs with hdvd
  · set e : ℕ := n / m
    have hme : m * e = n := Nat.mul_div_cancel' hdvd
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · rw [he0, mul_zero] at hme
        omega
      · exact hepos
    have hw1 : e.factorial * (m - 1).factorial ^ e ∣ ((m - 1) * e).factorial :=
      wreath_dvd (m - 1) e (by omega)
    have hle : (m - 1) * e ≤ n - 1 := by
      have : (m - 1) * e + e = m * e := by
        cases m with
        | zero => omega
        | succ m => simp [add_mul]
      omega
    have hw : e.factorial * (m - 1).factorial ^ e ∣ (n - 1).factorial :=
      dvd_trans hw1 (Nat.factorial_dvd_factorial hle)
    set q : ℕ := (n - 1).factorial / (e.factorial * (m - 1).factorial ^ e)
    have hq : ((n - 1).factorial : ℚ) =
        (q : ℚ) * ((e.factorial : ℚ) * ((m - 1).factorial : ℚ) ^ e) := by
      exact_mod_cast (Nat.div_mul_cancel hw).symm
    have hne1 : (e.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)
    have hne2 : ((m - 1).factorial : ℚ) ^ e ≠ 0 :=
      pow_ne_zero e (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1)))
    refine ⟨(q : ℤ) * c ^ e, ?_⟩
    rw [hq, div_pow]
    have : (q : ℚ) * ((e.factorial : ℚ) * ((m - 1).factorial : ℚ) ^ e) *
        ((c : ℚ) ^ e / ((m - 1).factorial : ℚ) ^ e / (e.factorial : ℚ)) =
        (q : ℚ) * (c : ℚ) ^ e := by
      field_simp
    rw [this]
    push_cast
    ring
  · exact ⟨0, by simp⟩

private noncomputable def H : ℚ⟦X⟧ := powSelf - 1 - X

private lemma coeff_zero_H : coeff 0 H = 0 := by
  rw [H, coeff_zero_eq_constantCoeff, map_sub, map_sub, constantCoeff_powSelf,
    map_one, constantCoeff_X]
  ring

private lemma constantCoeff_H : constantCoeff H = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_H]

private lemma coeff_one_H : coeff 1 H = 0 := by
  rw [H, map_sub, map_sub, coeff_one_powSelf, coeff_one, coeff_X]
  simp

private lemma coeff_H_int_pred (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℤ, coeff m H = (c : ℚ) / ((m - 1).factorial : ℚ) := by
  obtain ⟨c, hc⟩ := powSelf_int_pred m (by omega)
  refine ⟨c, ?_⟩
  have hHm : coeff m H = coeff m powSelf := by
    rw [H, map_sub, map_sub, coeff_one, coeff_X]
    have h0 : m ≠ 0 := by omega
    have h1 : m ≠ 1 := by omega
    simp [h0, h1]
  rw [hHm]
  have hne : ((m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  exact eq_div_iff_mul_eq hne |>.mpr (by rw [mul_comm, hc])

private lemma exp_subst_H_int_pred (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℤ, ((k - 1).factorial : ℚ) * coeff k ((exp ℚ).subst H) = z := by
  set Htrunc : ℚ⟦X⟧ := ∑ m ∈ Finset.Icc 2 k, C (coeff m H) * X ^ m
  have hHtrunc0 : constantCoeff Htrunc = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  have hagree : ∀ i ≤ k, coeff i H = coeff i Htrunc := by
    intro i hi
    rw [map_sum]
    simp_rw [coeff_C_mul, coeff_X_pow]
    by_cases hi2 : 2 ≤ i
    · have himem : i ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hi2, hi⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hmi
        simp [Ne.symm hmi]
      · intro hnot; exact absurd himem hnot
    · have hzero : ∑ m ∈ Finset.Icc 2 k, coeff m H * (if i = m then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hne : i ≠ m := by omega
        simp [hne]
      rw [hzero]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact coeff_zero_H
      · exact coeff_one_H
  rw [coeff_exp_subst_eq_of_coeff_eq_le constantCoeff_H hHtrunc0 hagree]
  have hprod : (exp ℚ).subst Htrunc =
      ∏ m ∈ Finset.Icc 2 k, (exp ℚ).subst (C (coeff m H) * X ^ m) := by
    apply exp_subst_finset_sum
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  rw [hprod]
  have hgen : ∀ S : Finset ℕ, (∀ m ∈ S, 2 ≤ m) →
      constantCoeff (∏ m ∈ S, (exp ℚ).subst (C (coeff m H) * X ^ m)) = 1 ∧
      ∀ n, 1 ≤ n →
        ∃ z : ℤ, ((n - 1).factorial : ℚ) *
          coeff n (∏ m ∈ S, (exp ℚ).subst (C (coeff m H) * X ^ m)) = z := by
    intro S hS
    classical
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp, fun n hn => ⟨0, by simp [coeff_one, show n ≠ 0 by omega]⟩⟩
    | insert m S hmS ih =>
      have hm2 : 2 ≤ m := hS m (Finset.mem_insert_self m S)
      obtain ⟨hS0, hSint⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      have hm0 : constantCoeff ((exp ℚ).subst (C (coeff m H) * X ^ m)) = 1 := by
        apply constantCoeff_subst_exp
        rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
      obtain ⟨c, hc⟩ := coeff_H_int_pred m hm2
      have hmint : ∀ n, 1 ≤ n →
          ∃ z : ℤ, ((n - 1).factorial : ℚ) *
            coeff n ((exp ℚ).subst (C (coeff m H) * X ^ m)) = z := by
        rw [hc]
        exact pred_int_single_factor m hm2 c
      rw [Finset.prod_insert hmS]
      exact ⟨by rw [map_mul, hm0, hS0, mul_one], pred_int_mul hm0 hS0 hmint hSint⟩
  exact (hgen (Finset.Icc 2 k) (fun m hm => (Finset.mem_Icc.mp hm).1)).2 k hk

theorem main_proof : ∀ n : ℕ, 1 < n → ∃ k : ℤ, a n = 1 + (n : ℚ) * k := by
  intro n hn
  have hegf : egf = (exp ℚ).subst H * exp ℚ := by
    have hsplit : powSelf - 1 = H + X := by rw [H]; ring
    rw [egf, hsplit, exp_subst_add constantCoeff_H constantCoeff_X, X_subst]
  rw [a, hegf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', mul_add]
  have h0 : (n.factorial : ℚ) * (coeff 0 ((exp ℚ).subst H) * coeff (n - 0) (exp ℚ)) = 1 := by
    rw [Nat.sub_zero, coeff_zero_eq_constantCoeff, constantCoeff_subst_exp constantCoeff_H,
      one_mul, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  rw [add_comm, h0, Finset.mul_sum]
  have hsum : ∃ z : ℤ,
      ∑ k ∈ Finset.range n,
        (n.factorial : ℚ) * (coeff (k + 1) ((exp ℚ).subst H) * coeff (n - (k + 1)) (exp ℚ)) =
      (n : ℚ) * z := by
    have hterm : ∀ k ∈ Finset.range n,
        ∃ z : ℤ,
          (n.factorial : ℚ) * (coeff (k + 1) ((exp ℚ).subst H) * coeff (n - (k + 1)) (exp ℚ)) =
          (n : ℚ) * z := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      obtain ⟨z, hz⟩ := exp_subst_H_int_pred (k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hz
      have hdvd : k.factorial * (n - 1 - k).factorial ∣ (n - 1).factorial := by
        have h1 := Nat.factorial_mul_factorial_dvd_factorial_add k (n - 1 - k)
        rwa [show k + (n - 1 - k) = n - 1 by omega] at h1
      set q : ℕ := (n - 1).factorial / (k.factorial * (n - 1 - k).factorial)
      have hq : (n.factorial : ℚ) =
          (n : ℚ) * (q : ℚ) * ((k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ)) := by
        have hnf : n.factorial = n * (n - 1).factorial := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
          rw [show (n - 1) + 1 = n by omega]
        have hdiv : q * (k.factorial * (n - 1 - k).factorial) = (n - 1).factorial :=
          Nat.div_mul_cancel hdvd
        have : n.factorial = n * q * (k.factorial * (n - 1 - k).factorial) := by
          rw [hnf, ← hdiv]; ring
        exact_mod_cast this
      refine ⟨(q : ℤ) * z, ?_⟩
      rw [show n - (k + 1) = n - 1 - k by omega, coeff_exp, Algebra.algebraMap_self,
        RingHom.id_apply, hq]
      have hne : ((n - 1 - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - k))
      have hcalc :
          (n : ℚ) * (q : ℚ) * ((k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ)) *
            (coeff (k + 1) ((exp ℚ).subst H) * (1 / ((n - 1 - k).factorial : ℚ))) =
          (n : ℚ) * ((q : ℚ) * ((k.factorial : ℚ) * coeff (k + 1) ((exp ℚ).subst H))) := by
        field_simp
      rw [hcalc, hz]
      push_cast
      ring
    choose f hf using hterm
    refine ⟨∑ k ∈ Finset.range n, if hk : k ∈ Finset.range n then f k hk else 0, ?_⟩
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [dif_pos hk, hf k hk]
  obtain ⟨k, hk⟩ := hsum
  exact ⟨k, by rw [hk]⟩

end OMA.A211193Proof

open OMA.A211193Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a211193.main :=
  main_proof
