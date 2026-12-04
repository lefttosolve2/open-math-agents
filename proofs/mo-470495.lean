import OMAStatements.S_mo_470495

namespace OMA.X_mo_470495

open scoped ENNReal BigOperators
open Finset Nat ArithmeticFunction

private noncomputable def W (s : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (n : ℝ)^s)

private theorem W_zero {s : ℝ} (hs : s ≠ 0) : W s 0 = 0 := by
  simp [W, Real.zero_rpow hs]

private theorem W_mul (s : ℝ) (a b : ℕ) : W s (a*b) = W s a * W s b := by
  rw [W, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  rw [show (1 : ℝ)/((a:ℝ)^s*(b:ℝ)^s) = (1/(a:ℝ)^s)*(1/(b:ℝ)^s) by
    rw [one_div, mul_inv_rev, one_div, one_div, mul_comm]]
  exact ENNReal.ofReal_mul (by positivity)

private theorem W_dilate (s : ℝ) (p a b : ℕ) :
    W (s*a) (p^b) = W s (p^(a*b)) := by
  unfold W
  congr 2
  push_cast
  rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ p),
    ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ p)]
  congr 1
  push_cast
  ring

private theorem zeta_sum {s : ℝ} (hs : 1 < s) :
    ENNReal.ofReal (riemannZeta (s : ℂ)).re = ∑' n, W s n := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ)^s) :=
    Real.summable_one_div_nat_rpow.mpr hs
  unfold W
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
  congr 1
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs)]
  have hterm (n : ℕ) : (1:ℂ)/(n:ℂ)^(s:ℂ) = ((1/(n:ℝ)^s : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
  simp_rw [hterm]
  change (∑' n : ℕ, Complex.ofRealCLM (1 / (n : ℝ)^s)).re = _
  rw [← Complex.ofRealCLM.map_tsum hsum]
  rfl

private theorem W_sum_finite {s : ℝ} (hs : 1 < s) : (∑' n, W s n) ≠ ⊤ := by
  rw [← zeta_sum hs]
  exact ENNReal.ofReal_ne_top

private noncomputable def pp (n : ℕ) : ℕ := if IsPrimePow n then 1 else 0

private theorem sum_pp (n : ℕ) : (∑ d ∈ n.divisors, pp d) = cardFactors n := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p k hp
    rw [Nat.sum_divisors_prime_pow hp, cardFactors_apply_prime_pow hp,
      Finset.sum_range_succ', pow_zero]
    simp [pp, isPrimePow_pow_iff, hp.prime.isPrimePow, not_isPrimePow_one]
  · intro a b ha hb hcop hA hB
    simp only [pp, ← Finset.sum_filter] at hA hB ⊢
    rw [Nat.mul_divisors_filter_prime_pow hcop, Finset.filter_union,
      Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hcop), hA, hB,
      cardFactors_mul (by omega) (by omega)]

private theorem sum_antidiagonal (F : ℕ × ℕ → ℝ≥0∞)
    (h0 : ∀ a, a.1 * a.2 = 0 → F a = 0) :
    (∑' a : ℕ × ℕ, F a) = ∑' n : ℕ, ∑ a ∈ n.divisorsAntidiagonal, F a := by
  rw [← ENNReal.tsum_fiberwise F (fun a => a.1*a.2)]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [Nat.divisorsAntidiagonal_zero, Finset.sum_empty]
    have he (a : ↥((fun a : ℕ × ℕ => a.1*a.2) ⁻¹' {0})) : F a.val = 0 :=
      h0 a.val a.property
    simp_rw [he, tsum_zero]
  · have he : ((fun a : ℕ × ℕ => a.1*a.2) ⁻¹' {n}) =
        (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
      ext a
      simp [Nat.mem_divisorsAntidiagonal, hn]
    calc
      _ = ∑' a : ↥(n.divisorsAntidiagonal), F a.val :=
        (Equiv.setCongr he).tsum_eq _
      _ = _ := Finset.tsum_subtype _ _

private theorem left_factor {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, ENNReal.ofReal ((cardFactors n : ℝ) / (n : ℝ)^s)) =
      (∑' n, W s n) * ∑' n, (pp n : ℝ≥0∞)*W s n := by
  rw [← ENNReal.tsum_mul_left]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [← ENNReal.tsum_prod, sum_antidiagonal _ (by
    rintro ⟨a,b⟩ h
    change a*b = 0 at h
    rcases Nat.mul_eq_zero.mp h with rfl | rfl <;>
      simp [W_zero (by linarith : s ≠ 0)])]
  apply tsum_congr
  intro n
  rw [show (∑ a ∈ n.divisorsAntidiagonal, W s a.2 * ((pp a.1 : ℝ≥0∞)*W s a.1)) =
      (∑ a ∈ n.divisorsAntidiagonal, (pp a.1 : ℝ≥0∞)) * W s n by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ab hab
    rw [← mul_left_comm, mul_comm (W s ab.2), ← W_mul, (Nat.mem_divisorsAntidiagonal.mp hab).1]]
  rw [Nat.sum_divisorsAntidiagonal (f := fun a _ => (pp a : ℝ≥0∞)), ← Nat.cast_sum, sum_pp, W,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

private theorem weight_primes (s : ℝ) :
    (∑' n, (pp n : ℝ≥0∞) * W s n) =
      ∑' p : Nat.Primes, ∑' k : ℕ, W s ((p : ℕ)^(k+1)) := by
  simp only [pp, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  have he (n : ℕ) : (if IsPrimePow n then W s n else 0) =
      ({n : ℕ | IsPrimePow n} : Set ℕ).indicator (W s) n := by
    classical
    by_cases h : IsPrimePow n <;> simp [h, Set.indicator]
  simp_rw [he]
  rw [← _root_.tsum_subtype (s := {n : ℕ | IsPrimePow n}) (W s)]
  change (∑' n : {n : ℕ // IsPrimePow n}, W s n.val) = _
  rw [← Nat.Primes.prodNatEquiv.tsum_eq, ENNReal.tsum_prod']
  rfl

private theorem prime_log {s : ℝ} (hs : 1 < s) :
    ENNReal.ofReal (Real.log (riemannZeta (s : ℂ)).re) =
      ∑' p : Nat.Primes, ∑' k : ℕ, ENNReal.ofReal (1/(k+1 : ℝ)) * W s ((p:ℕ)^(k+1)) := by
  let f (n : ℕ) : ℝ := vonMangoldt n / ((n : ℝ)^s * Real.log n)
  have hnonneg (n : ℕ) : 0 ≤ f n := by
    exact div_nonneg vonMangoldt_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
  have hf : Summable f := Summable.of_nonneg_of_le hnonneg (fun n => by
    rcases n with _ | _ | n
    · simp [f, Real.zero_rpow (show s ≠ 0 by linarith)]
    · simp [f]
    · have hlog : 0 < Real.log ((n+2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n+2 by omega))
      calc
        f (n+2) = (vonMangoldt (n+2) / Real.log ((n+2 : ℕ) : ℝ)) / ((n+2 : ℕ) : ℝ)^s := by
          simp only [f, div_div, mul_comm]
        _ ≤ 1 / ((n+2 : ℕ) : ℝ)^s := div_le_div_of_nonneg_right
          ((div_le_one hlog).mpr vonMangoldt_le_log) (by positivity))
    (Real.summable_one_div_nat_rpow.mpr hs)
  rw [log_riemannZeta_eq hs]
  change ENNReal.ofReal (∑' n, f n) = _
  rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hf]
  have hrestrict : (∑' n, ENNReal.ofReal (f n)) =
      ∑' n : {n : ℕ // IsPrimePow n}, ENNReal.ofReal (f n.val) := by
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun n : ℕ => ENNReal.ofReal (f n))
      (s := {n | IsPrimePow n})
    intro n hn
    by_contra! hh
    exact hn (by simp [f, vonMangoldt_eq_zero_iff.mpr hh])
  rw [hrestrict, ← Nat.Primes.prodNatEquiv.tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro p
  apply tsum_congr
  intro k
  simp only [Nat.Primes.coe_prodNatEquiv_apply, f, W]
  rw [← ENNReal.ofReal_mul (show 0 ≤ (1 / (↑k + 1) : ℝ) by positivity)]
  congr 1
  rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime p.property, Nat.cast_pow, Real.log_pow]
  have hp := p.property.log_ne_zero
  have hn : ((p : ℕ) : ℝ) ^ (k+1) ≠ 0 := by
    have : 0 < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.pos
    positivity
  push_cast
  field_simp

private theorem shift_sum (f : ℕ → ℝ≥0∞) (hf : f 0 = 0) :
    (∑' n, f (n+1)) = ∑' n, f n := by
  have he : ∑' n, f n = f 0 + ∑' n, f (n+1) := tsum_eq_zero_add' ENNReal.summable
  rw [hf, zero_add] at he
  exact he.symm

private noncomputable def totWeight (s : ℝ) (p : ℕ) (ab : ℕ × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.totient ab.1 : ℝ)/ab.1) *
    ENNReal.ofReal (1/(ab.2 : ℝ)) * W s (p^(ab.1*ab.2))

private theorem totWeight_zero (s : ℝ) (p : ℕ) (ab : ℕ × ℕ)
    (h : ab.1*ab.2 = 0) : totWeight s p ab = 0 := by
  rcases ab with ⟨a,b⟩
  change a*b = 0 at h
  rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp [totWeight]

private theorem totWeight_fiber (s : ℝ) (p n : ℕ) :
    (∑ ab ∈ n.divisorsAntidiagonal, totWeight s p ab) =
      if n = 0 then 0 else W s (p^n) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [if_neg hn]
  have he (ab : ℕ × ℕ) (hab : ab ∈ n.divisorsAntidiagonal) :
      totWeight s p ab = ENNReal.ofReal ((Nat.totient ab.1 : ℝ)/n) * W s (p^n) := by
    have hm := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hm' : (ab.1 : ℝ)*ab.2 = (n:ℝ) := by exact_mod_cast hm
    unfold totWeight
    rw [← ENNReal.ofReal_mul (show 0 ≤ ((Nat.totient ab.1 : ℝ)/ab.1) by positivity), hm]
    congr 2
    calc
      _ = ((Nat.totient ab.1 : ℝ) * 1) / ((ab.1 : ℝ) * ab.2) := div_mul_div_comm _ _ _ _
      _ = _ := by rw [mul_one, hm']
  rw [Finset.sum_congr rfl he, ← Finset.sum_mul,
    Nat.sum_divisorsAntidiagonal (f := fun a _ => ENNReal.ofReal ((Nat.totient a : ℝ)/n)),
    ← ENNReal.ofReal_sum_of_nonneg
    (fun d _ => by positivity), ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_totient]
  rw [div_self (by exact_mod_cast hn), ENNReal.ofReal_one, one_mul]

private theorem totWeight_sum (s : ℝ) (p : ℕ) :
    (∑' a : ℕ, ∑' b : ℕ, totWeight s p (a+1,b+1)) = ∑' k : ℕ, W s (p^(k+1)) := by
  have hz1 (a : ℕ) : totWeight s p (a,0) = 0 := totWeight_zero s p _ (mul_zero _)
  have hz2term (b : ℕ) : totWeight s p (0,b) = 0 := totWeight_zero s p _ (zero_mul _)
  have hz2 : (∑' b : ℕ, totWeight s p (0,b)) = 0 := by simp_rw [hz2term, tsum_zero]
  have hshift (a : ℕ) := shift_sum (fun b => totWeight s p (a,b)) (hz1 a)
  simp_rw [hshift]
  rw [shift_sum (fun a => ∑' b : ℕ, totWeight s p (a,b)) hz2, ← ENNReal.tsum_prod',
    sum_antidiagonal _ (totWeight_zero s p)]
  simp_rw [totWeight_fiber]
  have he := shift_sum (fun n => if n = 0 then 0 else W s (p^n)) (by simp)
  simpa only [Nat.add_one_ne_zero, if_false] using he.symm

private theorem totient_log {s : ℝ} (hs : 1 < s) :
    (∑' m : ℕ, ENNReal.ofReal
      ((Nat.totient (m+1) : ℝ)/(m+1) * Real.log (riemannZeta ((s*(m+1) : ℝ) : ℂ)).re)) =
      ∑' p : Nat.Primes, ∑' k : ℕ, W s ((p:ℕ)^(k+1)) := by
  calc
    _ = ∑' m : ℕ, ∑' p : Nat.Primes, ∑' k : ℕ, totWeight s (p:ℕ) (m+1,k+1) := by
      apply tsum_congr
      intro m
      have hs' : 1 < s * ((m : ℝ)+1) := by
        have h : 0 ≤ s * (m : ℝ) := mul_nonneg (by linarith) (by positivity)
        nlinarith
      rw [ENNReal.ofReal_mul (by positivity), prime_log hs']
      simp only [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro p
      apply tsum_congr
      intro k
      rw [totWeight, ← mul_assoc]
      have hW := W_dilate s (p : ℕ) (m+1) (k+1)
      push_cast at hW ⊢
      rw [hW]
    _ = ∑' p : Nat.Primes, ∑' m : ℕ, ∑' k : ℕ, totWeight s (p:ℕ) (m+1,k+1) :=
      ENNReal.tsum_comm
    _ = _ := tsum_congr fun p => totWeight_sum s p.val

private theorem solve (s : ℝ) (hs : 1 < s) :
    ((∑' n : ℕ, ENNReal.ofReal ((cardFactors n : ℝ) / (n : ℝ)^s)) =
      ENNReal.ofReal (riemannZeta (s : ℂ)).re *
        ∑' k : ℕ, ENNReal.ofReal
          ((Nat.totient (k + 1) : ℝ) / (k + 1) *
            Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)) ∧
    (∑' n : ℕ, ENNReal.ofReal ((cardFactors n : ℝ) / (n : ℝ)^s)) ≠ ⊤ := by
  rw [left_factor hs]
  constructor
  · rw [zeta_sum hs, totient_log hs, weight_primes]
  · apply ENNReal.mul_ne_top (W_sum_finite hs)
    apply ne_top_of_le_ne_top (W_sum_finite hs)
    apply ENNReal.tsum_le_tsum
    intro n
    by_cases h : IsPrimePow n <;> simp [pp,h]

end OMA.X_mo_470495

open OMA.X_mo_470495 in
theorem OMA.solution : type_of% @OMA.S_mo_470495.main := by
  exact solve
