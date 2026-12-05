import OMAStatements.S_mo_470495

/-!
# Proof for MathOverflow 470495

For real `s > 1`, we express `Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re` via the Euler
product over `Nat.Primes` and the Taylor series of `-Real.log (1 - p ^ (-s * (k + 1)))`.
Reindexing the `(k, j)` double sum by `m + 1 = (k + 1) * (j + 1)` and applying `Nat.sum_totient`
collapses the second factor on the right-hand side to `∑' p : Nat.Primes, ∑' m : ℕ, p ^ (-(m + 1) * s)`.
Multiplying by `(riemannZeta (s : ℂ)).re = ∑' r : ℕ, (r + 1) ^ (-s)` and grouping triples
`(r, p, m)` by `n = (r + 1) * p ^ (m + 1)` yields `ArithmeticFunction.cardFactors n / n ^ s`
term-by-term in `ENNReal`, and comparison with `∑' p, p ^ (-s)` gives finiteness.
-/

open scoped ENNReal

namespace OMA.S_mo_470495_Proof

private lemma ofReal_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ENNReal.ofReal (∑ x ∈ s, f x) = ∑ x ∈ s, ENNReal.ofReal (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [ENNReal.ofReal_add ha0 hs0, ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

private lemma tsum_ennreal_mul {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' a, ∑' b, f a * g b := by
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left]

private lemma summable_nat_add_one_rpow_neg {t : ℝ} (ht : 1 < t) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-t)) := by
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ t)⁻¹) := Real.summable_nat_rpow_inv.mpr ht
  have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ t)⁻¹) := (summable_nat_add_iff 1).mpr h0
  refine h1.congr fun n => ?_
  rw [← Real.rpow_neg (by positivity)]
  push_cast
  rfl

private lemma riemannZeta_ofReal_re_eq {t : ℝ} (ht : 1 < t) :
    (riemannZeta (t : ℂ)).re = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-t) := by
  have htre : 1 < (t : ℂ).re := by simpa using ht
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow htre
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-t)) := summable_nat_add_one_rpow_neg ht
  have hhas : HasSum (fun n : ℕ => ((((n : ℝ) + 1) ^ (-t) : ℝ) : ℂ))
      ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-t) : ℝ) : ℂ) := by
    have htend := Complex.continuous_ofReal.continuousAt.tendsto.comp hsum.hasSum
    simpa only [HasSum, Function.comp_def, ← Complex.ofReal_sum] using htend
  have hterm : (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (t : ℂ)) =
      (fun n : ℕ => ((((n : ℝ) + 1) ^ (-t) : ℝ) : ℂ)) := by
    ext n
    have h1 : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [one_div, ← Real.rpow_neg (by positivity)]
  rw [hz, hterm, hhas.tsum_eq, Complex.ofReal_re]

private lemma one_le_riemannZeta_ofReal_re {t : ℝ} (ht : 1 < t) :
    1 ≤ (riemannZeta (t : ℂ)).re := by
  rw [riemannZeta_ofReal_re_eq ht]
  have hle := (summable_nat_add_one_rpow_neg ht).le_tsum 0 (fun _ _ => by positivity)
  simpa using hle

private lemma hasProd_euler_real {t : ℝ} (ht : 1 < t) :
    HasProd (fun p : {q : ℕ // q.Prime} => (1 - ((p.1 : ℕ) : ℝ) ^ (-t))⁻¹) (riemannZeta (t : ℂ)).re := by
  have htre : 1 < (t : ℂ).re := by simpa using ht
  have hp : HasProd (fun p : {q : ℕ // q.Prime} => (1 - ((p.1 : ℕ) : ℂ) ^ (-(t : ℂ)))⁻¹)
      (riemannZeta (t : ℂ)) := riemannZeta_eulerProduct_hasProd htre
  have hterm : (fun p : {q : ℕ // q.Prime} => (1 - ((p.1 : ℕ) : ℂ) ^ (-(t : ℂ)))⁻¹) =
      (fun p : {q : ℕ // q.Prime} => (((1 - ((p.1 : ℕ) : ℝ) ^ (-t))⁻¹ : ℝ) : ℂ)) := by
    ext p
    have hp0 : (0 : ℝ) ≤ (p.1 : ℕ) := by positivity
    rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hp0]
    push_cast
    rfl
  rw [hterm] at hp
  have htend := Complex.continuous_re.continuousAt.tendsto.comp hp
  simpa only [HasProd, Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using htend

private lemma prime_rpow_neg_lt_one {p : {q : ℕ // q.Prime}} {t : ℝ} (ht : 0 < t) :
    ((p.1 : ℕ) : ℝ) ^ (-t) < 1 := by
  have hp1 : (1 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.2.one_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ht)

private lemma ofReal_log_riemannZeta_re {t : ℝ} (ht : 1 < t) :
    ENNReal.ofReal (Real.log (riemannZeta (t : ℂ)).re) =
      ∑' p : {q : ℕ // q.Prime}, ∑' j : ℕ,
        ENNReal.ofReal (((p.1 : ℕ) : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * t)) / ((j : ℝ) + 1)) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hz1 : 1 ≤ (riemannZeta (t : ℂ)).re := one_le_riemannZeta_ofReal_re ht
  have hzne : (riemannZeta (t : ℂ)).re ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hz1)
  have hlog := (Real.continuousAt_log hzne).tendsto.comp (hasProd_euler_real ht)
  have hsum_eq : ∀ s : Finset {q : ℕ // q.Prime},
      Real.log (∏ p ∈ s, (1 - ((p.1 : ℕ) : ℝ) ^ (-t))⁻¹) =
        ∑ p ∈ s, -Real.log (1 - ((p.1 : ℕ) : ℝ) ^ (-t)) := by
    intro s
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Real.log_inv]
    · intro p _
      have hplt := prime_rpow_neg_lt_one (p := p) ht0
      exact inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hplt))
  have hhas : HasSum (fun p : {q : ℕ // q.Prime} => -Real.log (1 - ((p.1 : ℕ) : ℝ) ^ (-t)))
      (Real.log (riemannZeta (t : ℂ)).re) := by
    simpa only [HasSum, Function.comp_def, hsum_eq] using hlog
  have hnonneg : ∀ p : {q : ℕ // q.Prime}, 0 ≤ -Real.log (1 - ((p.1 : ℕ) : ℝ) ^ (-t)) := by
    intro p
    have hp0 : 0 ≤ ((p.1 : ℕ) : ℝ) ^ (-t) := by positivity
    have hplt : ((p.1 : ℕ) : ℝ) ^ (-t) < 1 := prime_rpow_neg_lt_one ht0
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg hhas.summable]
  refine tsum_congr fun p => ?_
  have hplt : ((p.1 : ℕ) : ℝ) ^ (-t) < 1 := prime_rpow_neg_lt_one ht0
  have hp0 : 0 ≤ ((p.1 : ℕ) : ℝ) ^ (-t) := by positivity
  have habs : |((p.1 : ℕ) : ℝ) ^ (-t)| < 1 := by rwa [abs_of_nonneg hp0]
  have hp_has := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hp_nonneg : ∀ j : ℕ, 0 ≤ (((p.1 : ℕ) : ℝ) ^ (-t)) ^ (j + 1) / ((j : ℝ) + 1) :=
    fun j => by positivity
  rw [← hp_has.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hp_nonneg hp_has.summable]
  refine tsum_congr fun j => ?_
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring

private lemma divisor_sigma_ext {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {d₁ : ↥(m₁ + 1).divisors} {d₂ : ↥(m₂ + 1).divisors}
    (hd : d₁.1 = d₂.1) :
    (⟨m₁, d₁⟩ : Σ m : ℕ, ↥(m + 1).divisors) = ⟨m₂, d₂⟩ := by
  subst hm
  congr 1
  exact Subtype.ext hd

private def divisorEquiv :
    (Σ m : ℕ, ↥(m + 1).divisors) ≃ ℕ × ℕ where
  toFun x := (x.2.1 - 1, (x.1 + 1) / x.2.1 - 1)
  invFun p := ⟨(p.1 + 1) * (p.2 + 1) - 1, ⟨p.1 + 1, by
    rw [Nat.mem_divisors]
    have hpos : (p.1 + 1) * (p.2 + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hge : 0 < (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (by omega) (by omega)
    have heq : (p.1 + 1) * (p.2 + 1) - 1 + 1 = (p.1 + 1) * (p.2 + 1) := by omega
    rw [heq]
    exact ⟨dvd_mul_right _ _, hpos⟩⟩⟩
  left_inv x := by
    rcases x with ⟨m, d, hd⟩
    have hmem := Nat.mem_divisors.mp hd
    have hdvd : d ∣ m + 1 := hmem.1
    have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega
    have hmul : d * ((m + 1) / d) = m + 1 := Nat.mul_div_cancel' hdvd
    have hq_pos : 0 < (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have h1 : d - 1 + 1 = d := by omega
    have h2 : (m + 1) / d - 1 + 1 = (m + 1) / d := by omega
    have hm : (d - 1 + 1) * ((m + 1) / d - 1 + 1) - 1 = m := by
      rw [h1, h2, hmul]
      omega
    refine divisor_sigma_ext hm ?_
    dsimp
    omega
  right_inv p := by
    rcases p with ⟨k, j⟩
    dsimp
    have hge : 0 < (k + 1) * (j + 1) := Nat.mul_pos (by omega) (by omega)
    have heq : (k + 1) * (j + 1) - 1 + 1 = (k + 1) * (j + 1) := by omega
    rw [heq, Nat.mul_div_cancel_left _ (by omega)]
    simp

private lemma cardFactors_eq_sum_factorization (n : ℕ) :
    ArithmeticFunction.cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · set N := n + 2
      have hN1 : N ≠ 1 := by omega
      have hN0 : N ≠ 0 := by omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hdvd : p ∣ N := Nat.minFac_dvd N
      set m := N / p
      have hm_lt : m < N := Nat.div_lt_self (by omega) hp.one_lt
      have hm0 : m ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' hdvd
        change p * m = N at this
        rw [h0, mul_zero] at this
        omega
      have hN_eq : N = p * m := (Nat.mul_div_cancel' hdvd).symm
      have hcf : ArithmeticFunction.cardFactors N = 1 + ArithmeticFunction.cardFactors m := by
        rw [hN_eq, ArithmeticFunction.cardFactors_mul hp.ne_zero hm0,
          ArithmeticFunction.cardFactors_apply_prime hp]
      have hfac : N.factorization = p.factorization + m.factorization := by
        rw [hN_eq]
        exact Nat.factorization_mul hp.ne_zero hm0
      have hsum_eq : ∑ q ∈ N.primeFactors, N.factorization q =
          N.factorization.sum (fun _ e => e) := rfl
      have hm_sum : m.factorization.sum (fun _ e => e) = ∑ q ∈ m.primeFactors, m.factorization q :=
        rfl
      have hsum_add : (p.factorization + m.factorization).sum (fun _ e => e) =
          p.factorization.sum (fun _ e => e) + m.factorization.sum (fun _ e => e) := by
        refine Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      have hp_sum : p.factorization.sum (fun _ e => e) = 1 := by
        rw [hp.factorization, Finsupp.sum_single_index rfl]
      rw [hcf, ih m hm_lt, hsum_eq, hfac, hsum_add, hp_sum, hm_sum]

private lemma primePow_sigma_ext {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {p₁ : {q : ℕ // q ∈ n₁.primeFactors}} {p₂ : {q : ℕ // q ∈ n₂.primeFactors}}
    (hp : p₁.1 = p₂.1)
    {m₁ : Fin (n₁.factorization p₁.1)} {m₂ : Fin (n₂.factorization p₂.1)}
    (hm : m₁.1 = m₂.1) :
    (⟨n₁, p₁, m₁⟩ : Σ n : ℕ, Σ p : {q : ℕ // q ∈ n.primeFactors}, Fin (n.factorization p.1)) =
      ⟨n₂, p₂, m₂⟩ := by
  subst hn
  have hp' : p₁ = p₂ := Subtype.ext hp
  subst hp'
  exact congrArg (fun m => (⟨n₁, p₁, m⟩ :
    Σ n : ℕ, Σ p : {q : ℕ // q ∈ n.primeFactors}, Fin (n.factorization p.1))) (Fin.ext hm)

private def primePowEquiv :
    ℕ × {q : ℕ // q.Prime} × ℕ ≃
      Σ n : ℕ, Σ p : {q : ℕ // q ∈ n.primeFactors}, Fin (n.factorization p.1) where
  toFun x :=
    let r := x.1
    let p := x.2.1
    let m := x.2.2
    let n := (r + 1) * p.1 ^ (m + 1)
    have hn0 : n ≠ 0 := Nat.mul_ne_zero (by omega) (pow_ne_zero _ p.2.ne_zero)
    have hpow : p.1 ^ (m + 1) ∣ n := dvd_mul_left _ _
    have hp_dvd : p.1 ∣ n := dvd_trans (dvd_pow_self _ (by omega)) hpow
    have hmem : p.1 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨p.2, hp_dvd, hn0⟩
    have hm_le : m + 1 ≤ n.factorization p.1 :=
      (Nat.Prime.pow_dvd_iff_le_factorization p.2 hn0).mp hpow
    ⟨n, ⟨p.1, hmem⟩, ⟨m, by dsimp; omega⟩⟩
  invFun y :=
    let n := y.1
    let p := y.2.1.1
    let hp := y.2.1.2
    let m := y.2.2.1
    have hmem := Nat.mem_primeFactors.mp hp
    (n / p ^ (m + 1) - 1, ⟨p, hmem.1⟩, m)
  left_inv x := by
    rcases x with ⟨r, ⟨p, hp⟩, m⟩
    dsimp
    rw [Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    exact Prod.ext (by omega) (Prod.ext (Subtype.ext rfl) rfl)
  right_inv y := by
    rcases y with ⟨n, ⟨p, hp⟩, ⟨m, hm⟩⟩
    dsimp at hm
    have hmem := Nat.mem_primeFactors.mp hp
    have hpow : p ^ (m + 1) ∣ n :=
      (Nat.Prime.pow_dvd_iff_le_factorization hmem.1 hmem.2.2).mpr (by omega)
    have hdiv_pos : 0 < n / p ^ (m + 1) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hmem.2.2) hpow) (pow_pos hmem.1.pos _)
    have hn_eq : (n / p ^ (m + 1) - 1 + 1) * p ^ (m + 1) = n := by
      have h1 : n / p ^ (m + 1) - 1 + 1 = n / p ^ (m + 1) := by omega
      rw [h1, Nat.div_mul_cancel hpow]
    exact primePow_sigma_ext hn_eq rfl rfl

end OMA.S_mo_470495_Proof

theorem OMA.solution : type_of% @OMA.S_mo_470495.main := by
  intro s hs
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hrhs_k :
      (∑' k : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k : ℝ) + 1) *
        Real.log (riemannZeta ((s * ((k : ℝ) + 1) : ℝ) : ℂ)).re)) =
      ∑' p : {q : ℕ // q.Prime}, ∑' m : ℕ,
        ENNReal.ofReal (((p.1 : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s))) := by
    have hk_eq : ∀ k : ℕ,
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k : ℝ) + 1) *
          Real.log (riemannZeta ((s * ((k : ℝ) + 1) : ℝ) : ℂ)).re) =
        ∑' p : {q : ℕ // q.Prime}, ∑' j : ℕ, ENNReal.ofReal
          ((Nat.totient (k + 1) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
            ((p.1 : ℕ) : ℝ) ^ (-((((k + 1) * (j + 1) : ℕ) : ℝ) * s))) := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsk : 1 < s * ((k : ℝ) + 1) := by nlinarith
      have hz1 : 1 ≤ (riemannZeta ((s * ((k : ℝ) + 1) : ℝ) : ℂ)).re :=
        OMA.S_mo_470495_Proof.one_le_riemannZeta_ofReal_re hsk
      have hlog0 : 0 ≤ Real.log (riemannZeta ((s * ((k : ℝ) + 1) : ℝ) : ℂ)).re :=
        Real.log_nonneg hz1
      have hc0 : 0 ≤ (Nat.totient (k + 1) : ℝ) / ((k : ℝ) + 1) := by positivity
      rw [ENNReal.ofReal_mul hc0, OMA.S_mo_470495_Proof.ofReal_log_riemannZeta_re hsk]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun p => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [← ENNReal.ofReal_mul hc0]
      congr 1
      push_cast
      field_simp
    simp_rw [hk_eq]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun p => ?_
    have hswap :
        (∑' k : ℕ, ∑' j : ℕ, ENNReal.ofReal
          ((Nat.totient (k + 1) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
            ((p.1 : ℕ) : ℝ) ^ (-((((k + 1) * (j + 1) : ℕ) : ℝ) * s)))) =
        ∑' kj : ℕ × ℕ, ENNReal.ofReal
          ((Nat.totient (kj.1 + 1) : ℝ) / (((kj.1 + 1 : ℕ) : ℝ) * ((kj.2 + 1 : ℕ) : ℝ)) *
            ((p.1 : ℕ) : ℝ) ^ (-((((kj.1 + 1) * (kj.2 + 1) : ℕ) : ℝ) * s))) :=
      (ENNReal.tsum_prod' (f := fun kj : ℕ × ℕ => ENNReal.ofReal
        ((Nat.totient (kj.1 + 1) : ℝ) / (((kj.1 + 1 : ℕ) : ℝ) * ((kj.2 + 1 : ℕ) : ℝ)) *
          ((p.1 : ℕ) : ℝ) ^ (-((((kj.1 + 1) * (kj.2 + 1) : ℕ) : ℝ) * s))))).symm
    have hdiv_reind :
        (∑' kj : ℕ × ℕ, ENNReal.ofReal
          ((Nat.totient (kj.1 + 1) : ℝ) / (((kj.1 + 1 : ℕ) : ℝ) * ((kj.2 + 1 : ℕ) : ℝ)) *
            ((p.1 : ℕ) : ℝ) ^ (-((((kj.1 + 1) * (kj.2 + 1) : ℕ) : ℝ) * s)))) =
        ∑' c : (Σ m : ℕ, ↥(m + 1).divisors), ENNReal.ofReal
          ((Nat.totient c.2.1 : ℝ) / ((c.1 + 1 : ℕ) : ℝ) *
            ((p.1 : ℕ) : ℝ) ^ (-(((c.1 + 1 : ℕ) : ℝ) * s))) := by
      rw [← Equiv.tsum_eq OMA.S_mo_470495_Proof.divisorEquiv]
      refine tsum_congr fun ⟨m, ⟨d, hd⟩⟩ => ?_
      dsimp [OMA.S_mo_470495_Proof.divisorEquiv]
      have hmem := Nat.mem_divisors.mp hd
      have hdvd : d ∣ m + 1 := hmem.1
      have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega
      have hmul : d * ((m + 1) / d) = m + 1 := Nat.mul_div_cancel' hdvd
      have hq_pos : 0 < (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have h1 : d - 1 + 1 = d := by omega
      have h2 : (m + 1) / d - 1 + 1 = (m + 1) / d := by omega
      rw [h1, h2, hmul, ← Nat.cast_mul, hmul]
    rw [hswap, hdiv_reind, ENNReal.tsum_sigma (f := fun (m : ℕ) (d : ↥(m + 1).divisors) =>
      ENNReal.ofReal ((Nat.totient d.1 : ℝ) / ((m + 1 : ℕ) : ℝ) *
        ((p.1 : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s))))]
    refine tsum_congr fun m => ?_
    rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach (m + 1).divisors
      (f := fun d => ENNReal.ofReal ((Nat.totient d : ℝ) / ((m + 1 : ℕ) : ℝ) *
        ((p.1 : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s)))),
      ← OMA.S_mo_470495_Proof.ofReal_finset_sum _ _ (fun _ _ => by positivity)]
    congr 1
    rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_totient, div_self (by positivity),
      one_mul]
  have heq_main :
      (∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ) ^ s)) =
      ENNReal.ofReal (riemannZeta (s : ℂ)).re *
        ∑' k : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((k : ℝ) + 1) *
          Real.log (riemannZeta ((s * ((k : ℝ) + 1) : ℝ) : ℂ)).re) := by
    rw [hrhs_k, OMA.S_mo_470495_Proof.riemannZeta_ofReal_re_eq hs]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (OMA.S_mo_470495_Proof.summable_nat_add_one_rpow_neg hs)]
    rw [OMA.S_mo_470495_Proof.tsum_ennreal_mul]
    have hprod_eq :
        (∑' r : ℕ, ∑' p : {q : ℕ // q.Prime}, ENNReal.ofReal (((r : ℝ) + 1) ^ (-s)) *
          ∑' m : ℕ, ENNReal.ofReal (((p.1 : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s)))) =
        ∑' x : ℕ × {q : ℕ // q.Prime} × ℕ,
          ENNReal.ofReal ((((x.1 + 1) * x.2.1.1 ^ (x.2.2 + 1) : ℕ) : ℝ) ^ (-s)) := by
      have hinner : ∀ (r : ℕ) (p : {q : ℕ // q.Prime}),
          ENNReal.ofReal (((r : ℝ) + 1) ^ (-s)) *
            ∑' m : ℕ, ENNReal.ofReal (((p.1 : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s))) =
          ∑' m : ℕ, ENNReal.ofReal ((((r + 1) * p.1 ^ (m + 1) : ℕ) : ℝ) ^ (-s)) := by
        intro r p
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : ((p.1 : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s)) =
            ((p.1 ^ (m + 1) : ℕ) : ℝ) ^ (-s) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          ring
        rw [h1, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        push_cast
        rfl
      simp_rw [hinner]
      rw [ENNReal.tsum_prod']
      refine tsum_congr fun r => ?_
      rw [ENNReal.tsum_prod']
    have hreind :
        (∑' x : ℕ × {q : ℕ // q.Prime} × ℕ,
          ENNReal.ofReal ((((x.1 + 1) * x.2.1.1 ^ (x.2.2 + 1) : ℕ) : ℝ) ^ (-s))) =
        ∑' b : (Σ n : ℕ, Σ p : {q : ℕ // q ∈ n.primeFactors}, Fin (n.factorization p.1)),
          ENNReal.ofReal ((b.1 : ℝ) ^ (-s)) := by
      rw [← Equiv.tsum_eq OMA.S_mo_470495_Proof.primePowEquiv.symm]
      refine tsum_congr fun ⟨n, ⟨p, hp⟩, ⟨m, hm⟩⟩ => ?_
      dsimp [OMA.S_mo_470495_Proof.primePowEquiv] at hm ⊢
      have hmem := Nat.mem_primeFactors.mp hp
      have hpow : p ^ (m + 1) ∣ n :=
        (Nat.Prime.pow_dvd_iff_le_factorization hmem.1 hmem.2.2).mpr (by omega)
      have hdiv_pos : 0 < n / p ^ (m + 1) :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hmem.2.2) hpow) (pow_pos hmem.1.pos _)
      have h1 : n / p ^ (m + 1) - 1 + 1 = n / p ^ (m + 1) := by omega
      rw [h1, Nat.div_mul_cancel hpow]
    rw [hprod_eq, hreind, ENNReal.tsum_sigma (f := fun (n : ℕ)
      (_pm : Σ p : {q : ℕ // q ∈ n.primeFactors}, Fin (n.factorization p.1)) =>
      ENNReal.ofReal ((n : ℝ) ^ (-s)))]
    symm
    refine tsum_congr fun n => ?_
    rw [ENNReal.tsum_sigma (f := fun (p : {q : ℕ // q ∈ n.primeFactors})
      (_m : Fin (n.factorization p.1)) => ENNReal.ofReal ((n : ℝ) ^ (-s)))]
    have hinner_n :
        (∑' p : {q : ℕ // q ∈ n.primeFactors}, ∑' _m : Fin (n.factorization p.1),
          ENNReal.ofReal ((n : ℝ) ^ (-s))) =
        (∑ p ∈ n.primeFactors, (n.factorization p : ℝ≥0∞)) * ENNReal.ofReal ((n : ℝ) ^ (-s)) := by
      rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach n.primeFactors
        (f := fun p => ∑' _m : Fin (n.factorization p), ENNReal.ofReal ((n : ℝ) ^ (-s)))]
      simp_rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← Finset.sum_mul]
    rw [hinner_n, ← Nat.cast_sum, ← OMA.S_mo_470495_Proof.cardFactors_eq_sum_factorization]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        Real.rpow_neg (by positivity), div_eq_mul_inv]
  refine ⟨heq_main, ?_⟩
  rw [heq_main, hrhs_k]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  let c : ℝ := (1 - (2 : ℝ) ^ (-s))⁻¹
  have h2lt : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs0)
  have hc0 : 0 < c := inv_pos.mpr (sub_pos.mpr h2lt)
  have hsum_nat : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
    refine (Real.summable_nat_rpow_inv.mpr hs).congr fun n => ?_
    rw [← Real.rpow_neg (by positivity)]
  have hsum_primes : Summable (fun p : {q : ℕ // q.Prime} => c * ((p.1 : ℕ) : ℝ) ^ (-s)) :=
    (hsum_nat.subtype (fun q : ℕ => q.Prime)).mul_left c
  have hle :
      (∑' p : {q : ℕ // q.Prime}, ∑' m : ℕ,
        ENNReal.ofReal (((p.1 : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s)))) ≤
      ENNReal.ofReal (∑' p : {q : ℕ // q.Prime}, c * ((p.1 : ℕ) : ℝ) ^ (-s)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg hc0.le (by positivity)) hsum_primes]
    refine ENNReal.tsum_le_tsum fun p => ?_
    have hplt : ((p.1 : ℕ) : ℝ) ^ (-s) < 1 := OMA.S_mo_470495_Proof.prime_rpow_neg_lt_one hs0
    have hp0 : 0 ≤ ((p.1 : ℕ) : ℝ) ^ (-s) := by positivity
    have hgeom : HasSum (fun m : ℕ => ((p.1 : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * s)))
        (((p.1 : ℕ) : ℝ) ^ (-s) / (1 - ((p.1 : ℕ) : ℝ) ^ (-s))) := by
      have hg := (hasSum_geometric_of_lt_one hp0 hplt).mul_left (((p.1 : ℕ) : ℝ) ^ (-s))
      rw [← div_eq_mul_inv] at hg
      refine hg.congr_fun fun m => ?_
      have hp_pos : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.mpr p.2.pos
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add hp_pos]
      congr 1
      push_cast
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom.summable, hgeom.tsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp2 : (2 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.2.two_le
    have hple : ((p.1 : ℕ) : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hs0.le)
    have hdenom : 1 - (2 : ℝ) ^ (-s) ≤ 1 - ((p.1 : ℕ) : ℝ) ^ (-s) := by linarith
    have hinv : (1 - ((p.1 : ℕ) : ℝ) ^ (-s))⁻¹ ≤ c :=
      inv_anti₀ (sub_pos.mpr h2lt) hdenom
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv hp0
  exact ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
