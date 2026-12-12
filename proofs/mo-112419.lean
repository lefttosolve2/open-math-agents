import OMAStatements.S_mo_112419

open OMA.S_mo_112419
open scoped PNat

namespace OMA.S_mo_112419

lemma summable_totient_prod (r : ℝ) (hr : |r| < 1) :
    Summable fun p : ℕ+ × ℕ+ => (Nat.totient p.1 : ℝ) * r ^ (p.1 * p.2 : ℕ) := by
  have hbase : Summable fun p : ℕ+ × ℕ+ => (p.1 : ℝ) * |r| ^ (p.1 * p.2 : ℕ) := by
    have h := (summable_prod_mul_pow (𝕜 := ℝ) 1 (r := |r|) (by simpa using hr)).prod_symm
    simpa [Nat.mul_comm] using h
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le
    (g := fun p : ℕ+ × ℕ+ => ‖(Nat.totient p.1 : ℝ) * r ^ (p.1 * p.2 : ℕ)‖)
    (f := fun p : ℕ+ × ℕ+ => (p.1 : ℝ) * |r| ^ (p.1 * p.2 : ℕ)) ?_ ?_ hbase
  · intro p
    positivity
  · intro p
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    gcongr
    · exact_mod_cast Nat.totient_le p.1
    · rw [Real.norm_eq_abs]

lemma tsum_prod_weighted_eq_tsum_divisor_sum
    (F : ℕ → ℝ)
    (hf : Summable fun p : ℕ+ × ℕ+ => F p.1 * r ^ (p.1 * p.2 : ℕ)) :
    ∑' d : ℕ+, ∑' c : ℕ+, F d * r ^ (d * c : ℕ) =
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, F d) * r ^ (n : ℕ) := by
  suffices h : ∑' p : ℕ+ × ℕ+, F p.1 * r ^ (p.1 * p.2 : ℕ) =
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, F d) * r ^ (n : ℕ) by
    rwa [← hf.tsum_prod]
  have hsigma : Summable fun q : (n : ℕ+) × {x // x ∈ (n : ℕ).divisorsAntidiagonal} =>
      F (sigmaAntidiagonalEquivProd q).1 *
        r ^ ((sigmaAntidiagonalEquivProd q).1 * (sigmaAntidiagonalEquivProd q).2 : ℕ) :=
    (sigmaAntidiagonalEquivProd.summable_iff).2 hf
  rw [← sigmaAntidiagonalEquivProd.tsum_eq]
  rw [Summable.tsum_sigma hsigma]
  simp only [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, PNat.mk_coe,
    Equiv.coe_fn_mk]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]
  change (∑ x ∈ (n : ℕ).divisorsAntidiagonal.attach, F x.1.1 * r ^ (x.1.1 * x.1.2)) = _
  rw [show (∑ x ∈ (n : ℕ).divisorsAntidiagonal.attach, F x.1.1 * r ^ (x.1.1 * x.1.2)) =
      ∑ x ∈ (n : ℕ).divisorsAntidiagonal, F x.1 * r ^ (x.1 * x.2) from
    Finset.sum_attach ((n : ℕ).divisorsAntidiagonal)
      (fun x : ℕ × ℕ => F x.1 * r ^ (x.1 * x.2))]
  rw [Nat.sum_divisorsAntidiagonal (fun a b : ℕ => F a * r ^ (a * b))]
  trans ∑ d ∈ (n : ℕ).divisors, F d * r ^ (n : ℕ)
  · refine Finset.sum_congr rfl ?_
    intro d hd
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  · rw [Finset.sum_mul]

lemma tsum_pnat_geometric (z : ℝ) (hz : |z| < 1) :
    ∑' m : ℕ+, z ^ (m : ℕ) = z / (1 - z) := by
  rw [tsum_pnat_eq_tsum_succ]
  simp_rw [pow_succ']
  rw [tsum_mul_left]
  rw [tsum_geometric_of_abs_lt_one hz]
  ring

lemma tsum_totient_lambert (r : ℝ) (hr : |r| < 1) :
    ∑' n : ℕ+, (Nat.totient n : ℝ) * r ^ (n : ℕ) / (1 - r ^ (n : ℕ)) =
      ∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ) := by
  have hgeom : ∀ n : ℕ+, r ^ (n : ℕ) / (1 - r ^ (n : ℕ)) =
      ∑' m : ℕ+, (r ^ (n : ℕ)) ^ (m : ℕ) := by
    intro n
    symm
    apply tsum_pnat_geometric
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) hr n.ne_zero
  calc
    ∑' n : ℕ+, (Nat.totient n : ℝ) * r ^ (n : ℕ) / (1 - r ^ (n : ℕ))
        = ∑' n : ℕ+, (Nat.totient n : ℝ) *
            ∑' m : ℕ+, (r ^ (n : ℕ)) ^ (m : ℕ) := by
          refine tsum_congr fun n ↦ ?_
          rw [mul_div_assoc, hgeom n]
    _ = ∑' n : ℕ+, ∑' m : ℕ+,
          (Nat.totient n : ℝ) * (r ^ (n : ℕ)) ^ (m : ℕ) := by
          refine tsum_congr fun n ↦ ?_
          rw [tsum_mul_left]
    _ = ∑' n : ℕ+, ∑' m : ℕ+,
          (Nat.totient n : ℝ) * r ^ (n * m : ℕ) := by
          refine tsum_congr₂ fun n m ↦ ?_
          rw [pow_mul]
    _ = ∑' p : ℕ+ × ℕ+,
          (Nat.totient p.1 : ℝ) * r ^ (p.1 * p.2 : ℕ) := by
          simpa only [Prod.fst, Prod.snd] using (summable_totient_prod r hr).tsum_prod.symm
    _ = ∑' n : ℕ+, ∑' m : ℕ+,
          (Nat.totient n : ℝ) * r ^ (n * m : ℕ) := by
          simpa only [Prod.fst, Prod.snd] using (summable_totient_prod r hr).tsum_prod
    _ = ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, (Nat.totient d : ℝ)) * r ^ (n : ℕ) := by
          exact tsum_prod_weighted_eq_tsum_divisor_sum (fun d => (Nat.totient d : ℝ))
            (summable_totient_prod r hr)
    _ = ∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ) := by
          refine tsum_congr fun n ↦ ?_
          rw [show (∑ d ∈ (n : ℕ).divisors, (Nat.totient d : ℝ)) = (n : ℝ) by
            exact_mod_cast Nat.sum_totient (n : ℕ)]

lemma tsum_pnat_coe_mul_geometric (r : ℝ) (hr : |r| < 1) :
    ∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ) = r / (1 - r) ^ 2 := by
  have hsum : Summable fun n : ℕ => (n : ℝ) * r ^ n :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by simpa using hr)).summable
  have h := tsum_zero_pnat_eq_tsum_nat (f := fun n : ℕ => (n : ℝ) * r ^ n) hsum
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by simpa using hr)] at h
  simpa using h

end OMA.S_mo_112419

theorem OMA.solution : type_of% @OMA.S_mo_112419.main := by
  constructor
  · intro x hx
    rw [tsum_totient_lambert x hx]
    exact tsum_pnat_coe_mul_geometric x hx
  · have h := tsum_totient_lambert (1 / 2) (by norm_num)
    rw [tsum_pnat_coe_mul_geometric (1 / 2) (by norm_num)] at h
    norm_num at h
    convert h using 1
    refine tsum_congr fun n => ?_
    have hpow : (2 : ℝ) ^ (n : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsub : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by
      have : (1 : ℝ) < 2 ^ (n : ℕ) := one_lt_pow₀ (by norm_num) n.ne_zero
      linarith
    rw [div_pow, one_pow]
    field_simp [hpow, hsub]
