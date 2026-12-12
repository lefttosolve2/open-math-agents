import OMAStatements.S_mo_112419

private theorem totientLambert (x : ℝ) (hx : |x| < 1) :
    ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) =
      x / (1 - x) ^ 2 := by
  have hn : ‖x‖ < 1 := by simpa only [Real.norm_eq_abs] using hx
  let f : ℕ+ × ℕ+ → ℝ := fun p => (Nat.totient p.1 : ℝ) * x ^ (p.1.val * p.2.val)
  have hbound : Summable fun p : ℕ+ × ℕ+ => (p.1 : ℝ) * |x| ^ (p.1.val * p.2.val) := by
    have hb := (summable_prod_mul_pow 1 (r := |x|) (by simpa using hx)).prod_symm
    simpa [Nat.mul_comm] using hb
  have hf : Summable f := hbound.of_norm_bounded <| fun p => by
    simp only [f, norm_mul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le p.1.val) (by positivity)
  have hgeom (n : ℕ+) :
      (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) =
        ∑' m : ℕ+, f (n, m) := by
    have hp : ‖x ^ (n : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hn n.ne_zero
    simp only [f, pow_mul]
    rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ => (Nat.totient n : ℝ) * (x ^ (n : ℕ)) ^ m)]
    simp only [pow_succ', ← mul_assoc, tsum_mul_left, tsum_geometric_of_norm_lt_one hp, div_eq_mul_inv]
  simp_rw [hgeom]
  rw [← hf.tsum_prod]
  rw [← sigmaAntidiagonalEquivProd.tsum_eq]
  have hfs : Summable (fun a : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) =>
      f (sigmaAntidiagonalEquivProd a)) := sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  rw [hfs.tsum_sigma]
  have hcoeff (n : ℕ+) :
      (∑' a : Nat.divisorsAntidiagonal n, f (sigmaAntidiagonalEquivProd ⟨n, a⟩)) =
        (n : ℝ) * x ^ (n : ℕ) := by
    simp only [tsum_fintype, Finset.univ_eq_attach, f, sigmaAntidiagonalEquivProd,
      Equiv.coe_fn_mk, divisorsAntidiagonalFactors]
    change (∑ a ∈ (n : ℕ).divisorsAntidiagonal.attach,
      (Nat.totient a.val.1 : ℝ) * x ^ (a.val.1 * a.val.2)) = ((n : ℕ) : ℝ) * x ^ (n : ℕ)
    rw [Finset.sum_attach (f := fun a : ℕ × ℕ => (Nat.totient a.1 : ℝ) * x ^ (a.1 * a.2)),
      Nat.sum_divisorsAntidiagonal (fun a b => (Nat.totient a : ℝ) * x ^ (a * b))]
    calc
      _ = ∑ a ∈ (n : ℕ).divisors, (Nat.totient a : ℝ) * x ^ (n : ℕ) :=
        Finset.sum_congr rfl fun a ha => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]
  simp_rw [hcoeff]
  have ht := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have hshift := tsum_zero_pnat_eq_tsum_nat ht.summable
  simpa only [Nat.cast_zero, zero_mul, zero_add, ht.tsum_eq] using hshift

theorem OMA.solution : type_of% @OMA.S_mo_112419.main := by
  refine ⟨totientLambert, ?_⟩
  have h := totientLambert (1 / 2) (by norm_num)
  norm_num at h
  convert h using 1
  refine tsum_congr fun n => ?_
  have hpow : 1 < (2 : ℝ) ^ (n : ℕ) := one_lt_pow₀ (by norm_num) n.ne_zero
  rw [div_pow, one_pow]
  have hn : (2 : ℝ) ^ (n : ℕ) ≠ 0 := by positivity
  have hsub : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
  field_simp
