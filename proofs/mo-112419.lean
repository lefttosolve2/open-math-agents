import OMAStatements.S_mo_112419
import Mathlib

private lemma tsum_pnat_geom {r : ℝ} (hr : ‖r‖ < 1) :
    ∑' k : ℕ+, r ^ (k : ℕ) = r / (1 - r) := by
  have h0 : HasSum (fun k : ℕ => r ^ k) (1 - r)⁻¹ := hasSum_geometric_of_norm_lt_one hr
  have h1 : HasSum (fun k : ℕ => r ^ (k + 1)) (r * (1 - r)⁻¹) := by
    simpa [pow_succ'] using h0.mul_left r
  have h2 : ∑' k : ℕ, r ^ (k + 1) = r / (1 - r) := by
    rw [h1.tsum_eq, div_eq_mul_inv]
  rw [← h2]
  exact (Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => r ^ (n : ℕ))).symm

private lemma tsum_pnat_coe_mul_geom {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ)) = r / (1 - r) ^ 2 ∧
      Summable (fun n : ℕ+ => (n : ℝ) * ‖r‖ ^ (n : ℕ)) := by
  have hr' : ‖‖r‖‖ < 1 := by simpa using hr
  have hs0 : Summable (fun n : ℕ => (n : ℝ) * ‖r‖ ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr').summable
  have hs : Summable (fun n : ℕ+ => (n : ℝ) * ‖r‖ ^ (n : ℕ)) :=
    hs0.comp_injective PNat.coe_injective
  have hhas : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hs_r : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := hhas.summable
  have hval : ∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ) = ∑' n : ℕ, (n : ℝ) * r ^ n := by
    rw [hs_r.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact (Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => (n : ℝ) * r ^ (n : ℕ))).symm
  exact ⟨hval.trans hhas.tsum_eq, hs⟩

private def pnatProdEquivSigmaDivisors :
    (ℕ+ × ℕ+) ≃ Σ n : ℕ+, (n : ℕ).divisors where
  toFun p := ⟨p.1 * p.2, ⟨p.1, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (p.1 * p.2).ne_zero⟩⟩⟩
  invFun s :=
    let d := s.2.1
    let hd := s.2.2
    (⟨d, Nat.pos_of_mem_divisors hd⟩,
     ⟨(s.1 : ℕ) / d, Nat.div_pos (Nat.le_of_dvd s.1.pos (Nat.dvd_of_mem_divisors hd))
       (Nat.pos_of_mem_divisors hd)⟩)
  left_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext (Nat.mul_div_cancel_left _ p.1.pos))
  right_inv s := by
    rcases s with ⟨n, ⟨d, hd⟩⟩
    have h1 : d * ((n : ℕ) / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    refine Sigma.ext (Subtype.ext h1) ?_
    dsimp
    refine (Subtype.heq_iff_coe_eq (fun x => ?_)).mpr rfl
    have h2 : ((⟨d, Nat.pos_of_mem_divisors hd⟩ *
        ⟨(n : ℕ) / d, Nat.div_pos (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd)⟩ : ℕ+) : ℕ) = (n : ℕ) := h1
    rw [h2]

private lemma totient_lambert_series (x : ℝ) (hx : |x| < 1) :
    ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2 := by
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  obtain ⟨hsum_val, hsum_abs⟩ := tsum_pnat_coe_mul_geom hx_norm
  let f : (Σ n : ℕ+, (n : ℕ).divisors) → ℝ :=
    fun s => (Nat.totient s.2.1 : ℝ) * x ^ (s.1 : ℕ)
  have hf_norm : ∀ s, ‖f s‖ = (Nat.totient s.2.1 : ℝ) * ‖x‖ ^ (s.1 : ℕ) := by
    intro s
    simp only [f, norm_mul, norm_pow, Real.norm_natCast]
  have hfib_norm : ∀ n : ℕ+,
      HasSum (fun d : (n : ℕ).divisors => ‖f ⟨n, d⟩‖) ((n : ℝ) * ‖x‖ ^ (n : ℕ)) := by
    intro n
    have h_tot : (∑ d : (n : ℕ).divisors, (Nat.totient d.1 : ℝ)) = (n : ℝ) := by
      have h1 : (∑ d : (n : ℕ).divisors, (Nat.totient d.1 : ℝ)) =
          ∑ d ∈ (n : ℕ).divisors, (Nat.totient d : ℝ) :=
        Finset.sum_coe_sort ((n : ℕ).divisors) (fun d => (Nat.totient d : ℝ))
      rw [h1]
      exact_mod_cast Nat.sum_totient (n : ℕ)
    have hsum_d : ∑ d : (n : ℕ).divisors, ‖f ⟨n, d⟩‖ = (n : ℝ) * ‖x‖ ^ (n : ℕ) := by
      simp_rw [hf_norm, ← Finset.sum_mul, h_tot]
    exact hsum_d ▸ hasSum_fintype (fun d : (n : ℕ).divisors => ‖f ⟨n, d⟩‖)
  have hsumm_norm : Summable (fun s => ‖f s‖) :=
    (summable_sigma_of_nonneg (fun s => norm_nonneg _)).mpr
      ⟨fun n => (hfib_norm n).summable, by
        simpa only [fun n => (hfib_norm n).tsum_eq] using hsum_abs⟩
  have hsumm_f : Summable f := hsumm_norm.of_norm
  have h1 : ∑' s, f s = x / (1 - x) ^ 2 := by
    rw [hsumm_f.tsum_sigma' (fun _ => Summable.of_finite)]
    have hfib : ∀ n : ℕ+, ∑' d : (n : ℕ).divisors, f ⟨n, d⟩ = (n : ℝ) * x ^ (n : ℕ) := by
      intro n
      rw [tsum_fintype]
      have h_tot : (∑ d : (n : ℕ).divisors, (Nat.totient d.1 : ℝ)) = (n : ℝ) := by
        have h1 : (∑ d : (n : ℕ).divisors, (Nat.totient d.1 : ℝ)) =
            ∑ d ∈ (n : ℕ).divisors, (Nat.totient d : ℝ) :=
          Finset.sum_coe_sort ((n : ℕ).divisors) (fun d => (Nat.totient d : ℝ))
        rw [h1]
        exact_mod_cast Nat.sum_totient (n : ℕ)
      simp_rw [f, ← Finset.sum_mul, h_tot]
    simp_rw [hfib]
    exact hsum_val
  have hsumm_prod : Summable (fun p : ℕ+ × ℕ+ => f (pnatProdEquivSigmaDivisors p)) :=
    hsumm_f.comp_injective pnatProdEquivSigmaDivisors.injective
  have h2 : ∑' s, f s = ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) := by
    rw [← pnatProdEquivSigmaDivisors.tsum_eq f]
    rw [hsumm_prod.tsum_prod' (fun d => hsumm_prod.comp_injective (fun _ _ h => (Prod.ext_iff.mp h).2))]
    refine tsum_congr fun d => ?_
    have h_inner : (∑' k : ℕ+, f (pnatProdEquivSigmaDivisors (d, k))) =
        (Nat.totient d : ℝ) * (x ^ (d : ℕ) / (1 - x ^ (d : ℕ))) := by
      have hd_norm : ‖x ^ (d : ℕ)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hx_norm d.ne_zero
      have hgeom := tsum_pnat_geom hd_norm
      have h_eq : (fun k : ℕ+ => f (pnatProdEquivSigmaDivisors (d, k))) =
          fun k : ℕ+ => (Nat.totient d : ℝ) * (x ^ (d : ℕ)) ^ (k : ℕ) := by
        ext k
        simp [f, pnatProdEquivSigmaDivisors, pow_mul]
      rw [h_eq, tsum_mul_left, hgeom]
    rw [h_inner, mul_div_assoc']
  exact h2.symm.trans h1

theorem OMA.solution : type_of% @OMA.S_mo_112419.main := by
  refine ⟨totient_lambert_series, ?_⟩
  have h := totient_lambert_series (1 / 2) (by norm_num)
  have h_eq : (fun n : ℕ+ => (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1)) =
      fun n : ℕ+ => (Nat.totient n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) / (1 - (1 / 2 : ℝ) ^ (n : ℕ)) := by
    ext n
    have h2 : (2 : ℝ) ^ (n : ℕ) ≠ 0 := by positivity
    have h21 : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (n : ℕ) := one_lt_pow₀ (by norm_num) n.ne_zero
      linarith
    have h_half : (1 / 2 : ℝ) ^ (n : ℕ) = ((2 : ℝ) ^ (n : ℕ))⁻¹ := by simp
    have h_ne : 1 - ((2 : ℝ) ^ (n : ℕ))⁻¹ ≠ 0 := by
      have : ((2 : ℝ) ^ (n : ℕ))⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]
        right
        exact one_lt_pow₀ (by norm_num) n.ne_zero
      linarith
    rw [h_half]
    field_simp
  rw [h_eq, h]
  norm_num
