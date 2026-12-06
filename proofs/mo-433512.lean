import OMAStatements.S_mo_433512
import Mathlib

namespace OMA.Aux_mo_433512
open Filter Topology

lemma tendsto_zeta : Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re) atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => riemannZeta (s : ℂ)) atTop (𝓝 1) := by
    have key : Tendsto (fun s : ℝ => ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ)) atTop
        (𝓝 (∑' n : ℕ, (if n = 0 then (1 : ℂ) else 0))) := by
      have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) := by
        have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
        simpa using this
      refine tendsto_tsum_of_dominated_convergence
        (f := fun (s : ℝ) (n : ℕ) => (1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ))
        (g := fun n : ℕ => if n = 0 then (1 : ℂ) else 0)
        (bound := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) hsum ?_ ?_
      · intro n
        by_cases hn : n = 0
        · subst hn
          simp
        · have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
            linarith
          have h1 : Tendsto (fun s : ℝ => ((n : ℝ) + 1) ^ (-s)) atTop (𝓝 0) := by
            have := (tendsto_rpow_neg_atTop (y := 1) one_pos)
            simp only [Real.rpow_neg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]
            exact tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop_of_base_gt_one _ hn1)
          simp only [hn, if_false]
          have h2 : Tendsto (fun s : ℝ => ((1:ℝ) / ((n : ℝ) + 1) ^ s : ℝ)) atTop (𝓝 0) := by
            simpa [Real.rpow_neg (by positivity : (0:ℝ) ≤ (n:ℝ)+1), one_div] using h1
          have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
          refine h3.congr (fun s => ?_)
          simp only [Function.comp, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero]
          congr 1
          have : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
          rw [← this, Complex.ofReal_cpow (by positivity)]
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs n
        rw [norm_div, norm_one]
        have : ‖((n : ℂ) + 1) ^ (s : ℂ)‖ = ((n : ℝ) + 1) ^ s := by
          have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [this, ← Complex.ofReal_cpow (by positivity), Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        rw [this]
        apply one_div_le_one_div_of_le (by positivity)
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        have := Real.rpow_le_rpow_of_exponent_le h1 hs
        simpa using this
    have e : (∑' n : ℕ, (if n = 0 then (1 : ℂ) else 0)) = 1 := by
      rw [tsum_eq_single 0]; · simp
      intro b hb; simp [hb]
    rw [e] at key
    refine key.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  have := (Complex.continuous_re.tendsto 1).comp h
  simpa [Function.comp_def] using this

lemma term_tendsto (i q : ℕ) (hi : 0 < i) (hq : q ∣ i) (hqp : q.Prime) :
    Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2) atTop
      (𝓝 (if q = i then 1 else 0)) := by
  have hipos : (0 : ℝ) < i := by exact_mod_cast hi
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hqle : q ≤ i := Nat.le_of_dvd hi hq
  have eq : ∀ s : ℝ, 1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2
      = (((i : ℝ) ^ (s / 2))⁻¹ - ((q : ℝ) / i) ^ (s / 2)) ^ 2 := by
    intro s
    rw [Real.div_rpow hqpos.le hipos.le]
    have h : (i : ℝ) ^ s = ((i : ℝ) ^ (s / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hipos.le]; norm_num
    have hp : (0:ℝ) < (i : ℝ) ^ (s / 2) := by positivity
    rw [h]; field_simp
  simp_rw [eq]
  have hi1 : 1 ≤ i := hi
  have h2 : Tendsto (fun s : ℝ => ((i : ℝ) ^ (s / 2))⁻¹) atTop (𝓝 0) := by
    by_cases hi' : i = 1
    · -- then q = 1 contradiction
      exfalso
      have : q = 1 := by subst hi'; exact Nat.dvd_one.1 hq
      exact hqp.one_lt.ne' this
    · have : (1 : ℝ) < i := by
        have : 1 < i := by omega
        exact_mod_cast this
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop_of_base_gt_one _ this).comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  have h3 : Tendsto (fun s : ℝ => ((q : ℝ) / i) ^ (s / 2)) atTop (𝓝 (if q = i then 1 else 0)) := by
    by_cases hqi : q = i
    · subst hqi
      simp [div_self hqpos.ne']
    · simp only [hqi, if_false]
      have : (q : ℝ) / i < 1 := by
        rw [div_lt_one hipos]; exact_mod_cast lt_of_le_of_ne hqle hqi
      have h0 : (0:ℝ) ≤ (q:ℝ)/i := by positivity
      exact (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) this).comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have := (h2.sub h3).pow 2
  simpa using this

lemma block_tendsto (n i : ℕ) (hi : 2 ≤ i) :
    Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * ((Nat.primeCounting (n / i) : ℝ) + OMA.S_mo_433512.e s i)) atTop
      (𝓝 (if i.Prime then 1 else 0)) := by
  have hipos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have h1 : Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s) atTop (𝓝 0) := by
    have : (1 : ℝ) < i := by exact_mod_cast hi
    have := tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop_of_base_gt_one _ this)
    simpa [Function.comp_def, one_div] using this
  have h2 : Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * OMA.S_mo_433512.e s i) atTop
      (𝓝 (if i.Prime then 1 else 0)) := by
    have := tendsto_finsetSum i.primeFactors (fun q hq =>
      term_tendsto i q (by omega) (Nat.dvd_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hq))
    have e : (∑ q ∈ i.primeFactors, if q = i then (1:ℝ) else 0) = if i.Prime then 1 else 0 := by
      by_cases hp : i.Prime
      · simp [hp, Nat.Prime.primeFactors hp]
      · rw [if_neg hp]
        apply Finset.sum_eq_zero
        intro q hq
        rw [if_neg]
        rintro rfl
        exact hp (Nat.prime_of_mem_primeFactors hq)
    rw [e] at this
    refine this.congr (fun s => ?_)
    simp only [OMA.S_mo_433512.e]
    rw [Finset.mul_sum]
  have := (h1.mul_const (Nat.primeCounting (n / i) : ℝ)).add h2
  simp only [zero_mul, zero_add] at this
  refine this.congr (fun s => ?_)
  ring

lemma pi_eq (n : ℕ) : (Nat.primeCounting n : ℝ) = ∑ i ∈ Finset.Icc 2 n, (if i.Prime then (1:ℝ) else 0) := by
  rw [Finset.sum_boole]
  congr 1
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.two_le, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3⟩

end OMA.Aux_mo_433512

theorem OMA.solution : type_of% @OMA.S_mo_433512.main := by
  intro n hn
  have hz := OMA.Aux_mo_433512.tendsto_zeta
  have h1 : Filter.Tendsto (fun s : ℝ => 1 / (2 * (riemannZeta (s : ℂ)).re - 1)) Filter.atTop (nhds 1) := by
    have := (((hz.const_mul 2).sub_const 1))
    have h := this.inv₀ (by norm_num)
    have e : ((2:ℝ) * 1 - 1)⁻¹ = 1 := by norm_num
    rw [e] at h
    simpa [one_div] using h
  have h2 := tendsto_finsetSum (Finset.Icc 2 n) (fun i hi =>
    OMA.Aux_mo_433512.block_tendsto n i (Finset.mem_Icc.1 hi).1)
  rw [← OMA.Aux_mo_433512.pi_eq] at h2
  simpa using h1.mul h2

