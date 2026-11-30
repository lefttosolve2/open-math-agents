import OMAStatements.S_mo_182967

/-!
Put `x n = (n + c + 1) ^ b`. Since `b < -1` and `c ≥ 0`, `0 ≤ x n ≤ (n + 1) ^ b` and the series
`∑ x n` converges. Hence the family `s ↦ ∏ i ∈ s, a * x i`, indexed by the finite sets of naturals,
is summable; let `P` be its sum. Expanding the finite products shows that `∏ (1 + a * x n)`
converges to `P`. Grouping the finite sets by cardinality and using
`∏ i ∈ s, a * x i = a ^ |s| * ∏ i ∈ s, x i` gives `P = ∑ a ^ k * coefficient b c k`.
-/

namespace MO182967

theorem summable_x (b c : ℝ) (hb : b < -1) (hc : 0 ≤ c) :
    Summable fun n : ℕ => ((n : ℝ) + (c + 1)) ^ b := by
  have h1 : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ b :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hb)
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) b) (fun n => ?_) h1
  have h2 : (((n + 1 : ℕ) : ℝ)) ≤ (n : ℝ) + (c + 1) := by
    push_cast
    linarith
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)

end MO182967

theorem OMA.solution : type_of% @OMA.S_mo_182967.main := by
  intro a b c ha hb hc
  have hx := MO182967.summable_x b c hb hc
  have hxnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + (c + 1)) ^ b :=
    fun n => Real.rpow_nonneg (by positivity) b
  have hax : Summable fun n : ℕ => a * ((n : ℝ) + (c + 1)) ^ b := hx.mul_left a
  have hF : Summable fun s : Finset ℕ => ∏ i ∈ s, a * ((i : ℝ) + (c + 1)) ^ b :=
    summable_finsetProd_of_summable_nonneg (fun i => mul_nonneg ha.le (hxnn i)) hax
  refine ⟨∑' s : Finset ℕ, ∏ i ∈ s, a * ((i : ℝ) + (c + 1)) ^ b,
    hasProd_one_add_of_hasSum_prod hF.hasSum, ?_⟩
  have hσ : HasSum ((fun s : Finset ℕ => ∏ i ∈ s, a * ((i : ℝ) + (c + 1)) ^ b)
      ∘ (Equiv.sigmaFiberEquiv Finset.card))
      (∑' s : Finset ℕ, ∏ i ∈ s, a * ((i : ℝ) + (c + 1)) ^ b) :=
    (Equiv.sigmaFiberEquiv Finset.card).hasSum_iff.mpr hF.hasSum
  refine hσ.sigma fun k => ?_
  have hk := hσ.summable.sigma_factor k
  have hval : ∑' s : {s : Finset ℕ // s.card = k},
      ((fun s : Finset ℕ => ∏ i ∈ s, a * ((i : ℝ) + (c + 1)) ^ b)
        ∘ (Equiv.sigmaFiberEquiv Finset.card)) ⟨k, s⟩
      = a ^ k * OMA.S_mo_182967.coefficient b c k := by
    unfold OMA.S_mo_182967.coefficient
    rw [← tsum_mul_left]
    refine tsum_congr fun s => ?_
    show ∏ i ∈ s.val, a * ((i : ℝ) + (c + 1)) ^ b
      = a ^ k * ∏ n ∈ s.val, ((n : ℝ) + (c + 1)) ^ b
    rw [Finset.prod_mul_distrib, Finset.prod_const, s.2]
  rw [← hval]
  exact hk.hasSum
