import OMAStatements.S_mo_265902

open OMA.S_mo_265902 Filter Topology

namespace Mo265902

/-! ### Elementary facts about `ℓ²(ℕ)` -/

lemma norm_sq_eq (v : L2) : ‖v‖ ^ 2 = ∑' n, ‖v n‖ ^ 2 := by
  calc ‖v‖ ^ 2 = ‖v‖ ^ (2 : ENNReal).toReal := by norm_cast
    _ = ∑' n, ‖v n‖ ^ (2 : ENNReal).toReal := lp.norm_rpow_eq_tsum (by norm_num) v
    _ = ∑' n, ‖v n‖ ^ 2 := by norm_cast

lemma summable_sq (v : L2) : Summable (fun n => ‖v n‖ ^ 2) := by
  refine (Memℓp.summable (by norm_num) (lp.memℓp v)).congr (fun n => ?_)
  norm_cast

/-- The tail `∑_{n ≥ N} |vₙ|²`. -/
noncomputable def tail (N : ℕ) (v : L2) : ℝ := ∑' n, ‖v (n + N)‖ ^ 2

lemma tail_nonneg (N : ℕ) (v : L2) : 0 ≤ tail N v :=
  tsum_nonneg (fun _ => by positivity)

lemma split (N : ℕ) (v : L2) :
    ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 + tail N v = ‖v‖ ^ 2 := by
  rw [norm_sq_eq]
  exact (summable_sq v).sum_add_tsum_nat_add N

lemma tail_le (N : ℕ) (v : L2) : tail N v ≤ ‖v‖ ^ 2 := by
  have h := split N v
  have h0 : 0 ≤ ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

lemma sqrt_tail_le (N : ℕ) (v : L2) : Real.sqrt (tail N v) ≤ ‖v‖ :=
  calc Real.sqrt (tail N v) ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt (tail_le N v)
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)

lemma tail_zero (v : L2) : tail 0 v = ‖v‖ ^ 2 := by
  have h := split 0 v
  simp only [Finset.range_zero, Finset.sum_empty, zero_add] at h
  exact h

lemma tail_star (N : ℕ) (v : L2) : tail N (star v) = tail N v := by
  unfold tail
  refine tsum_congr (fun n => ?_)
  rw [lp.star_apply, norm_star]

/-! ### The multiplier estimate -/

lemma mult_bound (a : ℕ → ℂ) (A : L2 →L[ℂ] L2) (hA : ∀ (u : L2) (n : ℕ), A u n = a n * u n)
    (ha1 : ∀ n, ‖a n‖ ≤ 1) (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (haδ : ∀ n, n < N → ‖a n‖ ≤ δ)
    (v : L2) : ‖A v‖ ≤ δ * ‖v‖ + Real.sqrt (tail N v) := by
  have hAv : ∀ n, ‖(A v) n‖ ^ 2 = ‖a n‖ ^ 2 * ‖v n‖ ^ 2 := fun n => by
    rw [hA, norm_mul, mul_pow]
  have hsq : ‖A v‖ ^ 2 ≤ δ ^ 2 * ‖v‖ ^ 2 + tail N v := by
    have hsplitA := split N (A v)
    have hsplitv := split N v
    have h1 : ∑ n ∈ Finset.range N, ‖(A v) n‖ ^ 2 ≤
        δ ^ 2 * ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      rw [hAv]
      have hn' : n < N := Finset.mem_range.mp hn
      have h' : ‖a n‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (haδ n hn') 2
      exact mul_le_mul_of_nonneg_right h' (by positivity)
    have h2 : tail N (A v) ≤ tail N v := by
      unfold tail
      refine Summable.tsum_le_tsum (fun n => ?_) ?_ ?_
      · rw [hAv]
        have h' : ‖a (n + N)‖ ^ 2 ≤ 1 := by
          have := ha1 (n + N)
          have h0 := norm_nonneg (a (n + N))
          nlinarith
        have h0 : 0 ≤ ‖v (n + N)‖ ^ 2 := by positivity
        nlinarith
      · exact (summable_nat_add_iff N).mpr (summable_sq (A v))
      · exact (summable_nat_add_iff N).mpr (summable_sq v)
    have h3 : ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      linarith [tail_nonneg N v]
    have h4 : δ ^ 2 * ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 ≤ δ ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg δ)
    linarith
  have hs := Real.sq_sqrt (tail_nonneg N v)
  have hs0 := Real.sqrt_nonneg (tail N v)
  have hprod : 0 ≤ δ * ‖v‖ * Real.sqrt (tail N v) :=
    mul_nonneg (mul_nonneg hδ (norm_nonneg v)) hs0
  have hrhs : 0 ≤ δ * ‖v‖ + Real.sqrt (tail N v) := by positivity
  calc ‖A v‖ = Real.sqrt (‖A v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((δ * ‖v‖ + Real.sqrt (tail N v)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = δ * ‖v‖ + Real.sqrt (tail N v) := Real.sqrt_sq hrhs

lemma mult_le (a : ℕ → ℂ) (A : L2 →L[ℂ] L2) (hA : ∀ (u : L2) (n : ℕ), A u n = a n * u n)
    (ha1 : ∀ n, ‖a n‖ ≤ 1) (v : L2) : ‖A v‖ ≤ ‖v‖ := by
  have h := mult_bound a A hA ha1 0 0 le_rfl (fun n hn => absurd hn (Nat.not_lt_zero n)) v
  rw [tail_zero, Real.sqrt_sq (norm_nonneg v), zero_mul, zero_add] at h
  exact h

/-- The adjoint of the multiplier, written through `star`. -/
lemma inner_adj (a : ℕ → ℂ) (A : L2 →L[ℂ] L2) (hA : ∀ (u : L2) (n : ℕ), A u n = a n * u n)
    (y u : L2) : inner ℂ (star (A (star y))) u = inner ℂ y (A u) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr (fun n => ?_)
  simp only [lp.star_apply, hA, RCLike.inner_apply, starRingEnd_apply, star_star]
  ring

lemma traceNorm_le (S : L2 →L[ℂ] L2) (x y : ℕ → L2) (h : IsNuclearRep S x y) :
    traceNorm S ≤ ENNReal.ofReal (∑' k, ‖x k‖ * ‖y k‖) := by
  unfold traceNorm
  exact iInf_le_of_le x (iInf_le_of_le y (iInf_le (fun _ => _) h))

lemma tendsto_tail_sum (x y : ℕ → L2) (hsum : Summable (fun k => ‖x k‖ * ‖y k‖)) :
    Tendsto (fun N => ∑' k, Real.sqrt (tail N (x k)) * ‖y k‖) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun N k => Real.sqrt (tail N (x k)) * ‖y k‖) (g := fun _ => (0 : ℝ))
    (bound := fun k => ‖x k‖ * ‖y k‖) (𝓕 := atTop) hsum ?_ ?_
  · simpa only [tsum_zero] using h
  · intro k
    have h1 : Tendsto (fun N => tail N (x k)) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun n => ‖x k n‖ ^ 2)
    have h2 := (h1.sqrt).mul_const ‖y k‖
    simpa only [Real.sqrt_zero, zero_mul] using h2
  · refine Eventually.of_forall (fun N k => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (sqrt_tail_le N (x k)) (norm_nonneg _)

end Mo265902

open Mo265902

theorem OMA.solution : type_of% @OMA.S_mo_265902.main := by
  intro T hT ε hε
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp hT
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hx
  obtain ⟨hrep, -⟩ := iInf_lt_iff.mp hy
  obtain ⟨hsum, hTu⟩ := hrep
  have hsum' : Summable (fun k => ‖y k‖ * ‖x k‖) := hsum.congr (fun k => mul_comm _ _)
  have hF := tendsto_tail_sum x y hsum
  have hG := tendsto_tail_sum y x hsum'
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hF.eventually (Iio_mem_nhds hε2))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hG.eventually (Iio_mem_nhds hε2))
  have hS0 : 0 ≤ ∑' k, ‖x k‖ * ‖y k‖ := tsum_nonneg (fun k => by positivity)
  refine ⟨ε / (2 * (∑' k, ‖x k‖ * ‖y k‖ + 1)), by positivity, max N1 N2, ?_⟩
  intro a A hA ha1 haδ
  have hF' : ∑' k, Real.sqrt (tail (max N1 N2) (x k)) * ‖y k‖ < ε / 2 :=
    hN1 (max N1 N2) (le_max_left _ _)
  have hG' : ∑' k, Real.sqrt (tail (max N1 N2) (y k)) * ‖x k‖ < ε / 2 :=
    hN2 (max N1 N2) (le_max_right _ _)
  set N := max N1 N2 with hN
  set S := ∑' k, ‖x k‖ * ‖y k‖ with hS
  set δ := ε / (2 * (S + 1)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδS : δ * S ≤ ε / 2 := by
    have e : δ * (S + 1) = ε / 2 := by
      rw [hδ]
      field_simp
    calc δ * S ≤ δ * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0
      _ = ε / 2 := e
  have hbound := mult_bound a A hA ha1 N δ hδ0 haδ
  constructor
  · -- `A T`
    have hsumA : Summable (fun k => ‖A (x k)‖ * ‖y k‖) :=
      Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_right (mult_le a A hA ha1 (x k)) (norm_nonneg _)) hsum
    have hrepAT : IsNuclearRep (A.comp T) (fun k => A (x k)) y := by
      refine ⟨hsumA, fun u => ?_⟩
      have hsu : Summable (fun k => inner ℂ (y k) u • x k) := by
        refine Summable.of_norm_bounded (hsum.mul_left ‖u‖) (fun k => ?_)
        rw [norm_smul]
        calc ‖inner ℂ (y k) u‖ * ‖x k‖ ≤ (‖y k‖ * ‖u‖) * ‖x k‖ :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖u‖ * (‖x k‖ * ‖y k‖) := by ring
      rw [ContinuousLinearMap.comp_apply, hTu, ContinuousLinearMap.map_tsum A hsu]
      refine tsum_congr (fun k => ?_)
      rw [map_smul]
    have hsumT : Summable (fun k => Real.sqrt (tail N (x k)) * ‖y k‖) :=
      Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_right (sqrt_tail_le N (x k)) (norm_nonneg _)) hsum
    refine (traceNorm_le _ _ _ hrepAT).trans (ENNReal.ofReal_le_ofReal ?_)
    calc ∑' k, ‖A (x k)‖ * ‖y k‖
        ≤ ∑' k, (δ * (‖x k‖ * ‖y k‖) + Real.sqrt (tail N (x k)) * ‖y k‖) := by
          refine Summable.tsum_le_tsum (fun k => ?_) hsumA ((hsum.mul_left δ).add hsumT)
          calc ‖A (x k)‖ * ‖y k‖ ≤ (δ * ‖x k‖ + Real.sqrt (tail N (x k))) * ‖y k‖ :=
                mul_le_mul_of_nonneg_right (hbound (x k)) (norm_nonneg _)
            _ = δ * (‖x k‖ * ‖y k‖) + Real.sqrt (tail N (x k)) * ‖y k‖ := by ring
      _ = δ * S + ∑' k, Real.sqrt (tail N (x k)) * ‖y k‖ := by
          rw [Summable.tsum_add (hsum.mul_left δ) hsumT, tsum_mul_left]
      _ ≤ ε := by linarith
  · -- `T A`
    have hw : ∀ k, ‖star (A (star (y k)))‖ ≤ δ * ‖y k‖ + Real.sqrt (tail N (y k)) := by
      intro k
      have h := hbound (star (y k))
      rw [norm_star, tail_star] at h
      rw [norm_star]
      exact h
    have hw1 : ∀ k, ‖star (A (star (y k)))‖ ≤ ‖y k‖ := by
      intro k
      have h := mult_le a A hA ha1 (star (y k))
      rw [norm_star] at h
      rw [norm_star]
      exact h
    have hsumB : Summable (fun k => ‖x k‖ * ‖star (A (star (y k)))‖) :=
      Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_left (hw1 k) (norm_nonneg _)) hsum
    have hrepTA : IsNuclearRep (T.comp A) x (fun k => star (A (star (y k)))) := by
      refine ⟨hsumB, fun u => ?_⟩
      rw [ContinuousLinearMap.comp_apply, hTu]
      refine tsum_congr (fun k => ?_)
      rw [inner_adj a A hA]
    have hsumT : Summable (fun k => Real.sqrt (tail N (y k)) * ‖x k‖) :=
      Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_right (sqrt_tail_le N (y k)) (norm_nonneg _)) hsum'
    refine (traceNorm_le _ _ _ hrepTA).trans (ENNReal.ofReal_le_ofReal ?_)
    calc ∑' k, ‖x k‖ * ‖star (A (star (y k)))‖
        ≤ ∑' k, (δ * (‖x k‖ * ‖y k‖) + Real.sqrt (tail N (y k)) * ‖x k‖) := by
          refine Summable.tsum_le_tsum (fun k => ?_) hsumB ((hsum.mul_left δ).add hsumT)
          calc ‖x k‖ * ‖star (A (star (y k)))‖
              ≤ ‖x k‖ * (δ * ‖y k‖ + Real.sqrt (tail N (y k))) :=
                mul_le_mul_of_nonneg_left (hw k) (norm_nonneg _)
            _ = δ * (‖x k‖ * ‖y k‖) + Real.sqrt (tail N (y k)) * ‖x k‖ := by ring
      _ = δ * S + ∑' k, Real.sqrt (tail N (y k)) * ‖x k‖ := by
          rw [Summable.tsum_add (hsum.mul_left δ) hsumT, tsum_mul_left]
      _ ≤ ε := by linarith
