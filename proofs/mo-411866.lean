import OMAStatements.S_mo_411866

/-!
# Proof of the optimal double-series truncation theorem (`mo-411866`)

Comparing `weight (m, n)` against `((m + 1) ^ 2 * (n + 1) ^ 2)⁻¹` establishes
summability and the `a ≡ 1` worst-case tail bound. For any threshold set `U`, splitting
the total sum via `Summable.sum_add_tsum_compl` and comparing `U \ V` against `V \ U`
proves optimality of `U` among all finite sets of cardinality `≤ U.card`, and any `c > 0`
threshold set is contained in `Finset.range ⌈1 / c⌉₊ ×ˢ Finset.range ⌈1 / c⌉₊`.
-/

namespace OMA.P_mo_411866

open OMA.S_mo_411866

private lemma weight_nonneg (p : ℕ × ℕ) : 0 ≤ weight p := by
  dsimp [weight]
  positivity

private lemma weight_le_inv_sq_mul (p : ℕ × ℕ) :
    weight p ≤ (1 / ((p.1 : ℝ) + 1) ^ 2) * (1 / ((p.2 : ℝ) + 1) ^ 2) := by
  dsimp [weight]
  have h1 : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
  have hmax : 1 ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) :=
    le_max_of_le_left (by linarith)
  have hden : ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 ≤
      ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 *
        max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) :=
    le_mul_of_one_le_right (by positivity) hmax
  calc 1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 *
        max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1))
      ≤ 1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hden
    _ = (1 / ((p.1 : ℝ) + 1) ^ 2) * (1 / ((p.2 : ℝ) + 1) ^ 2) := by
        rw [one_div_mul_one_div]

private lemma summable_weight : Summable weight := by
  have hinv2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa [one_div] using h
  have hprod : Summable (fun p : ℕ × ℕ =>
      (1 / ((p.1 : ℝ) + 1) ^ 2) * (1 / ((p.2 : ℝ) + 1) ^ 2)) :=
    hinv2.mul_of_nonneg hinv2 (fun _ => by positivity) (fun _ => by positivity)
  exact Summable.of_nonneg_of_le weight_nonneg weight_le_inv_sq_mul hprod

private lemma tail_one_add_sum (S : Finset (ℕ × ℕ)) :
    (∑ p ∈ S, weight p) + tail S (fun _ => 1) = ∑' p : ℕ × ℕ, weight p := by
  let e : {p : ℕ × ℕ // p ∉ S} ≃ ↥((S : Set (ℕ × ℕ))ᶜ) :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htsum : (∑' p : {p // p ∉ S}, weight p.1) =
      ∑' x : ↥((S : Set (ℕ × ℕ))ᶜ), weight x.1 :=
    e.tsum_eq (fun x => weight x.1)
  have hsum := summable_weight.sum_add_tsum_compl (s := S)
  simpa [tail, htsum] using hsum

private lemma solve_main :
    (∀ (a : ℕ × ℕ → ℝ), (∀ p, |a p| ≤ 1) →
      Summable (fun p => a p * weight p) ∧
      ∀ U : Finset (ℕ × ℕ), |tail U a| ≤ tail U (fun _ => 1)) ∧
    (∀ (U : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c →
      (∀ p, p ∈ U ↔ c ≤ weight p) →
      ∀ V : Finset (ℕ × ℕ), V.card ≤ U.card →
        tail U (fun _ => 1) ≤ tail V (fun _ => 1)) ∧
    (∀ c : ℝ, 0 < c → ∃ U : Finset (ℕ × ℕ), ∀ p, p ∈ U ↔ c ≤ weight p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hnorm : ∀ p : ℕ × ℕ, ‖a p * weight p‖ ≤ weight p := by
      intro p
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg p)]
      exact mul_le_of_le_one_left (weight_nonneg p) (ha p)
    have hsum : Summable (fun p => a p * weight p) :=
      Summable.of_norm_bounded summable_weight hnorm
    refine ⟨hsum, fun U => ?_⟩
    have hsub_sum : Summable (fun p : {p // p ∉ U} => a p.1 * weight p.1) :=
      hsum.subtype _
    have hsub_w : Summable (fun p : {p // p ∉ U} => 1 * weight p.1) := by
      simpa [Function.comp_def] using summable_weight.subtype (fun p => p ∉ U)
    calc |tail U a|
        = ‖∑' p : {p // p ∉ U}, a p.1 * weight p.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' p : {p // p ∉ U}, ‖a p.1 * weight p.1‖ :=
          norm_tsum_le_tsum_norm hsub_sum.norm
      _ ≤ ∑' p : {p // p ∉ U}, 1 * weight p.1 := by
          refine hsub_sum.norm.tsum_le_tsum (fun p => ?_) hsub_w
          simpa using hnorm p.1
      _ = tail U (fun _ => 1) := rfl
  · intro U c hc hU V hcard
    have hsumU := tail_one_add_sum U
    have hsumV := tail_one_add_sum V
    have hsum_le : ∑ p ∈ V, weight p ≤ ∑ p ∈ U, weight p := by
      have hdisjUV : Disjoint (U ∩ V) (U \ V) := disjoint_inf_sdiff
      have hdisjVU : Disjoint (U ∩ V) (V \ U) := by
        rw [Finset.inter_comm]
        exact disjoint_inf_sdiff
      have hunionU : (U ∩ V) ∪ (U \ V) = U := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hunionV : (U ∩ V) ∪ (V \ U) = V := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hU_split : ∑ p ∈ U, weight p =
          ∑ p ∈ U ∩ V, weight p + ∑ p ∈ U \ V, weight p := by
        nth_rw 1 [← hunionU]
        exact Finset.sum_union hdisjUV
      have hV_split : ∑ p ∈ V, weight p =
          ∑ p ∈ U ∩ V, weight p + ∑ p ∈ V \ U, weight p := by
        nth_rw 1 [← hunionV]
        exact Finset.sum_union hdisjVU
      have hU_card : U.card = (U ∩ V).card + (U \ V).card := by
        nth_rw 1 [← hunionU]
        exact Finset.card_union_of_disjoint hdisjUV
      have hV_card : V.card = (U ∩ V).card + (V \ U).card := by
        nth_rw 1 [← hunionV]
        exact Finset.card_union_of_disjoint hdisjVU
      have hdiff_card : (V \ U).card ≤ (U \ V).card := by omega
      have hV_diff : ∑ p ∈ V \ U, weight p ≤ ((V \ U).card : ℝ) * c := by
        calc ∑ p ∈ V \ U, weight p
            ≤ ∑ _p ∈ V \ U, c := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_notU : p ∉ U := (Finset.mem_sdiff.mp hp).2
              exact le_of_lt (not_le.mp fun hle => hp_notU ((hU p).mpr hle))
          _ = ((V \ U).card : ℝ) * c := by simp [nsmul_eq_mul]
      have hU_diff : ((U \ V).card : ℝ) * c ≤ ∑ p ∈ U \ V, weight p := by
        calc ((U \ V).card : ℝ) * c
            = ∑ _p ∈ U \ V, c := by simp [nsmul_eq_mul]
          _ ≤ ∑ p ∈ U \ V, weight p := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact (hU p).mp (Finset.mem_sdiff.mp hp).1
      have hmid : ((V \ U).card : ℝ) * c ≤ ((U \ V).card : ℝ) * c := by
        gcongr
      linarith
    linarith
  · intro c hc
    let N : ℕ := Nat.ceil (1 / c)
    refine ⟨(Finset.range N ×ˢ Finset.range N).filter fun p => c ≤ weight p, fun p => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
    intro hcp
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith
    have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith
    have hmax : (1 : ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_max_of_le_left hp1
    have hw_le1 : weight p ≤ 1 / ((p.1 : ℝ) + 1) := by
      dsimp [weight]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq : (p.1 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by
        calc (p.1 : ℝ) + 1
            = ((p.1 : ℝ) + 1) * 1 * 1 := by ring
          _ ≤ ((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ 2 := by
            gcongr
            nlinarith
          _ = ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by ring
      exact hsq.trans (le_mul_of_one_le_right (by positivity) hmax)
    have hw_le2 : weight p ≤ 1 / ((p.2 : ℝ) + 1) := by
      dsimp [weight]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq : (p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by
        calc (p.2 : ℝ) + 1
            = 1 * ((p.2 : ℝ) + 1) * 1 := by ring
          _ ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by
            gcongr
            nlinarith
          _ = ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by ring
      exact hsq.trans (le_mul_of_one_le_right (by positivity) hmax)
    have h1 : (p.1 : ℝ) + 1 ≤ 1 / c := (le_div_iff₀ hc).mpr (by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (p.1 : ℝ) + 1)).mp (hcp.trans hw_le1)
      linarith)
    have h2 : (p.2 : ℝ) + 1 ≤ 1 / c := (le_div_iff₀ hc).mpr (by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (p.2 : ℝ) + 1)).mp (hcp.trans hw_le2)
      linarith)
    have hN : 1 / c ≤ (N : ℝ) := Nat.le_ceil (1 / c)
    exact ⟨Nat.cast_lt.mp (show (p.1 : ℝ) < N by linarith),
      Nat.cast_lt.mp (show (p.2 : ℝ) < N by linarith)⟩

end OMA.P_mo_411866

theorem OMA.solution : type_of% @OMA.S_mo_411866.main :=
  OMA.P_mo_411866.solve_main
