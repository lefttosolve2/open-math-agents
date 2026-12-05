import OMAStatements.S_mo_436641

open Filter Topology

namespace ZetaAux436641

lemma term_bound (m : ℕ) (σ t : ℝ) (hσ : 1 < σ) :
    ‖(Nat.nth Nat.Prime m : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ ≤ ((m : ℝ) + 1) ^ (-σ) := by
  have hp : 0 < Nat.nth Nat.Prime m := (Nat.prime_nth_prime m).pos
  rw [Complex.norm_natCast_cpow_of_pos hp]
  have h1 : ((m : ℝ) + 1) ≤ (Nat.nth Nat.Prime m : ℝ) := by
    have h := Nat.add_two_le_nth_prime m
    have h' : ((m + 2 : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime m : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have h2 : (-((σ : ℂ) + t * Complex.I)).re = -σ := by simp
  rw [h2]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)

lemma prod_bounds (c f : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1)
    (hf1 : ∀ k, 1 - c k ≤ f k) (hf2 : ∀ k, f k ≤ 1 + c k) (m : ℕ) :
    1 - ∑ k ∈ Finset.range m, c k ≤ ∏ k ∈ Finset.range m, f k ∧
      ∏ k ∈ Finset.range m, f k ≤ Real.exp (∑ k ∈ Finset.range m, c k) := by
  have hf0 : ∀ k, 0 ≤ f k := fun k => by linarith [hf1 k, hc1 k]
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have hP : 0 ≤ ∏ k ∈ Finset.range m, f k := Finset.prod_nonneg (fun k _ => hf0 k)
    have hS : 0 ≤ ∑ k ∈ Finset.range m, c k := Finset.sum_nonneg (fun k _ => hc0 k)
    constructor
    · have h1 : (∏ k ∈ Finset.range m, f k) * (1 - c m) ≤ (∏ k ∈ Finset.range m, f k) * f m :=
        mul_le_mul_of_nonneg_left (hf1 m) hP
      have h2 : (1 - ∑ k ∈ Finset.range m, c k) * (1 - c m) ≤
          (∏ k ∈ Finset.range m, f k) * (1 - c m) :=
        mul_le_mul_of_nonneg_right ih1 (by linarith [hc1 m])
      nlinarith [hc0 m]
    · have h3 : f m ≤ Real.exp (c m) := by linarith [hf2 m, Real.add_one_le_exp (c m)]
      exact mul_le_mul ih2 h3 (hf0 m) (Real.exp_nonneg _)

lemma tprod_bounds (c f : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) (hs : Summable c)
    (hf1 : ∀ k, 1 - c k ≤ f k) (hf2 : ∀ k, f k ≤ 1 + c k) :
    1 - ∑' k, c k ≤ ∏' k, f k ∧ ∏' k, f k ≤ Real.exp (∑' k, c k) := by
  have hS : 0 ≤ ∑' k, c k := tsum_nonneg hc0
  by_cases hm : Multipliable f
  · have h := hm.hasProd.tendsto_prod_nat
    have hle : ∀ m, ∑ k ∈ Finset.range m, c k ≤ ∑' k, c k :=
      fun m => hs.sum_le_tsum _ (fun k _ => hc0 k)
    constructor
    · exact ge_of_tendsto' h (fun m => by linarith [(prod_bounds c f hc0 hc1 hf1 hf2 m).1, hle m])
    · exact le_of_tendsto' h (fun m =>
        le_trans (prod_bounds c f hc0 hc1 hf1 hf2 m).2 (Real.exp_le_exp.mpr (hle m)))
  · rw [tprod_eq_one_of_not_multipliable hm]
    exact ⟨by linarith, Real.one_le_exp hS⟩

end ZetaAux436641

theorem OMA.solution : type_of% @OMA.S_mo_436641.main := by
  intro σ hσ ε hε
  set B : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ (-σ) with hB
  have hBsum : Summable B := by
    have h := Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)
    have h2 := (summable_nat_add_iff 1).mpr h
    simpa [hB] using h2
  have hBnn : ∀ m, 0 ≤ B m := fun m => by simp only [hB]; positivity
  have hB1 : ∀ m, B m ≤ 1 := fun m =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      (by linarith)
  have htail := tendsto_sum_nat_add B
  have hδ : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hδε : Real.log (1 + ε) < ε := by
    have := Real.log_lt_sub_one_of_pos (show 0 < 1 + ε by linarith) (by linarith : 1 + ε ≠ 1)
    linarith
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨N, fun n hn t => ?_⟩
  have hS := hN n hn
  have hs' : Summable (fun k => B (k + n)) := (summable_nat_add_iff n).mpr hBsum
  have key := ZetaAux436641.tprod_bounds (fun k => B (k + n))
    (fun k => ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖)
    (fun k => hBnn _) (fun k => hB1 _) hs'
    (fun k => by
      have h1 := ZetaAux436641.term_bound (k + n) σ t hσ
      have h2 := norm_sub_norm_le (1 : ℂ) ((Nat.nth Nat.Prime (k + n) : ℂ) ^
        (-((σ : ℂ) + t * Complex.I)))
      simp only [norm_one] at h2
      simp only [hB]
      linarith)
    (fun k => by
      have h1 := ZetaAux436641.term_bound (k + n) σ t hσ
      have h2 := norm_sub_le (1 : ℂ) ((Nat.nth Nat.Prime (k + n) : ℂ) ^
        (-((σ : ℂ) + t * Complex.I)))
      simp only [norm_one] at h2
      simp only [hB]
      linarith)
  obtain ⟨k1, k2⟩ := key
  have hexp : Real.exp (∑' k, B (k + n)) < 1 + ε := by
    calc Real.exp (∑' k, B (k + n)) < Real.exp (Real.log (1 + ε)) := Real.exp_lt_exp.mpr hS
      _ = 1 + ε := Real.exp_log (by linarith)
  rw [abs_sub_lt_iff]
  constructor <;> linarith
