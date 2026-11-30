import OMAStatements.S_mo_382643

namespace OMA.X_mo_382643

noncomputable def f (j n : ℕ) : ℝ := (1 / ((j : ℝ) + 2)) ^ (n + 2)

lemma inner (j : ℕ) : HasSum (fun n => f j n) (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
  have h0 : (0 : ℝ) ≤ 1 / ((j : ℝ) + 2) := by positivity
  have h1 : 1 / ((j : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left ((1 / ((j : ℝ) + 2)) ^ 2)
  have e1 : (fun n => f j n) = fun i => (1 / ((j : ℝ) + 2)) ^ 2 * (1 / ((j : ℝ) + 2)) ^ i := by
    funext n; simp only [f]; ring
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
  have e2 : 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      (1 / ((j : ℝ) + 2)) ^ 2 * (1 - 1 / ((j : ℝ) + 2))⁻¹ := by
    rw [one_sub_div hj2, show (j : ℝ) + 2 - 1 = (j : ℝ) + 1 by ring, inv_div]
    field_simp
  rw [e1, e2]; exact this

lemma outer : HasSum (fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have hp : ∀ N : ℕ, ∑ j ∈ Finset.range N, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp only [hp]
  have h2 : Filter.Tendsto (fun N : ℕ => 1 - 1 / ((N : ℝ) + 1)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h2

lemma real_main : HasSum (fun n : ℕ => ∑' j : ℕ, f j n) 1 := by
  have hnn : 0 ≤ fun p : ℕ × ℕ => f p.1 p.2 := fun p => by simp only [f]; positivity
  have hF : Summable (fun p : ℕ × ℕ => f p.1 p.2) := by
    rw [summable_prod_of_nonneg hnn]
    refine ⟨fun j => (inner j).summable, ?_⟩
    simp only [(inner _).tsum_eq]
    exact outer.summable
  have htot : ∑' p : ℕ × ℕ, f p.1 p.2 = 1 := by
    rw [hF.tsum_prod' (fun j => (inner j).summable)]
    simp only [(inner _).tsum_eq]
    exact outer.tsum_eq
  have hG : Summable (fun p : ℕ × ℕ => f p.2 p.1) := hF.prod_symm
  have hsum : Summable (fun n : ℕ => ∑' j : ℕ, f j n) := hG.prod
  have : ∑' n : ℕ, ∑' j : ℕ, f j n = 1 := by
    rw [← hG.tsum_prod' (fun n => hG.prod_factor n), ← htot]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => f p.1 p.2)
  rw [← this]; exact hsum.hasSum

end OMA.X_mo_382643

open OMA.X_mo_382643 in
theorem OMA.solution : type_of% @OMA.S_mo_382643.main := by
  have key : ∀ n : ℕ, riemannZeta ((n : ℂ) + 2) - 1 = ((∑' j : ℕ, f j n : ℝ) : ℂ) := by
    intro n
    have hk : 1 < n + 2 := by omega
    have hz := zeta_nat_eq_tsum_of_gt_one hk
    push_cast at hz
    rw [hz]
    have hs : Summable (fun m : ℕ => 1 / (m : ℂ) ^ (n + 2)) := by
      refine Summable.of_norm ?_
      simpa [norm_div, norm_pow] using (Real.summable_one_div_nat_pow (p := n + 2)).2 hk
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hs).tsum_eq_zero_add,
      Complex.ofReal_tsum]
    have e2 : ∑' b : ℕ, (1 : ℂ) / ((b : ℂ) + 1 + 1) ^ (n + 2) = ∑' j : ℕ, ((f j n : ℝ) : ℂ) :=
      tsum_congr fun b => by
        simp only [f]; push_cast
        rw [div_pow, one_pow, show (b : ℂ) + 1 + 1 = (b : ℂ) + 2 by ring]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at *
    rw [e2]
    simp
  rw [show (fun n : ℕ => riemannZeta ((n : ℂ) + 2) - 1) =
      fun n => ((∑' j : ℕ, f j n : ℝ) : ℂ) from funext key]
  simpa using (Complex.hasSum_ofReal (L := SummationFilter.unconditional ℕ)).2 real_main
