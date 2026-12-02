import OMAStatements.S_mo_382643

open Filter Topology

namespace OMAaux382643

lemma fiber (m : ℕ) :
    HasSum (fun n : ℕ => (1 / ((m : ℝ) + 2)) ^ (n + 2))
      (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
  have hr1 : 1 / ((m : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((1 / ((m : ℝ) + 2)) ^ 2)
  have e : 1 - 1 / ((m : ℝ) + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
    field_simp; ring
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have e1 : (fun n : ℕ => (1 / ((m : ℝ) + 2)) ^ (n + 2))
      = fun i : ℕ => (1 / ((m : ℝ) + 2)) ^ 2 * (1 / ((m : ℝ) + 2)) ^ i := by
    funext n; ring
  have e2 : 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))
      = (1 / ((m : ℝ) + 2)) ^ 2 * (1 - 1 / ((m : ℝ) + 2))⁻¹ := by
    rw [e, inv_div]; field_simp
  rw [e1, e2]; exact h

lemma telescope : HasSum (fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))
      = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have h3 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [h3]
      field_simp
      ring
  simp_rw [key]
  have h : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

lemma hasSum_f : HasSum (fun p : ℕ × ℕ => (1 / ((p.1 : ℝ) + 2)) ^ (p.2 + 2)) 1 := by
  have hs : Summable (fun p : ℕ × ℕ => (1 / ((p.1 : ℝ) + 2)) ^ (p.2 + 2)) := by
    rw [summable_prod_of_nonneg (fun p => by positivity)]
    refine ⟨fun m => (fiber m).summable, ?_⟩
    have e : (fun m : ℕ => ∑' n : ℕ, (1 / ((m : ℝ) + 2)) ^ (n + 2))
        = fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      funext m; exact (fiber m).tsum_eq
    rw [e]; exact telescope.summable
  have h := hs.hasSum
  have h2 := h.prod_fiberwise fiber
  have e := h2.unique telescope
  rw [e] at h
  exact h

lemma hasSum_g :
    HasSum (fun n : ℕ => ∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ (n + 2)) 1 := by
  have h : HasSum ((fun p : ℕ × ℕ => (1 / ((p.1 : ℝ) + 2)) ^ (p.2 + 2)) ∘ (Equiv.prodComm ℕ ℕ)) 1 :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hasSum_f
  exact h.prod_fiberwise (fun n => (h.summable.prod_factor n).hasSum)

lemma zeta_eq (n : ℕ) :
    riemannZeta ((n : ℂ) + 2) - 1
      = ((∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ (n + 2) : ℝ) : ℂ) := by
  have hz := zeta_nat_eq_tsum_of_gt_one (k := n + 2) (by omega)
  have hsum : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (n + 2)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hg : (∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ (n + 2))
      = ∑' i : ℕ, 1 / ((i + 2 : ℕ) : ℝ) ^ (n + 2) := by
    congr 1; funext m; push_cast; rw [one_div_pow]
  have hc : riemannZeta ((n : ℂ) + 2)
      = ((∑' k : ℕ, 1 / (k : ℝ) ^ (n + 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    have e : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [e, hz]
    congr 1; funext k; push_cast; rfl
  rw [hc, ← hsplit, hg]
  simp [Finset.sum_range_succ]

end OMAaux382643

theorem OMA.solution : type_of% @OMA.S_mo_382643.main := by
  have h := Complex.hasSum_ofReal.mpr OMAaux382643.hasSum_g
  have e : (fun n : ℕ => riemannZeta ((n : ℂ) + 2) - 1)
      = fun n : ℕ => ((∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ (n + 2) : ℝ) : ℂ) :=
    funext OMAaux382643.zeta_eq
  rw [e]
  simpa using h
