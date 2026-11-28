import OMAStatements.S_mo_306341

open Finset

private lemma hasDerivAt_rpow_div {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ p / p) (x ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 := h1.div_const p
  rwa [mul_div_cancel_left₀ _ hp.ne'] at h2

private lemma pair_ineq_ge_one {p q x y : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hy : 1 ≤ y) (hyx : y ≤ x) :
    0 ≤ p * (y ^ q - x ^ q) + q * (x ^ p - y ^ p) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  let g : ℝ → ℝ := fun t => t ^ p / p - t ^ q / q
  have hcont : ContinuousOn g (Set.Ici 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ p)).div_const p).continuousOn
    · exact ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ q)).div_const q).continuousOn
  have hderiv : ∀ t ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt g (t ^ (p - 1) - t ^ (q - 1)) t := by
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have ht0 : 0 < t := by linarith
    exact (hasDerivAt_rpow_div hp0 ht0).sub (hasDerivAt_rpow_div hq0 ht0)
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
    · intro t ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Ici] at ht
      have : t ^ (q - 1) ≤ t ^ (p - 1) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)
      linarith
  have hle : g y ≤ g x := hmono hy (le_trans hy hyx) hyx
  dsimp only [g] at hle
  have hmul : 0 ≤ p * q * (x ^ p / p - x ^ q / q - (y ^ p / p - y ^ q / q)) :=
    mul_nonneg (mul_nonneg hp0.le hq0.le) (sub_nonneg.mpr hle)
  have hEq : p * q * (x ^ p / p - x ^ q / q - (y ^ p / p - y ^ q / q)) =
      p * (y ^ q - x ^ q) + q * (x ^ p - y ^ p) := by
    field_simp
    ring
  linarith

private lemma pair_ineq_le_one {p q x y : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    0 ≤ p * (x ^ q - y ^ q) + q * (y ^ p - x ^ p) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  let g : ℝ → ℝ := fun t => t ^ p / p - t ^ q / q
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ p)).div_const p).continuousOn
    · exact ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ q)).div_const q).continuousOn
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivAt g (t ^ (p - 1) - t ^ (q - 1)) t := by
    intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_rpow_div hp0 ht.1).sub (hasDerivAt_rpow_div hq0 ht.1)
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
    · intro t ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Icc] at ht
      have : t ^ (p - 1) ≤ t ^ (q - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 (le_of_lt ht.2) (by linarith)
      linarith
  have hle : g x ≤ g y := hanti ⟨hy0, le_trans hyx hx1⟩ ⟨le_trans hy0 hyx, hx1⟩ hyx
  dsimp only [g] at hle
  have hmul : 0 ≤ p * q * (y ^ p / p - y ^ q / q - (x ^ p / p - x ^ q / q)) :=
    mul_nonneg (mul_nonneg hp0.le hq0.le) (sub_nonneg.mpr hle)
  have hEq : p * q * (y ^ p / p - y ^ q / q - (x ^ p / p - x ^ q / q)) =
      p * (x ^ q - y ^ q) + q * (y ^ p - x ^ p) := by
    field_simp
    ring
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_306341.main := by
  intro n a α hα_anti hα_ge ha_cases
  have hpair : ∀ i j : Fin n,
      0 ≤ α i * (a j ^ α j - a i ^ α j) + α j * (a i ^ α i - a j ^ α i) := by
    have hle_case : ∀ i j : Fin n, i ≤ j →
        0 ≤ α i * (a j ^ α j - a i ^ α j) + α j * (a i ^ α i - a j ^ α i) := by
      intro i j hij
      rcases ha_cases with ⟨ha_anti, ha_ge⟩ | ⟨ha_mono, ha_bounds⟩
      · exact pair_ineq_ge_one (hα_ge j) (hα_anti hij) (ha_ge j) (ha_anti hij)
      · exact pair_ineq_le_one (hα_ge j) (hα_anti hij)
          (ha_bounds i).1 (ha_mono hij) (ha_bounds j).2
    intro i j
    rcases le_total i j with hij | hji
    · exact hle_case i j hij
    · rw [add_comm]
      exact hle_case j i hji
  have hsum_nonneg :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        (α i * (a j ^ α j - a i ^ α j) + α j * (a i ^ α i - a j ^ α i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpair i j
  have hsplit :
      ∑ i : Fin n, ∑ j : Fin n,
        (α i * (a j ^ α j - a i ^ α j) + α j * (a i ^ α i - a j ^ α i)) =
      2 * ((∑ i : Fin n, α i) * (∑ i : Fin n, a i ^ α i) -
        ∑ i : Fin n, α i * (∑ j : Fin n, a i ^ α j)) := by
    simp_rw [Finset.sum_add_distrib]
    have hswap :
        ∑ i : Fin n, ∑ j : Fin n, α j * (a i ^ α i - a j ^ α i) =
        ∑ i : Fin n, ∑ j : Fin n, α i * (a j ^ α j - a i ^ α j) :=
      Finset.sum_comm
    rw [hswap, ← two_mul]
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  linarith
