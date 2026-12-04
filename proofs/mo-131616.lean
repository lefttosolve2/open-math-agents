import OMAStatements.S_mo_131616

/-!
# Unconstrained minimization of the logarithmic-coordinate energy for positive symmetric matrices

-- Credit: @Oceanswave

For positive symmetric `A` and positive `b`, keeping only the diagonal exponential terms gives
`energy A b z ≥ ∑ k, ((A k k / 2) * exp (2 * z k) - b k * z k)`. Each 1D summand is bounded below
by `-(b k)^2 / (2 * A k k)` and grows unboundedly as `|z k| → ∞`, making `energy A b` coercive on
`Fin n → ℝ`. Compactness of closed balls yields a global minimizer `y`, and differentiating
`t ↦ energy A b (Function.update y i t)` at `y i` gives the stationarity equations
`∑ j, A i j * exp (y i) * exp (y j) = b i`.
-/

open OMA.S_mo_131616

private lemma oneDim_lower_bound {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    -(c ^ 2 / (2 * a)) ≤ (a / 2) * Real.exp (2 * t) - c * t := by
  rcases le_or_gt t 0 with ht | ht
  · have h1 : (0 : ℝ) ≤ (a / 2) * Real.exp (2 * t) := by positivity
    have h2 : (0 : ℝ) ≤ -(c * t) := by nlinarith only [hc, ht]
    have h3 : (0 : ℝ) ≤ c ^ 2 / (2 * a) := by positivity
    linarith
  · have hexp1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hexp2 : (1 + t) ^ 2 ≤ Real.exp (2 * t) := by
      calc
        (1 + t) ^ 2 = (1 + t) * (1 + t) := sq (1 + t)
        _ ≤ Real.exp t * Real.exp t :=
          mul_le_mul hexp1 hexp1 (by linarith) (Real.exp_pos t).le
        _ = Real.exp (2 * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have ha0 : a ≠ 0 := ha.ne'
    have hsq : (0 : ℝ) ≤ (a * t - c) ^ 2 / (2 * a) := by positivity
    have hident : (a / 2) * (1 + t) ^ 2 - c * t + c ^ 2 / (2 * a) =
        (a * t - c) ^ 2 / (2 * a) + a * t + a / 2 := by
      field_simp
      ring
    nlinarith only [ha, ht, hexp2, hsq, hident]

private lemma oneDim_coercive {a c K : ℝ} (ha : 0 < a) (hc : 0 < c) (hK : 0 < K) (t : ℝ)
    (hKc : K / c ≤ |t|) (hKa : (2 * c + 2 * K) / a + 1 ≤ |t|) :
    K ≤ (a / 2) * Real.exp (2 * t) - c * t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [abs_of_nonpos ht] at hKc
    have hct : K ≤ -c * t := by
      have h1 : K ≤ -t * c := (div_le_iff₀ hc).mp hKc
      linarith
    have hexp : (0 : ℝ) ≤ (a / 2) * Real.exp (2 * t) := by positivity
    linarith
  · rw [abs_of_pos ht] at hKa
    have hpos_div : (0 : ℝ) ≤ (2 * c + 2 * K) / a := by positivity
    have ht1 : 1 ≤ t := by linarith
    have hat : 2 * c + 2 * K ≤ a * t := by
      have hdiv : (2 * c + 2 * K) / a ≤ t := by linarith
      have h1 := (div_le_iff₀ ha).mp hdiv
      linarith
    have hexp1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hexp2 : (1 + t) ^ 2 ≤ Real.exp (2 * t) := by
      calc
        (1 + t) ^ 2 = (1 + t) * (1 + t) := sq (1 + t)
        _ ≤ Real.exp t * Real.exp t :=
          mul_le_mul hexp1 hexp1 (by linarith) (Real.exp_pos t).le
        _ = Real.exp (2 * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have h1 : (c + K) * t ≤ (a / 2) * t ^ 2 := by nlinarith only [hat, ht]
    have h2 : K ≤ K * t := by nlinarith only [ht1, hK]
    nlinarith only [hexp2, ha, ht, h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hAsym hb
  let φ : Fin n → ℝ → ℝ := fun k t => (A k k / 2) * Real.exp (2 * t) - b k * t
  have hdiag : ∀ z : Fin n → ℝ, ∑ k : Fin n, φ k (z k) ≤ energy A b z := by
    intro z
    have hrow : ∀ k : Fin n,
        A k k * Real.exp (2 * z k) ≤ ∑ l : Fin n, A k l * Real.exp (z k + z l) := by
      intro k
      have h2 : 2 * z k = z k + z k := by ring
      rw [h2]
      exact Finset.single_le_sum (f := fun l => A k l * Real.exp (z k + z l))
        (fun l _ => mul_nonneg (hA k l).le (Real.exp_pos _).le) (Finset.mem_univ k)
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hrow k)
    have hrew : ∑ k : Fin n, φ k (z k) =
        (∑ k : Fin n, A k k * Real.exp (2 * z k)) / 2 - ∑ k : Fin n, b k * z k := by
      rw [Finset.sum_sub_distrib, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [hrew]
    unfold energy
    linarith
  let E0 : ℝ := energy A b 0
  let S : ℝ := ∑ k : Fin n, -(b k ^ 2 / (2 * A k k))
  let K : ℝ := |E0 - S| + 1
  have hK_pos : 0 < K := by positivity
  have hES : E0 ≤ K + S := by
    dsimp only [K]
    linarith [le_abs_self (E0 - S)]
  let R : ℝ := ∑ k : Fin n, (K / b k + (2 * b k + 2 * K) / A k k + 1)
  have hR_term : ∀ k : Fin n, 0 ≤ K / b k + (2 * b k + 2 * K) / A k k + 1 := by
    intro k
    have hAk := hA k k
    have hbk := hb k
    positivity
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg (fun k _ => hR_term k)
  have hcoerc : ∀ z : Fin n → ℝ, z ∉ Metric.closedBall (0 : Fin n → ℝ) R →
      energy A b 0 ≤ energy A b z := by
    intro z hz
    have hnorm : R < ‖z‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz
    have hex_i : ∃ i : Fin n, R < |z i| := by
      by_contra hnot
      push Not at hnot
      have hle : ‖z‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_nonneg).mpr (fun i => by
        simpa only [Real.norm_eq_abs] using hnot i)
      linarith
    obtain ⟨i, hi⟩ := hex_i
    have hRi : K / b i + (2 * b i + 2 * K) / A i i + 1 ≤ R :=
      Finset.single_le_sum (fun k _ => hR_term k) (Finset.mem_univ i)
    have hAi := hA i i
    have hbi := hb i
    have hKc : K / b i ≤ |z i| := by
      have hpos1 : (0 : ℝ) ≤ (2 * b i + 2 * K) / A i i + 1 := by positivity
      linarith
    have hKa : (2 * b i + 2 * K) / A i i + 1 ≤ |z i| := by
      have hpos2 : (0 : ℝ) ≤ K / b i := by positivity
      linarith
    have hφi : K ≤ φ i (z i) := oneDim_coercive hAi hbi hK_pos (z i) hKc hKa
    have hrest : ∑ k ∈ Finset.univ.erase i, -(b k ^ 2 / (2 * A k k)) ≤
        ∑ k ∈ Finset.univ.erase i, φ k (z k) :=
      Finset.sum_le_sum (fun k _ => oneDim_lower_bound (hA k k) (hb k) (z k))
    have hsum_φ : ∑ k : Fin n, φ k (z k) =
        φ i (z i) + ∑ k ∈ Finset.univ.erase i, φ k (z k) :=
      (Finset.add_sum_erase Finset.univ (fun k => φ k (z k)) (Finset.mem_univ i)).symm
    have hsum_S : S = -(b i ^ 2 / (2 * A i i)) +
        ∑ k ∈ Finset.univ.erase i, -(b k ^ 2 / (2 * A k k)) :=
      (Finset.add_sum_erase Finset.univ (fun k => -(b k ^ 2 / (2 * A k k)))
        (Finset.mem_univ i)).symm
    have hbi_le : -(b i ^ 2 / (2 * A i i)) ≤ 0 := by
      have : (0 : ℝ) ≤ b i ^ 2 / (2 * A i i) := by positivity
      linarith
    have hge : E0 ≤ ∑ k : Fin n, φ k (z k) := by linarith
    exact hge.trans (hdiag z)
  have henergy_cont : Continuous (energy A b) := by
    unfold energy
    exact ((continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        continuous_const.mul (Real.continuous_exp.comp
          ((continuous_apply i).add (continuous_apply j)))).div_const 2).sub
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
  obtain ⟨y, _, hy_min⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR_nonneg) henergy_cont.continuousOn
  have hy_global : ∀ z : Fin n → ℝ, energy A b y ≤ energy A b z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : Fin n → ℝ) R
    · exact hy_min hz
    · exact (hy_min (Metric.mem_closedBall_self hR_nonneg)).trans (hcoerc z hz)
  refine ⟨y, hy_global, fun i => ?_⟩
  let f : ℝ → ℝ := fun t => energy A b (Function.update y i t)
  have hmin : IsLocalMin f (y i) := Filter.Eventually.of_forall (fun t => by
    simpa only [f, Function.update_eq_self] using hy_global (Function.update y i t))
  have hupd : ∀ k : Fin n,
      HasDerivAt (fun t => Function.update y i t k) (if k = i then (1 : ℝ) else 0) (y i) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self]
      exact hasDerivAt_id' (y k)
    · simp only [Function.update_of_ne hki, if_neg hki]
      exact hasDerivAt_const (y i) (y k)
  have hderiv_raw : HasDerivAt f
      ((∑ k : Fin n, ∑ l : Fin n,
        A k l * (Real.exp (y k + y l) *
          ((if k = i then (1 : ℝ) else 0) + (if l = i then (1 : ℝ) else 0)))) / 2 -
        ∑ k : Fin n, b k * (if k = i then (1 : ℝ) else 0)) (y i) := by
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t => ∑ l : Fin n,
            A k l * Real.exp (Function.update y i t k + Function.update y i t l))
          (∑ l : Fin n, A k l * (Real.exp (y k + y l) *
            ((if k = i then (1 : ℝ) else 0) + (if l = i then (1 : ℝ) else 0)))) (y i) := by
      intro k _
      exact HasDerivAt.fun_sum (fun l _ => by
        have hd := ((hupd k).add (hupd l)).exp.const_mul (A k l)
        simpa [Function.update_eq_self] using hd)
    have h2 := (HasDerivAt.fun_sum h1).div_const 2
    have h3 : HasDerivAt (fun t => ∑ k : Fin n, b k * Function.update y i t k)
        (∑ k : Fin n, b k * (if k = i then (1 : ℝ) else 0)) (y i) :=
      HasDerivAt.fun_sum (fun k _ => (hupd k).const_mul (b k))
    exact h2.sub h3
  have hlin : (∑ k : Fin n, b k * (if k = i then (1 : ℝ) else 0)) = b i := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hquad_sum : (∑ k : Fin n, ∑ l : Fin n,
      A k l * (Real.exp (y k + y l) *
        ((if k = i then (1 : ℝ) else 0) + (if l = i then (1 : ℝ) else 0)))) / 2 =
      ∑ j : Fin n, A i j * Real.exp (y i) * Real.exp (y j) := by
    have hsplit : ∀ k l : Fin n,
        A k l * (Real.exp (y k + y l) *
          ((if k = i then (1 : ℝ) else 0) + (if l = i then (1 : ℝ) else 0))) =
        (if k = i then A k l * Real.exp (y k + y l) else 0) +
          (if l = i then A k l * Real.exp (y k + y l) else 0) := by
      intro k l
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hp1 : (∑ k : Fin n, ∑ l : Fin n,
        if k = i then A k l * Real.exp (y k + y l) else 0) =
        ∑ j : Fin n, A i j * Real.exp (y i + y j) := by
      have hinner : ∀ k : Fin n,
          (∑ l : Fin n, if k = i then A k l * Real.exp (y k + y l) else 0) =
          if k = i then ∑ l : Fin n, A k l * Real.exp (y k + y l) else 0 := by
        intro k
        split_ifs <;> simp
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hp2 : (∑ k : Fin n, ∑ l : Fin n,
        if l = i then A k l * Real.exp (y k + y l) else 0) =
        ∑ j : Fin n, A i j * Real.exp (y i + y j) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hAsym k i, add_comm (y k) (y i)]
    rw [hp1, hp2]
    have hhalf : ((∑ j : Fin n, A i j * Real.exp (y i + y j)) +
        ∑ j : Fin n, A i j * Real.exp (y i + y j)) / 2 =
        ∑ j : Fin n, A i j * Real.exp (y i + y j) := by ring
    rw [hhalf]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Real.exp_add, mul_assoc]
  have h0 : deriv f (y i) = 0 := hmin.deriv_eq_zero
  rw [hderiv_raw.deriv, hquad_sum, hlin] at h0
  linarith
