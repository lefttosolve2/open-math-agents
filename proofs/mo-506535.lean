import OMAStatements.S_mo_506535
import Mathlib

/-!
The candidate derivative is `L h = ∑ᵢ hᵢ • Dᵢ f(a)`. Change one coordinate at a time:
`y_k` takes the first `k` coordinates from `a + h` and the rest from `a`, so
`f(a + h) - f(a) = ∑_{k<n} (f(y_{k+1}) - f(y_k))`. On the `k`-th step only coordinate `k` moves,
and the mean value inequality applied to `t ↦ f(update y_k k t) - t • D_k f(a)` bounds the
step's error by `η |h_k|` once every point on the way is within `δ` of `a`, where `δ` is chosen
from the continuity of the partials at `a`. Summing gives `‖f(a+h) - f(a) - L h‖ ≤ n η ‖h‖`.
-/

open Filter Topology Function

theorem OMA.solution : type_of% @OMA.S_mo_506535.main := by
  intro n m U f a hU ha hpart hcont
  set D : Fin n → (Fin n → ℝ) → (Fin m → ℝ) :=
    fun i x => deriv (fun t : ℝ => f (update x i t)) (x i) with hD
  set L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (D i a) with hL
  have hLh : ∀ h : Fin n → ℝ, L h = ∑ i : Fin n, h i • D i a := by
    intro h
    simp [hL]
  refine ⟨L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set η : ℝ := c / (n + 1) with hη
  have hη0 : 0 < η := by positivity
  -- a neighbourhood of `a` inside `U` where every partial is within `η` of its value at `a`
  have hev : ∀ᶠ x in 𝓝 a, x ∈ U ∧ ∀ i, ‖D i x - D i a‖ < η := by
    refine Filter.Eventually.and (hU.mem_nhds ha) ?_
    rw [eventually_all]
    intro i
    have := (hcont i).eventually (Metric.ball_mem_nhds (D i a) hη0)
    filter_upwards [this] with x hx
    rw [dist_eq_norm] at hx
    exact hx
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  -- the path
  set y : ℕ → (Fin n → ℝ) := fun k j => if (j : ℕ) < k then a j + h j else a j with hy
  have hy0 : y 0 = a := by funext j; simp [hy]
  have hyn : y n = a + h := by funext j; simp [hy, j.2]
  have hstep : ∀ k (hk : k < n), y (k + 1) = update (y k) ⟨k, hk⟩ (a ⟨k, hk⟩ + h ⟨k, hk⟩) := by
    intro k hk
    funext j
    by_cases hj : j = ⟨k, hk⟩
    · subst hj; simp [hy]
    · rw [update_of_ne hj]
      have : (j : ℕ) ≠ k := fun h' => hj (Fin.ext h')
      simp only [hy]
      split_ifs <;> first | rfl | omega
  have hyk : ∀ k (hk : k < n), y k ⟨k, hk⟩ = a ⟨k, hk⟩ := by
    intro k hk; simp [hy]
  -- each step
  have hone : ∀ k (hk : k < n), ‖f (y (k + 1)) - f (y k) - h ⟨k, hk⟩ • D ⟨k, hk⟩ a‖ ≤
      η * ‖h‖ := by
    intro k hk
    set i : Fin n := ⟨k, hk⟩ with hi
    set s := Set.uIcc (a i) (a i + h i) with hs
    have hnear : ∀ t ∈ s, dist (update (y k) i t) a < δ := by
      intro t ht
      rw [dist_pi_lt_iff hδ]
      intro j
      rw [Real.dist_eq]
      have hhj : |h j| ≤ ‖h‖ := by
        have := norm_le_pi_norm h j
        rwa [Real.norm_eq_abs] at this
      by_cases hj : j = i
      · subst hj
        rw [update_self]
        have : |t - a i| ≤ |h i| := by
          rcases le_total 0 (h i) with h0 | h0
          · rw [hs, Set.uIcc_of_le (by linarith)] at ht
            rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg h0]; linarith [ht.2]
          · rw [hs, Set.uIcc_of_ge (by linarith)] at ht
            rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos h0]; linarith [ht.1]
        linarith
      · rw [update_of_ne hj]
        simp only [hy]
        split_ifs
        · rw [show a j + h j - a j = h j by ring]; linarith
        · simp; exact hδ
    have hderiv : ∀ t ∈ s, HasDerivWithinAt (fun t => f (update (y k) i t) - t • D i a)
        (D i (update (y k) i t) - D i a) s t := by
      intro t ht
      have hz := hball (hnear t ht)
      have hdiff := hpart _ hz.1 i
      rw [update_self] at hdiff
      have e : (fun s : ℝ => f (update (update (y k) i t) i s)) =
          fun s : ℝ => f (update (y k) i s) := by
        funext s; rw [update_idem]
      rw [e] at hdiff
      have hD' : D i (update (y k) i t) = deriv (fun s : ℝ => f (update (y k) i s)) t := by
        simp only [hD, update_self, e]
      rw [hD']
      have h3 : HasDerivAt (fun t => f (update (y k) i t) - t • D i a)
          (deriv (fun s => f (update (y k) i s)) t - D i a) t := by
        have := hdiff.hasDerivAt.sub ((hasDerivAt_id t).smul_const (D i a))
        simp only [one_smul] at this
        exact this
      exact h3.hasDerivWithinAt
    have hbound : ∀ t ∈ s, ‖D i (update (y k) i t) - D i a‖ ≤ η := by
      intro t ht
      exact ((hball (hnear t ht)).2 i).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    have e1 : f (update (y k) i (a i + h i)) = f (y (k + 1)) := by rw [hstep k hk]
    have e2 : f (update (y k) i (a i)) = f (y k) := by
      rw [← hyk k hk, update_eq_self]
    rw [e1, e2] at hmvt
    have e3 : f (y (k + 1)) - (a i + h i) • D i a - (f (y k) - a i • D i a) =
        f (y (k + 1)) - f (y k) - h i • D i a := by
      rw [add_smul]; abel
    rw [e3] at hmvt
    refine hmvt.trans ?_
    rw [show a i + h i - a i = h i by ring]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) hη0.le
  -- telescoping
  set E : ℕ → (Fin m → ℝ) := fun k => if hk : k < n then
    f (y (k + 1)) - f (y k) - h ⟨k, hk⟩ • D ⟨k, hk⟩ a else 0 with hE
  have hsum : ∑ k ∈ Finset.range n, (f (y (k + 1)) - f (y k)) = f (y n) - f (y 0) :=
    Finset.sum_range_sub (fun k => f (y k)) n
  rw [hyn, hy0] at hsum
  have htel : f (a + h) - f a - L h = ∑ k ∈ Finset.range n, E k := by
    rw [hLh, Finset.sum_fin_eq_sum_range, ← hsum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [hE, dif_pos hk]
  rw [htel]
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ k ∈ Finset.range n, ‖E k‖ ≤ η * ‖h‖ := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [hE, dif_pos hk]
    exact hone k hk
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
  rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith
