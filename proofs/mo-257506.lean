import OMAStatements.S_mo_257506

/-!
Proof (Gauss quadrature argument).

Let `W i = ∫ ℓ_i` where `ℓ_i` are the Lagrange basis polynomials at the nodes `x i`.
For a polynomial `r` of degree `< 2N`, divide by the monic `g`: `r = (r %ₘ g) + g * (r /ₘ g)`.
The quotient has degree `< N`, so its integral against `g` vanishes, and the remainder has
degree `< N` and agrees with `r` at the roots `x i`, hence equals the interpolant of `r`.
So `∫ r = ∑ i, r (x i) * W i` (exact quadrature). Taking `r = ℓ_i ^ 2` gives `W i = ∫ ℓ_i ^ 2 ≥ 0`,
and `r = 1` gives `∑ W i = μ(univ)`.

Let `P` be the interpolant of `f` and `D = q - P`, the interpolant of the node values of `q - f`,
which are bounded by `E`. Then `∫ D ^ 2 = ∑ D (x i) ^ 2 * W i ≤ E ^ 2 * μ(univ)`, and
`∫ (f - q) ^ 2 ≤ E ^ 2 * μ(univ)` because `μ` is carried by `Ω`.
Finally `(f - P) ^ 2 ≤ 2 (f - q) ^ 2 + 2 D ^ 2`, so `∫ (f - P) ^ 2 ≤ 4 E ^ 2 μ(univ)`.
-/

open MeasureTheory Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_257506.main := by
  intro Ω μ _ hΩ hm N hN g hg hd orth x hx hxΩ roots f hf q hq E hE approx
  classical
  set W : Fin N → ℝ := fun i => ∫ t, (Lagrange.basis Finset.univ x i).eval t ∂μ with hWdef
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin N)) := hx.injOn
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  have quad : ∀ r : ℝ[X], r.natDegree < 2 * N →
      ∫ t, r.eval t ∂μ = ∑ i, r.eval (x i) * W i := by
    intro r hr
    have hdecomp := Polynomial.modByMonic_add_div r g
    have hdiv : (r /ₘ g).natDegree < N := by
      rw [Polynomial.natDegree_divByMonic r hg, hd]
      omega
    have hmod : r %ₘ g = Lagrange.interpolate Finset.univ x (fun i => r.eval (x i)) := by
      apply Lagrange.eq_interpolate_of_eval_eq _ hinj
      · rw [hcard]
        have := Polynomial.degree_modByMonic_lt r hg
        rwa [Polynomial.degree_eq_natDegree hg.ne_zero, hd] at this
      · intro i _
        have := congrArg (Polynomial.eval (x i)) hdecomp
        simp only [Polynomial.eval_add, Polynomial.eval_mul, roots i, zero_mul,
          add_zero] at this
        exact this
    have h1 : (fun t => r.eval t) =
        fun t => (r %ₘ g).eval t + g.eval t * (r /ₘ g).eval t := by
      funext t
      conv_lhs => rw [← hdecomp]
      simp only [Polynomial.eval_add, Polynomial.eval_mul]
    have hint2 : Integrable (fun t => g.eval t * (r /ₘ g).eval t) μ := by
      simpa only [Polynomial.eval_mul] using hm (g * (r /ₘ g))
    rw [h1, integral_add (hm _) hint2, orth _ hdiv, add_zero, hmod,
      Lagrange.interpolate_apply]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [integral_finsetSum _ (fun i _ => (hm (Lagrange.basis Finset.univ x i)).const_mul _)]
    simp only [integral_const_mul, hWdef]
  have hbasis : ∀ i j, (Lagrange.basis Finset.univ x i).eval (x j) = if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      exact Lagrange.eval_basis_self hinj (Finset.mem_univ _)
    · exact Lagrange.eval_basis_of_ne hij (Finset.mem_univ _)
  have hWnn : ∀ i, 0 ≤ W i := by
    intro i
    have hdeg : (Lagrange.basis Finset.univ x i ^ 2).natDegree < 2 * N := by
      rw [Polynomial.natDegree_pow, Lagrange.natDegree_basis hinj (Finset.mem_univ _), hcard]
      omega
    have := quad _ hdeg
    simp only [Polynomial.eval_pow, hbasis] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (fun h => absurd (Finset.mem_univ i) h)] at this
    simp only [if_true, one_pow, one_mul] at this
    rw [← this]
    exact integral_nonneg fun t => sq_nonneg _
  have hWsum : ∑ i, W i = μ.real Set.univ := by
    have := quad 1 (by simp; omega)
    simp only [Polynomial.eval_one, one_mul, integral_const, smul_eq_mul, mul_one] at this
    exact this.symm
  set h : Fin N → ℝ := (fun i => q.eval (x i)) - (fun i => f (x i)) with hhdef
  set P := Lagrange.interpolate Finset.univ x (fun i => f (x i)) with hPdef
  set D := Lagrange.interpolate Finset.univ x h with hDdef
  have hqdeg : q.degree < (Finset.univ : Finset (Fin N)).card := by
    rw [hcard]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hq)
  have hDeq : D = q - P := by
    rw [hDdef, hhdef, map_sub, ← Lagrange.eq_interpolate hinj hqdeg]
  have hhE : ∀ i, h i ^ 2 ≤ E ^ 2 := by
    intro i
    have := approx (x i) (hxΩ i)
    have h2 := abs_le.mp this
    simp only [hhdef, Pi.sub_apply]
    nlinarith [h2.1, h2.2]
  have hDint : ∫ t, (D.eval t) ^ 2 ∂μ ≤ E ^ 2 * μ.real Set.univ := by
    have hdeg : (D ^ 2).natDegree < 2 * N := by
      have h1 : D.natDegree ≤ N - 1 := by
        apply Polynomial.natDegree_le_of_degree_le
        have := Lagrange.degree_interpolate_le (r := h) hinj
        rwa [hcard] at this
      have := Polynomial.natDegree_pow_le (p := D) (n := 2)
      omega
    have := quad _ hdeg
    simp only [Polynomial.eval_pow] at this
    rw [this, ← hWsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hDdef, Lagrange.eval_interpolate_at_node h hinj (Finset.mem_univ _)]
    exact mul_le_mul_of_nonneg_right (hhE i) (hWnn i)
  -- the uniform approximation part
  have hF1meas : AEStronglyMeasurable (fun t => (f t - q.eval t) ^ 2) μ :=
    (hf.1.sub q.continuous.aestronglyMeasurable).pow 2
  have hF1bd : ∀ᵐ t ∂μ, (f t - q.eval t) ^ 2 ≤ E ^ 2 := by
    filter_upwards [hΩ] with t ht
    have h2 := abs_le.mp (approx t ht)
    nlinarith [h2.1, h2.2]
  have hF1int : Integrable (fun t => (f t - q.eval t) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (E ^ 2)) hF1meas ?_
    filter_upwards [hF1bd] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ht
  have hF1 : ∫ t, (f t - q.eval t) ^ 2 ∂μ ≤ E ^ 2 * μ.real Set.univ := by
    calc ∫ t, (f t - q.eval t) ^ 2 ∂μ ≤ ∫ _, E ^ 2 ∂μ :=
          integral_mono_ae hF1int (integrable_const _) hF1bd
      _ = E ^ 2 * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hF2int : Integrable (fun t => (D.eval t) ^ 2) μ := by
    have hfun : (fun t => (D.eval t) ^ 2) = fun t => (D ^ 2).eval t := by
      funext t
      rw [Polynomial.eval_pow]
    rw [hfun]
    exact hm _
  have hmain : ∫ t, (f t - P.eval t) ^ 2 ∂μ ≤ 4 * E ^ 2 * μ.real Set.univ := by
    have hle : ∫ t, (f t - P.eval t) ^ 2 ∂μ ≤
        ∫ t, (2 * (f t - q.eval t) ^ 2 + 2 * (D.eval t) ^ 2) ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => sq_nonneg _)
        ((hF1int.const_mul 2).add (hF2int.const_mul 2)) (Filter.Eventually.of_forall fun t => ?_)
      have : D.eval t = q.eval t - P.eval t := by rw [hDeq, Polynomial.eval_sub]
      simp only
      rw [this]
      nlinarith [sq_nonneg (f t - q.eval t - (q.eval t - P.eval t))]
    rw [integral_add (hF1int.const_mul 2) (hF2int.const_mul 2), integral_const_mul,
      integral_const_mul] at hle
    linarith
  have hm0 : 0 ≤ μ.real Set.univ := measureReal_nonneg
  calc Real.sqrt (∫ t, (f t - P.eval t) ^ 2 ∂μ) ≤ Real.sqrt (4 * E ^ 2 * μ.real Set.univ) :=
        Real.sqrt_le_sqrt hmain
    _ = 2 * Real.sqrt (μ.real Set.univ) * E := by
        rw [show 4 * E ^ 2 * μ.real Set.univ = (2 * E) ^ 2 * μ.real Set.univ by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
