import OMAStatements.S_mo_457970

/-!
# Proof of Closed-Form Riemannian Hessian of the Karcher Mean on $\mathbb{S}_{++}^d$ (`mo-457970`)

Zero-extra-import proof of `OMA.S_mo_457970.main`:
1. Exact hyperbolic Jacobi-field ODE verification for `jacobiMode` and `jacobiModeDeriv`.
2. Spectral bounds $1 \le \psi(u) \le 1 + |u|$ and rigidity $\psi(u) = 1 \iff u = 0$ via
   monotonicity of $u \cosh u - \sinh u$ and `Real.add_one_le_exp (2 * u)`.
3. Two-sided Karcher Hessian bounds and flat commuting identity.
4. Exact 1D geodesic derivatives along $\gamma(t) = x \exp(t v / x)$ and unique geometric-mean
   characterization.
-/

namespace OMA.P_mo_457970

open scoped BigOperators
open OMA.S_mo_457970

/-! ### Section 1: Hyperbolic Jacobi-Field ODE Derivation -/

private lemma jacobiMode_properties (ω v : ℝ) :
    jacobiMode ω v 0 = 0 ∧
    jacobiMode ω v 1 = v ∧
    (∀ t : ℝ,
      HasDerivAt (jacobiMode ω v) (jacobiModeDeriv ω v t) t ∧
      HasDerivAt (jacobiModeDeriv ω v) (ω ^ 2 * jacobiMode ω v t) t) ∧
    jacobiModeDeriv ω v 1 = hessKernel ω * v := by
  by_cases hω : ω = 0
  · subst hω
    have hf : jacobiMode 0 v = fun t => t * v := by
      funext t; simp [jacobiMode]
    have hfd : jacobiModeDeriv 0 v = fun _ => v := by
      funext t; simp [jacobiModeDeriv]
    refine ⟨by simp [jacobiMode], by simp [jacobiMode], ?_, by simp [jacobiModeDeriv, hessKernel]⟩
    intro t
    rw [hf, hfd]
    refine ⟨?_, ?_⟩
    · simpa using (hasDerivAt_id t).mul_const v
    · simpa using hasDerivAt_const t v
  · have hf : jacobiMode ω v = fun t => Real.sinh (ω * t) / Real.sinh ω * v := by
      funext t; simp [jacobiMode, hω]
    have hfd : jacobiModeDeriv ω v = fun t => ω * Real.cosh (ω * t) / Real.sinh ω * v := by
      funext t; simp [jacobiModeDeriv, hω]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [jacobiMode, hω]
    · simp [jacobiMode, hω]
    · intro t
      rw [hf, hfd]
      have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      refine ⟨?_, ?_⟩
      · have h1 := (((Real.hasDerivAt_sinh (ω * t)).comp t hlin).div_const (Real.sinh ω)).mul_const v
        have heq : Real.cosh (ω * t) * ω / Real.sinh ω * v =
            ω * Real.cosh (ω * t) / Real.sinh ω * v := by ring
        rwa [heq] at h1
      · have h1 := ((((Real.hasDerivAt_cosh (ω * t)).comp t hlin).const_mul ω).div_const
            (Real.sinh ω)).mul_const v
        have heq : ω * (Real.sinh (ω * t) * ω) / Real.sinh ω * v =
            ω ^ 2 * (Real.sinh (ω * t) / Real.sinh ω * v) := by ring
        rwa [heq] at h1
    · simp [jacobiModeDeriv, hessKernel, hω]

/-! ### Section 2: Spectral Bounds on $\psi(u) = u \coth(u)$ -/

private lemma sinh_lt_mul_cosh_of_pos {u : ℝ} (hu : 0 < u) :
    Real.sinh u < u * Real.cosh u := by
  let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt g (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub (Real.hasDerivAt_sinh t)
    have heq : 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
    rwa [heq] at h1
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg_deriv t).deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have hlt : g 0 < g u := hg_mono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (le_of_lt hu) hu
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma mul_cosh_le_one_add_mul_sinh (u : ℝ) :
    u * Real.cosh u ≤ (1 + u) * Real.sinh u := by
  have hexp : 2 * u + 1 ≤ Real.exp (2 * u) := Real.add_one_le_exp (2 * u)
  have hpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hmul : (2 * u + 1) * Real.exp (-u) ≤ Real.exp (2 * u) * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right hexp (le_of_lt hpos)
  have h2u : Real.exp (2 * u) * Real.exp (-u) = Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2u] at hmul
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith

private lemma hessKernel_properties (u : ℝ) :
    hessKernel (-u) = hessKernel u ∧
    1 ≤ hessKernel u ∧
    (hessKernel u = 1 ↔ u = 0) ∧
    hessKernel u ≤ 1 + |u| := by
  have heven : hessKernel (-u) = hessKernel u := by
    by_cases hu : u = 0
    · subst hu; simp [hessKernel]
    · have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
      simp only [hessKernel, hu, hnu, ↓reduceIte, Real.cosh_neg, Real.sinh_neg]
      ring
  have hpos_case : ∀ x : ℝ, 0 < x → 1 < hessKernel x ∧ hessKernel x ≤ 1 + x := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    have hspos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    simp only [hessKernel, hxne, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hspos, one_mul]
      exact sinh_lt_mul_cosh_of_pos hx
    · rw [div_le_iff₀ hspos]
      exact mul_cosh_le_one_add_mul_sinh x
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hpos : 0 < -u := neg_pos.mpr hlt
    rcases hpos_case (-u) hpos with ⟨h1, h2⟩
    rw [heven] at h1 h2
    refine ⟨heven, le_of_lt h1, ⟨fun heq => by linarith, fun h0 => by linarith⟩, ?_⟩
    rw [abs_of_neg hlt]
    exact h2
  · simp [hessKernel]
  · rcases hpos_case u hgt with ⟨h1, h2⟩
    refine ⟨heven, le_of_lt h1, ⟨fun heq => by linarith, fun h0 => by linarith⟩, ?_⟩
    rw [abs_of_pos hgt]
    exact h2

/-! ### Section 3: Closed-Form Karcher Hessian Bounds -/

private lemma karcherHessQuad_bounds {n d : Nat} (hn : 0 < n)
    (lam : Fin n → Fin d → ℝ) (V : Fin n → Fin d → Fin d → ℝ) (normSq Dmax : ℝ)
    (hnorm : ∀ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, (V i j k) ^ 2 = normSq)
    (hspread : ∀ i j k, |lam i j - lam i k| / 2 ≤ Dmax)
    (_ : 0 ≤ Dmax) :
    2 * normSq ≤ karcherHessQuad lam V ∧
    karcherHessQuad lam V ≤ 2 * (1 + Dmax) * normSq ∧
    ((∀ i j k, lam i j = lam i k) → karcherHessQuad lam V = 2 * normSq) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h2n_nonneg : 0 ≤ 2 / (n : ℝ) := by positivity
  have hsum_lower :
      (n : ℝ) * normSq ≤
        ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d,
          hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2 := by
    calc (n : ℝ) * normSq = ∑ _i : Fin n, normSq := by simp
      _ = ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, 1 * (V i j k) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [one_mul, hnorm i]
      _ ≤ ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d,
            hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_right (hessKernel_properties _).2.1 (sq_nonneg _)
  have hsum_upper :
      ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d,
        hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2 ≤
      (n : ℝ) * ((1 + Dmax) * normSq) := by
    calc ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d,
            hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2
        ≤ ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, (1 + Dmax) * (V i j k) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => ?_
            have hle : hessKernel ((lam i j - lam i k) / 2) ≤ 1 + Dmax := by
              have h1 := (hessKernel_properties ((lam i j - lam i k) / 2)).2.2.2
              have habs : |(lam i j - lam i k) / 2| = |lam i j - lam i k| / 2 := by
                rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              rw [habs] at h1
              linarith [hspread i j k]
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ∑ i : Fin n, (1 + Dmax) * normSq := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [← Finset.mul_sum, hnorm i]
      _ = (n : ℝ) * ((1 + Dmax) * normSq) := by simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [karcherHessQuad]
    calc 2 * normSq = (2 / (n : ℝ)) * ((n : ℝ) * normSq) := by field_simp
      _ ≤ (2 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d,
            hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_lower h2n_nonneg
  · simp only [karcherHessQuad]
    calc (2 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d,
            hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2
        ≤ (2 / (n : ℝ)) * ((n : ℝ) * ((1 + Dmax) * normSq)) :=
          mul_le_mul_of_nonneg_left hsum_upper h2n_nonneg
      _ = 2 * (1 + Dmax) * normSq := by field_simp
  · intro hcomm
    simp only [karcherHessQuad]
    have hsum : ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d,
        hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2 = (n : ℝ) * normSq := by
      have hterm : ∀ i j k, hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2 = (V i j k) ^ 2 := by
        intro i j k
        rw [hcomm i j k, sub_self, zero_div]
        simp [hessKernel]
      simp only [hterm, hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp

/-! ### Section 4: Explicit 1D Geodesic Derivatives and Geometric Mean Minimizer -/

private lemma karcher1D_geodesic_properties {n : Nat} (hn : 0 < n)
    (A : Fin n → ℝ) (hA : ∀ i, 0 < A i) (x v : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => karcher1D A (x * Real.exp (t * (v / x))))
      ((2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x / A i)) * (v / x)) 0 ∧
    HasDerivAt (fun t : ℝ =>
        (2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x * Real.exp (t * (v / x)) / A i)) * (v / x))
      (2 * (v / x) ^ 2) 0 ∧
    ((∑ i : Fin n, Real.log (x / A i) = 0) ↔
      x = Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (A i))) := by
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hlog_div : ∀ (i : Fin n) (t : ℝ),
      Real.log (A i / (x * Real.exp (t * (v / x)))) =
        Real.log (A i / x) - t * (v / x) := by
    intro i t
    have h1 : A i / (x * Real.exp (t * (v / x))) = (A i / x) / Real.exp (t * (v / x)) := by
      field_simp
    rw [h1, Real.log_div (ne_of_gt (div_pos (hA i) hx)) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp]
  have hlog_div2 : ∀ (i : Fin n) (t : ℝ),
      Real.log (x * Real.exp (t * (v / x)) / A i) =
        Real.log (x / A i) + t * (v / x) := by
    intro i t
    have h1 : x * Real.exp (t * (v / x)) / A i = (x / A i) * Real.exp (t * (v / x)) := by
      field_simp
    rw [h1, Real.log_mul (ne_of_gt (div_pos hx (hA i))) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp]
  have hlog_inv : ∀ i : Fin n, Real.log (A i / x) = -Real.log (x / A i) := by
    intro i
    rw [Real.log_div (ne_of_gt (hA i)) (ne_of_gt hx),
      Real.log_div (ne_of_gt hx) (ne_of_gt (hA i))]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hfn : (fun t : ℝ => karcher1D A (x * Real.exp (t * (v / x)))) =
        fun t : ℝ => (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (A i / x) - t * (v / x)) ^ 2 := by
      funext t
      simp only [karcher1D, hlog_div]
    rw [hfn]
    have hterm : ∀ i : Fin n,
        HasDerivAt (fun t : ℝ => (Real.log (A i / x) - t * (v / x)) ^ 2)
          (2 * Real.log (x / A i) * (v / x)) 0 := by
      intro i
      have hlin : HasDerivAt (fun t : ℝ => Real.log (A i / x) - t * (v / x)) (-(v / x)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => Real.log (A i / x) - t * (v / x)) (0 - 1 * (v / x)) 0 :=
          (hasDerivAt_const (0 : ℝ) (Real.log (A i / x))).fun_sub
            ((hasDerivAt_id (0 : ℝ)).mul_const (v / x))
        have heq : (0 : ℝ) - 1 * (v / x) = -(v / x) := by ring
        rwa [heq] at h1
      have hsq := hlin.fun_pow 2
      have heq : ((2 : ℕ) : ℝ) * (Real.log (A i / x) - 0 * (v / x)) ^ (2 - 1) * -(v / x) =
          2 * Real.log (x / A i) * (v / x) := by
        rw [hlog_inv i]
        norm_num
      rwa [heq] at hsq
    have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin n, (Real.log (A i / x) - t * (v / x)) ^ 2)
        (∑ i : Fin n, 2 * Real.log (x / A i) * (v / x)) 0 :=
      HasDerivAt.fun_sum fun i _ => hterm i
    have hmul := hsum.const_mul (1 / (n : ℝ))
    have heq : (1 / (n : ℝ)) * ∑ i : Fin n, 2 * Real.log (x / A i) * (v / x) =
        (2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x / A i)) * (v / x) := by
      have hrew : ∀ i : Fin n, 2 * Real.log (x / A i) * (v / x) =
          (2 * (v / x)) * Real.log (x / A i) := fun i => by ring
      simp only [hrew, ← Finset.mul_sum]
      ring
    rwa [heq] at hmul
  · have hfn : (fun t : ℝ =>
        (2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x * Real.exp (t * (v / x)) / A i)) * (v / x)) =
        fun t : ℝ =>
          (2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x / A i)) * (v / x) + t * (2 * (v / x) ^ 2) := by
      funext t
      simp only [hlog_div2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hfn]
    have h1 : HasDerivAt (fun t : ℝ =>
        (2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x / A i)) * (v / x) + t * (2 * (v / x) ^ 2))
        (0 + 1 * (2 * (v / x) ^ 2)) 0 :=
      (hasDerivAt_const (0 : ℝ)
        ((2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x / A i)) * (v / x))).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (2 * (v / x) ^ 2))
    have heq : (0 : ℝ) + 1 * (2 * (v / x) ^ 2) = 2 * (v / x) ^ 2 := by ring
    rwa [heq] at h1
  · have hsum_split : ∑ i : Fin n, Real.log (x / A i) =
        (n : ℝ) * Real.log x - ∑ i : Fin n, Real.log (A i) := by
      have hrew : ∀ i : Fin n, Real.log (x / A i) = Real.log x - Real.log (A i) :=
        fun i => Real.log_div (ne_of_gt hx) (ne_of_gt (hA i))
      simp only [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_split]
    constructor
    · intro h0
      have hlogx : Real.log x = (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (A i) := by
        have h1 : (n : ℝ) * Real.log x = ∑ i : Fin n, Real.log (A i) := by linarith
        field_simp
        linarith
      calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
        _ = Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (A i)) := by rw [hlogx]
    · intro hx_eq
      have hlogx : Real.log x = (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (A i) := by
        rw [hx_eq, Real.log_exp]
      rw [hlogx]
      field_simp
      ring

end OMA.P_mo_457970

theorem OMA.solution : type_of% @OMA.S_mo_457970.main := by
  open OMA.S_mo_457970 OMA.P_mo_457970 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω v
    exact jacobiMode_properties ω v
  · intro u
    exact hessKernel_properties u
  · intro n d hn lam V normSq Dmax hnorm hspread hD
    exact karcherHessQuad_bounds hn lam V normSq Dmax hnorm hspread hD
  · intro n hn A hA x v hx
    exact karcher1D_geodesic_properties hn A hA x v hx
