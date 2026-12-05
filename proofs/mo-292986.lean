import OMAStatements.S_mo_292986
import Mathlib

/-
Disproof. Both alternatives say that the tangential part of DX(x)(X x) vanishes on the sphere
(for the J-alternative: the derivative of y x X(y) in the direction X x is x x DX(x)(X x), which is
tangent, so it must vanish, so DX(x)(X x) is parallel to x). Along the periodic trajectory g this
gives g'' = -K g with K = |g'|^2 a positive constant, so g stays in a plane with a constant unit
normal n. Differentiating the condition in the direction n (second derivatives of X, symmetric)
yields the Riccati equation b' = -(K + b^2) for b(t) = <DX(g t) n, n>. But b is periodic, so by
Rolle b' vanishes somewhere, which is impossible since K > 0.
-/

open scoped RealInnerProductSpace

namespace OMA.Aux292986

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem decomp (x e n u : E) (hx : ‖x‖ = 1) (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hxe : ⟪x, e⟫ = 0) (hxn : ⟪x, n⟫ = 0) (hen : ⟪e, n⟫ = 0) :
    u = ⟪x, u⟫ • x + ⟪e, u⟫ • e + ⟪n, u⟫ • n := by
  have hon : Orthonormal ℝ (![x, e, n] : Fin 3 → E) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hx, he, hn, hxe, hxn, hen, real_inner_comm]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (![x, e, n] : Fin 3 → E)) := by
    rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  have h := (OrthonormalBasis.mk hon hsp).sum_repr' u
  simp only [OrthonormalBasis.coe_mk, Fin.sum_univ_three] at h
  simpa using h.symm

theorem exists_normal (p q : E) : ∃ n : E, ‖n‖ = 1 ∧ ⟪p, n⟫ = 0 ∧ ⟪q, n⟫ = 0 := by
  let K : Submodule ℝ E := Submodule.span ℝ (({p, q} : Finset E) : Set E)
  have h1 : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card (R := ℝ) ({p, q} : Finset E)).trans Finset.card_le_two
  have h2 := Submodule.finrank_add_finrank_orthogonal K
  have h3 : Module.finrank ℝ E = 3 := by simp
  have h4 : 0 < Module.finrank ℝ Kᗮ := by omega
  obtain ⟨⟨m, hm⟩, hm0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h4
  have hm0' : m ≠ 0 := fun h => hm0 (by ext1; simpa using h)
  have hp : p ∈ K := Submodule.subset_span (by simp)
  have hq : q ∈ K := Submodule.subset_span (by simp)
  rw [Submodule.mem_orthogonal] at hm
  refine ⟨(‖m‖)⁻¹ • m, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm0')]
  · rw [inner_smul_right, hm p hp, mul_zero]
  · rw [inner_smul_right, hm q hq, mul_zero]

theorem key (X : E → E) (x n : E) (hx : ‖x‖ = 1) (hn : ‖n‖ = 1) (hxn : ⟪x, n⟫ = 0)
    (hX : AnalyticAt ℝ X x)
    (hT : ∀ y : E, ‖y‖ = 1 → ⟪y, X y⟫ = 0)
    (hC : ∀ y : E, ‖y‖ = 1 → fderiv ℝ X y (X y) = ⟪y, fderiv ℝ X y (X y)⟫ • y) :
    ⟪fderiv ℝ (fderiv ℝ X) x n (X x), n⟫ + ⟪fderiv ℝ X x (fderiv ℝ X x n), n⟫
        = ⟪x, fderiv ℝ X x (X x)⟫ ∧
      ⟪n, X x⟫ + ⟪x, fderiv ℝ X x n⟫ = 0 := by
  set σ : ℝ → E := fun s => Real.cos s • x + Real.sin s • n with hσ
  have hnx : ⟪n, x⟫ = 0 := by rw [real_inner_comm]; exact hxn
  have hσn : ∀ s, ⟪σ s, n⟫ = Real.sin s := by
    intro s
    simp only [hσ, inner_add_left, inner_smul_left, hxn, real_inner_self_eq_norm_sq, hn]
    simp
  have hσ1 : ∀ s, ‖σ s‖ = 1 := by
    intro s
    have h : ‖σ s‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [hσ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hx, hn, hxn, hnx]
      simp only [conj_trivial]
      nlinarith [Real.sin_sq_add_cos_sq s]
    have h0 : 0 ≤ ‖σ s‖ := norm_nonneg _
    nlinarith
  have hσ0 : σ 0 = x := by simp [hσ]
  have hσd : HasDerivAt σ n 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Real.cos s • x) (-(Real.sin 0) • x) 0 :=
      (Real.hasDerivAt_cos 0).smul_const x
    have h2 : HasDerivAt (fun s : ℝ => Real.sin s • n) (Real.cos 0 • n) 0 :=
      (Real.hasDerivAt_sin 0).smul_const n
    have h3 := h1.add h2
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h3
    exact h3
  have hX2 : ContDiffAt ℝ 2 X x := hX.contDiffAt
  have hXd : HasFDerivAt X (fderiv ℝ X x) x :=
    (hX2.differentiableAt (by norm_num)).hasFDerivAt
  have hD1 : ContDiffAt ℝ 1 (fderiv ℝ X) x := hX2.fderiv_right (by norm_num)
  have hDd : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) x) x :=
    (hD1.differentiableAt (by norm_num)).hasFDerivAt
  have hF : HasFDerivAt (fun y => fderiv ℝ X y (X y))
      ((fderiv ℝ X x).comp (fderiv ℝ X x) + (fderiv ℝ (fderiv ℝ X) x).flip (X x)) x :=
    hDd.clm_apply hXd
  have hXσ : HasDerivAt (fun s => X (σ s)) (fderiv ℝ X x n) 0 := by
    have hXd' : HasFDerivAt X (fderiv ℝ X x) (σ 0) := by rw [hσ0]; exact hXd
    exact hXd'.comp_hasDerivAt (0 : ℝ) hσd
  have hFσ : HasDerivAt (fun s => fderiv ℝ X (σ s) (X (σ s)))
      (((fderiv ℝ X x).comp (fderiv ℝ X x) + (fderiv ℝ (fderiv ℝ X) x).flip (X x)) n) 0 := by
    have hF' : HasFDerivAt (fun y => fderiv ℝ X y (X y))
      ((fderiv ℝ X x).comp (fderiv ℝ X x) + (fderiv ℝ (fderiv ℝ X) x).flip (X x)) (σ 0) := by
      rw [hσ0]; exact hF
    exact hF'.comp_hasDerivAt (0 : ℝ) hσd
  constructor
  · have hφ := hFσ.inner ℝ (hasDerivAt_const (0 : ℝ) n)
    have hψ := (hσd.inner ℝ hFσ).mul (Real.hasDerivAt_sin 0)
    have heq : (fun s => ⟪fderiv ℝ X (σ s) (X (σ s)), n⟫) =
        (fun s => ⟪σ s, fderiv ℝ X (σ s) (X (σ s))⟫ * Real.sin s) := by
      funext s
      have h := congrArg (fun v => ⟪v, n⟫) (hC (σ s) (hσ1 s))
      simp only [inner_smul_left, hσn] at h
      simpa using h
    rw [heq] at hφ
    have hu := hφ.unique hψ
    simp only [hσ0] at hu
    simp at hu
    rw [inner_add_left] at hu
    linarith
  · have hφ := hσd.inner ℝ hXσ
    have heq : (fun s => ⟪σ s, X (σ s)⟫) = (fun _ => (0 : ℝ)) := by
      funext s
      exact hT (σ s) (hσ1 s)
    rw [heq] at hφ
    have hu := hφ.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simp only [hσ0] at hu
    linarith

noncomputable def Jl (a : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => OMA.S_mo_292986.sphereJ a v
      map_add' := by
        intro u v
        simp [OMA.S_mo_292986.sphereJ]
      map_smul' := by
        intro c v
        simp [OMA.S_mo_292986.sphereJ] }

theorem Jl_apply (a v : E) : Jl a v = OMA.S_mo_292986.sphereJ a v := rfl

theorem J_line (x V u : E) (s : ℝ) :
    OMA.S_mo_292986.sphereJ (x + s • V) u = Jl x u + s • Jl V u := by
  simp [Jl_apply, OMA.S_mo_292986.sphereJ]

theorem J_self (V : E) : OMA.S_mo_292986.sphereJ V V = 0 := by
  simp [OMA.S_mo_292986.sphereJ]

theorem J_perp (x W : E) (hx : ‖x‖ = 1)
    (h : OMA.S_mo_292986.sphereJ x W - ⟪x, OMA.S_mo_292986.sphereJ x W⟫ • x = 0) :
    W = ⟪x, W⟫ • x := by
  have hN : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq x
    rw [hx, PiLp.inner_apply, Fin.sum_univ_three] at h
    simpa using h
  have h0 := congrArg (fun v : E => v 0) h
  have h1 := congrArg (fun v : E => v 1) h
  have h2 := congrArg (fun v : E => v 2) h
  simp [OMA.S_mo_292986.sphereJ, PiLp.inner_apply, Fin.sum_univ_three, cross_apply] at h0 h1 h2
  have e0 : x 1 * W 2 - x 2 * W 1 = 0 := by linear_combination h0
  have e1 : x 2 * W 0 - x 0 * W 2 = 0 := by linear_combination h1
  have e2 : x 0 * W 1 - x 1 * W 0 = 0 := by linear_combination h2
  ext i
  fin_cases i
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination (-(x 1)) * e2 + (x 2) * e1 - (W 0) * hN
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination (x 0) * e2 - (x 2) * e0 - (W 1) * hN
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination (-(x 0)) * e1 + (x 1) * e0 - (W 2) * hN

theorem J_reduce (X : E → E) (x : E) (hx : ‖x‖ = 1) (hXd : DifferentiableAt ℝ X x)
    (D : E →L[ℝ] E)
    (hD : HasFDerivAt (fun y => OMA.S_mo_292986.sphereJ y (X y)) D x)
    (h0 : D (X x) - ⟪x, D (X x)⟫ • x = 0) :
    fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x := by
  set V : E := X x with hV
  set l : ℝ → E := fun s => x + s • V with hl
  have hl0 : l 0 = x := by simp [hl]
  have hld : HasDerivAt l V 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • V) ((1 : ℝ) • V) 0 := (hasDerivAt_id (0 : ℝ)).smul_const V
    have h2 := h1.const_add x
    simp only [one_smul] at h2
    exact h2
  have hXl : HasDerivAt (fun s => X (l s)) (fderiv ℝ X x V) 0 := by
    have hXd' : HasFDerivAt X (fderiv ℝ X x) (l 0) := by rw [hl0]; exact hXd.hasFDerivAt
    exact hXd'.comp_hasDerivAt (0 : ℝ) hld
  have hYl : HasDerivAt (fun s => OMA.S_mo_292986.sphereJ (l s) (X (l s))) (D V) 0 := by
    have hD' : HasFDerivAt (fun y => OMA.S_mo_292986.sphereJ y (X y)) D (l 0) := by
      rw [hl0]; exact hD
    exact hD'.comp_hasDerivAt (0 : ℝ) hld
  have hA : HasDerivAt (fun s => Jl x (X (l s))) (Jl x (fderiv ℝ X x V)) 0 :=
    (Jl x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hXl
  have hB : HasDerivAt (fun s => Jl V (X (l s))) (Jl V (fderiv ℝ X x V)) 0 :=
    (Jl V).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hXl
  have hB' := (hasDerivAt_id (0 : ℝ)).smul hB
  have hS := hA.add hB'
  have heq : (fun s => OMA.S_mo_292986.sphereJ (l s) (X (l s))) =
      (fun s => Jl x (X (l s)) + s • Jl V (X (l s))) := by
    funext s
    exact J_line x V (X (l s)) s
  rw [heq] at hYl
  have hu := hYl.unique hS
  simp only [id, hl0, zero_smul, one_smul, zero_add] at hu
  rw [Jl_apply V, ← hV, J_self, add_zero, Jl_apply] at hu
  rw [hu] at h0
  exact J_perp x _ hx h0

/-- Decomposition with a non-normalized middle vector. -/
theorem decomp' (x V n u : E) (K : ℝ) (hK : 0 < K) (hx : ‖x‖ = 1) (hV : ⟪V, V⟫ = K)
    (hn : ‖n‖ = 1) (hxV : ⟪x, V⟫ = 0) (hxn : ⟪x, n⟫ = 0) (hVn : ⟪V, n⟫ = 0) :
    u = ⟪x, u⟫ • x + (⟪V, u⟫ / K) • V + ⟪n, u⟫ • n := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hss : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK.le
  have hVnorm : ‖V‖ = Real.sqrt K := by
    rw [← hV, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have he : ‖(Real.sqrt K)⁻¹ • V‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, hVnorm, inv_mul_cancel₀ hs.ne']
  have h := decomp x ((Real.sqrt K)⁻¹ • V) n u hx he hn
    (by rw [inner_smul_right, hxV, mul_zero]) hxn (by rw [inner_smul_left, hVn, mul_zero])
  have h2 : ⟪(Real.sqrt K)⁻¹ • V, u⟫ • ((Real.sqrt K)⁻¹ • V) = (⟪V, u⟫ / K) • V := by
    rw [inner_smul_left, smul_smul]
    congr 1
    simp only [conj_trivial]
    field_simp
    rw [Real.sq_sqrt hK.le]
    ring
  rw [h2] at h
  exact h

theorem no_trajectory (X : E → E) (γ : ℝ → E) (T : ℝ) (hTpos : 0 < T) (hper : Function.Periodic γ T)
    (hnc : ∃ s t : ℝ, γ s ≠ γ t)
    (hγS : ∀ t, ‖γ t‖ = 1)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hA : ∀ y : E, ‖y‖ = 1 → AnalyticAt ℝ X y)
    (hT : ∀ y : E, ‖y‖ = 1 → ⟪y, X y⟫ = 0)
    (hC : ∀ y : E, ‖y‖ = 1 → fderiv ℝ X y (X y) = ⟪y, fderiv ℝ X y (X y)⟫ • y) : False := by
  -- derivative of the velocity
  have hV : ∀ t, HasDerivAt (fun t => X (γ t)) (fderiv ℝ X (γ t) (X (γ t))) t := by
    intro t
    exact ((hA _ (hγS t)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hγ t)
  -- the normal component of the acceleration
  have hμ : ∀ t, ⟪γ t, fderiv ℝ X (γ t) (X (γ t))⟫ = -⟪X (γ t), X (γ t)⟫ := by
    intro t
    have h1 := (hγ t).inner ℝ (hV t)
    have heq : (fun t => ⟪γ t, X (γ t)⟫) = (fun _ => (0 : ℝ)) := by
      funext s
      exact hT (γ s) (hγS s)
    rw [heq] at h1
    have hu := h1.unique (hasDerivAt_const t (0 : ℝ))
    linarith
  have hVγ : ∀ t, ⟪X (γ t), γ t⟫ = 0 := by
    intro t
    rw [real_inner_comm]
    exact hT (γ t) (hγS t)
  -- constant speed
  have hsp : ∀ t, HasDerivAt (fun t => ⟪X (γ t), X (γ t)⟫) 0 t := by
    intro t
    have h1 := (hV t).inner ℝ (hV t)
    have h2 : ⟪X (γ t), fderiv ℝ X (γ t) (X (γ t))⟫ = 0 := by
      rw [hC (γ t) (hγS t), inner_smul_right, hVγ t, mul_zero]
    have h3 : ⟪fderiv ℝ X (γ t) (X (γ t)), X (γ t)⟫ = 0 := by
      rw [real_inner_comm]; exact h2
    rw [h2, h3, add_zero] at h1
    exact h1
  have hK : ∀ t, ⟪X (γ t), X (γ t)⟫ = ⟪X (γ 0), X (γ 0)⟫ := by
    intro t
    exact is_const_of_deriv_eq_zero (f := fun t => ⟪X (γ t), X (γ t)⟫)
      (fun s => (hsp s).differentiableAt) (fun s => (hsp s).deriv) t 0
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ⟪X (γ 0), X (γ 0)⟫ := ⟨_, rfl⟩
  rw [← hKdef] at hK
  have hKpos : 0 < K := by
    have hK0 : 0 ≤ K := by rw [hKdef]; exact real_inner_self_nonneg
    rcases hK0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ t, X (γ t) = 0 := by
        intro t
        have := hK t
        rw [← h] at this
        exact inner_self_eq_zero.mp this
      obtain ⟨s, t, hst⟩ := hnc
      apply hst
      refine is_const_of_deriv_eq_zero (f := γ) (fun s => (hγ s).differentiableAt) (fun s => ?_) s t
      rw [(hγ s).deriv, hz s]
  -- the constant normal
  obtain ⟨n, hn, hpn, hqn⟩ := exists_normal (γ 0) (X (γ 0))
  have hg : ∀ t, HasDerivAt (fun t => ⟪γ t, n⟫) ⟪X (γ t), n⟫ t := by
    intro t
    have h1 := (hγ t).inner ℝ (hasDerivAt_const t n)
    simpa using h1
  have hh : ∀ t, HasDerivAt (fun t => ⟪X (γ t), n⟫) (-K * ⟪γ t, n⟫) t := by
    intro t
    have h1 := (hV t).inner ℝ (hasDerivAt_const t n)
    have h2 : ⟪fderiv ℝ X (γ t) (X (γ t)), n⟫ = -K * ⟪γ t, n⟫ := by
      rw [hC (γ t) (hγS t), inner_smul_left, hμ t, hK t]
      simp
    rw [inner_zero_right, zero_add, h2] at h1
    exact h1
  have hen : ∀ t, HasDerivAt
      (fun t => ⟪X (γ t), n⟫ * ⟪X (γ t), n⟫ + K * (⟪γ t, n⟫ * ⟪γ t, n⟫)) 0 t := by
    intro t
    have h1 : HasDerivAt
        (fun t => ⟪X (γ t), n⟫ * ⟪X (γ t), n⟫ + K * (⟪γ t, n⟫ * ⟪γ t, n⟫))
        (-K * ⟪γ t, n⟫ * ⟪X (γ t), n⟫ + ⟪X (γ t), n⟫ * (-K * ⟪γ t, n⟫) +
          K * (⟪X (γ t), n⟫ * ⟪γ t, n⟫ + ⟪γ t, n⟫ * ⟪X (γ t), n⟫)) t :=
      ((hh t).mul (hh t)).add (((hg t).mul (hg t)).const_mul K)
    have hz : -K * ⟪γ t, n⟫ * ⟪X (γ t), n⟫ + ⟪X (γ t), n⟫ * (-K * ⟪γ t, n⟫) +
          K * (⟪X (γ t), n⟫ * ⟪γ t, n⟫ + ⟪γ t, n⟫ * ⟪X (γ t), n⟫) = 0 := by ring
    rw [hz] at h1
    exact h1
  have hen0 : ∀ t, ⟪X (γ t), n⟫ ^ 2 + K * ⟪γ t, n⟫ ^ 2 = 0 := by
    intro t
    have := is_const_of_deriv_eq_zero
      (f := fun t => ⟪X (γ t), n⟫ * ⟪X (γ t), n⟫ + K * (⟪γ t, n⟫ * ⟪γ t, n⟫))
      (fun s => (hen s).differentiableAt) (fun s => (hen s).deriv) t 0
    simp only [hpn, hqn] at this
    nlinarith [this]
  have hγn : ∀ t, ⟪γ t, n⟫ = 0 := by
    intro t
    have h1 := hen0 t
    have h2 : K * ⟪γ t, n⟫ ^ 2 = 0 := by
      nlinarith [sq_nonneg ⟪X (γ t), n⟫, mul_nonneg hKpos.le (sq_nonneg ⟪γ t, n⟫)]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hKpos.ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
  have hVn : ∀ t, ⟪X (γ t), n⟫ = 0 := by
    intro t
    have h1 := hen0 t
    rw [hγn t] at h1
    simpa using h1
  -- the Riccati equation
  have hb : ∀ t, HasDerivAt (fun t => ⟪fderiv ℝ X (γ t) n, n⟫)
      (-(K + ⟪fderiv ℝ X (γ t) n, n⟫ ^ 2)) t := by
    intro t
    have hX2 : ContDiffAt ℝ 2 X (γ t) := (hA _ (hγS t)).contDiffAt
    have hD1 : ContDiffAt ℝ 1 (fderiv ℝ X) (γ t) := hX2.fderiv_right (by norm_num)
    have hDd : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) (γ t)) (γ t) :=
      (hD1.differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasDerivAt (fun t => fderiv ℝ X (γ t))
        (fderiv ℝ (fderiv ℝ X) (γ t) (X (γ t))) t := hDd.comp_hasDerivAt t (hγ t)
    have h2 := h1.clm_apply (hasDerivAt_const t n)
    have h3 := h2.inner ℝ (hasDerivAt_const t n)
    simp only [map_zero, add_zero, inner_zero_right, zero_add] at h3
    have hsym : fderiv ℝ (fderiv ℝ X) (γ t) (X (γ t)) n = fderiv ℝ (fderiv ℝ X) (γ t) n (X (γ t)) :=
      (hX2.isSymmSndFDerivAt (by simp)) (X (γ t)) n
    obtain ⟨k1, k2⟩ := key X (γ t) n (hγS t) hn (hγn t) (hA _ (hγS t)) hT hC
    have hxw : ⟪γ t, fderiv ℝ X (γ t) n⟫ = 0 := by
      have : ⟪n, X (γ t)⟫ = 0 := by rw [real_inner_comm]; exact hVn t
      linarith
    have hw := decomp' (γ t) (X (γ t)) n (fderiv ℝ X (γ t) n) K hKpos (hγS t) (hK t) hn
      (hT _ (hγS t)) (hγn t) (hVn t)
    have hw2 := congrArg (fun v => ⟪fderiv ℝ X (γ t) v, n⟫) hw
    simp only [hxw, zero_smul, zero_add, map_add, map_smul, inner_add_left, inner_smul_left] at hw2
    have hFn : ⟪fderiv ℝ X (γ t) (X (γ t)), n⟫ = 0 := by
      rw [hC (γ t) (hγS t), inner_smul_left, hγn t, mul_zero]
    rw [hFn] at hw2
    have hnw : ⟪n, fderiv ℝ X (γ t) n⟫ = ⟪fderiv ℝ X (γ t) n, n⟫ := real_inner_comm _ _
    rw [hnw] at hw2
    simp only [conj_trivial, mul_zero, zero_add] at hw2
    rw [hμ t, hK t] at k1
    have hval : ⟪fderiv ℝ (fderiv ℝ X) (γ t) n (X (γ t)), n⟫ =
        -(K + ⟪fderiv ℝ X (γ t) n, n⟫ ^ 2) := by
      linear_combination k1 - hw2
    rw [hsym, hval] at h3
    exact h3
  -- Rolle
  have hb0 : ⟪fderiv ℝ X (γ 0) n, n⟫ = ⟪fderiv ℝ X (γ T) n, n⟫ := by
    have : γ T = γ 0 := by simpa using hper 0
    rw [this]
  have hcont : ContinuousOn (fun t => ⟪fderiv ℝ X (γ t) n, n⟫) (Set.Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt).continuousOn
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_zero (f := fun t => ⟪fderiv ℝ X (γ t) n, n⟫)
    (f' := fun t => -(K + ⟪fderiv ℝ X (γ t) n, n⟫ ^ 2)) hTpos hcont hb0 (fun t _ => hb t)
  nlinarith [sq_nonneg ⟪fderiv ℝ X (γ ξ) n, n⟫]

end OMA.Aux292986

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292986.main) := by
  rintro ⟨X, ⟨hA, hT⟩, ⟨γ, T, U, ⟨hTpos, hper, hnc, hrange, hint⟩, -⟩, hcov⟩
  have hS : ∀ y : OMA.Aux292986.E, ‖y‖ = 1 → y ∈ OMA.S_mo_292986.roundSphere := by
    intro y hy
    simp [OMA.S_mo_292986.roundSphere, hy]
  have hA' : ∀ y : OMA.Aux292986.E, ‖y‖ = 1 → AnalyticAt ℝ X y := fun y hy => hA y (hS y hy)
  have hT' : ∀ y : OMA.Aux292986.E, ‖y‖ = 1 → ⟪y, X y⟫ = 0 := fun y hy => hT y (hS y hy)
  have hC : ∀ y : OMA.Aux292986.E, ‖y‖ = 1 →
      fderiv ℝ X y (X y) = ⟪y, fderiv ℝ X y (X y)⟫ • y := by
    intro y hy
    rcases hcov with h | h
    · obtain ⟨D, hD, h0⟩ := h y (hS y hy)
      rw [← hD.fderiv] at h0
      exact sub_eq_zero.mp h0
    · obtain ⟨D, hD, h0⟩ := h y (hS y hy)
      exact OMA.Aux292986.J_reduce X y hy (hA' y hy).differentiableAt D hD h0
  have hγS : ∀ t, ‖γ t‖ = 1 := by
    intro t
    have h := hrange (Set.mem_range_self t)
    simpa [OMA.S_mo_292986.roundSphere] using h
  exact OMA.Aux292986.no_trajectory X γ T hTpos hper hnc hγS hint hA' hT' hC
