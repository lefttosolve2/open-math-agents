import OMAStatements.S_arxiv_2010_14600
import Mathlib

/-!
With T = K† K + β I and h arbitrary, expanding the squares gives
cost (z + h) = cost z + ⟪T z - K† u, h⟫ + ‖K h‖² / 2 + β ‖h‖² / 2.
So T z = K† u makes z a minimiser, and conversely testing h = t (T z - K† u) for a suitable
t forces T z - K† u = 0. The bilinear form (x, y) ↦ ⟪T x, y⟫ is coercive (constant β), so
Lax-Milgram gives a solution of T z = K† u, and the expansion shows two minimisers coincide.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14600.main := by
  intro E _ _ _ K u β hβ
  have key : ∀ z h, OMA.S_arxiv_2010_14600.cost K u β (z + h) =
      OMA.S_arxiv_2010_14600.cost K u β z +
        inner ℝ (OMA.S_arxiv_2010_14600.hessian K β z - ContinuousLinearMap.adjoint K u) h +
        ‖K h‖ ^ 2 / 2 + β * ‖h‖ ^ 2 / 2 := by
    intro z h
    have e1 : K (z + h) - u = (K z - u) + K h := by
      rw [map_add]
      abel
    have e2 : inner ℝ (OMA.S_arxiv_2010_14600.hessian K β z - ContinuousLinearMap.adjoint K u) h =
        inner ℝ (K z - u) (K h) + β * inner ℝ z h := by
      simp only [OMA.S_arxiv_2010_14600.hessian, add_apply,
        ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_sub_left, inner_add_left, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left]
      ring
    simp only [OMA.S_arxiv_2010_14600.cost]
    rw [e1, e2, norm_add_sq_real, norm_add_sq_real]
    ring
  have hiff : ∀ z, (∀ w, OMA.S_arxiv_2010_14600.cost K u β z ≤
      OMA.S_arxiv_2010_14600.cost K u β w) ↔
      OMA.S_arxiv_2010_14600.hessian K β z = ContinuousLinearMap.adjoint K u := by
    intro z
    constructor
    · intro hmin
      obtain ⟨g, hg⟩ : ∃ g, g = OMA.S_arxiv_2010_14600.hessian K β z -
          ContinuousLinearMap.adjoint K u := ⟨_, rfl⟩
      have hq : ∀ t : ℝ, 0 ≤ t * ‖g‖ ^ 2 + t ^ 2 * (‖K g‖ ^ 2 + β * ‖g‖ ^ 2) / 2 := by
        intro t
        have h1 := key z (t • g)
        have h2 := hmin (z + t • g)
        rw [← hg] at h1
        simp only [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
        linarith
      have hc : 0 ≤ (‖K g‖ ^ 2 + β * ‖g‖ ^ 2) / 2 := by
        have := mul_nonneg hβ.le (sq_nonneg ‖g‖)
        have := sq_nonneg ‖K g‖
        linarith
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t * ((‖K g‖ ^ 2 + β * ‖g‖ ^ 2) / 2 + 1) = -‖g‖ ^ 2 :=
        ⟨_, div_mul_cancel₀ _ (by linarith : (0 : ℝ) < (‖K g‖ ^ 2 + β * ‖g‖ ^ 2) / 2 + 1).ne'⟩
      have e : t * ‖g‖ ^ 2 + t ^ 2 * (‖K g‖ ^ 2 + β * ‖g‖ ^ 2) / 2 = -t ^ 2 := by
        linear_combination t * ht
      have h0 := hq t
      have htz : t = 0 := by nlinarith
      rw [htz, zero_mul] at ht
      have hn : ‖g‖ = 0 := by nlinarith [norm_nonneg g]
      have hg0 := norm_eq_zero.mp hn
      rw [hg] at hg0
      exact sub_eq_zero.mp hg0
    · intro hTz w
      have h1 := key z (w - z)
      rw [hTz, sub_self, inner_zero_left, show z + (w - z) = w by abel] at h1
      have := mul_nonneg hβ.le (sq_nonneg ‖w - z‖)
      have := sq_nonneg ‖K (w - z)‖
      linarith
  refine ⟨?_, hiff⟩
  obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] E →L[ℝ] ℝ,
      ∀ x y, B x y = inner ℝ (OMA.S_arxiv_2010_14600.hessian K β x) y :=
    ⟨(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (OMA.S_arxiv_2010_14600.hessian K β),
      fun _ _ ↦ rfl⟩
  have hcoer : IsCoercive B := by
    refine ⟨β, hβ, fun x ↦ ?_⟩
    rw [hB]
    simp only [OMA.S_arxiv_2010_14600.hessian, add_apply,
      ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖K x‖]
  obtain ⟨z₀, hz₀⟩ := hcoer.continuousLinearEquivOfBilin.surjective (ContinuousLinearMap.adjoint K u)
  have hz₀' : OMA.S_arxiv_2010_14600.hessian K β z₀ = ContinuousLinearMap.adjoint K u :=
    (hcoer.unique_continuousLinearEquivOfBilin fun w ↦ (hB z₀ w).symm).trans hz₀
  refine ⟨z₀, (hiff z₀).mpr hz₀', fun y hy ↦ ?_⟩
  have h1 := key z₀ (y - z₀)
  rw [hz₀', sub_self, inner_zero_left, show z₀ + (y - z₀) = y by abel] at h1
  have h2 := hy z₀
  have h3 := sq_nonneg ‖K (y - z₀)‖
  have h4 : ‖y - z₀‖ ^ 2 ≤ 0 := by nlinarith
  have h5 : ‖y - z₀‖ = 0 := by nlinarith [norm_nonneg (y - z₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h5)
