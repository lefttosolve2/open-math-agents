import OMAStatements.S_mo_414194
import Mathlib

-- Problem mo-414194: take E = polynomial functions on [0, 1] with the sup norm (a subspace of
-- C([0, 1], ℝ)) and T p (t) = p (t²). Since t ↦ t² maps [0, 1] onto itself, T is an isometry
-- (so injective with bounded inverse on its range). Its range is dense by the Weierstrass
-- theorem: given a polynomial p, approximate s ↦ p (√s) uniformly on [0, 1] by a polynomial q;
-- then q (t²) is uniformly close to p (t). It is not surjective: q (t²) = t on [0, 1] would make
-- q.comp (X²) = X, impossible since the left side has even degree.

open Polynomial

private abbrev I := Set.Icc (0 : ℝ) 1

private noncomputable def P : Submodule ℝ C(I, ℝ) := (polynomialFunctions I).toSubmodule

private lemma memP {f : C(I, ℝ)} : f ∈ P ↔ ∃ p : ℝ[X], ∀ x : I, f x = p.eval (x : ℝ) := by
  simp only [P, Subalgebra.mem_toSubmodule, polynomialFunctions, Subalgebra.mem_map,
    Algebra.mem_top, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun x => by simp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, by ext x; simp [hp x]⟩

private lemma sq_mem (t : I) : (t : ℝ) ^ 2 ∈ I := by
  constructor
  · positivity
  · nlinarith [t.2.1, t.2.2]

private def sqI : C(I, I) :=
  ⟨fun t => ⟨(t : ℝ) ^ 2, sq_mem t⟩, Continuous.subtype_mk (by fun_prop) _⟩

private def Lc : C(I, ℝ) →ₗ[ℝ] C(I, ℝ) where
  toFun f := f.comp sqI
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma Lc_apply (f : C(I, ℝ)) (x : I) : Lc f x = f ⟨(x : ℝ) ^ 2, sq_mem x⟩ := rfl

private lemma norm_Lc (f : C(I, ℝ)) : ‖Lc f‖ = ‖f‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun x => ?_)
    exact f.norm_coe_le_norm _
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun x => ?_)
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    let y : I := ⟨Real.sqrt x, Real.sqrt_nonneg _, by
      rw [Real.sqrt_le_one]; exact x.2.2⟩
    have hy : (⟨(y : ℝ) ^ 2, sq_mem y⟩ : I) = x := by
      ext; simp [y, Real.sq_sqrt hx0]
    have := (Lc f).norm_coe_le_norm y
    rwa [Lc_apply, hy] at this

private lemma Lc_maps : ∀ f ∈ P, Lc f ∈ P := by
  intro f hf
  obtain ⟨p, hp⟩ := memP.1 hf
  refine memP.2 ⟨p.comp (X ^ 2), fun x => ?_⟩
  rw [Lc_apply, hp]
  simp [eval_comp]

private noncomputable def Tc : P →L[ℝ] P :=
  (Lc.restrict (p := P) (q := P) Lc_maps).mkContinuous 1 (fun x => by
    rw [one_mul]
    show ‖Lc (x : C(I, ℝ))‖ ≤ ‖(x : C(I, ℝ))‖
    rw [norm_Lc])

private lemma norm_T (x : P) : ‖Tc x‖ = ‖x‖ := by
  show ‖Lc (x : C(I, ℝ))‖ = ‖(x : C(I, ℝ))‖
  exact norm_Lc _

theorem OMA.solution : type_of% @OMA.S_mo_414194.main := by
  refine ⟨P, inferInstance, inferInstance, Tc, ?_, ?_, ⟨1, fun x => by rw [norm_T, one_mul]⟩, ?_⟩
  · intro x y hxy
    have h : ‖Tc (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self]; simp
    rw [norm_T] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 h)
  · rw [Metric.denseRange_iff]
    intro g r hr
    obtain ⟨p, hp⟩ := memP.1 g.2
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1
      (fun s => p.eval (Real.sqrt s)) (by fun_prop) (r / 2) (by linarith)
    let y : P := ⟨q.toContinuousMapOn I, memP.2 ⟨q, fun x => by simp⟩⟩
    refine ⟨y, ?_⟩
    rw [dist_eq_norm]
    show ‖(g : C(I, ℝ)) - Lc (y : C(I, ℝ))‖ < r
    rw [ContinuousMap.norm_lt_iff _ hr]
    intro x
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hmem : (x : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := sq_mem x
    have := hq _ hmem
    rw [Real.sqrt_sq hx0] at this
    simp only [ContinuousMap.sub_apply, Lc_apply, hp, Real.norm_eq_abs]
    show |eval (↑x) p - eval ((x : ℝ) ^ 2) q| < r
    rw [abs_sub_comm]
    linarith
  · intro hs
    let idt : P := ⟨(X : ℝ[X]).toContinuousMapOn I, memP.2 ⟨X, fun x => by simp⟩⟩
    obtain ⟨y, hy⟩ := hs idt
    obtain ⟨q, hq⟩ := memP.1 y.2
    have hpt : ∀ x : I, q.eval ((x : ℝ) ^ 2) = x := by
      intro x
      have := congrArg (fun z : P => (z : C(I, ℝ)) x) hy
      change Lc (y : C(I, ℝ)) x = _ at this
      rw [Lc_apply, hq] at this
      simpa [idt] using this
    have hzero : q.comp (X ^ 2) - X = 0 := by
      apply eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (s := Set.Icc (0 : ℝ) 1) ?_ (Set.Icc_infinite (by norm_num))
      intro x hx
      have := hpt ⟨x, hx⟩
      simp only [Set.mem_setOf_eq, IsRoot, eval_sub, eval_comp, eval_pow, eval_X]
      simp only at this
      rw [this, sub_self]
    have hc : q.comp (X ^ 2) = X := sub_eq_zero.1 hzero
    have := congrArg natDegree hc
    rw [natDegree_comp, natDegree_X_pow, natDegree_X] at this
    omega
