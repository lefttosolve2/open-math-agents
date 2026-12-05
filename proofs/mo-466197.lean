import OMAStatements.S_mo_466197
import Mathlib

lemma OMA.aux466197 {k R A : Type*} [CommRing k] [CommRing R] [CommRing A] [Algebra k A]
    [Algebra R A] (g : k →+* R) (hg : ∀ c, algebraMap R A (g c) = algebraMap k A c)
    (s : Finset A) (hs : Algebra.adjoin k (s : Set A) = ⊤) (h : ∀ x ∈ s, IsIntegral R x) :
    Module.Finite R A := by
  have key : ∀ x : A, x ∈ Algebra.adjoin k (s : Set A) → x ∈ Algebra.adjoin R (s : Set A) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap c =>
      rw [← hg c]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have htop : Algebra.adjoin R (s : Set A) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact key x (by rw [hs]; exact Algebra.mem_top)
  have hfg : (Algebra.adjoin R (s : Set A)).toSubmodule.FG :=
    fg_adjoin_of_finite s.finite_toSet (fun x hx => h x (by simpa using hx))
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact Module.finite_def.2 hfg

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs f
  letI : Algebra (MvPolynomial (Fin d) k) A := f.toRingHom.toAlgebra
  constructor
  · rintro ⟨_, hfin⟩ x _
    haveI : Module.Finite (MvPolynomial (Fin d) k) A := hfin
    exact IsIntegral.of_finite _ x
  · intro h
    refine ⟨ha, ?_⟩
    exact OMA.aux466197 (MvPolynomial.C) (fun c => MvPolynomial.aeval_C a c) s hs h
