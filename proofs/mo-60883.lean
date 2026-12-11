import OMAStatements.S_mo_60883

/-
Crux. For every pair of commutative rings R and K with K nontrivial, every
ring homomorphism ev : R →+* K and all a b : R, if the quotient of R × R by
the R-span of {(-b,a)} is linearly equivalent over R to R, then
(ev a, ev b) ≠ (0,0).
-/

open OMA.S_mo_60883
open TopologicalSpace
open scoped Manifold ContDiff

private theorem relation_evaluates_nonzero {R K : Type*}
    [CommRing R] [CommRing K] [Nontrivial K]
    (ev : R →+* K) (a b : R) (equiv : PullbackIdealStalk a b ≃ₗ[R] R) :
    (ev a, ev b) ≠ (0, 0) := by
  let relation := Submodule.span R ({(-b, a)} : Set (R × R))
  let F : R × R →ₗ[R] R := equiv.toLinearMap.comp relation.mkQ
  let first := F (1, 0)
  let second := F (0, 1)
  have formula (w : R × R) : F w = w.1 * first + w.2 * second := by
    have decompose : w = w.1 • (1, 0) + w.2 • (0, 1) := by
      ext <;> simp [smul_eq_mul]
    calc
      F w = F (w.1 • (1, 0) + w.2 • (0, 1)) := congrArg F decompose
      _ = w.1 * first + w.2 * second := by
        simp only [map_add, map_smul, smul_eq_mul, first, second]
  intro h
  have ha : ev a = 0 := congrArg Prod.fst h
  have hb : ev b = 0 := congrArg Prod.snd h
  have hker : F (second, -first) = 0 := by
    rw [formula]
    change second * first + -first * second = 0
    ring
  have hq : (Submodule.Quotient.mk (second, -first) : (R × R) ⧸ relation) = 0 := by
    apply equiv.injective
    rw [map_zero]
    exact hker
  have hmem : (second, -first) ∈ relation := (Submodule.Quotient.mk_eq_zero relation).mp hq
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have hsecond : ev second = 0 := by
    have ht' := congrArg (fun w : R × R => ev w.1) ht
    change ev (t * -b) = ev second at ht'
    simpa [hb] using ht'.symm
  have hfirst : ev first = 0 := by
    have ht' := congrArg (fun w : R × R => ev w.2) ht
    change ev (t * a) = ev (-first) at ht'
    simpa [ha] using ht'
  have hsurj : Function.Surjective F :=
    equiv.surjective.comp relation.mkQ_surjective
  obtain ⟨w, hw⟩ := hsurj 1
  rw [formula] at hw
  have hOne := congrArg (fun r : R => ev r) hw
  simp [hfirst, hsecond] at hOne

theorem OMA.solution : type_of% @OMA.S_mo_60883.main := by
  intro d M N _ _ _ _ _ _ _ _ _ _ p f hf hfree
  let U := chartPreimage p f hf.1
  let g := smoothCenteredCoordinates p f hf
  have hne (x : U) : g x ≠ 0 := by
    let a := smoothGerm U x (firstCoordinate U g)
    let b := smoothGerm U x (secondCoordinate U g)
    let ev := smoothSheafCommRing.eval (realModel d) 𝓘(ℝ, ℂ) M ℂ x.1
    obtain ⟨equiv⟩ := hfree x
    have h := relation_evaluates_nonzero ev a b equiv
    have ha : ev a = (g x).1 :=
      smoothSheafCommRing.eval_germ U x.1 x.2 (firstCoordinate U g)
    have hb : ev b = (g x).2 :=
      smoothSheafCommRing.eval_germ U x.1 x.2 (secondCoordinate U g)
    rw [ha, hb] at h
    exact h
  refine ⟨fun x => Submodule.span ℂ {g x}, ?_, ?_⟩
  · intro x
    exact Submodule.mem_span_singleton_self (g x)
  · intro _
    refine ⟨⊤, by simp, ⟨fun y => g y.1, g.contMDiff.comp contMDiff_subtype_val⟩, ?_⟩
    intro y
    exact ⟨hne y.1, rfl⟩
