import OMAStatements.S_mo_485558
import Mathlib

/-!
Part 1: injective ring maps are monomorphisms; for the diagonal statement we
evaluate at the pure tensors `x ⊗ 1` and `1 ⊗ x`.
Part 2: the two composites `R' → R' ⊗ R' → K' ⊗_K K'` factor through `R' → K'`
followed by the two inclusions of `K'`, and those agree on `K`; generic
separatedness then gives the cocycle condition, and descent plus injectivity
on `K → K'` give the rest.
Part 3: a unit `u'` of `R'` mapping to the image of `t` in `K'` equals the image
of `t` in `R'`, so `t` is a unit because `R → R'` is local.
-/

open OMA.S_mo_485558 in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_485558.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R R' A _ _ _ ι hι a b
    exact ⟨fun h => RingHom.ext fun x => hι (RingHom.congr_fun h x), fun h => by rw [h]⟩
  · intro R K S A _ _ _ _ j f
    constructor
    · intro h a b h1 h2
      exact ⟨R, inferInstance, RingHom.id R, fun _ _ h => h, by rw [h a b h1 h2]⟩
    · intro h a b h1 h2
      obtain ⟨R', _, ι, hι, hc⟩ := h a b h1 h2
      exact RingHom.ext fun x => hι (RingHom.congr_fun hc x)
  · intro S A R _ _ _ _ _ a b
    have key : ∀ h : A →ₐ[S] R,
        h.comp (Algebra.TensorProduct.lmul' S) =
          Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) → h = a ∧ h = b := by
      intro h e
      constructor
      · ext x
        have t : h (x * 1) = a x * b 1 := DFunLike.congr_fun e (x ⊗ₜ[S] (1 : A))
        rw [mul_one, map_one, mul_one] at t
        exact t
      · ext x
        have t : h (1 * x) = a 1 * b x := DFunLike.congr_fun e ((1 : A) ⊗ₜ[S] x)
        rw [one_mul, map_one, one_mul] at t
        exact t
    refine ⟨⟨?_, ?_⟩, fun h e => (key h e).1⟩
    · rintro ⟨h, e⟩
      exact (key h e).1.symm.trans (key h e).2
    · rintro rfl
      exact ⟨a, Algebra.TensorProduct.ext' (fun x y => map_mul a x y)⟩
  · intro R R' K K' _ _ _ _ _ _ _ _ _ _ _ I hD hS hK γ
    obtain ⟨hD1, hD2⟩ := hD
    have eL : (tensorSquareMap R R' K K').comp
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')) =
        ((Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := K') (B := K')).restrictScalars
          R).comp (IsScalarTower.toAlgHom R R' K') :=
      Algebra.TensorProduct.lift_comp_includeLeft _ _ _
    have eR : (tensorSquareMap R R' K K').comp
        (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')) =
        ((Algebra.TensorProduct.includeRight (R := K) (A := K') (B := K')).restrictScalars
          R).comp (IsScalarTower.toAlgHom R R' K') :=
      Algebra.TensorProduct.lift_comp_includeRight' _ _ _
    have eK : ((Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := K')
        (B := K')).restrictScalars R).comp (IsScalarTower.toAlgHom R K K') =
        ((Algebra.TensorProduct.includeRight (R := K) (A := K') (B := K')).restrictScalars
          R).comp (IsScalarTower.toAlgHom R K K') := by
      refine AlgHom.ext fun k => ?_
      show (algebraMap K K' k) ⊗ₜ[K] (1 : K') = (1 : K') ⊗ₜ[K] (algebraMap K K' k)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have eO : (IsScalarTower.toAlgHom R K K').comp (Algebra.ofId R K) =
        (IsScalarTower.toAlgHom R R' K').comp (Algebra.ofId R R') := Subsingleton.elim _ _
    have c2a : ∀ γ' : I.obj R',
        I.map (IsScalarTower.toAlgHom R R' K') γ' = I.map (IsScalarTower.toAlgHom R K K') γ →
        I.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')) γ' =
          I.map (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')) γ' := by
      intro γ' e
      apply hS
      rw [← I.map_comp, ← I.map_comp, eL, eR, I.map_comp, I.map_comp, e, ← I.map_comp,
        ← I.map_comp, eK]
    refine ⟨c2a, ⟨?_, ?_⟩, fun γ₀ γ₁ h => hD1 h⟩
    · rintro ⟨γ', e⟩
      obtain ⟨γ₀, h0⟩ := hD2 γ' (c2a γ' e)
      refine ⟨γ₀, hK ?_⟩
      rw [← I.map_comp, eO, I.map_comp, h0, e]
    · rintro ⟨γ₀, rfl⟩
      exact ⟨I.map (Algebra.ofId R R') γ₀, by rw [← I.map_comp, ← I.map_comp, eO]⟩
  · intro R K _ _ _ _ hRK t ht0 htu γ
    refine ⟨⟨(1 : Rˣ)⟩, ?_⟩
    intro R' K' _ _ _ _ _ _ _ _ _ _ hinj
    refine ⟨⟨(1 : R'ˣ)⟩, ?_⟩
    rintro ⟨u', hu⟩
    have h : algebraMap R' K' ((show R'ˣ from u') : R') =
        algebraMap K K' (algebraMap R K t) := congrArg Units.val hu
    have e : ((show R'ˣ from u') : R') = algebraMap R R' t :=
      hinj (h.trans ((IsScalarTower.algebraMap_apply R K K' t).symm.trans
        (IsScalarTower.algebraMap_apply R R' K' t)))
    have hunit : IsUnit (algebraMap R R' t) := by
      rw [← e]
      exact Units.isUnit _
    exact htu (IsLocalHom.map_nonunit t hunit)
