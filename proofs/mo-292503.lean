import OMAStatements.S_mo_292503
import Mathlib

open TensorProduct AlgebraicGeometry

lemma notFG_seq :
    ¬ (RingHom.ker (Algebra.TensorProduct.lmul' (ZMod 2) (S := ℕ → ZMod 2))).FG := by
  classical
  rintro ⟨T, hT⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ → ((ℕ → ZMod 2) ⊗[ZMod 2] (ℕ → ZMod 2) →ₐ[ZMod 2] ZMod 2),
      ∀ m n a b, φ m n (a ⊗ₜ[ZMod 2] b) = a m * b n :=
    ⟨fun m n => Algebra.TensorProduct.lift (Pi.evalAlgHom (ZMod 2) (fun _ : ℕ => ZMod 2) m)
      (Pi.evalAlgHom (ZMod 2) (fun _ : ℕ => ZMod 2) n) (fun _ _ => Commute.all _ _),
      fun m n a b => by simp⟩
  have key : ∀ m t, φ m m t = Algebra.TensorProduct.lmul' (ZMod 2) (S := ℕ → ZMod 2) t m := by
    intro m t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply]
    | tmul a b => rw [hφ, Algebra.TensorProduct.lmul'_apply_tmul, Pi.mul_apply]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  have hF : ∀ t : (ℕ → ZMod 2) ⊗[ZMod 2] (ℕ → ZMod 2), ∃ F : Finset (ℕ → ZMod 2),
      ∀ m n, (∀ f ∈ F, f m = f n) → φ m n t = φ m m t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun m n _ => by simp only [map_zero]⟩
    | tmul a b =>
      exact ⟨{b}, fun m n h => by rw [hφ, hφ, h b (Finset.mem_singleton_self b)]⟩
    | add x y hx hy =>
      obtain ⟨F, hF⟩ := hx
      obtain ⟨G, hG⟩ := hy
      refine ⟨F ∪ G, fun m n h => ?_⟩
      rw [map_add, map_add, hF m n (fun f hf => h f (Finset.mem_union_left _ hf)),
        hG m n (fun f hf => h f (Finset.mem_union_right _ hf))]
  choose F hF using hF
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun (k : ℕ) (f : T.biUnion F) => f.1 k)
  have hle : RingHom.ker (Algebra.TensorProduct.lmul' (ZMod 2) (S := ℕ → ZMod 2))
      ≤ RingHom.ker (φ m n) := by
    rw [← hT]
    refine Submodule.span_le.2 fun t ht => ?_
    have h0 : t ∈ RingHom.ker (Algebra.TensorProduct.lmul' (ZMod 2) (S := ℕ → ZMod 2)) := by
      rw [← hT]
      exact Submodule.subset_span ht
    show φ m n t = 0
    rw [hF t m n (fun f hf => congrFun h ⟨f, Finset.mem_biUnion.2 ⟨t, ht, hf⟩⟩), key,
      RingHom.mem_ker.1 h0, Pi.zero_apply]
  have hx : (Pi.single m 1 : ℕ → ZMod 2) ⊗ₜ[ZMod 2] (1 : ℕ → ZMod 2)
      - (1 : ℕ → ZMod 2) ⊗ₜ[ZMod 2] (Pi.single m 1 : ℕ → ZMod 2)
      ∈ RingHom.ker (Algebra.TensorProduct.lmul' (ZMod 2) (S := ℕ → ZMod 2)) := by
    simp [RingHom.mem_ker]
  have := RingHom.mem_ker.1 (hle hx)
  rw [map_sub, hφ, hφ, Pi.single_eq_same, Pi.single_eq_of_ne hmn.symm] at this
  simp only [Pi.one_apply, mul_one, mul_zero, sub_zero] at this
  exact (by decide : (1 : ZMod 2) ≠ 0) this

theorem OMA.solution : type_of% @OMA.S_mo_292503.main := by
  refine ⟨?_, ?_, ?_, notFG_seq⟩
  · intro R S _ _ _ _ _
    unfold OMA.S_mo_292503.diag
    infer_instance
  · have h : ∀ x : ℕ → ZMod 2, KaehlerDifferential.D (ZMod 2) (ℕ → ZMod 2) x = 0 := by
      intro x
      have hx : x * x = x := funext fun n => (by decide : ∀ a : ZMod 2, a * a = a) (x n)
      have h2 : x + x = 0 := funext fun n => (by decide : ∀ a : ZMod 2, a + a = 0) (x n)
      have := (KaehlerDifferential.D (ZMod 2) (ℕ → ZMod 2)).leibniz x x
      rwa [hx, ← add_smul, h2, zero_smul] at this
    refine ⟨subsingleton_of_forall_eq 0 fun w => ?_⟩
    have hw : w ∈ Submodule.span (ℕ → ZMod 2)
        (Set.range (KaehlerDifferential.D (ZMod 2) (ℕ → ZMod 2))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    have hb : Submodule.span (ℕ → ZMod 2)
        (Set.range (KaehlerDifferential.D (ZMod 2) (ℕ → ZMod 2))) ≤ ⊥ :=
      Submodule.span_le.2 (by
        rintro _ ⟨x, rfl⟩
        simp [h])
    simpa using hb hw
  · intro hopen
    have h1 : LocallyOfFinitePresentation
        (OMA.S_mo_292503.diag (ZMod 2) (ℕ → ZMod 2)) := inferInstance
    have h2 := (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).1 h1
    letI := (Algebra.TensorProduct.lmul' (ZMod 2) (S := ℕ → ZMod 2)).toRingHom.toAlgebra
    haveI : Algebra.FinitePresentation ((ℕ → ZMod 2) ⊗[ZMod 2] (ℕ → ZMod 2))
        (ℕ → ZMod 2) := h2
    haveI : Algebra.FinitePresentation ((ℕ → ZMod 2) ⊗[ZMod 2] (ℕ → ZMod 2))
        ((ℕ → ZMod 2) ⊗[ZMod 2] (ℕ → ZMod 2)) := Algebra.FinitePresentation.self _
    have hs : Function.Surjective (Algebra.ofId ((ℕ → ZMod 2) ⊗[ZMod 2] (ℕ → ZMod 2))
        (ℕ → ZMod 2)) := fun x => ⟨x ⊗ₜ[ZMod 2] (1 : ℕ → ZMod 2), by
      show Algebra.TensorProduct.lmul' (ZMod 2) (x ⊗ₜ[ZMod 2] (1 : ℕ → ZMod 2)) = x
      simp⟩
    have h3 := Algebra.FinitePresentation.ker_fG_of_surjective
      (Algebra.ofId ((ℕ → ZMod 2) ⊗[ZMod 2] (ℕ → ZMod 2)) (ℕ → ZMod 2)) hs
    exact notFG_seq h3
