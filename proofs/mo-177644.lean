import OMAStatements.S_mo_177644
import Mathlib
open OMA.S_mo_177644

theorem OMA.S_mo_177644.eval_twist {k : Type} [Field k] {m : ℕ} (τ : k ≃+* k)
    (f : MvPolynomial (Fin m) k) (P : Fin m → k) :
    τ (MvPolynomial.eval P (twistPoly m τ.symm f)) = MvPolynomial.eval (τ ∘ P) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [twistPoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, twistPoly, MvPolynomial.map_X, MvPolynomial.eval_X,
      Function.comp_apply] at hp ⊢

theorem OMA.S_mo_177644.twist_bij {k : Type} [Field k] (m : ℕ) (τ : k ≃+* k) :
    Function.Bijective (twistPoly m τ) := by
  have h1 : ∀ f, twistPoly m τ (twistPoly m τ.symm f) = f := by
    intro f; simp [twistPoly, MvPolynomial.map_map, MvPolynomial.map_id]
  have h2 : ∀ f, twistPoly m τ.symm (twistPoly m τ f) = f := by
    intro f; simp [twistPoly, MvPolynomial.map_map, MvPolynomial.map_id]
  exact ⟨Function.LeftInverse.injective h2, Function.RightInverse.surjective h1⟩

theorem OMA.S_mo_177644.comap_point {k : Type} [Field k] {m : ℕ} (τ : k ≃+* k) (P : Fin m → k) :
    Ideal.comap (twistPoly m τ.symm) (pointIdeal P) = pointIdeal (τ ∘ P) := by
  ext f
  simp only [Ideal.mem_comap, pointIdeal, RingHom.mem_ker]
  rw [← OMA.S_mo_177644.eval_twist τ f P]
  simp

/-- Coefficient twisting is a ring automorphism of k[T]; everything follows from the evaluation
identity σ(eval_P(f^{σ⁻¹})) = eval_{σ∘P}(f), proved by polynomial induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_177644.main := by
  intro k _ σ m
  refine ⟨⟨fun f => ⟨?_, ?_⟩, fun c => ?_, fun i => ?_, fun f d => ?_⟩,
    ⟨fun f P => OMA.S_mo_177644.eval_twist σ f P, fun idx F P => ?_, fun P => ?_, fun P Q => ?_⟩,
    ⟨fun P => OMA.S_mo_177644.comap_point σ P, fun P i => ?_, fun idx F => ?_⟩, fun P => ?_⟩
  · simp [twistPoly, MvPolynomial.map_map, MvPolynomial.map_id]
  · simp [twistPoly, MvPolynomial.map_map, MvPolynomial.map_id]
  · simp [twistPoly]
  · simp [twistPoly]
  · constructor
    · intro h; exact h.map _
    · intro h; exact h.of_map (f := (σ.symm : k →+* k)) σ.symm.injective
  · simp only [zeroLocus, Set.mem_setOf_eq]
    refine forall_congr' fun j => ?_
    rw [← OMA.S_mo_177644.eval_twist σ (F j) P]
    simp
  · simp
  · simp only [ProjEquiv, Function.comp_apply]
    constructor
    · rintro ⟨lam, hl, h⟩
      exact ⟨σ lam, by simpa using hl, fun i => by rw [h i, map_mul]⟩
    · rintro ⟨lam, hl, h⟩
      refine ⟨σ.symm lam, by simpa using hl, fun i => ?_⟩
      apply σ.injective
      rw [h i, map_mul, RingEquiv.apply_symm_apply]
  · simp [twistPoly]
  · have hb := OMA.S_mo_177644.twist_bij m σ.symm
    have : Set.range (fun j => twistPoly m σ.symm (F j)) = (twistPoly m σ.symm) '' Set.range F := by
      ext; simp
    rw [this, ← Ideal.map_span, Ideal.comap_map_of_bijective _ hb]
  · have := OMA.S_mo_177644.comap_point σ.symm P
    simpa using this
