import OMAStatements.S_mo_368001
import Mathlib

/-!
Forward: if σ extends ρ, then h := σ (inr (ofAdd 1)) works, because in the semidirect product
inl (φ x) = inr g * inl x * inr g⁻¹ for the generator g. Backward: from the condition on the
generators, ρ (φ x) = h * ρ x * h⁻¹ for all x (two homomorphisms out of a free group agreeing on
generators), and by induction on k the same holds for φ ^ k and h ^ k; this is the compatibility
needed by SemidirectProduct.lift ρ (zpowersHom h), whose restriction to the left factor is ρ.
The hypothesis ρ ≠ 1 is not needed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368001.main := by
  intro n φ ρ _
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ (SemidirectProduct.inr (Multiplicative.ofAdd 1)), fun i => ?_⟩
    have e := congrArg σ (SemidirectProduct.inl_aut (φ := OMA.S_mo_368001.cyclicAction φ)
      (Multiplicative.ofAdd (1 : ℤ)) (FreeGroup.of i))
    simp only [map_mul, map_inv] at e
    have hc : OMA.S_mo_368001.cyclicAction φ (Multiplicative.ofAdd 1) = φ := by
      simp [OMA.S_mo_368001.cyclicAction]
    rw [hc] at e
    rw [← hσ]
    simp only [MonoidHom.comp_apply]
    exact e.symm
  · rintro ⟨h, hh⟩
    have hhom : ρ.comp φ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp ρ :=
      FreeGroup.ext_hom _ _ fun i => by simpa [MulAut.conj_apply] using (hh i).symm
    have hbase : ∀ x, ρ (φ x) = h * ρ x * h⁻¹ := fun x => by
      simpa [MulAut.conj_apply] using DFunLike.congr_fun hhom x
    have hinv : ∀ x, ρ (φ⁻¹ x) = h⁻¹ * ρ x * h := fun x => by
      have e := hbase (φ⁻¹ x)
      rw [MulAut.apply_inv_self] at e
      rw [e]
      group
    have hall : ∀ k : ℤ, ∀ x, ρ ((φ ^ k) x) = h ^ k * ρ x * (h ^ k)⁻¹ := by
      intro k
      induction k using Int.induction_on with
      | zero => intro x; simp
      | succ i ih =>
        intro x
        rw [zpow_add_one, zpow_add_one, MulAut.mul_apply, ih, hbase]
        group
      | pred i ih =>
        intro x
        rw [zpow_sub_one, zpow_sub_one, MulAut.mul_apply, ih, hinv]
        group
    refine ⟨SemidirectProduct.lift ρ (zpowersHom _ h) fun g => ?_,
      SemidirectProduct.lift_comp_inl _ _ _⟩
    refine MonoidHom.ext fun x => ?_
    exact hall g.toAdd x
