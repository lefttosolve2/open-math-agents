import OMAStatements.S_mo_384776
open scoped TensorProduct
open OMA.S_mo_384776
private noncomputable def inc : ℤ →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap
private noncomputable def FM : ℕ → Submodule ℤ ℚ
  | 0 => ⊤
  | 1 => inc.range
  | _ => ⊥
private noncomputable def FN : ℕ → Submodule ℤ (ZMod 2)
  | 0 => ⊤
  | _ => ⊥
private lemma am : Antitone FM := by
  intro i j hij
  cases i with
  | zero => simp [FM]
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => cases j <;> simp [FM]
      | succ i =>
        cases j with
        | zero => omega
        | succ j => simp [FM]
private lemma an : Antitone FN := by
  intro i j hij
  cases i with
  | zero => simp [FN]
  | succ i => cases j with
    | zero => omega
    | succ j => simp [FN]
private noncomputable def eM : grPiece FM 1 ≃ₗ[ℤ] ℤ :=
  (Submodule.quotEquivOfEqBot _ (by
    change Submodule.comap (inc.range.subtype) ⊥ = ⊥
    rw [Submodule.comap_bot, Submodule.ker_subtype])).trans
    (LinearEquiv.ofInjective inc (by exact Int.cast_injective)).symm
private noncomputable def eN : grPiece FN 0 ≃ₗ[ℤ] ZMod 2 :=
  (Submodule.quotEquivOfEqBot _ (by
    change Submodule.comap (⊤ : Submodule ℤ (ZMod 2)).subtype ⊥ = ⊥
    rw [Submodule.comap_bot, Submodule.ker_subtype])).trans
    Submodule.topEquiv
private lemma tensor_subsingleton : Subsingleton (ℚ ⊗[ℤ] ZMod 2) := by
  suffices h : ∀ t : ℚ ⊗[ℤ] ZMod 2, t = 0 by
    exact ⟨fun a b => (h a).trans (h b).symm⟩
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul x y =>
    have hx : (2 : ℤ) • (x / 2) = x := by simp [zsmul_eq_mul]; ring
    rw [← hx, TensorProduct.smul_tmul]
    have hy : (2 : ℤ) • y = 0 := by
      have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [zsmul_eq_mul, htwo, zero_mul]
    rw [hy, TensorProduct.tmul_zero]
  | add x y hx hy => simp [hx, hy]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384776.main) := by
  intro h
  obtain ⟨FT, _, _, he⟩ := h ℤ ℚ (ZMod 2) FM FN am an rfl rfl
  let _ : Subsingleton (ℚ ⊗[ℤ] ZMod 2) := tensor_subsingleton
  let _ : Subsingleton (FT 1) := inferInstance
  let _ : Subsingleton (grPiece FT 1) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  obtain ⟨e⟩ := he 1
  let _ : Subsingleton (gradedSum FM FN 1) := e.surjective.subsingleton
  let i : Fin 2 := ⟨1, by omega⟩
  let _ : Subsingleton (grPiece FM 1 ⊗[ℤ] grPiece FN 0) :=
    (DirectSum.of_injective (β := fun j : Fin 2 =>
      grPiece FM (j : ℕ) ⊗[ℤ] grPiece FN (1 - (j : ℕ))) i).subsingleton
  let ee : (grPiece FM 1 ⊗[ℤ] grPiece FN 0) ≃ₗ[ℤ] ZMod 2 :=
    (TensorProduct.congr eM eN).trans (TensorProduct.lid ℤ (ZMod 2))
  have hz : (0 : ZMod 2) = 1 := by
    have : Subsingleton (ZMod 2) := ee.surjective.subsingleton
    exact Subsingleton.elim _ _
  exact zero_ne_one hz
