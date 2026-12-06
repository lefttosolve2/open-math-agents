import OMAStatements.S_mo_463226

namespace OMA.P463226
open OMA.S_mo_463226

theorem conj_range_normal (X : Type) [Group X] :
    ((MulAut.conj : X →* MulAut X).range).Normal := by
  constructor
  rintro _ ⟨u, rfl⟩ f
  refine ⟨f u, ?_⟩
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem inn_le (X : Type) [Group X] : Inn X ≤ (MulAut.conj : X →* MulAut X).range := by
  have := conj_range_normal X
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨u, rfl⟩
  exact ⟨u, rfl⟩

def shear {G H : Type} [Group G] [CommGroup H] (ψ : G →* H) : MulAut (G × H) where
  toFun x := (x.1, x.2 * ψ x.1)
  invFun x := (x.1, x.2 * (ψ x.1)⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    ext
    · rfl
    · simp only [Prod.snd_mul, Prod.fst_mul, map_mul]
      exact mul_mul_mul_comm _ _ _ _

theorem shear_pow {G H : Type} [Group G] [CommGroup H] (ψ : G →* H) (n : ℕ) (x : G × H) :
    (shear ψ ^ n) x = (x.1, x.2 * ψ x.1 ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, ih]
    simp [shear, pow_succ', mul_assoc]

theorem sol_aux : ∀ k a : ℕ, 1 ≤ k → 1 ≤ a →
    ¬ (outProd (FreeGroup (Fin k)) (Multiplicative (Fin a → ℤ))).FiniteIndex := by
  intro k a hk ha hfin
  set G := FreeGroup (Fin k)
  set H := Multiplicative (Fin a → ℤ)
  let ψ : G →* H := FreeGroup.lift (fun _ => Multiplicative.ofAdd (fun _ => (1 : ℤ)))
  have hidx : (outProd G H).index ≠ 0 := hfin.index_ne_zero
  obtain ⟨n, hn, -, hmem⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hidx (QuotientGroup.mk' (Inn (G × H)) (shear ψ))
  rw [← map_pow] at hmem
  obtain ⟨p, ⟨q, rfl⟩, hpq⟩ := hmem
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hpq
  obtain ⟨⟨u, w⟩, huw⟩ := inn_le (G × H) hpq
  have key : shear ψ ^ n = prodAut G H q * MulAut.conj (u, w) := by
    rw [huw, mul_inv_cancel_left]
  have hx := congrArg (fun f : MulAut (G × H) => (f (FreeGroup.of ⟨0, hk⟩, 1)).2) key
  simp only [shear_pow, MulAut.mul_apply, MulAut.conj_apply] at hx
  have h1 : ((prodAut G H q) ((u, w) * (FreeGroup.of ⟨0, hk⟩, 1) * (u, w)⁻¹)).2 = 1 := by
    change q.2 (w * 1 * w⁻¹) = 1
    rw [mul_one, mul_inv_cancel, map_one]
  have h2 : ψ (FreeGroup.of ⟨0, hk⟩) = Multiplicative.ofAdd (fun _ => (1 : ℤ)) := by
    exact FreeGroup.lift_apply_of
  rw [h1, h2, one_mul] at hx
  have h0 := congrArg (fun z : H => Multiplicative.toAdd z ⟨0, ha⟩) hx
  have h3 : Multiplicative.toAdd (Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ)) ^ n) ⟨0, ha⟩
      = (n : ℤ) := by
    rw [toAdd_pow, toAdd_ofAdd]
    simp
  have h4 : Multiplicative.toAdd (1 : Multiplicative (Fin a → ℤ)) ⟨0, ha⟩ = 0 := rfl
  have h5 : (n : ℤ) = 0 := h3.symm.trans (h0.trans h4)
  omega

end OMA.P463226

theorem OMA.solution : type_of% @OMA.S_mo_463226.main := OMA.P463226.sol_aux
