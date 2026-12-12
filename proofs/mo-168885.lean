import OMAStatements.S_mo_168885

open OMA.S_mo_168885 Equiv Finset
open scoped Classical

namespace RegularCount
variable {n : ℕ}

-- Refinement is equivalent to preserving the block of every label.
lemma preserves (σ : Perm (Fin n)) (q : Setoid (Fin n)) :
    Perm.SameCycle.setoid σ ≤ q ↔ ∀ x, Quotient.mk q (σ x) = Quotient.mk q x := by
  constructor
  · intro h x
    apply Quotient.sound
    exact h ((Perm.SameCycle.refl σ x).apply_left)
  · intro h x y hxy
    obtain ⟨k, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
    apply Quotient.exact
    clear hxy
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, h, ih]

variable {α β : Type} (c : α → β)

def glue (f : ∀ b, Perm {x // c x = b}) (x : α) : α :=
  (f (c x) ⟨x, rfl⟩).val

lemma glue_at (f : ∀ b, Perm {x // c x = b}) {b : β} (x : {x // c x = b}) :
    glue c f x.val = (f b x).val := by
  rcases x with ⟨x, rfl⟩
  rfl

def joinBlocks (f : ∀ b, Perm {x // c x = b}) : Perm α where
  toFun := glue c f
  invFun := glue c (fun b => (f b).symm)
  left_inv x := by
    unfold glue
    change glue c (fun b => (f b).symm) (f (c x) ⟨x,rfl⟩).val = x
    rw [glue_at, Equiv.symm_apply_apply]
  right_inv x := by
    change glue c f ((f (c x)).symm ⟨x,rfl⟩).val = x
    rw [glue_at, Equiv.apply_symm_apply]

-- A block-preserving permutation is a family of permutations on fibers.
def blocks : {σ : Perm α // ∀ x, c (σ x) = c x} ≃ (∀ b, Perm {x // c x = b}) where
  toFun σ b := σ.val.subtypePerm (p := fun x => c x = b) (fun x => by rw [σ.property])
  invFun f := ⟨joinBlocks c f, fun x => (f (c x) ⟨x,rfl⟩).property⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    rfl
  right_inv f := by
    funext b
    apply Equiv.ext
    intro x
    exact Subtype.ext (glue_at c f x)

lemma count_le (q : Setoid (Fin n)) :
    (weight q : ℤ) = ∑ σ : Perm (Fin n), if Perm.SameCycle.setoid σ ≤ q then (1 : ℤ) else 0 := by
  let _ := Fintype.ofFinite (Quotient q)
  have e : Nat.card {σ : Perm (Fin n) // Perm.SameCycle.setoid σ ≤ q} = weight q := by
    rw [Nat.card_congr ((Equiv.subtypeEquiv (Equiv.refl _) (fun σ => preserves σ q)).trans
      (blocks (Quotient.mk q))), Nat.card_pi]
    simp only [Nat.card_perm, weight]
  rw [← e, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
  simp

-- Each orbit partition contributes exactly once after inversion.
lemma invert {A : Type} [PartialOrder A] [LocallyFiniteOrder A] [DecidableEq A]
    (r p : A) [LocallyFiniteOrderBot A] :
    (∑ q ∈ Iic p, IncidenceAlgebra.mu ℤ q p * (if r ≤ q then (1 : ℤ) else 0)) =
    if r = p then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have he : (Iic p).filter (r ≤ ·) = Icc r p := by
    ext q
    simp [and_comm]
  rw [he, IncidenceAlgebra.sum_Icc_mu_left]


end RegularCount
open RegularCount

theorem OMA.solution : type_of% @OMA.S_mo_168885.main := by
  intro n d _
  let _ := parts n
  let _ := intervals n
  have exactCycles (p : Setoid (Fin n)) :
      (∑ q ∈ Iic p, IncidenceAlgebra.mu ℤ q p * (weight q : ℤ)) =
      ∑ σ : Perm (Fin n), if Perm.SameCycle.setoid σ = p then (1 : ℤ) else 0 := by
    simp_rw [count_le, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => invert _ _
  change (Nat.card {σ : Perm (Fin n) // separated d (Perm.SameCycle.setoid σ)} : ℤ) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold answer
  simp only [exactCycles]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

