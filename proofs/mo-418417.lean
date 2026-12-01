import OMAStatements.S_mo_418417

open Finset Equiv.Perm OMA.S_mo_418417

namespace OMA.X_mo_418417

theorem rows {A : Type*} [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A) (p : P) :
    detLike (fun i j => M (p i) j) = sign p • detLike M := by
  let M' : Matrix (Fin 3) (Fin 3) A := fun i j => M (p i) j
  change detLike M' = _
  unfold detLike
  rw [smul_sum]
  calc
    (∑ σ : P, sign σ • ∑ ρ : P, word M' σ ρ) =
        ∑ σ : P, sign (p⁻¹ * σ) • ∑ ρ : P, word M' (p⁻¹ * σ) ρ :=
      (Equiv.sum_comp (Equiv.mulLeft p⁻¹) (fun σ : P => sign σ • ∑ ρ : P, word M' σ ρ)).symm
    _ = _ := by
      apply sum_congr rfl
      intro σ _
      rw [Equiv.Perm.sign_mul, sign_inv, ← smul_smul]
      congr 2
      apply sum_congr rfl
      intro ρ _
      simp [word, M', mul_apply]

theorem columns {A : Type*} [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A) (p : P) :
    detLike (fun i j => M i (p j)) = sign p • detLike M := by
  let M' : Matrix (Fin 3) (Fin 3) A := fun i j => M i (p j)
  change detLike M' = _
  unfold detLike
  rw [smul_sum]
  calc
    (∑ σ : P, sign σ • ∑ ρ : P, word M' σ ρ) =
        ∑ σ : P, sign (σ * p) • ∑ ρ : P, word M' (σ * p) ρ :=
      (Equiv.sum_comp (Equiv.mulRight p) (fun σ : P => sign σ • ∑ ρ : P, word M' σ ρ)).symm
    _ = _ := by
      apply sum_congr rfl
      intro σ _
      rw [Equiv.Perm.sign_mul, mul_comm (sign σ), ← smul_smul]
      congr 2
      exact Equiv.sum_comp (Equiv.mulLeft p) (word M σ)

theorem word_comm {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (σ ρ : P) :
    word M σ ρ = 2 • ∏ i, M (σ i) i := by
  have he := Equiv.prod_comp ρ (fun i => M (σ i) i)
  rw [← he]
  simp [word, Fin.prod_univ_three, mul_assoc]
  ring

end OMA.X_mo_418417

open OMA.X_mo_418417

theorem OMA.solution : type_of% @OMA.S_mo_418417.main := by
  constructor
  · intro A _ M p
    exact ⟨rows M p, columns M p⟩
  · intro R _ M
    unfold detLike
    rw [Matrix.det_apply, smul_sum]
    apply sum_congr rfl
    intro σ _
    simp [word_comm, Fintype.card_perm, Units.smul_def, zsmul_eq_mul, nsmul_eq_mul]
    ring
