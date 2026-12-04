import OMAStatements.S_mo_418417

-- Problem: Non-associative algebras and determinant over 3 by 3 matrices
-- Upstream: formal-conjectures statements/mo-418417.lean (declaration OMA.S_mo_418417.main)
-- Credit: @sdphadke
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset BigOperators
open OMA.S_mo_418417

/-- Reindexing a signed sum by left multiplication: `∑ σ, sign σ • f (p * σ)`. -/
lemma sum_sign_mulLeft {A : Type*} [AddCommGroup A] (f : P → A) (p : P) :
    ∑ σ, Equiv.Perm.sign σ • f (p * σ)
      = Equiv.Perm.sign p • ∑ σ, Equiv.Perm.sign σ • f σ := by
  have h1 : ∀ σ : P, Equiv.Perm.sign σ • f (p * σ)
      = Equiv.Perm.sign (p⁻¹ * (p * σ)) • f (p * σ) := by
    intro σ
    rw [inv_mul_cancel_left]
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ)]
  rw [Fintype.sum_equiv (Equiv.mulLeft p)
    (fun σ => Equiv.Perm.sign (p⁻¹ * (p * σ)) • f (p * σ))
    (fun τ => Equiv.Perm.sign (p⁻¹ * τ) • f τ) (fun σ => rfl)]
  have h2 : ∀ τ : P, Equiv.Perm.sign (p⁻¹ * τ) • f τ
      = Equiv.Perm.sign p⁻¹ • (Equiv.Perm.sign τ • f τ) := by
    intro τ
    rw [Equiv.Perm.sign_mul]
    simp only [mul_smul]
  rw [Finset.sum_congr rfl (fun τ _ => h2 τ), Finset.smul_sum, Equiv.Perm.sign_inv]

/-- Reindexing a signed sum by right multiplication: `∑ σ, sign σ • f (σ * p)`. -/
lemma sum_sign_mulRight {A : Type*} [AddCommGroup A] (f : P → A) (p : P) :
    ∑ σ, Equiv.Perm.sign σ • f (σ * p)
      = Equiv.Perm.sign p • ∑ σ, Equiv.Perm.sign σ • f σ := by
  rw [Fintype.sum_equiv (Equiv.mulRight p)
    (fun σ => Equiv.Perm.sign σ • f (σ * p))
    (fun τ => Equiv.Perm.sign (τ * p⁻¹) • f τ)
    (fun σ => by
      show Equiv.Perm.sign σ • f (σ * p)
        = Equiv.Perm.sign (σ * p * p⁻¹) • f (σ * p)
      rw [mul_inv_cancel_right])]
  have h2 : ∀ τ : P, Equiv.Perm.sign (τ * p⁻¹) • f τ
      = Equiv.Perm.sign p • (Equiv.Perm.sign τ • f τ) := by
    intro τ
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_smul, smul_comm]
  rw [Finset.sum_congr rfl (fun τ _ => h2 τ), Finset.smul_sum]

/-- Row permutations change `detLike` by the sign. The word identity is definitional:
`word (M ∘ p rows) σ ρ = word M (p * σ) ρ`. -/
lemma detLike_row {A : Type*} [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A)
    (p : P) :
    detLike (fun i j => M (p i) j) = Equiv.Perm.sign p • detLike M := by
  have hw : ∀ σ ρ : P, word (fun i j => M (p i) j) σ ρ = word M (p * σ) ρ :=
    fun σ ρ => rfl
  unfold detLike
  simp only [hw]
  exact sum_sign_mulLeft (fun τ => ∑ ρ, word M τ ρ) p

/-- Column permutations change `detLike` by the sign. -/
lemma detLike_col {A : Type*} [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A)
    (p : P) :
    detLike (fun i j => M i (p j)) = Equiv.Perm.sign p • detLike M := by
  have hw : ∀ σ ρ : P, word (fun i j => M i (p j)) σ ρ = word M (σ * p⁻¹) (p * ρ) := by
    intro σ ρ
    simp only [word, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  unfold detLike
  simp only [hw]
  have hinner : ∀ σ : P, ∑ ρ : P, word M (σ * p⁻¹) (p * ρ)
      = ∑ υ : P, word M (σ * p⁻¹) υ := by
    intro σ
    exact Fintype.sum_equiv (Equiv.mulLeft p) _ _ (fun ρ => rfl)
  trans ∑ σ : P, Equiv.Perm.sign σ • ∑ υ : P, word M (σ * p⁻¹) υ
  · apply Finset.sum_congr rfl
    intro σ _
    rw [hinner σ]
  · have h := sum_sign_mulRight (fun τ => ∑ ρ, word M τ ρ) p⁻¹
    rw [Equiv.Perm.sign_inv] at h
    exact h

/-- Over a commutative ring, `detLike` is twelve times the usual determinant:
each word is twice the corresponding monomial, and the inner sum over the six
`ρ`'s is independent of `ρ`. -/
lemma detLike_comm {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A) :
    detLike M = 12 • M.det := by
  have hword : ∀ σ ρ : P, word M σ ρ = 2 • ∏ i, M (σ (ρ i)) (ρ i) := by
    intro σ ρ
    simp only [word, Fin.prod_univ_three]
    rw [← mul_assoc, two_nsmul]
  have hprod : ∀ σ ρ : P, ∏ i, M (σ (ρ i)) (ρ i) = ∏ j, M (σ j) j := by
    intro σ ρ
    exact Equiv.prod_comp ρ (fun j => M (σ j) j)
  have hinner : ∀ σ : P, ∑ ρ : P, (2 : ℕ) • ∏ j, M (σ j) j
      = (12 : ℕ) • ∏ j, M (σ j) j := by
    intro σ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      show Nat.factorial 3 = 6 from by decide, smul_smul]
    norm_num
  rw [Matrix.det_apply]
  unfold detLike
  simp only [hword, hprod, hinner]
  have hcomm : ∀ σ : P, Equiv.Perm.sign σ • (12 : ℕ) • ∏ j, M (σ j) j
      = (12 : ℕ) • (Equiv.Perm.sign σ • ∏ j, M (σ j) j) := fun σ => smul_comm _ _ _
  simp only [hcomm, ← Finset.smul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_418417.main := by
  constructor
  · intro A _ M p
    exact ⟨detLike_row M p, detLike_col M p⟩
  · intro R _ M
    exact detLike_comm M
