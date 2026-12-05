import OMAStatements.S_arxiv_1903_07042

/-!
The full pointwise Schur-complement descriptor equivalence.
Source: Karim Cherifi, Volker Mehrmann and Kamel Hariche,
Numerical methods to compute a minimal realization of a port-Hamiltonian
system, Section3/equation8 and the eliminated-state constraint,
https://arxiv.org/abs/1903.07042 , DOI10.48550/arXiv.1903.07042 .
This source is a preprint; no final refereed publication was verified.
Canonical statement: OMAStatements.S_arxiv_1903_07042; the stale brief
still requests formalization and provides no credited statement PR.

The proof is newly authored from two inverse identities and direct block
matrix-vector algebra. It proves both directions of every dynamic,
algebraic-state and output equality, including zero dimensions. It does
not claim general minimal realization, passivity, or a data-based model
construction. No other agent mathematical note or external target code
is used.
-/
namespace OwnSchur
open Matrix
open scoped Matrix
lemma solve {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (v b : Fin n → ℝ) : A *ᵥ v=b ↔ v=A⁻¹ *ᵥ b := by
  constructor
  · intro he
    have hh := congrArg (fun x => A⁻¹ *ᵥ x) he
    simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A hA,Matrix.one_mulVec] using hh
  · intro he
    rw [he,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hA,Matrix.one_mulVec]

open OMA.S_arxiv_1903_07042
set_option maxHeartbeats 800000 in
lemma own_root : type_of% @OMA.S_arxiv_1903_07042.main := by
  intro d a m S A11 A12 A21 A22 B1 B2 C1 C2 D hS hA x dx w u y
  dsimp only
  have hlow : (0=A21 *ᵥ x+A22 *ᵥ w+B2 *ᵥ u) ↔
      w=-(A22⁻¹ *ᵥ (A21 *ᵥ x+B2 *ᵥ u)) := by
    constructor
    · intro he
      have hrow : A22 *ᵥ w=-(A21 *ᵥ x+B2 *ᵥ u) := by linear_combination -he
      have hh := (solve A22 hA _ _).mp hrow
      simpa only [Matrix.mulVec_neg] using hh
    · intro he
      have hh := (solve A22 hA w (-(A21 *ᵥ x+B2 *ᵥ u))).mpr
        (by simpa only [Matrix.mulVec_neg] using he)
      linear_combination -hh
  rw [hlow]
  constructor
  · rintro ⟨hd,hw,hy⟩
    refine ⟨?_,hw,?_⟩
    · rw [hw] at hd
      have hh := (solve S hS _ _).mp hd
      simp only [Matrix.sub_mulVec,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_neg,
        ←Matrix.mulVec_mulVec] at hh ⊢
      linear_combination hh
    · rw [hw] at hy
      simp only [Matrix.sub_mulVec,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_neg,
        ←Matrix.mulVec_mulVec] at hy ⊢
      linear_combination hy
  · rintro ⟨hd,hw,hy⟩
    refine ⟨?_,hw,?_⟩
    · rw [hw]
      apply (solve S hS _ _).mpr
      simp only [Matrix.sub_mulVec,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_neg,
        ←Matrix.mulVec_mulVec] at hd ⊢
      linear_combination hd
    · rw [hw]
      simp only [Matrix.sub_mulVec,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_neg,
        ←Matrix.mulVec_mulVec] at hy ⊢
      linear_combination hy
end OwnSchur

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_07042.main := OwnSchur.own_root
