import OMAStatements.S_mo_57052
import Mathlib

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
open OMA.S_mo_57052

namespace Mo57052Proof

theorem gram_eval {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = x ⬝ᵥ ((Tᵀ * T) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]

theorem positive_perturbation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsSelfAdjoint A) :
    ∃ t : ℝ, 0 < t ∧ ∃ T : Matrix (Fin n) (Fin n) ℝ, Tᵀ * T = 1 + t • A := by
  let M := Matrix (Fin n) (Fin n) ℝ
  have hHerm : A.IsHermitian := hA
  let c := (∑ i, |hHerm.eigenvalues i|) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hA' : algebraMap ℝ M (-c) ≤ A := by
    refine algebraMap_le_of_le_spectrum (p := IsSelfAdjoint) ?_ hA
    intro x hx
    obtain ⟨i, rfl⟩ := hHerm.spectrum_real_eq_range_eigenvalues ▸ hx
    have hi := Finset.single_le_sum (f := fun j => |hHerm.eigenvalues j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [c]
    linarith [neg_abs_le (hHerm.eigenvalues i)]
  rw [map_neg] at hA'
  have h := neg_le_iff_add_nonneg'.mp hA'
  have ht := inv_pos.mpr hc
  have h' := (h.posSemidef.smul ht.le).nonneg
  rw [smul_add, Algebra.smul_def c⁻¹ (algebraMap ℝ M c), ← map_mul,
    inv_mul_cancel₀ hc.ne', map_one] at h'
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h'
  exact ⟨c⁻¹, ht, T, by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hT.symm⟩

theorem minimum_lower {n : ℕ} (W : Finset (Fin n → ℝ)) (hW : DetectsOrthogonality n W) :
    Fintype.card (Sym2 (Fin n)) ≤ W.card := by
  let A (g : Sym2 (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => g s(i, j)
  let E : (Sym2 (Fin n) → ℝ) →ₗ[ℝ] (W → ℝ) :=
    { toFun := fun g w => w.val ⬝ᵥ (A g *ᵥ w.val)
      map_add' := fun f g => by
        funext w
        change w.val ⬝ᵥ ((A f + A g) *ᵥ w.val) =
          w.val ⬝ᵥ (A f *ᵥ w.val) + w.val ⬝ᵥ (A g *ᵥ w.val)
        rw [add_mulVec, dotProduct_add]
      map_smul' := fun c g => by
        funext w
        change w.val ⬝ᵥ ((c • A g) *ᵥ w.val) = c • (w.val ⬝ᵥ (A g *ᵥ w.val))
        rw [smul_mulVec, dotProduct_smul] }
  have hE : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro g hg
    have hg0 : E g = 0 := hg
    have hA : IsSelfAdjoint (A g) := by
      show star (A g) = A g
      ext i j
      simp only [A, Matrix.star_apply, Matrix.of_apply, star_trivial]
      exact congrArg g (Sym2.eq_swap)
    obtain ⟨t, ht, T, hT⟩ := positive_perturbation (A g) hA
    have hTest (x : Fin n → ℝ) (hx : x ∈ W) : (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = x ⬝ᵥ x := by
      have hEval : x ⬝ᵥ (A g *ᵥ x) = 0 := congrFun hg0 ⟨x, hx⟩
      rw [gram_eval, hT, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        hEval, smul_zero, add_zero]
    have hA0 : A g = 0 := by
      have hEq : (1 : Matrix (Fin n) (Fin n) ℝ) + t • A g = 1 + 0 := by
        rw [← hT, add_zero, hW T hTest]
      exact (smul_eq_zero.mp (add_left_cancel hEq)).resolve_left ht.ne'
    funext z
    refine Sym2.inductionOn z (fun i j => ?_)
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hA0
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hE

theorem main :
    ∀ n : ℕ,
      (∃ W : Finset (Fin n → ℝ), DetectsOrthogonality n W ∧ W.card = n + n.choose 2) ∧
      (∀ W : Finset (Fin n → ℝ), DetectsOrthogonality n W → n + n.choose 2 ≤ W.card) := by
  classical
  intro n
  have hCard : Fintype.card (Sym2 (Fin n)) = n + n.choose 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_succ_succ, Nat.choose_one_right]
  have hLower (W : Finset (Fin n → ℝ)) (hW : DetectsOrthogonality n W) :
      n + n.choose 2 ≤ W.card := hCard ▸ minimum_lower W hW
  let w : Sym2 (Fin n) → (Fin n → ℝ) :=
    Sym2.lift ⟨fun i j => Pi.single i 1 + Pi.single j 1, fun _ _ => add_comm _ _⟩
  let W := Finset.univ.image w
  have hW : DetectsOrthogonality n W := by
    intro T h
    let A := Tᵀ * T - 1
    have hSym : Aᵀ = A := by simp [A, Matrix.transpose_mul]
    have hPair (i j : Fin n) : A i i + A i j + A j i + A j j = 0 := by
      have hm : w s(i, j) ∈ W := Finset.mem_image_of_mem w (Finset.mem_univ _)
      have he := h _ hm
      rw [gram_eval] at he
      have hz : (w s(i, j)) ⬝ᵥ (A *ᵥ w s(i, j)) = 0 := by
        change (w s(i, j)) ⬝ᵥ ((Tᵀ * T - 1) *ᵥ w s(i, j)) = 0
        rw [sub_mulVec, one_mulVec, dotProduct_sub, he, sub_self]
      simpa [w, Sym2.lift_mk, mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one,
        single_dotProduct, add_assoc, add_left_comm, add_comm] using hz
    have hDiag (i : Fin n) : A i i = 0 := by linarith [hPair i i]
    have hZero : A = 0 := by
      ext i j
      have hS : A j i = A i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hSym
      change A i j = 0
      linarith [hDiag i, hDiag j, hPair i j]
    exact sub_eq_zero.mp hZero
  have hUpper : W.card ≤ n + n.choose 2 := by
    calc
      W.card ≤ (Finset.univ : Finset (Sym2 (Fin n))).card := Finset.card_image_le
      _ = _ := by rw [Finset.card_univ, hCard]
  exact ⟨⟨W, hW, le_antisymm hUpper (hLower W hW)⟩, hLower⟩

end Mo57052Proof

theorem OMA.solution : type_of% @OMA.S_mo_57052.main := Mo57052Proof.main
