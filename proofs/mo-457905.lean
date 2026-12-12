import OMAStatements.S_mo_457905
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open OMA.S_mo_457905

namespace OMA.P_mo_457905

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def asLinear (J : V → V) (h : IsLinearEndo J) : V →ₗ[ℝ] V where
  toFun := J
  map_add' := h.1
  map_smul' := h.2

lemma endoNeg (J : V → V) (h : IsLinearEndo J) (x : V) : J (-x) = -(J x) :=
  (asLinear J h).map_neg x

lemma oddDim (k : ℕ) (J : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ))
    (h : IsAlmostComplex J) : False := by
  let L := asLinear J h.1
  let E := LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := Fin (2 * k + 1))
  have hs : L * L = -1 := by
    apply LinearMap.ext
    intro x
    exact h.2 x
  have hm : E L * E L = -(1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) := by
    rw [← map_mul, hs, map_neg, map_one]
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin,
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hd
  nlinarith [sq_nonneg (Matrix.det (E L))]

lemma nijenhuisFacts (br : V → V → V) (J : V → V)
    (hb : IsLieBracket br) (hj : IsAlmostComplex J) :
    (∀ x y : V, nijenhuis br J x y = -nijenhuis br J y x) ∧
    (∀ x : V, nijenhuis br J x x = 0) ∧
    (∀ x y : V, nijenhuis br J (J x) y = -J (nijenhuis br J x y)) ∧
    (∀ x y : V, nijenhuis br J x (J y) = -J (nijenhuis br J x y)) ∧
    (∀ x : V, ∀ (a b : ℝ), nijenhuis br J x (a • x + b • J x) = 0) := by
  rcases hb with ⟨addL, smulL, addR, smulR, alt, _⟩
  rcases hj with ⟨⟨jadd, jsmul⟩, square⟩
  let L := asLinear J ⟨jadd, jsmul⟩
  have jneg (x : V) : J (-x) = -J x := L.map_neg x
  have jsub (x y : V) : J (x - y) = J x - J y := L.map_sub x y
  have jzero : J 0 = 0 := L.map_zero
  have skew (x y : V) : br x y = -br y x := by
    have h := alt (x + y)
    rw [addL, addR x, addR y, alt x, alt y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have negL (x y : V) : br (-x) y = -br x y := by
    simpa only [neg_smul, one_smul] using smulL (-1) x y
  have skewN (x y : V) : nijenhuis br J x y = -nijenhuis br J y x := by
    unfold nijenhuis
    rw [skew (J x) (J y), skew (J x) y, skew x (J y), skew x y, jneg, jneg]
    abel
  have diag (x : V) : nijenhuis br J x x = 0 := by
    unfold nijenhuis
    rw [alt, alt, skew (J x) x, jneg]
    abel
  have antiL (x y : V) : nijenhuis br J (J x) y = -J (nijenhuis br J x y) := by
    simp only [nijenhuis, square, negL, jneg, jsub]
    abel
  have antiR (x y : V) : nijenhuis br J x (J y) = -J (nijenhuis br J x y) := by
    rw [skewN x (J y), antiL y x, skewN y x, jneg]
    abel
  have nadd (x y z : V) :
      nijenhuis br J x (y + z) = nijenhuis br J x y + nijenhuis br J x z := by
    simp only [nijenhuis, jadd, addR]
    abel
  have nsmul (c : ℝ) (x y : V) : nijenhuis br J x (c • y) = c • nijenhuis br J x y := by
    simp only [nijenhuis, jsmul, smulR, smul_sub]
  refine ⟨skewN, diag, antiL, antiR, ?_⟩
  intro x a b
  rw [nadd, nsmul, nsmul, antiR, diag, jzero]
  simp

lemma dotNeg (n : ℕ) (u v : Fin n → ℝ) : euclDot n u (-v) = -euclDot n v u := by
  simp only [euclDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_comm (u _) (v _)]

end OMA.P_mo_457905

open OMA.P_mo_457905

theorem OMA.solution : type_of% @OMA.S_mo_457905.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro V _ _ J h
    have hl (x : V) : -J (J x) = x := by rw [h.2, neg_neg]
    have hr (x : V) : J (-J x) = x := by rw [endoNeg J h.1, hl]
    have hleft : Function.LeftInverse (fun x => -J x) J := hl
    have hright : Function.RightInverse (fun x => -J x) J := hr
    refine ⟨⟨hleft.injective, hright.surjective⟩, fun x => ⟨hr x, hl x⟩, ?_⟩
    intro c v hv
    have he : (c * c) • v = -v := by
      calc
        (c * c) • v = c • J v := by rw [mul_smul, ← hv]
        _ = J (J v) := by conv_rhs => rw [hv, h.1.2]
        _ = -v := h.2 v
    have hz : (c * c + 1) • v = 0 := by rw [add_smul, he, one_smul, neg_add_cancel]
    exact (smul_eq_zero.mp hz).resolve_left (by nlinarith [mul_self_nonneg c])
  · exact oddDim
  · intro V _ _ br J hb hj
    exact nijenhuisFacts br J hb hj
  · intro V _ _ br J _ hj x y
    simp only [complexBracketParts, nijenhuis, hj.1.1]
    abel
  · intro V _ _ J h
    refine ⟨?_, ?_⟩
    · intro u v
      have hz : J 0 = 0 := (asLinear J h.1).map_zero
      simp [diffNijenhuis, hz]
    · intro A Ainv ha hi hai hia
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x y
        simp only [hi.1, h.1.1, ha.1]
      · intro c x
        simp only [hi.2, h.1.2, ha.2]
      · intro x
        dsimp only
        rw [hia, h.2, endoNeg A ha, hai]
  · intro r h0 h1 N
    rw [le_div_iff₀ (sub_pos.mpr h1), schauderPartialSum, geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg h0 _)
  · intro M
    obtain ⟨N, hN⟩ := exists_nat_gt M
    exact ⟨N, by simpa [schauderPartialSum] using hN⟩
  · intro n J h
    constructor
    · intro u v
      simp only [symmetrizedDot, h.2]
      have hh : euclDot n (-u) (-v) = euclDot n u v := by
        simp only [euclDot, Pi.neg_apply, neg_mul_neg]
      rw [hh, add_comm]
    · intro u
      rw [symmetrizedDot, h.2, dotNeg, add_neg_cancel]
