import OMAStatements.S_mo_435993
import Mathlib

open Polynomial

theorem OMA.aux435993 (p : (ZMod 2)[X]) (h : p.Monic) (a b c x : AdjoinRoot p) :
    a * x ^ 2 + b * x = c ↔
      Matrix.mulVec (fun i j : Fin p.natDegree => (AdjoinRoot.modByMonicHom h
        (a * AdjoinRoot.root p ^ (2 * (j : ℕ)) + b * AdjoinRoot.root p ^ (j : ℕ))).coeff i)
        ((AdjoinRoot.powerBasisAux' h).repr x) = (AdjoinRoot.powerBasisAux' h).repr c := by
  have h2 : (2 : AdjoinRoot p) = 0 := by
    have e : (2 : AdjoinRoot p) = algebraMap (ZMod 2) (AdjoinRoot p) 2 := (map_ofNat _ 2).symm
    rw [e]
    have e2 : (2 : ZMod 2) = 0 := rfl
    rw [e2, map_zero]
  have hrr : ∀ r : ZMod 2, r * r = r := by decide
  let Lₗ : AdjoinRoot p →ₗ[ZMod 2] AdjoinRoot p :=
    { toFun := fun x => a * x ^ 2 + b * x
      map_add' := fun x y => by
        show a * (x + y) ^ 2 + b * (x + y) = (a * x ^ 2 + b * x) + (a * y ^ 2 + b * y)
        linear_combination (a * x * y) * h2
      map_smul' := fun r x => by
        show a * (r • x) ^ 2 + b * (r • x) = r • (a * x ^ 2 + b * x)
        rw [_root_.smul_pow, sq r, hrr r, mul_smul_comm, mul_smul_comm, smul_add] }
  have hLₗ : ∀ y, Lₗ y = a * y ^ 2 + b * y := fun y => rfl
  have hB : ∀ j : Fin p.natDegree,
      (AdjoinRoot.powerBasisAux' h) j = AdjoinRoot.root p ^ (j : ℕ) :=
    fun j => (AdjoinRoot.powerBasis' h).basis_eq_pow j
  have key : ∀ x, Matrix.mulVec (fun i j : Fin p.natDegree => (AdjoinRoot.modByMonicHom h
        (a * AdjoinRoot.root p ^ (2 * (j : ℕ)) + b * AdjoinRoot.root p ^ (j : ℕ))).coeff i)
        ((AdjoinRoot.powerBasisAux' h).repr x)
        = ⇑((AdjoinRoot.powerBasisAux' h).repr (a * x ^ 2 + b * x)) := by
    intro x
    funext i
    have hx : Lₗ x = ∑ j, (AdjoinRoot.powerBasisAux' h).repr x j •
        Lₗ ((AdjoinRoot.powerBasisAux' h) j) := by
      conv_lhs => rw [← (AdjoinRoot.powerBasisAux' h).sum_repr x]
      rw [map_sum]
      simp only [map_smul]
    have hi : (AdjoinRoot.powerBasisAux' h).repr (a * x ^ 2 + b * x) i
        = ∑ j, (AdjoinRoot.powerBasisAux' h).repr x j *
          (AdjoinRoot.powerBasisAux' h).repr (Lₗ ((AdjoinRoot.powerBasisAux' h) j)) i := by
      rw [← hLₗ x, hx, map_sum, Finsupp.finsetSum_apply]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hi]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    congr 1
    rw [hLₗ, hB, ← pow_mul, mul_comm (j : ℕ) 2, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  constructor
  · intro hx
    rw [key, hx]
  · intro hx
    rw [key] at hx
    exact (AdjoinRoot.powerBasisAux' h).repr.injective (DFunLike.coe_injective hx)

theorem OMA.solution : type_of% @OMA.S_mo_435993.main := by
  intro p _ h a b c B M x
  exact OMA.aux435993 p h a b c x
