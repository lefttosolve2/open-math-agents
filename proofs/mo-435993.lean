import OMAStatements.S_mo_435993
import Mathlib

/-!
In characteristic two, `x ↦ a x ^ 2 + b x` is additive and commutes with scalars of `ZMod 2`, hence
it is `ZMod 2`-linear. Expanding `x` in the power basis `root ^ j` gives the image as the combination
of the columns `a root ^ (2 j) + b root ^ j`, whose coordinates are the polynomial coefficients of the
remainder; so the coordinates of `a x ^ 2 + b x` are `M` applied to those of `x`, and the equation is
equivalent to equality of coordinates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435993.main := by
  intro p _ h a b c B M x
  have two : (2 : AdjoinRoot p) = 0 := by
    have e : (1 + 1 : ZMod 2) = 0 := by decide
    have := congrArg (algebraMap (ZMod 2) (AdjoinRoot p)) e
    rw [map_add, map_one, map_zero, one_add_one_eq_two] at this
    exact this
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  let L : AdjoinRoot p →ₗ[ZMod 2] AdjoinRoot p :=
    { toFun := fun y => a * y ^ 2 + b * y
      map_add' := fun y z => by
        show a * (y + z) ^ 2 + b * (y + z) = (a * y ^ 2 + b * y) + (a * z ^ 2 + b * z)
        linear_combination (a * y * z) * two
      map_smul' := fun t y => by
        show a * (t • y) ^ 2 + b * (t • y) = t • (a * y ^ 2 + b * y)
        rcases h01 t with rfl | rfl
        · rw [zero_smul, zero_smul]
          ring
        · rw [one_smul, one_smul] }
  have hLB : ∀ j, L (B j) =
      a * AdjoinRoot.root p ^ (2 * (j : ℕ)) + b * AdjoinRoot.root p ^ (j : ℕ) := by
    intro j
    show a * ((AdjoinRoot.powerBasis' h).basis j) ^ 2 + b * (AdjoinRoot.powerBasis' h).basis j = _
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    ring
  have hrep : ∀ y (i : Fin p.natDegree), B.repr y i = (AdjoinRoot.modByMonicHom h y).coeff i :=
    fun y i => AdjoinRoot.powerBasisAux'_repr_apply_to_fun h y i
  have key : ∀ i, B.repr (a * x ^ 2 + b * x) i = M.mulVec (B.repr x) i := by
    intro i
    have e : a * x ^ 2 + b * x = ∑ j, B.repr x j •
        (a * AdjoinRoot.root p ^ (2 * (j : ℕ)) + b * AdjoinRoot.root p ^ (j : ℕ)) := by
      calc a * x ^ 2 + b * x = L x := rfl
        _ = L (∑ j, B.repr x j • B j) := by rw [B.sum_repr x]
        _ = _ := by simp only [map_sum, map_smul, hLB]
    rw [e]
    refine (hrep _ i).trans ?_
    simp only [map_sum, map_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
      Matrix.mulVec, dotProduct, M]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · intro e
    funext i
    rw [← key i, e]
  · intro e
    apply B.repr.injective
    ext i
    rw [key i, e]
