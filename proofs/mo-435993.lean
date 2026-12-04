import OMAStatements.S_mo_435993

namespace OMA.P_mo_435993

open OMA.S_mo_435993 Polynomial

theorem solution : type_of% @OMA.S_mo_435993.main := by
  intro p _ h a b c
  dsimp only
  intro x
  let B := (AdjoinRoot.powerBasis' h).basis
  let M : Matrix (Fin p.natDegree) (Fin p.natDegree) (ZMod 2) :=
    fun i j => (AdjoinRoot.modByMonicHom h
      (a * AdjoinRoot.root p ^ (2 * (j : ℕ)) +
        b * AdjoinRoot.root p ^ (j : ℕ))).coeff i
  have htwo : (2 : AdjoinRoot p) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (AdjoinRoot p)) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hadd_sq : ∀ u v : AdjoinRoot p, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
    intro u v
    calc (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by ring
      _ = u ^ 2 + 0 * (u * v) + v ^ 2 := by rw [htwo]
      _ = u ^ 2 + v ^ 2 := by ring
  have hsmul_sq : ∀ (r : ZMod 2) (u : AdjoinRoot p), (r • u) ^ 2 = r • u ^ 2 := by
    intro r u
    fin_cases r
    · change ((0 : ZMod 2) • u) ^ 2 = (0 : ZMod 2) • u ^ 2; simp
    · change ((1 : ZMod 2) • u) ^ 2 = (1 : ZMod 2) • u ^ 2; simp
  let T : AdjoinRoot p →ₗ[ZMod 2] AdjoinRoot p :=
    { toFun := fun u => a * u ^ 2 + b * u
      map_add' := fun u v => by rw [hadd_sq]; ring
      map_smul' := fun r u => by
        simp only [RingHom.id_apply, hsmul_sq, smul_add, mul_smul_comm] }
  have hrepr_coeff : ∀ (u : AdjoinRoot p) (i : Fin p.natDegree),
      B.repr u i = (AdjoinRoot.modByMonicHom h u).coeff i :=
    fun _ _ => rfl
  have hmulVec_eq : M.mulVec (B.repr x) = B.repr (T x) := by
    ext i
    have hRHS : ∀ k : Fin (AdjoinRoot.powerBasis' h).dim,
        (B.repr (T x)) k = ∑ j : Fin (AdjoinRoot.powerBasis' h).dim,
          (B.repr x) j * (B.repr (T (B j))) k := by
      intro k
      conv_lhs => rw [← B.sum_repr x]
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hRHS i]
    change ∑ j : Fin p.natDegree, M i j * (B.repr x) j =
      ∑ j : Fin p.natDegree, (B.repr x) j * (B.repr (T (B j))) i
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 1
    have hBj : B j = AdjoinRoot.root p ^ (j : ℕ) :=
      (AdjoinRoot.powerBasis' h).basis_eq_pow j
    rw [hrepr_coeff (T (B j)) i]
    simp only [M, T, LinearMap.coe_mk, AddHom.coe_mk, hBj, ← pow_mul, mul_comm (j : ℕ) 2]
  rw [hmulVec_eq]
  constructor
  · intro hTx
    change T x = c at hTx
    rw [hTx]
  · intro hrepr
    exact B.repr.injective (Finsupp.ext (congrFun hrepr))

end OMA.P_mo_435993

theorem OMA.solution : type_of% @OMA.S_mo_435993.main :=
  OMA.P_mo_435993.solution
