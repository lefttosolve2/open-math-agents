import OMAStatements.S_mo_463226
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-463226`: `Out(F_k) × Out(ℤ^a)` does not have finite index in `Out(F_k × ℤ^a)`

For `k ≥ 1` and `a ≥ 1`, let `G = FreeGroup (Fin k)` and `H = Multiplicative (Fin a → ℤ)`.
Define the homomorphism `ψ : G →* H` sending every generator of `F_k` to the all-ones vector
`oneVec a ∈ H`, and define the shear automorphism `σ ∈ Aut(G × H)` by `σ(g, z) = (g, z * ψ(g))`.
By induction, `σ ^ n (g, z) = (g, z * ψ(g) ^ n)` for all `n : ℕ`.

Every element of `Inn(G × H)` is a conjugation `MulAut.conj (c₁, c₂)` (since the image of
`MulAut.conj` is already a normal subgroup of `Aut(G × H)`). If `outProd G H` had finite index,
some positive power `σ ^ n` would equal `prodAut (α, β) * MulAut.conj (c₁, c₂)`, whose second
coordinate sends `(FreeGroup.of 0, 1)` to `β (c₂ * 1 * c₂⁻¹) = 1`. Comparing with `(σ ^ n)(g₀, 1)`
forces `(oneVec a) ^ n = 1`, contradicting `0 < n`.
-/

namespace OMA.S_mo_463226.ProofAux

open OMA.S_mo_463226

private def oneVec (a : ℕ) : Multiplicative (Fin a → ℤ) :=
  Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ))

private def psi (k a : ℕ) : FreeGroup (Fin k) →* Multiplicative (Fin a → ℤ) :=
  FreeGroup.lift (fun _ : Fin k => oneVec a)

private def shear (k a : ℕ) :
    MulAut (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) where
  toFun p := (p.1, p.2 * psi k a p.1)
  invFun p := (p.1, p.2 * (psi k a p.1)⁻¹)
  left_inv p := Prod.ext rfl (mul_inv_cancel_right p.2 (psi k a p.1))
  right_inv p := Prod.ext rfl (inv_mul_cancel_right p.2 (psi k a p.1))
  map_mul' p q := by
    refine Prod.ext rfl ?_
    change p.2 * q.2 * psi k a (p.1 * q.1) = p.2 * psi k a p.1 * (q.2 * psi k a q.1)
    rw [map_mul]
    ac_rfl

private lemma shear_apply (k a : ℕ)
    (p : FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) :
    shear k a p = (p.1, p.2 * psi k a p.1) :=
  rfl

private lemma shear_pow_apply (k a : ℕ) :
    ∀ (n : ℕ) (p : FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)),
      (shear k a ^ n) p = (p.1, p.2 * psi k a p.1 ^ n)
  | 0, p => by
      rw [pow_zero, pow_zero, MulAut.one_apply, mul_one]
  | n + 1, p => by
      rw [pow_succ', MulAut.mul_apply, shear_pow_apply k a n, shear_apply]
      exact Prod.ext rfl (by rw [mul_assoc, ← pow_succ])

private lemma conj_range_normal (X : Type) [Group X] :
    (MulAut.conj : X →* MulAut X).range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ φ
  refine ⟨φ x, ?_⟩
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]

private lemma inn_le_conj_range (X : Type) [Group X] :
    Inn X ≤ (MulAut.conj : X →* MulAut X).range := by
  exact @Subgroup.normalClosure_le_normal (MulAut X) _ _ _ (conj_range_normal X)
    (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)

lemma main_proof : ∀ k a : ℕ, 1 ≤ k → 1 ≤ a →
    ¬ (outProd (FreeGroup (Fin k)) (Multiplicative (Fin a → ℤ))).FiniteIndex := by
  intro k a hk ha hfin
  let G := FreeGroup (Fin k)
  let H := Multiplicative (Fin a → ℤ)
  have hne : (outProd G H).index ≠ 0 := Subgroup.finiteIndex_iff.mp hfin
  obtain ⟨n, hn_pos, _, hmem⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hne
      (QuotientGroup.mk' (Inn (G × H)) (shear k a))
  rw [← map_pow] at hmem
  obtain ⟨ρ, hρ_range, hρ_eq⟩ := Subgroup.mem_map.mp hmem
  obtain ⟨⟨α, β⟩, rfl⟩ := hρ_range
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hρ_eq
  obtain ⟨⟨c₁, c₂⟩, hc⟩ := inn_le_conj_range (G × H) hρ_eq
  have hsh : shear k a ^ n = prodAut G H (α, β) * MulAut.conj (c₁, c₂) := by
    rw [hc, mul_inv_cancel_left]
  let g₀ : G := FreeGroup.of ⟨0, hk⟩
  have heval := congrArg (fun f : MulAut (G × H) => (f (g₀, (1 : H))).2) hsh
  rw [shear_pow_apply, one_mul] at heval
  have hrhs : ((prodAut G H (α, β) * MulAut.conj (c₁, c₂)) (g₀, (1 : H))).2 = 1 := by
    change β (c₂ * 1 * c₂⁻¹) = 1
    rw [mul_one, mul_inv_cancel, map_one]
  rw [hrhs] at heval
  have hpsi : psi k a g₀ = oneVec a := FreeGroup.lift_apply_of
  rw [hpsi] at heval
  have hpow_toAdd : ∀ m : ℕ, Multiplicative.toAdd (oneVec a ^ m) = m • Multiplicative.toAdd (oneVec a) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, toAdd_mul, ih, succ_nsmul]
  have hcoord := congrArg (fun z : H => Multiplicative.toAdd z ⟨0, ha⟩) heval
  rw [hpow_toAdd, toAdd_one] at hcoord
  change (n • (fun _ : Fin a => (1 : ℤ))) ⟨0, ha⟩ = (0 : Fin a → ℤ) ⟨0, ha⟩ at hcoord
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, mul_one] at hcoord
  omega

end OMA.S_mo_463226.ProofAux

theorem OMA.solution : type_of% @OMA.S_mo_463226.main :=
  OMA.S_mo_463226.ProofAux.main_proof
