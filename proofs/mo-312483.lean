import OMAStatements.S_mo_312483

-- Problem: condition on rational polyhedral cone to guarantee dual cone is homogeneous
-- Upstream: formal-conjectures statements/mo-312483.lean:0 (declaration OMA.S_mo_312483.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`y` lies in the dual cone iff `yᵀA ≥ 0` (test against the standard basis vectors).
Generators: the rows of `B = A⁻¹`, since `(row j of B) A = e_j`; with `δ = A 1` one gets
`δ · (row j of B) = (B A 1)_j = 1`. If `c = yᵀA ≥ 0` then `y = cᵀ B = Σ c_j (row j of B)`;
conversely `(Σ c_j row_j(B)) A = c ≥ 0`.
-/

namespace OMA.MO312483
open Matrix OMA.S_mo_312483

lemma dual_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (y : Fin d → ℤ) :
    dualLattice A y ↔ ∀ j, 0 ≤ Matrix.vecMul y A j := by
  have key : ∀ x : Fin d → ℝ, (fun i => (y i : ℝ)) ⬝ᵥ (realMatrix A *ᵥ x) =
      ∑ j, ((Matrix.vecMul y A j : ℤ) : ℝ) * x j := by
    intro x
    simp only [dotProduct, Matrix.mulVec, realMatrix, Matrix.map_apply, Matrix.vecMul,
      Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  constructor
  · intro h j
    have h1 := h (Pi.single j 1) (fun i => by
      by_cases hij : i = j <;> simp [Pi.single_apply, hij])
    rw [key] at h1
    simp [Pi.single_apply] at h1
    exact_mod_cast h1
  · intro h x hx
    rw [key]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast h j) (hx j)

theorem solution_main' : type_of% @OMA.S_mo_312483.main := by
  intro d A B hAB hBA
  refine ⟨fun j i => B j i, A *ᵥ (fun _ => 1), fun j => ⟨?_, ?_⟩, fun y => ?_⟩
  · rw [dual_iff]
    intro k
    have e : Matrix.vecMul (fun i => B j i) A k = (B * A) j k := by
      simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
    rw [e, hBA, Matrix.one_apply]
    split_ifs <;> norm_num
  · have e : (A *ᵥ fun _ => (1:ℤ)) ⬝ᵥ (fun i => B j i) = ((B * A) *ᵥ fun _ => (1:ℤ)) j := by
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e, hBA, Matrix.one_mulVec]
  · rw [dual_iff]
    constructor
    · intro h
      refine ⟨fun j => (Matrix.vecMul y A j).toNat, ?_⟩
      have e : ∀ j, (((Matrix.vecMul y A j).toNat : ℕ) : ℤ) = Matrix.vecMul y A j :=
        fun j => Int.toNat_of_nonneg (h j)
      simp only [e]
      have hy : Matrix.vecMul (Matrix.vecMul y A) B = y := by
        rw [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
      funext i
      rw [Finset.sum_apply]
      conv_lhs => rw [← hy]
      simp [Matrix.vecMul, dotProduct]
    · rintro ⟨c, rfl⟩ j
      have e : Matrix.vecMul (∑ k, (c k : ℤ) • fun i => B k i) A j =
          ∑ k, (c k : ℤ) * (B * A) k j := by
        simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [e, hBA]
      simp [Matrix.one_apply]

end OMA.MO312483

theorem OMA.solution : type_of% @OMA.S_mo_312483.main := OMA.MO312483.solution_main'
