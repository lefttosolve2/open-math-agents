import OMAStatements.S_mo_370969
import Mathlib

-- Problem: MathOverflow 370969, system of "Frobenius-twisted" linear equations in characteristic p.
-- Upstream: statements/mo-370969.lean
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude)
--
-- Proof idea (following Lev Soukhanov's comment on the MO page).  Put N = n - 1.  Raising row i
-- to the power p ^ (N - i) is an injective ring map on L, and turns the row into the ordinary
-- linear equation  sum_j (a i j) ^ p ^ (N - i) * y j = (b i) ^ p ^ (N - i)  in y j = x j ^ p ^ N.
-- Since L is algebraically closed of characteristic p, x |-> x ^ p ^ N is a bijection of L, so
-- unique solvability in x is unique solvability of the linear system in y, i.e. the matrix of
-- the linear system is invertible; its determinant is the image of the stated determinant
-- under the injective map K -> L.

namespace OMA.P370969

open Matrix in
/-- A square linear system over a field has exactly one solution iff the determinant is nonzero. -/
lemma existsUnique_mulVec_iff {L : Type*} [Field L] {n : ℕ} (M : Matrix (Fin n) (Fin n) L)
    (c : Fin n → L) : (∃! y : Fin n → L, M *ᵥ y = c) ↔ M.det ≠ 0 := by
  constructor
  · rintro ⟨y0, hy0, huniq⟩
    have hinj : Function.Injective M.mulVec := by
      intro v w hvw
      have h1 : M *ᵥ (y0 + v - w) = c := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, hy0, hvw]; simp
      have h2 := huniq _ h1
      have h3 : v - w = 0 := by
        have : y0 + (v - w) = y0 := by rw [← add_sub_assoc]; exact h2
        simpa using this
      exact sub_eq_zero.mp h3
    have hu : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hinj
    exact ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero
  · intro hdet
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    refine ⟨M⁻¹ *ᵥ c, ?_, ?_⟩
    · show M *ᵥ (M⁻¹ *ᵥ c) = c
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
    · intro y hy
      show y = M⁻¹ *ᵥ c
      rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]

end OMA.P370969

theorem OMA.solution : type_of% @OMA.S_mo_370969.main := by
  intro p _ K _ _ L _ _ _ n a b
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set N : ℕ := n - 1 with hN
  -- the linear system
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j : Fin n => a i j ^ p ^ (N - (i : ℕ))
  let M' : Matrix (Fin n) (Fin n) L := (algebraMap K L).mapMatrix M
  let c : Fin n → L := fun i => algebraMap K L (b i) ^ p ^ (N - (i : ℕ))
  -- x ↦ x ^ p ^ N is bijective on L
  have hbij : Function.Bijective (fun x : L => x ^ p ^ N) := by
    constructor
    · intro x y hxy
      exact (iterateFrobenius L p N).injective (by simpa [iterateFrobenius_def] using hxy)
    · intro y
      exact IsAlgClosed.exists_pow_nat_eq y (pow_pos hp N)
  have hbij' : Function.Bijective (fun (x : Fin n → L) (j : Fin n) => x j ^ p ^ N) := by
    constructor
    · intro x y hxy
      funext j
      exact hbij.1 (congrFun hxy j)
    · intro y
      choose f hf using hbij.2
      exact ⟨fun j => f (y j), funext fun j => hf (y j)⟩
  have hrow : ∀ (x : Fin n → L) (i : Fin n),
      (∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
        ∑ j, algebraMap K L (a i j) ^ p ^ (N - (i : ℕ)) * (x j ^ p ^ N) = c i := by
    intro x i
    have hi : (i : ℕ) + (N - (i : ℕ)) = N := by have := i.isLt; omega
    have key : iterateFrobenius L p (N - (i : ℕ))
          (∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ)) =
        ∑ j, algebraMap K L (a i j) ^ p ^ (N - (i : ℕ)) * (x j ^ p ^ N) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, hi]
    have hc : iterateFrobenius L p (N - (i : ℕ)) (algebraMap K L (b i)) = c i := by
      rw [iterateFrobenius_def]
    rw [← key, ← hc]
    exact ((iterateFrobenius L p (N - (i : ℕ))).injective.eq_iff).symm
  have hsys : ∀ x : Fin n → L,
      (∀ i : Fin n, ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
        M'.mulVec (fun j => x j ^ p ^ N) = c := by
    intro x
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [hrow x i]
    simp [M', M, Matrix.mulVec, dotProduct]
  have hdet : M'.det ≠ 0 ↔ M.det ≠ 0 := by
    have h : M'.det = algebraMap K L M.det := (RingHom.map_det _ _).symm
    rw [h]
    exact (map_ne_zero_iff _ (algebraMap K L).injective)
  rw [← hdet, ← OMA.P370969.existsUnique_mulVec_iff M' c]
  exact (existsUnique_congr hsys).trans
    (hbij'.existsUnique_iff (p := fun y : Fin n → L => M'.mulVec y = c)).symm
