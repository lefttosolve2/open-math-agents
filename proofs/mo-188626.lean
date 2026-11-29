import OMAStatements.S_mo_188626
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace OMA.S_mo_188626

open Matrix

private theorem actionStep {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (v : V → R) (k : ℕ) :
    A ^ (k + 1) *ᵥ v = A *ᵥ (A ^ k *ᵥ v) := by
  rw [pow_succ', mulVec_mulVec]

private theorem criterion {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A B : Matrix V V R) (v : V → R) :
    (∀ k : ℕ, A ^ k *ᵥ v = B ^ k *ᵥ v) ↔
      (∀ w ∈ walkSpan A v, A *ᵥ w = B *ᵥ w) := by
  constructor
  · intro h
    have hk : walkSpan A v ≤ LinearMap.ker (A.mulVecLin - B.mulVecLin) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change A ^ k *ᵥ v ∈ LinearMap.ker (A.mulVecLin - B.mulVecLin)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      change A *ᵥ (A ^ k *ᵥ v) = B *ᵥ (A ^ k *ᵥ v)
      rw [← actionStep, h (k + 1), actionStep, h k]
    intro w hw
    have hz := LinearMap.mem_ker.mp (hk hw)
    exact sub_eq_zero.mp hz
  · intro h k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [actionStep, actionStep]
      have hm : A ^ k *ᵥ v ∈ walkSpan A v :=
        Submodule.subset_span (Set.mem_range_self k)
      rw [h _ hm, ih]

private def leftSign (i : Fin 10) : ℤ :=
  if i.val < 2 then 1 else if i.val < 4 then -1 else 0

private def rightSign (i : Fin 10) : ℤ :=
  if 4 ≤ i.val ∧ i.val < 6 then 1 else if 6 ≤ i.val ∧ i.val < 8 then -1 else 0

private def crossSign (i j : Fin 10) : ℤ :=
  leftSign i * rightSign j + rightSign i * leftSign j

private def marker (i j : Fin 10) : Prop :=
  (i = 8 ∧ (j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6)) ∨
  (i = 9 ∧ (j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 7))

private instance (i j : Fin 10) : Decidable (marker i j) := by
  unfold marker
  infer_instance

private def sample (s : ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if marker i j ∨ marker j i ∨ crossSign i j = s then 1 else 0

private theorem validPositive : simpleAdjacency (sample 1) := by
  unfold simpleAdjacency
  refine ⟨?_, by decide, ?_⟩
  · have h : ∀ p : Fin 10 × Fin 10, sample 1 p.1 p.2 = sample 1 p.2 p.1 := by decide
    exact fun i j => h (i,j)
  · have h : ∀ p : Fin 10 × Fin 10, sample 1 p.1 p.2 = 0 ∨ sample 1 p.1 p.2 = 1 := by decide
    exact fun i j => h (i,j)

private theorem validNegative : simpleAdjacency (sample (-1)) := by
  unfold simpleAdjacency
  refine ⟨?_, by decide, ?_⟩
  · have h : ∀ p : Fin 10 × Fin 10, sample (-1) p.1 p.2 = sample (-1) p.2 p.1 := by decide
    exact fun i j => h (i,j)
  · have h : ∀ p : Fin 10 × Fin 10, sample (-1) p.1 p.2 = 0 ∨ sample (-1) p.1 p.2 = 1 := by decide
    exact fun i j => h (i,j)

private theorem before_diff :
    sample 1 - sample (-1) = vecMulVec leftSign rightSign + vecMulVec rightSign leftSign := by
  ext i j
  have h : ∀ p : Fin 10 × Fin 10, (sample 1 - sample (-1)) p.1 p.2 =
      (vecMulVec leftSign rightSign + vecMulVec rightSign leftSign) p.1 p.2 := by decide
  exact h (i,j)

private theorem left_action : leftSign ᵥ* sample 1 = (2 : ℤ) • rightSign := by
  funext i
  have h : ∀ i, (leftSign ᵥ* sample 1) i = ((2 : ℤ) • rightSign) i := by decide
  exact h i

private theorem right_action : rightSign ᵥ* sample 1 = (2 : ℤ) • leftSign := by
  funext i
  have h : ∀ i, (rightSign ᵥ* sample 1) i = ((2 : ℤ) • leftSign) i := by decide
  exact h i

private theorem powers_zero (k : ℕ) :
    leftSign ⬝ᵥ (sample 1 ^ k *ᵥ fun _ => 1) = 0 ∧
    rightSign ⬝ᵥ (sample 1 ^ k *ᵥ fun _ => 1) = 0 := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mulVec]
    decide
  | succ k ih =>
    constructor
    · rw [actionStep, dotProduct_mulVec, left_action, smul_dotProduct, ih.2, smul_zero]
    · rw [actionStep, dotProduct_mulVec, right_action, smul_dotProduct, ih.1, smul_zero]

private theorem sample_equal (k : ℕ) :
    sample 1 ^ k *ᵥ (fun _ => 1) = sample (-1) ^ k *ᵥ (fun _ => 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [actionStep, actionStep, ← ih]
    apply sub_eq_zero.mp
    rw [← sub_mulVec, before_diff, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
    simp [powers_zero k]

private theorem has_edge : ∃ i j, sample 1 i j = 1 ∧
    degree (sample 1) i = 4 ∧ degree (sample 1) j = 2 :=
  ⟨0, 5, by decide, by decide, by decide⟩

set_option maxRecDepth 4000 in
private theorem lacks_edge : ∀ i j, sample (-1) i j = 1 →
    ¬ (degree (sample (-1)) i = 4 ∧ degree (sample (-1)) j = 2) := by
  have h : ∀ p : Fin 10 × Fin 10, sample (-1) p.1 p.2 = 1 →
      ¬ (degree (sample (-1)) p.1 = 4 ∧ degree (sample (-1)) p.2 = 2) := by decide
  exact fun i j => h (i,j)

end OMA.S_mo_188626

open OMA.S_mo_188626 in
theorem OMA.solution : type_of% @OMA.S_mo_188626.main :=
  ⟨fun _ _ _ _ _ A B v => criterion A B v,
    sample 1, sample (-1), validPositive, validNegative, sample_equal, has_edge, lacks_edge⟩
