import OMAStatements.S_mo_119765

open OMA.S_mo_119765
open scoped BigOperators

private theorem stacked_left {n : ℕ}
    (A : Matrix (N n) (N n × T) ℂ) (B : Matrix (N n) (T × N n) ℂ)
    (v : (N n × T) × N n → ℂ) (i j : N n) :
    (stacked A B).mulVec v (.inl (i,j)) = A.mulVec (fun p => v (p,j)) i := by
  classical
  simp [stacked, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul]

private theorem stacked_right {n : ℕ}
    (A : Matrix (N n) (N n × T) ℂ) (B : Matrix (N n) (T × N n) ℂ)
    (v : (N n × T) × N n → ℂ) (i j : N n) :
    (stacked A B).mulVec v (.inr (i,j)) =
      B.mulVec (fun p => v ((i,p.1),p.2)) j := by
  classical
  simp [stacked, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

private theorem pure_left {n : ℕ} (A : Matrix (N n) (N n × T) ℂ)
    (a : N n → ℂ) (b : T → ℂ) (c : N n → ℂ) (i j : N n) :
    A.mulVec (fun p => pureVec a b c (p,j)) i =
      (leftPencil A b).mulVec a i * c j := by
  simp only [Matrix.mulVec, dotProduct, leftPencil, Matrix.of_apply, pureVec,
    Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem pure_right {n : ℕ} (B : Matrix (N n) (T × N n) ℂ)
    (a : N n → ℂ) (b : T → ℂ) (c : N n → ℂ) (i j : N n) :
    B.mulVec (fun p => pureVec a b c ((i,p.1),p.2)) j =
      a i * (rightPencil B b).mulVec c j := by
  simp only [Matrix.mulVec, dotProduct, rightPencil, Matrix.of_apply, pureVec,
    Fintype.sum_prod_type_right, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_119765.main := by
  intro n A B
  have hstack (v) : (stacked A B).mulVec v = 0 ↔
      (∀ j, A.mulVec (fun p => v (p,j)) = 0) ∧
      (∀ i, B.mulVec (fun p => v ((i,p.1),p.2)) = 0) := by
    simp only [funext_iff, Pi.zero_apply]
    constructor
    · intro h
      exact ⟨fun j i => (stacked_left A B v i j).symm.trans (h (.inl (i,j))),
        fun i j => (stacked_right A B v i j).symm.trans (h (.inr (i,j)))⟩
    · rintro ⟨hA, hB⟩ (⟨i,j⟩ | ⟨i,j⟩)
      · exact (stacked_left A B v i j).trans (hA j i)
      · exact (stacked_right A B v i j).trans (hB i j)
  refine ⟨hstack, fun b _ => ?_⟩
  constructor
  · rintro ⟨a, c, ha, hc, h⟩
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hz
      exact ha (funext hz)
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra! hz
      exact hc (funext hz)
    have ⟨hA, hB⟩ := (hstack _).mp h
    refine ⟨Matrix.exists_mulVec_eq_zero_iff.mp ⟨a, ha, ?_⟩,
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, ?_⟩⟩
    · funext k
      have he := congrFun (hA j) k
      rw [pure_left] at he
      exact (mul_eq_zero.mp he).resolve_right hj
    · funext k
      have he := congrFun (hB i) k
      rw [pure_right] at he
      exact (mul_eq_zero.mp he).resolve_left hi
  · rintro ⟨hA, hB⟩
    obtain ⟨a, ha, hea⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
    obtain ⟨c, hc, hec⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB
    refine ⟨a, c, ha, hc, (hstack _).mpr ⟨?_, ?_⟩⟩
    · intro j
      funext i
      simp [pure_left, hea]
    · intro i
      funext j
      simp [pure_right, hec]
