import OMAReductions.R_mo_230346_R1

namespace CoordinateRecurrence230346

open OMA.S_mo_230346 OMA.R_mo_230346_R1 Filter Matrix

private abbrev Vec (K : Type) := Fin 2 → K

private def previous {K : Type} [Zero K] (x : ℕ → Vec K) : ℕ → Vec K
  | 0 => 0
  | n+1 => x n

private def smallVec {K : Type} [NormedField K] (x : ℕ → Vec K) : Prop :=
  ∀ i, Tendsto (fun n => x n i) atTop (nhds 0)

private def rowLeft {K : Type} [Field K] (θ : K) (y : ℕ → Vec K) (n : ℕ) (i : Fin 2) : K :=
  -θ * (y n i)^2 + (previous y n i)^2

/-- The row equations after eliminating the left two coordinates. -/
private def RowRec {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (y : ℕ → Vec K) : Prop :=
  smallVec y ∧ ∀ n i, (rowLeft θ y n i)^2 - ∑ j : Fin 2, (y n j)^2 * A j i = y n i

/-- The column equations after eliminating the right two coordinates. -/
private def ColRec {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (x : ℕ → Vec K) : Prop :=
  smallVec x ∧ ∀ n i, -θ * x n i - (∑ j : Fin 2, A i j * (x n j)^2) +
    previous x n i = (x n i)^4

variable {K : Type} [NormedField K]

private def left (v : ℕ → Ix → K) : ℕ → Vec K := fun n i => v n (.inl i)
private def right (v : ℕ → Ix → K) : ℕ → Vec K := fun n i => v n (.inr i)
private def merge (x y : ℕ → Vec K) : ℕ → Ix → K := fun n => Sum.elim (x n) (y n)
private def squared (x : ℕ → Vec K) : ℕ → Vec K := fun n i => (x n i)^2

private theorem previous_left (v : ℕ → Ix → K) (n : ℕ) (i : Fin 2) :
    prev v n (.inl i) = previous (left v) n i := by
  cases n <;> rfl

private theorem previous_right (v : ℕ → Ix → K) (n : ℕ) (i : Fin 2) :
    prev v n (.inr i) = previous (right v) n i := by
  cases n <;> rfl

private theorem row_at_left (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (v : ℕ → Ix → K) (n : ℕ) (i : Fin 2) :
    ((fr (v n) ᵥ* Qzero θ A) + (fr (prev v n) ᵥ* Qone)) (.inl i) =
      rowLeft θ (right v) n i := by
  fin_cases i <;>
    simp [Qzero, Qone, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      fr, rowLeft, right, previous_right, Matrix.one_apply] <;> ring

private theorem row_at_right (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (v : ℕ → Ix → K) (n : ℕ) (i : Fin 2) :
    ((fr (v n) ᵥ* Qzero θ A) + (fr (prev v n) ᵥ* Qone)) (.inr i) =
      (left v n i)^2 - ∑ j : Fin 2, (right v n j)^2 * A j i := by
  fin_cases i <;>
    simp [Qzero, Qone, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      fr, left, right, Matrix.one_apply] <;> ring

private theorem col_at_left (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (v : ℕ → Ix → K) (n : ℕ) (i : Fin 2) :
    ((Qzero θ A *ᵥ v n) + (Qone *ᵥ prev v n)) (.inl i) = right v n i := by
  fin_cases i <;>
    simp [Qzero, Qone, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      right, Matrix.one_apply]

private theorem col_at_right (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (v : ℕ → Ix → K) (n : ℕ) (i : Fin 2) :
    ((Qzero θ A *ᵥ v n) + (Qone *ᵥ prev v n)) (.inr i) =
      -θ * left v n i - (∑ j : Fin 2, A i j * right v n j) + previous (left v) n i := by
  fin_cases i <;>
    simp [Qzero, Qone, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      left, right, previous_left, Matrix.one_apply] <;> ring

private theorem small_previous {x : ℕ → Vec K} (h : smallVec x) :
    smallVec (previous x) := by
  intro i
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [previous] using h i

private theorem row_sound {θ : K} {A : Matrix (Fin 2) (Fin 2) K}
    {v : ℕ → Ix → K} (h : rowSol θ A v) :
    RowRec θ A (right v) ∧ v = merge (rowLeft θ (right v)) (right v) := by
  have hl (n : ℕ) (i : Fin 2) : rowLeft θ (right v) n i = left v n i :=
    (row_at_left θ A v n i).symm.trans (congrFun (h.2 n) (.inl i))
  constructor
  · refine ⟨fun i => h.1 (.inr i), fun n i => ?_⟩
    rw [hl]
    exact (row_at_right θ A v n i).symm.trans (congrFun (h.2 n) (.inr i))
  · funext n i
    rcases i with i | i
    · exact (hl n i).symm
    · rfl

private theorem row_complete {θ : K} {A : Matrix (Fin 2) (Fin 2) K}
    {y : ℕ → Vec K} (h : RowRec θ A y) :
    rowSol θ A (merge (rowLeft θ y) y) := by
  constructor
  · intro j
    rcases j with i | i
    · have hc : Tendsto (fun _ : ℕ => -θ) atTop (nhds (-θ)) := tendsto_const_nhds
      have hleft := (hc.mul ((h.1 i).pow 2)).add
        (((small_previous h.1) i).pow 2)
      simpa [rowLeft, merge] using hleft
    · exact h.1 i
  · intro n
    funext j
    rcases j with i | i
    · rw [row_at_left]
      rfl
    · rw [row_at_right]
      exact h.2 n i

private theorem col_sound {θ : K} {A : Matrix (Fin 2) (Fin 2) K}
    {v : ℕ → Ix → K} (h : colSol θ A v) :
    ColRec θ A (left v) ∧ v = merge (left v) (squared (left v)) := by
  have hr (n : ℕ) (i : Fin 2) : right v n i = squared (left v) n i :=
    (col_at_left θ A v n i).symm.trans (congrFun (h.2 n) (.inl i))
  constructor
  · refine ⟨fun i => h.1 (.inl i), fun n i => ?_⟩
    have hright := (col_at_right θ A v n i).symm.trans (congrFun (h.2 n) (.inr i))
    change -θ * left v n i - (∑ j : Fin 2, A i j * right v n j) +
      previous (left v) n i = (right v n i)^2 at hright
    simp only [hr, squared, ← pow_mul] at hright
    exact hright
  · funext n i
    rcases i with i | i
    · rfl
    · exact hr n i

private theorem col_complete {θ : K} {A : Matrix (Fin 2) (Fin 2) K}
    {x : ℕ → Vec K} (h : ColRec θ A x) :
    colSol θ A (merge x (squared x)) := by
  constructor
  · intro j
    rcases j with i | i
    · exact h.1 i
    · simpa [merge, squared] using (h.1 i).pow 2
  · intro n
    funext j
    rcases j with i | i
    · rw [col_at_left]
      rfl
    · rw [col_at_right]
      rw [show left (merge x (squared x)) = x from rfl]
      simpa [left, right, merge, squared, fr, ← pow_mul] using h.2 n i

theorem result : OMA.R_mo_230346_R1.H1 := by
  intro K _ θ A
  constructor
  · constructor
    · intro hz y hy
      have h := hz _ (row_complete hy)
      exact congrArg right h
    · intro hz v hv
      obtain ⟨hy, eq⟩ := row_sound hv
      rw [eq, hz _ hy]
      funext n j
      rcases j with i | i
      · cases n <;> simp [merge, rowLeft, previous]
      · rfl
  · constructor
    · intro hz x hx
      have h := hz _ (col_complete hx)
      exact congrArg left h
    · intro hz v hv
      obtain ⟨hx, eq⟩ := col_sound hv
      rw [eq, hz _ hx]
      funext n j
      rcases j with i | i
      · rfl
      · simp [merge, squared]

end CoordinateRecurrence230346

theorem OMA.solution : OMA.R_mo_230346_R1.H1 := CoordinateRecurrence230346.result
