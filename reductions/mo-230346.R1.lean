import OMAStatements.S_mo_230346

namespace OMA.R_mo_230346_R1

open OMA.S_mo_230346 Filter Matrix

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

private theorem nonzero_of_zero_iff {U V : Type} [Zero U] [Zero V]
    {P : U → Prop} {Q : V → Prop}
    (h : (∀ x, P x → x = 0) ↔ ∀ y, Q y → y = 0)
    (w : ∃ y, Q y ∧ y ≠ 0) : ∃ x, P x ∧ x ≠ 0 := by
  classical
  by_contra hn
  have zero (x : U) (hx : P x) : x = 0 := by
    by_contra hx0
    exact hn ⟨x, hx, hx0⟩
  obtain ⟨y, hy, hy0⟩ := w
  exact hy0 (h.mp zero y hy)

def H1 : Prop :=
  ∀ (K : Type) [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K),
    ((∀ v, rowSol θ A v → v = 0) ↔ ∀ y, RowRec θ A y → y = 0) ∧
    ((∀ v, colSol θ A v → v = 0) ↔ ∀ x, ColRec θ A x → x = 0)

def H2 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] [IsAlgClosed K]
    [CharP K 2] [IsUltrametricDist K] [Algebra Base K], completionData K →
    let θ : K := algebraMap Base K (HahnSeries.single (-1 : ℤ) 1)
    let A : Matrix (Fin 2) (Fin 2) K := !![θ, θ^6; (θ^2)⁻¹, 0]
    (∀ y, RowRec θ A y → y = 0) ∧ (∃ x, ColRec θ A x ∧ x ≠ 0) ∧
    (∃ y, RowRec θ A.transpose y ∧ y ≠ 0) ∧ (∀ x, ColRec θ A.transpose x → x = 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_230346.main := by
  intro relate rec K _ _ _ _ _ _ h
  let θ : K := algebraMap Base K (HahnSeries.single (-1 : ℤ) 1)
  let A : Matrix (Fin 2) (Fin 2) K := !![θ, θ^6; (θ^2)⁻¹, 0]
  obtain ⟨rowZero, colNonzero, rowNonzero, colZero⟩ := rec K h
  exact ⟨(relate K θ A).1.mpr rowZero, nonzero_of_zero_iff (relate K θ A).2 colNonzero,
    nonzero_of_zero_iff (relate K θ A.transpose).1 rowNonzero,
    (relate K θ A.transpose).2.mpr colZero⟩

end OMA.R_mo_230346_R1
