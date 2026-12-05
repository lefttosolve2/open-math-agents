import OMAStatements.S_arxiv_2403_10350

open OMA

open S_arxiv_2403_10350

private def rightCone : Set (Fin 3 → ℝ) :=
  {x | 0 < x 1 ∧ x 1 < x 0 ∧ -x 0 < x 2 ∧ x 2 < x 0}

private def leftCone : Set (Fin 3 → ℝ) :=
  {x | 0 < x 1 ∧ x 1 < -x 0 ∧ x 0 < x 2 ∧ x 2 < -x 0}

private theorem rightCone_isCone : IsCone rightCone := by
  constructor
  · simp [rightCone]
  · intro x hx r hr
    rcases hx with ⟨h₁, h₂, h₃, h₄⟩
    change 0 < r * x 1 ∧ r * x 1 < r * x 0 ∧
      -(r * x 0) < r * x 2 ∧ r * x 2 < r * x 0
    exact ⟨mul_pos hr h₁, mul_lt_mul_of_pos_left h₂ hr,
      by simpa only [mul_neg] using mul_lt_mul_of_pos_left h₃ hr,
      mul_lt_mul_of_pos_left h₄ hr⟩

private theorem leftCone_isCone : IsCone leftCone := by
  constructor
  · simp [leftCone]
  · intro x hx r hr
    rcases hx with ⟨h₁, h₂, h₃, h₄⟩
    change 0 < r * x 1 ∧ r * x 1 < -(r * x 0) ∧
      r * x 0 < r * x 2 ∧ r * x 2 < -(r * x 0)
    exact ⟨mul_pos hr h₁,
      by simpa only [mul_neg] using mul_lt_mul_of_pos_left h₂ hr,
      mul_lt_mul_of_pos_left h₃ hr,
      by simpa only [mul_neg] using mul_lt_mul_of_pos_left h₄ hr⟩

private theorem cones_disjoint : ∀ x ∈ rightCone, -x ∉ leftCone := by
  intro x hx hneg
  have hp : 0 < x 1 := hx.1
  have hn : 0 < -x 1 := hneg.1
  linarith

private def translation (i : Fin 3) : ℤ := if i = 1 then 2 else 0

private def slicePoint (m : ℕ) (i : Fin 3) : ℤ :=
  if i = 0 then -((m : ℤ) + 2) else if i = 1 then 1 else 0

private theorem slicePoint_injective : Function.Injective slicePoint := by
  intro m n h
  have h₀ := congrFun h 0
  change -((m : ℤ) + 2) = -((n : ℤ) + 2) at h₀
  omega

private theorem slicePoint_mem (m : ℕ) :
    latticeVector (translation - slicePoint m) ∈ rightCone ∧
    latticeVector (slicePoint m) ∈ leftCone := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [rightCone, leftCone, latticeVector, slicePoint, translation, Pi.sub_apply, h20, h21]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) := by
  intro h
  obtain ⟨C, _, hC⟩ :=
    h 3 (by decide) rightCone leftCone rightCone_isCone leftCone_isCone cones_disjoint
  obtain ⟨s, hs, _⟩ := hC translation
  let inclusion : ℕ → s := fun n => ⟨slicePoint n, (hs _).mpr (slicePoint_mem n)⟩
  have hi : Function.Injective inclusion := by
    intro m n heq
    exact slicePoint_injective (congrArg Subtype.val heq)
  let _ : Finite ℕ := Finite.of_injective inclusion hi
  exact not_finite ℕ
