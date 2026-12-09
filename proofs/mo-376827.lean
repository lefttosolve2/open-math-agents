import OMAStatements.S_mo_376827

-- Crux: ∀ x : Sl3, x ∈ demazureModule → ∀ j : Fin 3,
--   (x : Matrix (Fin 3) (Fin 3) ℂ) 2 j = 0.

open OMA.S_mo_376827

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

private def bottomRowZero : Submodule ℂ Sl3 where
  carrier := {x | ∀ j, (x : Mat) 2 j = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy j
    change (x : Mat) 2 j + (y : Mat) 2 j = 0
    rw [hx j, hy j, add_zero]
  smul_mem' := by
    intro c x hx j
    change c * (x : Mat) 2 j = 0
    rw [hx j, mul_zero]

private theorem ad_matrix (a x : Sl3) :
    (ad a x : Mat) = (a : Mat) * (x : Mat) - (x : Mat) * (a : Mat) := by
  rfl

private theorem single_mem_bottomRowZero (i j : Fin 3) (hne : i ≠ j) (hi : i ≠ 2) :
    LieAlgebra.SpecialLinear.single i j hne 1 ∈ bottomRowZero := by
  intro k
  change Matrix.single i j (1 : ℂ) 2 k = 0
  rw [Matrix.single_apply, if_neg (fun h => hi h.1)]

private theorem ad_mem_bottomRowZero {a x : Sl3} (ha : a ∈ bottomRowZero)
    (hx : x ∈ bottomRowZero) : ad a x ∈ bottomRowZero := by
  intro j
  have ha' : ∀ k, (a : Mat) 2 k = 0 := ha
  have hx' : ∀ k, (x : Mat) 2 k = 0 := hx
  simp [ad_matrix, Matrix.mul_apply, ha', hx']

private theorem demazure_bottomRow (x : Sl3) (hx : x ∈ demazureModule) :
    ∀ j : Fin 3, (x : Mat) 2 j = 0 := by
  have hle : demazureModule ≤ bottomRowZero := sInf_le
    ⟨single_mem_bottomRowZero 1 0 (by decide) (by decide),
      fun _ hx => ad_mem_bottomRowZero
        (single_mem_bottomRowZero 0 1 (by decide) (by decide)) hx,
      fun _ hx => ad_mem_bottomRowZero
        (single_mem_bottomRowZero 1 2 (by decide) (by decide)) hx⟩
  exact hle hx

private def h1Weights : Fin 3 → ℂ := ![1, -1, 0]

private theorem h1_matrix : (h1 : Mat) = Matrix.diagonal h1Weights := by
  rw [h1, LieAlgebra.SpecialLinear.val_singleSubSingle]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [h1Weights, Matrix.sub_apply, Matrix.single_apply, Matrix.diagonal_apply]

private theorem h1Weights_injective : Function.Injective h1Weights := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [h1Weights] at h

private theorem offDiagonal_zero (x : Sl3) (hh1 : ad h1 x = 0)
    (i j : Fin 3) (hij : i ≠ j) : (x : Mat) i j = 0 := by
  have h := congrArg (fun y : Sl3 => (y : Mat) i j) hh1
  change (ad h1 x : Mat) i j = 0 at h
  rw [ad_matrix, h1_matrix, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_comm ((x : Mat) i j), ← sub_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (sub_ne_zero.mpr (fun heq => hij (h1Weights_injective heq)))

private theorem demazure_zero (x : Sl3) (hx : x ∈ demazureModule)
    (hh1 : ad h1 x = 0) (he2 : ad e2 x = 0) : x = 0 := by
  have h22 := demazure_bottomRow x hx 2
  have he2Entry := congrArg (fun y : Sl3 => (y : Mat) 1 2) he2
  change (ad e2 x : Mat) 1 2 = 0 at he2Entry
  have he2Matrix : (e2 : Mat) = Matrix.single 1 2 1 := rfl
  have h11 : (x : Mat) 1 1 = 0 := by
    rw [ad_matrix, he2Matrix, Matrix.sub_apply, Matrix.single_mul_apply_same,
      Matrix.mul_single_apply_same, h22, mul_zero, mul_one, zero_sub] at he2Entry
    exact neg_eq_zero.mp he2Entry
  have h00 : (x : Mat) 0 0 = 0 := by
    have htrace : Matrix.trace (x : Mat) = 0 := x.property
    simpa [Matrix.trace, Fin.sum_univ_three, h11, h22] using htrace
  apply Subtype.ext
  change (x : Mat) = 0
  ext i j
  change (x : Mat) i j = 0
  by_cases hij : i = j
  · subst j
    fin_cases i
    · exact h00
    · exact h11
    · exact h22
  · exact offDiagonal_zero x hh1 i j hij

private theorem moduleMultiplicity_zero : moduleMultiplicity = 0 := by
  unfold moduleMultiplicity
  have hbot : demazureModule ⊓ ((ad h1).ker ⊓ (ad h2).ker) ⊓
      ((ad e1 ∘ₗ ad e1).ker ⊓ (ad e2).ker) = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    rcases hx with ⟨⟨hd, hh1, _⟩, _, he2⟩
    exact demazure_zero x hd (LinearMap.mem_ker.mp hh1) (LinearMap.mem_ker.mp he2)
  rw [hbot, finrank_bot]

theorem OMA.solution : type_of% @OMA.S_mo_376827.main := by
  exact ⟨moduleMultiplicity_zero, by decide⟩
