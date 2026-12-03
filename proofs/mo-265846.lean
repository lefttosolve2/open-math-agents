import OMAStatements.S_mo_265846
import Mathlib

/-! A symplectic copy of the D4 lattice, scaled to covolume one: `A = c • R • B` where `B` is a
basis of D4 that is symplectic for the form `x ↦ (1/2) xᵀ K y`, and `R` is a rotation carrying
`K / √2` to the standard form. Its 24 minimal vectors realise both pairing patterns. -/

namespace OMA.P_mo_265846

open OMA.S_mo_265846

noncomputable def s : ℝ := Real.sqrt 2
noncomputable def c : ℝ := Real.sqrt (s / 2)

theorem hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
theorem hc : c ^ 2 = s / 2 := Real.sq_sqrt (by have := hs0; positivity)
theorem hc0 : 0 < c := Real.sqrt_pos.2 (by have := hs0; positivity)

noncomputable def fA (x : Vector4) : Vector4 :=
  ![c * (-x 0), c * (s / 2 * (-x 1 + x 3)),
    c * (s / 2 * (-2 * x 0 - x 1 - 2 * x 2 + x 3)), c * (-x 0 - x 1 - x 3)]

noncomputable def LA : Vector4 →ₗ[ℝ] Vector4 where
  toFun := fA
  map_add' x y := by
    ext i; fin_cases i <;> simp [fA] <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp [fA] <;> ring

theorem sympl (x y : Vector4) : pairing (fA x) (fA y) = pairing x y := by
  simp only [pairing, fA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (s * (x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1)) * hc +
    ((x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1) / 2) * hs

theorem len (x : Vector4) : squaredLength (fA x) =
    s / 2 * ((-x 0) ^ 2 + (-x 0 - x 1 - x 2 + x 3) ^ 2 + (-x 0 - x 2) ^ 2 +
      (-x 0 - x 1 - x 3) ^ 2) := by
  simp only [squaredLength, fA, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((-x 0) ^ 2 + (-x 0 - x 1 - x 2 + x 3) ^ 2 + (-x 0 - x 2) ^ 2 +
      (-x 0 - x 1 - x 3) ^ 2) * hc +
    (c ^ 2 / 2 * ((-x 0 - x 1 - x 2 + x 3) ^ 2 + (-x 0 - x 2) ^ 2)) * hs

theorem inj : Function.Injective LA := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hp : ∀ y, pairing x y = 0 := by
    intro y
    rw [← sympl]
    have : fA x = 0 := hx
    rw [this]
    simp [pairing]
  have h0 := hp ![0, 0, 1, 0]
  have h1 := hp ![0, 0, 0, 1]
  have h2 := hp ![1, 0, 0, 0]
  have h3 := hp ![0, 1, 0, 0]
  simp [pairing] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

noncomputable def A : Vector4 ≃ₗ[ℝ] Vector4 := LinearEquiv.ofInjectiveEndo LA inj

theorem A_apply (x : Vector4) : A x = fA x := rfl

theorem isSymp : IsSymplectic A := fun x y => by
  rw [A_apply, A_apply, sympl]

theorem int_bound (z : Fin 4 → ℤ)
    (hz : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 ∨ z 3 ≠ 0) :
    2 ≤ (-z 0) ^ 2 + (-z 0 - z 1 - z 2 + z 3) ^ 2 + (-z 0 - z 2) ^ 2 +
      (-z 0 - z 1 - z 3) ^ 2 := by
  have key : ∀ y : ℤ, ∃ k, y ^ 2 = 2 * k + y ∧ y ≤ y ^ 2 ∧ -y ≤ y ^ 2 := by
    intro y
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self y
    refine ⟨k, by linear_combination hk, by nlinarith, by nlinarith⟩
  obtain ⟨k0, e0, a0, b0⟩ := key (-z 0)
  obtain ⟨k1, e1, a1, b1⟩ := key (-z 0 - z 1 - z 2 + z 3)
  obtain ⟨k2, e2, a2, b2⟩ := key (-z 0 - z 2)
  obtain ⟨k3, e3, a3, b3⟩ := key (-z 0 - z 1 - z 3)
  generalize (-z 0) ^ 2 = t0 at *
  generalize (-z 0 - z 1 - z 2 + z 3) ^ 2 = t1 at *
  generalize (-z 0 - z 2) ^ 2 = t2 at *
  generalize (-z 0 - z 1 - z 3) ^ 2 = t3 at *
  omega

theorem minimal (zv : Fin 4 → ℤ)
    (hv : (-zv 0) ^ 2 + (-zv 0 - zv 1 - zv 2 + zv 3) ^ 2 + (-zv 0 - zv 2) ^ 2 +
      (-zv 0 - zv 1 - zv 3) ^ 2 = 2) (hv0 : zv 0 ≠ 0) :
    IsMinimal A (A fun i => (zv i : ℝ)) := by
  have hlenv : squaredLength (A fun i => (zv i : ℝ)) = s / 2 * 2 := by
    rw [A_apply, len]
    congr 1
    exact_mod_cast hv
  refine ⟨⟨zv, rfl⟩, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    rw [A_apply] at this
    simp only [fA, Matrix.cons_val_zero, Pi.zero_apply] at this
    have hc' := hc0
    have : (zv 0 : ℝ) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    exact hv0 (by exact_mod_cast this)
  · rintro w ⟨z, rfl⟩ hw
    simp only at hw ⊢
    have hz : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 ∨ z 3 ≠ 0 := by
      by_contra h
      push Not at h
      apply hw
      have : (fun i => (z i : ℝ)) = 0 := by
        ext i
        fin_cases i <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
      rw [this, map_zero]
    have hb := int_bound z hz
    rw [hlenv, A_apply, len]
    apply mul_le_mul_of_nonneg_left _ (by have := hs0; positivity)
    have : ((2 : ℤ) : ℝ) ≤ (((-z 0) ^ 2 + (-z 0 - z 1 - z 2 + z 3) ^ 2 + (-z 0 - z 2) ^ 2 +
      (-z 0 - z 1 - z 3) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    linarith

theorem pairA (a b : Fin 4 → ℤ) :
    pairing (A fun i => (a i : ℝ)) (A fun i => (b i : ℝ)) =
      ((a 0 * b 2 + a 1 * b 3 - a 2 * b 0 - a 3 * b 1 : ℤ) : ℝ) := by
  rw [isSymp]
  simp [pairing]

theorem indep (a b c' : Fin 4 → ℤ)
    (h : ∀ g : Fin 3 → ℝ, (∀ j : Fin 4, g 0 * a j + g 1 * b j + g 2 * c' j = 0) → g = 0) :
    LinearIndependent ℝ ![A fun i => (a i : ℝ), A fun i => (b i : ℝ), A fun i => (c' i : ℝ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hlin : A (fun j => g 0 * a j + g 1 * b j + g 2 * c' j) = 0 := by
    rw [← hg]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← map_smul, ← map_add]
    congr 1
  have h0 : (fun j => g 0 * a j + g 1 * b j + g 2 * c' j) = 0 := by
    rw [← map_zero A] at hlin
    exact A.injective hlin
  have := h g fun j => congrFun h0 j
  intro i
  simp [this]

end OMA.P_mo_265846

open OMA.S_mo_265846 OMA.P_mo_265846 in
theorem OMA.solution : type_of% @OMA.S_mo_265846.main := by
  refine ⟨⟨A, isSymp, ![A fun i => ((![-1, 0, 1, 1] : Fin 4 → ℤ) i : ℝ),
      A fun i => ((![1, -1, -1, 0] : Fin 4 → ℤ) i : ℝ),
      A fun i => ((![1, 0, -2, -1] : Fin 4 → ℤ) i : ℝ)], ?_, ?_, ?_, ?_, ?_⟩,
    ⟨A, isSymp, ![A fun i => ((![-1, 0, 1, 1] : Fin 4 → ℤ) i : ℝ),
      A fun i => ((![1, -1, -1, 0] : Fin 4 → ℤ) i : ℝ),
      A fun i => ((![1, -1, -1, -1] : Fin 4 → ℤ) i : ℝ)], ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply indep
    intro g hg
    have h0 := hg 0
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    simp at h0 h1 h2 h3
    ext i
    fin_cases i <;> simp <;> linarith
  · intro i
    fin_cases i
    · exact minimal _ (by decide) (by decide)
    · exact minimal _ (by decide) (by decide)
    · exact minimal _ (by decide) (by decide)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [pairA]; simp <;> norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [pairA]; simp <;> norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [pairA]; simp <;> norm_num
  · apply indep
    intro g hg
    have h0 := hg 0
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    simp at h0 h1 h2 h3
    ext i
    fin_cases i <;> simp <;> linarith
  · intro i
    fin_cases i
    · exact minimal _ (by decide) (by decide)
    · exact minimal _ (by decide) (by decide)
    · exact minimal _ (by decide) (by decide)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [pairA]; simp <;> norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [pairA]; simp <;> norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [pairA]; simp <;> norm_num
