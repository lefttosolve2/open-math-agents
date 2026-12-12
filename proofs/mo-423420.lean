import OMAStatements.S_mo_423420
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_423420

theorem x200w6_mem (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    M ∈ Heis3Z ↔ (M.1 0 0 = 1 ∧ M.1 1 1 = 1 ∧ M.1 2 2 = 1 ∧
                  M.1 1 0 = 0 ∧ M.1 2 0 = 0 ∧ M.1 2 1 = 0) := Iff.rfl

/-- The matrix with a single off-diagonal entry `k` at position `(0,2)`. -/
def x200w6_zm (k : ℤ) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, 0, k; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

/-- A generator-like element with entries `a` at `(0,1)` and `b` at `(1,2)`. -/
def x200w6_gm (a b : ℤ) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, a, 0; 0, 1, b; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem x200w6_gm_mem (a b : ℤ) : x200w6_gm a b ∈ Heis3Z := by
  rw [x200w6_mem]
  simp [x200w6_gm]

theorem x200w6_zm_mem (k : ℤ) : x200w6_zm k ∈ Heis3Z := by
  rw [x200w6_mem]
  simp [x200w6_zm]

theorem x200w6_zm_center (k : ℤ) :
    (⟨x200w6_zm k, x200w6_zm_mem k⟩ : Heis3Z) ∈ Subgroup.center Heis3Z := by
  rw [Subgroup.mem_center_iff]
  rintro ⟨g, hg⟩
  rw [x200w6_mem] at hg
  obtain ⟨h00, h11, h22, h10, h20, h21⟩ := hg
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [x200w6_zm, Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22, h10, h20, h21,
      add_comm]

theorem x200w6_center_entries (z : Heis3Z) (hz : z ∈ Subgroup.center Heis3Z) :
    z.1.1 0 1 = 0 ∧ z.1.1 1 2 = 0 := by
  rw [Subgroup.mem_center_iff] at hz
  obtain ⟨h00, h11, h22, h10, h20, h21⟩ := (x200w6_mem z.1).mp z.2
  have hx := congrArg (fun g : Heis3Z => g.1.1 0 2) (hz ⟨x200w6_gm 1 0, x200w6_gm_mem 1 0⟩)
  have hy := congrArg (fun g : Heis3Z => g.1.1 0 2) (hz ⟨x200w6_gm 0 1, x200w6_gm_mem 0 1⟩)
  simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hx hy
  simp [x200w6_gm, Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22, h10, h20, h21] at hx hy
  constructor <;> linarith

/-- The isomorphism. -/
noncomputable def x200w6_equiv : Subgroup.center Heis3Z ≃* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (z.1.1.1 0 2)
  invFun k := ⟨⟨x200w6_zm (Multiplicative.toAdd k), x200w6_zm_mem _⟩, x200w6_zm_center _⟩
  left_inv z := by
    obtain ⟨h00, h11, h22, h10, h20, h21⟩ := (x200w6_mem z.1.1).mp z.1.2
    obtain ⟨h01, h12⟩ := x200w6_center_entries z.1 z.2
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x200w6_zm, h00, h11, h22, h10, h20, h21, h01, h12]
  right_inv k := by
    simp [x200w6_zm]
  map_mul' a b := by
    obtain ⟨h00, h11, h22, h10, h20, h21⟩ := (x200w6_mem a.1.1).mp a.1.2
    obtain ⟨h01, h12⟩ := x200w6_center_entries a.1 a.2
    obtain ⟨g00, g11, g22, g10, g20, g21⟩ := (x200w6_mem b.1.1).mp b.1.2
    obtain ⟨g01, g12⟩ := x200w6_center_entries b.1 b.2
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    rw [← ofAdd_add]
    congr 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22, h10, h20, h21, h01, h12,
      g00, g11, g22, g10, g20, g21, g01, g12]
    ring

theorem x200w6_sol : type_of% @main := ⟨x200w6_equiv⟩

end OMA.S_mo_423420

theorem OMA.solution : type_of% @OMA.S_mo_423420.main := OMA.S_mo_423420.x200w6_sol
