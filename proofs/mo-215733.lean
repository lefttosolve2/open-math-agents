import OMAStatements.S_mo_215733

namespace D8Lattice
open Matrix
open scoped Classical
lemma bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (x : Fin n → ℝ) (hx : ∀ j,|x j| ≤ 1) (k : Fin n → ℤ)
    (hk : A *ᵥ (fun i => (k i:ℝ))=x) (i : Fin n) :
    |(k i:ℝ)| ≤ ∑ j,|(A⁻¹) i j| := by
  have hi : A⁻¹ *ᵥ x=(fun i => (k i:ℝ)) := by
    rw [← hk,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A hA,Matrix.one_mulVec]
  calc
    |(k i:ℝ)|=|∑ j,(A⁻¹) i j*x j| := by exact congrArg abs (congrFun hi i).symm
    _ ≤ ∑ j,|(A⁻¹) i j*x j| := Finset.abs_sum_le_sum_abs _ _
    _=∑ j,|(A⁻¹) i j| * |x j| := by simp only [abs_mul]
    _ ≤ ∑ j,|(A⁻¹) i j| := Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (abs_nonneg _) (hx j)
set_option maxHeartbeats 1000000 in
lemma whole : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),A.det=1 →
    let r : Fin n → ℤ := fun i => ⌊∑ j,|(A⁻¹) i j|⌋
    let I : Finset (Fin n → ℤ) := Fintype.piFinset fun i => Finset.Icc (-r i) (r i)
    let output : Finset (Fin n → ℝ) := (I.image fun k => A *ᵥ (fun i => (k i:ℝ))).filter (fun x => ∀ i,|x i| ≤ 1)
    ∀ x,x ∈ output ↔ (∀ i,|x i| ≤ 1) ∧ ∃ k : Fin n → ℤ,A *ᵥ (fun i => (k i:ℝ))=x := by
  intro n A hd r I output x
  have hu : IsUnit A.det := by rw [hd];exact isUnit_one
  change x ∈ (I.image fun k => A *ᵥ (fun i => (k i:ℝ))).filter (fun x => ∀ i,|x i| ≤ 1) ↔ _
  constructor
  · intro h
    obtain ⟨hx,hbound⟩ := Finset.mem_filter.mp h
    obtain ⟨k,hkI,hk⟩ := Finset.mem_image.mp hx
    exact ⟨hbound,k,hk⟩
  · rintro ⟨hbound,k,hk⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,?_,hk⟩,hbound⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    have hi := abs_le.mp (bound A hu x hbound k hk i)
    have hupper : k i ≤ r i := Int.le_floor.mpr hi.2
    have hlower : -k i ≤ r i := Int.le_floor.mpr (by exact_mod_cast (neg_le.mp hi.1))
    constructor <;> omega
end D8Lattice

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := D8Lattice.whole
