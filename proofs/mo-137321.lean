import OMAStatements.S_mo_137321

-- Problem: lattice-point feasibility in a bounded polytope by box search (MathOverflow 137321)
-- Upstream: formal-conjectures statements/mo-137321.lean (declaration OMA.S_mo_137321.main)
-- Part 1: a feasible integer point lies in the real feasible set, hence in the box.
-- Part 2: a bounded set in the sup norm has an integer coordinate bound.
-- Part 3: x = (U A) x = U (A x) ≤ U b ≤ B and -x = (V A) x ≤ V b ≤ B.

namespace OMA.P137321

open Matrix OMA.S_mo_137321

theorem cast_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) (i : Fin m) :
    (A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (x j : ℝ))) i = (((A *ᵥ x) i : ℤ) : ℝ) := by
  simp [Matrix.mulVec, dotProduct]

theorem mulVec_mono {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) (hU : ∀ i j, 0 ≤ U i j)
    (y z : Fin m → ℝ) (h : ∀ j, y j ≤ z j) (i : Fin n) : (U *ᵥ y) i ≤ (U *ᵥ z) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hU i j)

end OMA.P137321

open OMA.P137321 OMA.S_mo_137321 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    constructor
    · intro h
      have := of_decide_eq_true h
      obtain ⟨w, hw⟩ := this
      exact ⟨_, hw⟩
    · rintro ⟨x, hx⟩
      apply decide_eq_true
      have hmem : (fun j => (x j : ℝ)) ∈ realPoints A b := by
        intro i
        rw [cast_mulVec]
        exact_mod_cast hx i
      have hb : ∀ i, |(x i : ℤ)| ≤ (B : ℤ) := by
        intro i
        have := hB _ hmem i
        exact_mod_cast this
      refine ⟨fun i => ⟨(x i + B).toNat, ?_⟩, ?_⟩
      · have := abs_le.mp (hb i)
        omega
      · have : latticePoint B (fun i => ⟨(x i + B).toNat, by
            have := abs_le.mp (hb i); omega⟩) = x := by
          funext i
          have := abs_le.mp (hb i)
          simp only [latticePoint]
          omega
        rw [this]
        exact hx
  · intro hbd
    obtain ⟨C, hC⟩ := hbd.exists_norm_le
    refine ⟨⌈C⌉₊, fun x hx i => ?_⟩
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x i
      _ ≤ C := hC x hx
      _ ≤ _ := Nat.le_ceil C
  · intro B U V hUV hU hV hb x hx i
    have hU' : ∀ i j, 0 ≤ U i j := fun i j => (hUV i j).1
    have hV' : ∀ i j, 0 ≤ V i j := fun i j => (hUV i j).2
    have h1 : x i = (U *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) i := by
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    have h2 : -x i = (V *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) i := by
      rw [Matrix.mulVec_mulVec, hV, Matrix.neg_mulVec, Matrix.one_mulVec]
      rfl
    have u := mulVec_mono U hU' _ _ hx i
    have v := mulVec_mono V hV' _ _ hx i
    rw [abs_le]
    constructor
    · linarith [(hb i).2]
    · linarith [(hb i).1]
