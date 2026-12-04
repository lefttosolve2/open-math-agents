import OMAStatements.S_mo_331142
import Mathlib

/-!
`block` and `root` are monoid homomorphisms (entrywise computation), injective by reading off
entries. `root x` commutes with `upper`, and `root x = block !![1, x; 0, 1]`, which gives one
direction. Conversely, if `block A = upper * block B * upper⁻¹` then
`upper * block B = block A * upper`; comparing entries gives `A 0 0 = 1`, `A 1 0 = 0` and
`A 1 1 = 1`, so `block A = root (A 0 1)`.
-/

open Matrix MatrixGroups OMA.S_mo_331142 in
theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  obtain ⟨i, hi⟩ : ∃ i : SL(2, k) →* SL(3, k), ∀ A, i A = block A :=
    ⟨{ toFun := block
       map_one' := by
         ext a b
         fin_cases a <;> fin_cases b <;> simp [block]
       map_mul' := fun A B => by
         ext a b
         rw [Matrix.SpecialLinearGroup.coe_mul]
         fin_cases a <;> fin_cases b <;>
           simp [block, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
             Fin.sum_univ_three, Fin.sum_univ_two] },
      fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Multiplicative k →* SL(3, k), ∀ x, u x = root (Multiplicative.toAdd x) :=
    ⟨{ toFun := fun x => root (Multiplicative.toAdd x)
       map_one' := by
         ext a b
         fin_cases a <;> fin_cases b <;> simp [root]
       map_mul' := fun x y => by
         ext a b
         rw [Matrix.SpecialLinearGroup.coe_mul]
         fin_cases a <;> fin_cases b <;>
           simp [root, Matrix.mul_apply,
             Fin.sum_univ_three, add_comm] },
      fun _ => rfl⟩
  have comm : ∀ t : k, upper k * root t = root t * upper k := by
    intro t
    ext a b
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases a <;> fin_cases b <;>
      simp [upper, root, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨i, u, hi, fun x => hu (Multiplicative.ofAdd x), ?_, ?_, ?_⟩
  · intro A B h
    rw [hi, hi] at h
    have h' := congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k)) h
    ext a b
    fin_cases a <;> fin_cases b
    · simpa [block] using congrFun (congrFun h' 0) 0
    · simpa [block] using congrFun (congrFun h' 0) 2
    · simpa [block] using congrFun (congrFun h' 2) 0
    · simpa [block] using congrFun (congrFun h' 2) 2
  · intro x y h
    rw [hu, hu] at h
    have h' := congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k)) h
    simpa [root] using congrFun (congrFun h' 0) 2
  · intro M
    constructor
    · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      rw [hi] at hA hB
      subst hA
      have hB' : upper k * block B = block A * upper k := by
        rw [← hB, inv_mul_cancel_right]
      have E := congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k)) hB'
      simp only [Matrix.SpecialLinearGroup.coe_mul] at E
      have e01 := congrFun (congrFun E 0) 1
      have e21 := congrFun (congrFun E 2) 1
      have e12 := congrFun (congrFun E 1) 2
      have e22 := congrFun (congrFun E 2) 2
      simp [upper, block, Matrix.mul_apply, Fin.sum_univ_three] at e01 e21 e12 e22
      have ha : (A : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 := by linear_combination -e01
      have hc : (A : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by linear_combination -e21
      have hd : (A : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := by linear_combination e12 - e22
      refine ⟨Multiplicative.ofAdd ((A : Matrix (Fin 2) (Fin 2) k) 0 1), ?_⟩
      rw [hu]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [root, block, ha, hc, hd]
    · rintro ⟨x, rfl⟩
      rw [hu]
      let A : SL(2, k) := ⟨!![1, Multiplicative.toAdd x; 0, 1], by simp [Matrix.det_fin_two]⟩
      have hA : block A = root (Multiplicative.toAdd x) := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [A, block, root]
      refine ⟨⟨A, by rw [hi, hA]⟩, ⟨A, ?_⟩⟩
      rw [hi, hA, comm, mul_inv_cancel_right]
