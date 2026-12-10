import OMAStatements.S_mo_58586
import Mathlib

/-!
If z vanishes off S and x is the restriction of z to S, then every row residual equals
(M z + q) i, because M i j = 0 for j outside the neighbours of i. Forward: take S the support
of z; the nonnegative products z i * w i sum to 0, so w i = 0 where z i > 0. Backward: extend x
by zero outside S; then w is 0 on S and nonnegative off S, so every product z i * w i is 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_58586.main := by
  intro n M q hM
  have hres : ∀ (S : Finset (Fin n)) (x : S → ℝ) (z : Fin n → ℝ), (∀ j : S, x j = z j) →
      (∀ j, j ∉ S → z j = 0) → ∀ i, OMA.S_mo_58586.rowResidual M q S x i =
        (M.mulVec z) i + q i := by
    intro S x z hxz hz i
    unfold OMA.S_mo_58586.rowResidual
    rw [add_comm (q i)]
    congr 1
    show _ = ∑ j, M i j * z j
    calc (∑ j : S, if (j : Fin n) ∈ OMA.S_mo_58586.neighbors i then M i j * x j else 0)
        = ∑ j : S, M i j * z j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hxz j]
          by_cases h : (j : Fin n) ∈ OMA.S_mo_58586.neighbors i
          · rw [if_pos h]
          · rw [if_neg h, hM i j h, zero_mul]
      _ = ∑ j ∈ S, M i j * z j := Finset.sum_coe_sort S (fun j => M i j * z j)
      _ = ∑ j, M i j * z j :=
          Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by rw [hz j hj, mul_zero])
  constructor
  · rintro ⟨z, hz0, hw0, hdot⟩
    have hprod : ∀ i, z i * ((M.mulVec z) i + q i) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hz0 i) (hw0 i))).mp hdot i
        (Finset.mem_univ i)
    have hoff : ∀ j, j ∉ Finset.univ.filter (fun i => 0 < z i) → z j = 0 := by
      intro j hj
      have hn : ¬ 0 < z j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact le_antisymm (not_lt.mp hn) (hz0 j)
    have hr := hres (Finset.univ.filter (fun i => 0 < z i)) (fun j => z j) z (fun _ => rfl) hoff
    refine ⟨Finset.univ.filter (fun i => 0 < z i), fun j => z j, fun j => hz0 j, ?_, ?_⟩
    · intro i hi
      rw [hr i]
      exact (mul_eq_zero.mp (hprod i)).resolve_left (ne_of_gt (Finset.mem_filter.mp hi).2)
    · intro i _
      rw [hr i]
      exact hw0 i
  · rintro ⟨S, x, hx0, hS, hnS⟩
    obtain ⟨z, hz⟩ : ∃ z : Fin n → ℝ, z = fun i => if h : i ∈ S then x ⟨i, h⟩ else 0 := ⟨_, rfl⟩
    have hzS : ∀ i (h : i ∈ S), z i = x ⟨i, h⟩ := fun i h => by simp only [hz, dif_pos h]
    have hzn : ∀ i, i ∉ S → z i = 0 := fun i h => by simp only [hz, dif_neg h]
    have hr := hres S x z (fun j => (hzS j j.2).symm) hzn
    refine ⟨z, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i ∈ S
      · rw [hzS i h]
        exact hx0 _
      · exact le_of_eq (hzn i h).symm
    · intro i
      rw [← hr i]
      by_cases h : i ∈ S
      · exact le_of_eq (hS i h).symm
      · exact hnS i h
    · show ∑ i, z i * ((M.mulVec z) i + q i) = 0
      refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases h : i ∈ S
      · rw [← hr i, hS i h, mul_zero]
      · rw [hzn i h, zero_mul]
