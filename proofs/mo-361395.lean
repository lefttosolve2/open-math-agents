import OMAStatements.S_mo_361395
import Mathlib
open OMA.S_mo_361395
namespace OMAAux_S_mo_361395

theorem main_aux :
    ∀ (k d c : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i) →
      (({x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}.ncard : ℕ) : ℤ) =
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1) ^ A.card * (f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) : ℤ)  := by
  intro k d c a ha
  have bound : ∀ (m : ℕ) (x : Fin k → ℕ), ∑ i, a i * x i = m → ∀ i, x i ≤ m := by
    intro m x h i
    rw [← h]
    exact le_trans (Nat.le_mul_of_pos_left (x i) (ha i))
      (Finset.single_le_sum (f := fun j => a j * x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  set S : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ => Finset.range (c + 1)).filter fun x => ∑ i, a i * x i = c with hS
  have memS : ∀ x, x ∈ S ↔ ∑ i, a i * x i = c := by
    intro x
    rw [hS, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun h => h.2, fun h => ⟨fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (bound c x h i)), h⟩⟩
  have lhs : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c} = ↑(S.filter fun x => ∀ i, x i ≤ d) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_filter, memS]
    exact And.comm
  have step : ∀ A : Finset (Fin k),
      f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) = (S.filter fun x => ∀ i ∈ A, d < x i).card := by
    intro A
    set e : Fin k → ℕ := fun i => if i ∈ A then d + 1 else 0 with he
    have se : ∀ y : Fin k → ℕ, ∑ i, a i * (y i + e i) = ∑ i, a i * y i + (d + 1) * ∑ i ∈ A, a i := by
      intro y
      simp only [mul_add, Finset.sum_add_distrib, he, mul_ite, mul_zero, Finset.sum_ite_mem,
        Finset.univ_inter]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have img : ↑(S.filter fun x => ∀ i ∈ A, d < x i) =
        (fun y i => y i + e i) '' {x : Fin k → ℕ | ((∑ i, a i * x i : ℕ) : ℤ) = (c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)} := by
      ext x
      simp only [Finset.coe_filter, memS, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        have le : ∀ i, e i ≤ x i := by
          intro i
          simp only [he]
          split
          · exact h2 i (by assumption)
          · exact Nat.zero_le _
        have back : (fun i => x i - e i + e i) = x := funext fun i => Nat.sub_add_cancel (le i)
        refine ⟨fun i => x i - e i, ?_, back⟩
        have := se (fun i => x i - e i)
        simp only [Nat.sub_add_cancel (le _)] at this
        rw [h1] at this
        have h3 := congrArg (Nat.cast : ℕ → ℤ) this
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum A] at h3
        linear_combination -h3
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, ?_⟩
        · have h3 := congrArg (Nat.cast : ℕ → ℤ) (se y)
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum A, hy, sub_add_cancel] at h3
          exact_mod_cast h3
        · intro i hi
          simp only [he, if_pos hi]
          omega
    unfold f
    rw [← Set.ncard_coe_finset, img, Set.ncard_image_of_injective]
    intro y y' h
    funext i
    exact Nat.add_right_cancel (congrFun h i)
  have ind : ∀ x : Fin k → ℕ, (if (∀ i, x i ≤ d) then (1 : ℤ) else 0) =
      ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, (-1) ^ A.card * (if (∀ i ∈ A, d < x i) then 1 else 0) := by
    intro x
    have h1 : (if (∀ i, x i ≤ d) then (1 : ℤ) else 0) = ∏ i, ((-(if d < x i then (1 : ℤ) else 0)) + 1) := by
      split
      · rename_i h
        refine (Finset.prod_eq_one fun i _ => ?_).symm
        rw [if_neg (not_lt.mpr (h i)), neg_zero, zero_add]
      · rename_i h
        obtain ⟨i, hi⟩ := not_forall.mp h
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        rw [if_pos (not_le.mp hi), neg_add_cancel]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]
    congr!
  rw [lhs, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.mul_sum, step, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
end OMAAux_S_mo_361395

theorem OMA.solution : type_of% @OMA.S_mo_361395.main := by exact @OMAAux_S_mo_361395.main_aux
