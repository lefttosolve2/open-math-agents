import OMAStatements.S_mo_435151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u, hu, hS⟩
    have hex : ∃ j, u j ≠ 0 := by
      by_contra hcon
      have hall : ∀ j, u j = 0 := by
        intro j
        by_contra hj
        exact hcon ⟨j, hj⟩
      have hzero : (∑ j, u j ^ 2) = 0 :=
        Finset.sum_eq_zero (fun j _ => by rw [hall j]; ring)
      rw [hzero] at hu
      exact zero_ne_one hu
    obtain ⟨j, hj⟩ := hex
    have hpos : 0 < |u j| := abs_pos.mpr hj
    refine ⟨j, fun l => u l / |u j|, ?_, ?_⟩
    · rcases lt_trichotomy (u j) 0 with h | h | h
      · right
        show u j / |u j| = -1
        rw [abs_of_neg h, div_neg, div_self hj]
      · exact absurd h hj
      · left
        show u j / |u j| = 1
        rw [abs_of_pos h, div_self hj]
    · intro i hi
      have h := hS i hi
      have heq : (∑ l, u l / |u j| * x i l) = (∑ l, u l * x i l) / |u j| := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        ring
      show 0 ≤ ∑ l, u l / |u j| * x i l
      rw [heq]
      exact div_nonneg h hpos.le
  · rintro ⟨j, v, hv, hS⟩
    have hN : 0 < ∑ l, v l ^ 2 := by
      have h1 : v j ^ 2 ≤ ∑ l, v l ^ 2 :=
        Finset.single_le_sum (f := fun l => v l ^ 2) (fun l _ => sq_nonneg (v l))
          (Finset.mem_univ j)
      have h2 : v j ^ 2 = 1 := by
        rcases hv with h | h <;> rw [h] <;> norm_num
      linarith
    have hs : 0 < Real.sqrt (∑ l, v l ^ 2) := Real.sqrt_pos.mpr hN
    refine ⟨fun l => v l / Real.sqrt (∑ l, v l ^ 2), ?_, ?_⟩
    · have heq : (∑ l, (v l / Real.sqrt (∑ l, v l ^ 2)) ^ 2)
          = (∑ l, v l ^ 2) / (Real.sqrt (∑ l, v l ^ 2)) ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        rw [div_pow]
      show (∑ l, (v l / Real.sqrt (∑ l, v l ^ 2)) ^ 2) = 1
      rw [heq, Real.sq_sqrt hN.le, div_self hN.ne']
    · intro i hi
      have h := hS i hi
      have heq : (∑ l, v l / Real.sqrt (∑ l, v l ^ 2) * x i l)
          = (∑ l, v l * x i l) / Real.sqrt (∑ l, v l ^ 2) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        ring
      show 0 ≤ ∑ l, v l / Real.sqrt (∑ l, v l ^ 2) * x i l
      rw [heq]
      exact div_nonneg h hs.le
