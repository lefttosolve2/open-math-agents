import OMAStatements.S_mo_309424
import Mathlib
open scoped BigOperators Classical

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by
  intro I J _ _ p hp ht r c q S chi embed
  have hr (i : I) : 0 ≤ r i := Finset.sum_nonneg fun j _ => hp i j
  have hc (j : J) : 0 ≤ c j := Finset.sum_nonneg fun i _ => hp i j
  have hrow (i : I) (j : J) : p i j ≤ r i :=
    Finset.single_le_sum (fun j _ => hp i j) (Finset.mem_univ j)
  have hcol (i : I) (j : J) : p i j ≤ c j :=
    Finset.single_le_sum (fun i _ => hp i j) (Finset.mem_univ i)
  have hct : ∑ j, c j = 1 := ht
  have hrt : ∑ i, r i = 1 := by
    change ∑ i, ∑ j, p i j = 1
    rw [Finset.sum_comm]
    exact ht
  have hdist : chi = dist (embed (fun a => p a.val.1 a.val.2 / q a.val))
      (embed (fun _ => 1)) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    change (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val) =
      ∑ a : S, dist (Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val))
        (Real.sqrt (q a.val) * 1) ^ 2
    apply Finset.sum_congr rfl
    intro a _
    rw [Real.dist_eq, sq_abs]
    have ha : 0 < q a.val := a.property
    calc
      _ = (Real.sqrt (q a.val))^2 * ((p a.val.1 a.val.2 - q a.val) / q a.val)^2 := by
        rw [Real.sq_sqrt ha.le]
        field_simp
      _ = _ := by
        rw [← mul_pow]
        congr 1
        field_simp
        <;> ring
  have hzero : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    constructor
    · intro hz i j
      by_cases h : 0 < q (i,j)
      · let a : S := ⟨(i,j), h⟩
        have hle : (p i j - q (i,j))^2 / q (i,j) ≤ chi :=
          Finset.single_le_sum (f := fun b : S => (p b.val.1 b.val.2 - q b.val)^2 / q b.val)
            (fun b _ => div_nonneg (sq_nonneg _) b.property.le) (Finset.mem_univ a)
        rw [hz, div_le_iff₀ h, zero_mul] at hle
        change p i j = q (i,j)
        nlinarith
      · change ¬ 0 < r i * c j at h
        have hq : r i * c j = 0 := le_antisymm (le_of_not_gt h) (mul_nonneg (hr i) (hc j))
        rw [hq]
        rcases mul_eq_zero.mp hq with hi | hj
        · exact le_antisymm ((hrow i j).trans hi.le) (hp i j)
        · exact le_antisymm ((hcol i j).trans hj.le) (hp i j)
    · intro h
      change (∑ a : S, (p a.val.1 a.val.2 - r a.val.1 * c a.val.2)^2 / q a.val) = 0
      simp [h]
  refine ⟨hdist, hzero, hzero.trans ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨r, hr, hrt, fun i j => (h i j).trans (mul_comm _ _)⟩
    · rintro ⟨v, _, _, hv⟩
      have he (i : I) : r i = v i := by
        change ∑ j, p i j = v i
        simp_rw [hv, ← Finset.sum_mul, hct, one_mul]
      intro i j
      rw [he, hv, mul_comm]
  · intro l u hl hu hb
    change _ ≤ (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val) ∧
      (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val) ≤ _
    rw [Finset.sum_div, Finset.sum_div]
    exact ⟨Finset.sum_le_sum (fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) a.property (hb a).2),
      Finset.sum_le_sum (fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) hl (hb a).1)⟩
