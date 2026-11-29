import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4

/-! Count the seven Boolean sign triples by removing the all-negative triple. -/

open Finset EuclideanGeometry OMA.R_Erdos101_erdos_101_R5_H2_R4 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4.H1 := by
  classical
  intro η _ V W _ q1 q2 q3 nc off density
  choose x y z sum rec unique using fun p => bary_exists_unique nc p
  let sign (b : Bool) : ℝ := if b then 1 else -1
  let codes := (univ : Finset (Bool × Bool × Bool)).erase (false,false,false)
  let code (p : ℝ²) := (decide (0 < x p), decide (0 < y p), decide (0 < z p))
  let F i := W.filter fun p => code p = i
  have belongs (p : ℝ²) : code p ∈ codes := by
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h
    have a := of_decide_eq_false (congrArg Prod.fst h)
    have b := of_decide_eq_false (congrArg (fun j => j.2.1) h)
    have c := of_decide_eq_false (congrArg (fun j => j.2.2) h)
    linarith only [sum p, le_of_not_gt a, le_of_not_gt b, le_of_not_gt c]
  have cover : W ⊆ codes.biUnion F := fun p hp =>
    mem_biUnion.mpr ⟨code p, belongs p, mem_filter.mpr ⟨hp,rfl⟩⟩
  have ncodes : codes.Nonempty := ⟨(true,false,false), by simp [codes]⟩
  have num : codes.card = 7 := by simp [codes, card_erase_of_mem, Fintype.card_prod]
  obtain ⟨i, hi, large⟩ : ∃ i ∈ codes, η / 7 * (V.card : ℝ) ≤ (F i).card := by
    by_contra! small
    have upper := sum_lt_sum_of_nonempty ncodes (fun j hj => small j hj)
    rw [sum_const, nsmul_eq_mul, num] at upper
    have lower : (W.card : ℝ) ≤ ∑ j ∈ codes, ((F j).card : ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    linarith
  have sides (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]
  have neg (b : Bool) : sign b = -1 ↔ b = false := by cases b <;> norm_num [sign]
  have positive (t : ℝ) (ht : t ≠ 0) : 0 < sign (decide (0 < t)) * t := by
    by_cases h : 0 < t
    · simp [sign, h]
    · have : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht
      simp [sign, h, this]
  refine ⟨sign i.1, sign i.2.1, sign i.2.2, sides _, sides _, sides _, ?_,
    F i, filter_subset _ _, large, ?_⟩
  · rintro ⟨a,b,c⟩
    exact (mem_erase.mp hi).1 (Prod.ext ((neg _).mp a)
      (Prod.ext ((neg _).mp b) ((neg _).mp c)))
  · intro p hp
    obtain ⟨hw, e⟩ := mem_filter.mp hp
    obtain ⟨ab,bc,ca⟩ := off p hw
    obtain ⟨a,b,c⟩ := bary_ne_zero_of_not_mem_sides (sum p) (rec p) ab bc ca
    rw [← e]
    exact ⟨x p, y p, z p, sum p, rec p, positive _ a, positive _ b, positive _ c⟩
