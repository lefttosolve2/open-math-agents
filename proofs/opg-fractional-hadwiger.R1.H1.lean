import OMAReductions.R_opg_fractional_hadwiger_R1
open Finset

-- Step opg-fractional-hadwiger.R1.H1: the fractional chromatic number is at most the chromatic number
-- Credit: @journeyseeker29-dotcom

/-! Take an optimal proper colouring `C : V → Fin k` with `k = χ(G)` and give weight `1` to each
of its colour classes (as finsets). Colour classes are independent, every vertex lies in its own
class, and the total weight is the number of distinct classes, at most `k`. -/

open OMA.S_opg_fractional_hadwiger

theorem OMA.solution : OMA.R_opg_fractional_hadwiger_R1.H1 := by
  intro V _ _ G
  obtain ⟨C⟩ := SimpleGraph.colorable_chromaticNumber_of_fintype G
  set k := G.chromaticNumber.toNat
  let cls : Fin k → Finset V := fun i => univ.filter (fun v => C v = i)
  let T : Finset (Finset V) := univ.image cls
  let w : Finset V → ℝ := fun I => if I ∈ T then 1 else 0
  have hw0 : ∀ I, 0 ≤ w I := fun I => by simp only [w]; split_ifs <;> norm_num
  have hsum : ∑ I, w I = (T.card : ℝ) := by
    simp only [w]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hmem : (∑ I, w I) ∈ {s : ℝ | ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧
      (∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I) ∧
      s = ∑ I, w I} := by
    refine ⟨w, hw0, ?_, ?_, rfl⟩
    · intro I hI
      have hIT : I ∈ T := by
        by_contra h
        exact hI (by simp only [w, if_neg h])
      obtain ⟨i, -, rfl⟩ := mem_image.mp hIT
      intro x hx y hy _ hadj
      simp only [cls, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
      exact C.valid hadj (hx.trans hy.symm)
    · intro v
      have hin : cls (C v) ∈ univ.filter (fun I : Finset V => v ∈ I) := by
        simp [cls]
      have hw1 : w (cls (C v)) = 1 := by
        simp only [w]
        rw [if_pos (mem_image_of_mem cls (mem_univ _))]
      calc (1 : ℝ) = w (cls (C v)) := hw1.symm
        _ ≤ _ := single_le_sum (fun I _ => hw0 I) hin
  have hbdd : BddBelow {s : ℝ | ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧
      (∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I) ∧
      s = ∑ I, w I} := by
    refine ⟨0, ?_⟩
    rintro s ⟨w', hw', -, -, rfl⟩
    exact sum_nonneg (fun I _ => hw' I)
  have hle : chif G ≤ ∑ I, w I := csInf_le hbdd hmem
  have hcard : (T.card : ℝ) ≤ k := by
    have := card_image_le (s := (univ : Finset (Fin k))) (f := cls)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  unfold chi
  linarith [hle, hsum, hcard]
