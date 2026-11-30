import OMAStatements.S_mo_60638
import Mathlib

open OMA.S_mo_60638

lemma sum_ff (g : (Fin 2 → Fin 2) → ℝ) :
    ∑ x, g x = g ![0,0] + g ![0,1] + g ![1,0] + g ![1,1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have e : ∀ a b : Fin 2, (piFinTwoEquiv fun _ => Fin 2).symm (a, b) = ![a, b] := by
    intro a b; ext i; fin_cases i <;> rfl
  simp only [e]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60638.main) := by
  intro h
  have hadm : admissible (n := 2) ![![-1, 1], ![1, -1]] ![1/2, 1/2] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> simp [Fin.sum_univ_two]
    · intro i j
      by_cases hij : i = j
      · subst hij; exact Relation.ReflTransGen.refl
      · apply Relation.ReflTransGen.single
        refine ⟨hij, ?_⟩
        fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
    · intro j; fin_cases j <;> norm_num [Fin.sum_univ_two]
  obtain ⟨f, hvar, hall⟩ := h 2 2 le_rfl two_pos _ _ ![1, 3] hadm
    (by intro i; fin_cases i <;> norm_num)
  have hF := hall (fun x => if x 0 = 0 then 1 else 0) (by
    simp only [variance, sum_ff]
    norm_num [Fin.prod_univ_two])
  simp only [variance, energy, powerTest, sum_ff] at hvar hF
  simp [Fin.prod_univ_two, Fin.sum_univ_two, Function.update_apply] at hvar hF
  nlinarith [sq_nonneg ((f 0 - f 1)^2)]
