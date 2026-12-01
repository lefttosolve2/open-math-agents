import OMAStatements.S_mo_212761

open OMA.S_mo_212761

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212761.main) := by
  intro h
  let e : Fin 1 → Fin 2 × Fin 2 := fun _ => (0, 1)
  let c : Fin 2 → Fin 1 := fun _ => 0
  have hinj : Function.Injective e := fun _ _ _ => Subsingleton.elim _ _
  have hordered : ∀ i, (e i).1 < (e i).2 := by
    intro i
    decide
  have hdegree (v : Fin 2) : degree e v = 1 := by
    fin_cases v <;> decide
  have hfraction (σ : Equiv.Perm (Fin 1 × Bool)) : fraction e c σ = 1 := by
    simp [fraction, c]
  have hmean : expected e c = 1 := by
    simp [expected, hfraction]
  have hproposed : proposed e c = 2 := by
    norm_num [proposed, c, hdegree, Fin.sum_univ_two]
  have hbad := h 2 1 1 e c (by decide) hinj hordered
  norm_num [hfraction, hmean, hproposed] at hbad
