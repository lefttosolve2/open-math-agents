import OMAStatements.S_mo_381907

open OMA.S_mo_381907
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_381907.main := by
  intro n hn
  rintro ⟨c, hproper, hsize⟩
  let fiber (i : Fin 4) := (Finset.univ : Finset (Fin (n + 1))).filter (fun v => c v = i)
  have hhub : fiber (c 0) = {0} := by
    ext v
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hne
      exact hproper v 0 ⟨hne, Or.inr (Or.inl rfl)⟩ hv
    · rintro rfl
      rfl
  have hbound (i : Fin 4) : (fiber i).card ≤ if i = c 0 then 1 else 2 := by
    by_cases hi : i = c 0
    · simp [hi, hhub]
    · have h := hsize i (c 0)
      change (fiber i).card ≤ (fiber (c 0)).card + 1 at h
      simpa [hi, hhub] using h
  have hcount : n + 1 = ∑ i : Fin 4, (fiber i).card := by
    simpa only [Fintype.card_fin, Finset.card_univ, fiber] using
      (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := c) (fun _ _ => Finset.mem_univ _))
  have hs : (∑ i : Fin 4, if i = c 0 then 1 else 2) = 7 := by
    generalize c 0 = j
    fin_cases j <;> decide
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hbound i)
  rw [← hcount, hs] at ht
  omega
