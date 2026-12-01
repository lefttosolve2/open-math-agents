import OMAStatements.S_mo_507706

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  classical
  intro V _ G K _ _
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : (1 : K) = 0 := by linear_combination h3 - h
    exact one_ne_zero this
  have hm : (-1 : K) ≠ 1 := by
    intro h
    apply h2
    linear_combination -h
  constructor
  · rintro ⟨x, he, hv⟩
    have roots (v : V) : x v = 0 ∨ x v = 1 ∨ x v = -1 := by
      have h : x v * ((x v - 1) * (x v + 1)) = 0 := by linear_combination hv v
      simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at h
      exact h
    let c (v : V) : Fin 3 := if x v = 0 then 0 else if x v = 1 then 1 else 2
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro u v huv hc
    have hx : x u = x v := by
      rcases roots u with hu|hu|hu <;> rcases roots v with hw|hw|hw <;> simp_all [c]
    have h := he u v huv
    simp [hx, h2] at h
  · rintro ⟨c⟩
    have edge (i j : Fin 3) (hn : i ≠ j) : ((i.val : K) - j.val - 1) * ((i.val : K) - j.val - 2) = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all <;> first | linear_combination -h3 | left; linear_combination -h3 | right; linear_combination -h3 | ring
    have vertex (i : Fin 3) : (i.val : K)^3 - i.val = 0 := by
      fin_cases i <;> norm_num <;> linear_combination 2*h3
    exact ⟨fun v => ((c v).val : K), fun _ _ huv => edge _ _ (c.valid huv), fun v => vertex (c v)⟩
