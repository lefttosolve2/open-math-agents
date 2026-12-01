import OMAStatements.S_mo_507706

-- Problem: mo-507706
-- Credit: @blackhusky777 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h20 : (2 : K) ≠ 0 := by
    intro h
    have h1 : (1 : K) = 0 := by linear_combination h3 - h
    exact one_ne_zero h1
  have h21 : (2 : K) ≠ 1 := by
    intro h
    have h1 : (1 : K) = 0 := by linear_combination h
    exact one_ne_zero h1
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  constructor
  · rintro ⟨x, hadj, hroot⟩
    have hval : ∀ v, x v = 0 ∨ x v = 1 ∨ x v = 2 := by
      intro v
      have hf : x v * ((x v - 1) * (x v - 2)) = 0 := by
        linear_combination hroot v - (x v ^ 2 - x v) * h3
      rcases mul_eq_zero.mp hf with h | h
      · exact Or.inl h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inr (Or.inl (sub_eq_zero.mp h))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h))
    classical
    have key : ∀ a b : K, (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) →
        (if a = 0 then (0 : Fin 3) else if a = 1 then 1 else 2) =
          (if b = 0 then (0 : Fin 3) else if b = 1 then 1 else 2) → a = b := by
      intro a b ha hb h
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => if x v = 0 then (0 : Fin 3) else if x v = 1 then 1 else 2) ?_⟩
    intro u v huv hc
    have hxuv : x u = x v := key (x u) (x v) (hval u) (hval v) hc
    have hd := hadj u v huv
    rw [hxuv] at hd
    apply h20
    linear_combination hd
  · rintro ⟨c⟩
    have aux1 : ∀ a b : Fin 3, a ≠ b →
        (((a : ℕ) : K) - ((b : ℕ) : K) - 1) * (((a : ℕ) : K) - ((b : ℕ) : K) - 2) = 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
        first
          | (left; linear_combination (-1 : K) * h3)
          | (right; linear_combination (-1 : K) * h3)
          | ring
    have aux2 : ∀ a : Fin 3, ((a : ℕ) : K) ^ 3 - ((a : ℕ) : K) = 0 := by
      intro a
      fin_cases a <;> simp <;> linear_combination 2 * h3
    exact ⟨fun v => (((c v : Fin 3) : ℕ) : K),
      fun u v huv => aux1 (c u) (c v) (c.valid huv), fun v => aux2 (c v)⟩
