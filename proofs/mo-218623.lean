import OMAStatements.S_mo_218623

-- Problem: mo-218623
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  intro xs
  have key : ∀ (xs : List ℕ) (g : ℕ → ℚ), (OMA.S_mo_218623.lcmTable xs).sum (fun d c => (c : ℚ) * g d) = (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * g (ys.foldr Nat.lcm 1)).sum := by
    intro xs
    induction xs with
    | nil =>
      intro g
      simp [OMA.S_mo_218623.lcmTable]
    | cons a xs ih =>
      intro g
      have hT : OMA.S_mo_218623.lcmTable (a :: xs) = OMA.S_mo_218623.lcmTable xs - (OMA.S_mo_218623.lcmTable xs).mapDomain (Nat.lcm a) := rfl
      have ih2 : (OMA.S_mo_218623.lcmTable xs).sum (fun d c => (c : ℚ) * g (Nat.lcm a d)) = (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * g (Nat.lcm a (ys.foldr Nat.lcm 1))).sum := ih (fun d => g (Nat.lcm a d))
      have e : (List.map ((fun ys : List ℕ => (-1 : ℚ) ^ ys.length * g (ys.foldr Nat.lcm 1)) ∘ List.cons a) xs.sublists').sum = (-1 : ℚ) * (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * g (Nat.lcm a (ys.foldr Nat.lcm 1))).sum := by
        rw [← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro ys _
        simp only [Function.comp_apply, List.length_cons, List.foldr_cons, pow_succ]
        ring
      rw [hT, Finsupp.sum_sub_index (by intro d c1 c2; push_cast; ring), Finsupp.sum_mapDomain_index (by intro d; simp) (by intro d c1 c2; push_cast; ring), ih g, ih2, List.sublists'_cons, List.map_append, List.sum_append, List.map_map, e]
      ring
  have h : (OMA.S_mo_218623.lcmTable xs).sum (fun d c => (c : ℚ) * ((d : ℚ))⁻¹) = (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * (((ys.foldr Nat.lcm 1 : ℕ) : ℚ))⁻¹).sum := key xs (fun d => (d : ℚ)⁻¹)
  show 1 - (OMA.S_mo_218623.lcmTable xs).sum (fun d c => (c : ℚ) / d) = 1 - (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length / ((ys.foldr Nat.lcm 1 : ℕ) : ℚ)).sum
  simp only [div_eq_mul_inv]
  rw [h]
