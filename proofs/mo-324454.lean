import OMAStatements.S_mo_324454

-- Problem: x^[n+1] = x^[n] * x^[n] and non-associativity of permutative LD-algebras
-- (MathOverflow 324454)
-- Upstream: formal-conjectures statements/mo-324454.lean (declaration OMA.S_mo_324454.main)
-- Credit: @yhay81
-- (1) Induction with left self-distributivity. (2) Associativity with x * 1 = 1 and 1 * y = y gives
-- x * y = y, so the Fibonacci terms of (x, x) are all x, and permutativity forces x = 1.

theorem OMA.solution : type_of% @OMA.S_mo_324454.main := by
  intro X op one hLD h1 h2
  refine ⟨?_, ?_⟩
  · intro x p hp0 hp n
    induction n with
    | zero => rw [hp 0, hp0]
    | succ n ih =>
      calc p (n + 1 + 1) = op x (p (n + 1)) := hp _
        _ = op x (op (p n) (p n)) := by rw [ih]
        _ = op (op x (p n)) (op x (p n)) := hLD _ _ _
        _ = op (p (n + 1)) (p (n + 1)) := by rw [hp n]
  · intro hperm ⟨a, b, hab⟩ hassoc
    have hproj : ∀ x y, op x y = y := by
      intro x y
      calc op x y = op x (op one y) := by rw [h1]
        _ = op (op x one) y := (hassoc x one y).symm
        _ = y := by rw [h2, h1]
    have hx : ∃ x, x ≠ one := by
      by_cases ha : a = one
      · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    obtain ⟨x, hx⟩ := hx
    obtain ⟨n, hn⟩ := hperm x x (fun _ => x) rfl rfl (fun n => (hproj x x).symm)
    exact hx hn
