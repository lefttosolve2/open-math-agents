import OMAStatements.S_mo_278816
import Mathlib.Tactic

/-- Direct computations; the raising operator is pinned down on a basis by `[H,E'] = 2E'`
(using that 2 and 3 are non-zero-divisors) and `[E',F] = H`. -/
theorem OMA.solution : type_of% @OMA.S_mo_278816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ hdom
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      constructor
      · intro h
        rcases hdom x y h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h) <;> simp [h]
    · intro x y
      rw [Prod.mk.injEq, and_comm]
    · intro t t_inv ht
      refine ⟨fun p => (p.1 * t_inv, p.2), fun q => (q.1 * t, q.2), ?_, ?_, ?_, ?_⟩
      · intro p hp
        show p.1 * t_inv * p.2 = 1
        calc p.1 * t_inv * p.2 = t * t_inv * 0 + t_inv * (p.1 * p.2) := by ring
          _ = 1 := by rw [hp, mul_zero, zero_add, mul_comm, ht]
      · intro q hq
        show q.1 * t * q.2 = t
        calc q.1 * t * q.2 = (q.1 * q.2) * t := by ring
          _ = t := by rw [hq, one_mul]
      · intro p _
        refine Prod.ext ?_ rfl
        show p.1 * t_inv * t = p.1
        rw [mul_assoc, mul_comm t_inv, ht, mul_one]
      · intro q _
        refine Prod.ext ?_ rfl
        show q.1 * t * t_inv = q.1
        rw [mul_assoc, ht, mul_one]
  · intro K _
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (intros; simp_all; done)
    all_goals intro p
    all_goals constructor
    all_goals first
      | (rintro ⟨q, rfl⟩; rfl)
      | (intro h; exact ⟨(p.2, 0), Prod.ext h.symm rfl⟩)
  · intro R V _ _ _ N Wm1 W0 hNN hWm hW0 hdiff hsurj
    refine ⟨fun w => ⟨hsurj w, fun ⟨v, hv⟩ => hv ▸ hWm v⟩, fun v => ⟨hW0 v, fun h => ?_⟩⟩
    have := hdiff v 0 (by rw [h, map_zero])
    simpa using this
  · intro K _ h2 h3
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp <;> ring
    · intro v
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp <;> ring
    · intro v
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp
    · intro v
      simp
    · intro E' hadd hsmul hHE hEF v
      have z0 : E' (0, (0, 0), 0) = (0, (0, 0), 0) := by
        have := hsmul 0 (0, (0, 0), 0)
        simp only [zero_mul] at this
        exact this
      have m4 : E' (0, (0, 0), -1) = (-1 * (E' (0, (0, 0), 1)).1,
          (-1 * (E' (0, (0, 0), 1)).2.1.1, -1 * (E' (0, (0, 0), 1)).2.1.2),
          -1 * (E' (0, (0, 0), 1)).2.2) := by
        have := hsmul (-1) (0, (0, 0), 1)
        simp only [mul_zero, mul_one] at this
        exact this
      have k1 := hHE (1, (0, 0), 0)
      have k2 := hHE (0, (1, 0), 0)
      have k3 := hHE (0, (0, 1), 0)
      have k4 := hHE (0, (0, 0), 1)
      have f1 := hEF (1, (0, 0), 0)
      simp only [neg_zero] at k1 k2 k3 k4 f1
      rw [z0] at k2 k3
      rw [m4] at k4
      simp only [Prod.mk.injEq] at k1 k2 k3 k4
      have v1 : E' (1, (0, 0), 0) = (0, (0, 0), 0) := by
        obtain ⟨ka, ⟨kb, kc⟩, kd⟩ := k1
        refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> dsimp only
        · exact h2 _ (by linear_combination -ka)
        · exact h3 _ (by linear_combination -kb)
        · exact h3 _ (by linear_combination -kc)
        · exact h2 _ (h2 _ (by linear_combination -kd))
      have v2 : E' (0, (1, 0), 0) = (0, (0, 0), 0) := by
        obtain ⟨ka, ⟨kb, kc⟩, kd⟩ := k2
        refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> dsimp only
        · linear_combination -ka
        · exact h2 _ (by linear_combination -kb)
        · exact h2 _ (by linear_combination -kc)
        · exact h3 _ (by linear_combination -kd)
      have v3 : E' (0, (0, 1), 0) = (0, (0, 0), 0) := by
        obtain ⟨ka, ⟨kb, kc⟩, kd⟩ := k3
        refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> dsimp only
        · linear_combination -ka
        · exact h2 _ (by linear_combination -kb)
        · exact h2 _ (by linear_combination -kc)
        · exact h3 _ (by linear_combination -kd)
      rw [v1] at f1
      simp only [Prod.mk.injEq] at f1
      have v4 : E' (0, (0, 0), 1) = (1, (0, 0), 0) := by
        obtain ⟨_, ⟨kb, kc⟩, kd⟩ := k4
        refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> dsimp only
        · linear_combination f1.1
        · linear_combination -kb
        · linear_combination -kc
        · exact h2 _ (by linear_combination -kd)
      obtain ⟨a, ⟨b, c⟩, d⟩ := v
      have s1 := hsmul a (1, (0, 0), 0)
      have s2 := hsmul b (0, (1, 0), 0)
      have s3 := hsmul c (0, (0, 1), 0)
      have s4 := hsmul d (0, (0, 0), 1)
      simp only [mul_one, mul_zero] at s1 s2 s3 s4
      rw [v1] at s1
      rw [v2] at s2
      rw [v3] at s3
      rw [v4] at s4
      simp only [mul_one, mul_zero] at s1 s2 s3 s4
      have a1 := hadd (a, (0, 0), 0) (0, (b, 0), 0)
      simp only [add_zero, zero_add] at a1
      rw [s1, s2] at a1
      simp only [add_zero] at a1
      have a2 := hadd (a, (b, 0), 0) (0, (0, c), 0)
      simp only [add_zero, zero_add] at a2
      rw [a1, s3] at a2
      simp only [add_zero] at a2
      have a3 := hadd (a, (b, c), 0) (0, (0, 0), d)
      simp only [add_zero, zero_add] at a3
      rw [a2, s4] at a3
      simp only [add_zero, zero_add] at a3
      exact a3
