import OMAStatements.S_oeis_a338799

open OMA.S_oeis_a338799

theorem OMA.solution : type_of% @OMA.S_oeis_a338799.main := by
  intro L n hn
  have u (v : ℕ) : {p | Represents n v p}.Subsingleton := by
    rintro ⟨a, b⟩ ⟨ha, hab, h⟩ ⟨c, d⟩ ⟨hc, hcd, h'⟩
    by_contra e
    dsimp only at h h'
    rw [Prod.mk.injEq, not_and_or] at e
    have m := fun x y : ℕ => (lt_or_ge x y).imp
      (fun h => And.intro h (Nat.pow_lt_pow_left h (show n ≠ 0 by omega)))
      fun h => And.intro h (Nat.pow_le_pow_left h n)
    have := m a c
    have := m c a
    have := m b d
    have := m d b
    have := m b c
    have := m c b
    have := m a d
    have := m d a
    have := L n 2 2 ![a, b] ![c, d] (by omega) (by decide) (by decide)
      (by simp [Fin.forall_fin_two]; omega) (by simp [Fin.forall_fin_two]; omega)
      (by simp [Fin.forall_fin_two]; omega) (by simp [Fin.sum_univ_two, h, h'])
    omega
  refine ⟨u, dif_neg fun h => ?_⟩
  obtain ⟨v, p, q, hp, hq, -, -, -, -, e⟩ := h.2
  exact e (u v hp hq)
