import OMAStatements.S_mo_455840

open OMA.S_mo_455840

private lemma sub0_inj : Function.Injective (fun x => sub x 0) := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [sub]

private lemma sub1_inj : Function.Injective (fun x => sub x 1) := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [sub]

private lemma no_even_pair {u : ℕ → Fin 4}
    (h0 : ∀ n, u (2 * n) = sub (u n) 0) (h1 : ∀ n, u (2 * n + 1) = sub (u n) 1)
    (k : ℕ) (a b : Fin 4) (hab : ∀ x : Fin 4, ¬ (sub x 0 = a ∧ sub x 1 = b)) :
    ¬ (u (2 * k) = a ∧ u (2 * k + 1) = b) := by
  rintro ⟨ha, hb⟩
  rw [h0 k] at ha
  rw [h1 k] at hb
  exact hab (u k) ⟨ha, hb⟩

private lemma no_triple {u : ℕ → Fin 4}
    (h0 : ∀ n, u (2 * n) = sub (u n) 0) (h1 : ∀ n, u (2 * n + 1) = sub (u n) 1)
    (c : Fin 4) (hc : ∀ x : Fin 4, ¬ (sub x 0 = c ∧ sub x 1 = c)) (k : ℕ) :
    ¬ (u k = c ∧ u (k + 1) = c ∧ u (k + 2) = c) := by
  rintro ⟨hk0, hk1, hk2⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact no_even_pair h0 h1 m c c hc ⟨by simpa [two_mul] using hk0, by simpa [two_mul] using hk1⟩
  · exact no_even_pair h0 h1 (m + 1) c c hc
      ⟨by simpa [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] using hk1,
       by simpa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using hk2⟩

private lemma no_0303 {u : ℕ → Fin 4}
    (h0 : ∀ n, u (2 * n) = sub (u n) 0) (h1 : ∀ n, u (2 * n + 1) = sub (u n) 1) (k : ℕ) :
    ¬ (u k = 0 ∧ u (k + 1) = 3 ∧ u (k + 2) = 0 ∧ u (k + 3) = 3) := by
  rintro ⟨hk0, hk1, hk2, hk3⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact no_even_pair h0 h1 m 0 3 (by intro x; fin_cases x <;> decide)
      ⟨by simpa [two_mul] using hk0, by simpa [two_mul] using hk1⟩
  · have hm0 : u m = 2 := by
      have := h1 m; rw [hk0] at this; generalize u m = x at this; fin_cases x <;> first | rfl | exact absurd this (by decide)
    have hm1 : u (m + 1) = 2 := by
      have := h0 (m + 1)
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, hk1] at this
      generalize u (m + 1) = x at this; fin_cases x <;> first | rfl | exact absurd this (by decide)
    have hm2 : u (m + 2) = 2 := by
      have := h0 (m + 2)
      rw [show 2 * (m + 2) = 2 * m + 1 + 3 by omega, hk3] at this
      generalize u (m + 2) = x at this; fin_cases x <;> first | rfl | exact absurd this (by decide)
    exact no_triple h0 h1 2 (by intro x; fin_cases x <;> decide) m ⟨hm0, hm1, hm2⟩

private lemma no_2121 {u : ℕ → Fin 4}
    (h0 : ∀ n, u (2 * n) = sub (u n) 0) (h1 : ∀ n, u (2 * n + 1) = sub (u n) 1) (k : ℕ) :
    ¬ (u k = 2 ∧ u (k + 1) = 1 ∧ u (k + 2) = 2 ∧ u (k + 3) = 1) := by
  rintro ⟨hk0, hk1, hk2, hk3⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact no_even_pair h0 h1 m 2 1 (by intro x; fin_cases x <;> decide)
      ⟨by simpa [two_mul] using hk0, by simpa [two_mul] using hk1⟩
  · have hm0 : u m = 1 := by
      have := h1 m; rw [hk0] at this; generalize u m = x at this; fin_cases x <;> first | rfl | exact absurd this (by decide)
    have hm1 : u (m + 1) = 1 := by
      have := h0 (m + 1)
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, hk1] at this
      generalize u (m + 1) = x at this; fin_cases x <;> first | rfl | exact absurd this (by decide)
    have hm2 : u (m + 2) = 1 := by
      have := h0 (m + 2)
      rw [show 2 * (m + 2) = 2 * m + 1 + 3 by omega, hk3] at this
      generalize u (m + 2) = x at this; fin_cases x <;> first | rfl | exact absurd this (by decide)
    exact no_triple h0 h1 1 (by intro x; fin_cases x <;> decide) m ⟨hm0, hm1, hm2⟩

private lemma not_even_odd_match {u : ℕ → Fin 4}
    (h0 : ∀ n, u (2 * n) = sub (u n) 0) (h1 : ∀ n, u (2 * n + 1) = sub (u n) 1)
    (a b : ℕ) (heq : ∀ m < 8, u (2 * a + m) = u (2 * b + 1 + m)) : False := by
  have e0 : sub (u a) 0 = sub (u b) 1 := by
    have := heq 0 (by omega); simpa [h0 a, h1 b] using this
  have e1 : sub (u a) 1 = sub (u (b + 1)) 0 := by
    have := heq 1 (by omega)
    rw [h1 a, show 2 * b + 1 + 1 = 2 * (b + 1) by omega, h0 (b + 1)] at this
    exact this
  have e2 : sub (u (a + 1)) 0 = sub (u (b + 1)) 1 := by
    have := heq 2 (by omega)
    rw [show 2 * a + 2 = 2 * (a + 1) by omega, h0 (a + 1),
      show 2 * b + 1 + 2 = 2 * (b + 1) + 1 by omega, h1 (b + 1)] at this
    exact this
  have e3 : sub (u (a + 1)) 1 = sub (u (b + 2)) 0 := by
    have := heq 3 (by omega)
    rw [show 2 * a + 3 = 2 * (a + 1) + 1 by omega, h1 (a + 1),
      show 2 * b + 1 + 3 = 2 * (b + 2) by omega, h0 (b + 2)] at this
    exact this
  have e4 : sub (u (a + 2)) 0 = sub (u (b + 2)) 1 := by
    have := heq 4 (by omega)
    rw [show 2 * a + 4 = 2 * (a + 2) by omega, h0 (a + 2),
      show 2 * b + 1 + 4 = 2 * (b + 2) + 1 by omega, h1 (b + 2)] at this
    exact this
  have e5 : sub (u (a + 2)) 1 = sub (u (b + 3)) 0 := by
    have := heq 5 (by omega)
    rw [show 2 * a + 5 = 2 * (a + 2) + 1 by omega, h1 (a + 2),
      show 2 * b + 1 + 5 = 2 * (b + 3) by omega, h0 (b + 3)] at this
    exact this
  have e6 : sub (u (a + 3)) 0 = sub (u (b + 3)) 1 := by
    have := heq 6 (by omega)
    rw [show 2 * a + 6 = 2 * (a + 3) by omega, h0 (a + 3),
      show 2 * b + 1 + 6 = 2 * (b + 3) + 1 by omega, h1 (b + 3)] at this
    exact this
  have e7 : sub (u (a + 3)) 1 = sub (u (b + 4)) 0 := by
    have := heq 7 (by omega)
    rw [show 2 * a + 7 = 2 * (a + 3) + 1 by omega, h1 (a + 3),
      show 2 * b + 1 + 7 = 2 * (b + 4) by omega, h0 (b + 4)] at this
    exact this
  have hcases : (u a = 0 ∧ u (a + 1) = 3 ∧ u (a + 2) = 0 ∧ u (a + 3) = 3) ∨
      (u a = 2 ∧ u (a + 1) = 1 ∧ u (a + 2) = 2 ∧ u (a + 3) = 1) ∨
      (u b = 0 ∧ u (b + 1) = 3 ∧ u (b + 2) = 0 ∧ u (b + 3) = 3) ∨
      (u (b + 1) = 2 ∧ u (b + 2) = 1 ∧ u (b + 3) = 2 ∧ u (b + 4) = 1) := by
    generalize u a = x0, u (a + 1) = x1, u (a + 2) = x2, u (a + 3) = x3,
      u b = y0, u (b + 1) = y1, u (b + 2) = y2, u (b + 3) = y3, u (b + 4) = y4
      at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
    fin_cases x0 <;> fin_cases y0 <;> first | exact absurd e0 (by decide) | skip
    all_goals fin_cases y1 <;> first | exact absurd e1 (by decide) | skip
    all_goals fin_cases x1 <;> first | exact absurd e2 (by decide) | skip
    all_goals fin_cases y2 <;> first | exact absurd e3 (by decide) | skip
    all_goals fin_cases x2 <;> first | exact absurd e4 (by decide) | skip
    all_goals fin_cases y3 <;> first | exact absurd e5 (by decide) | skip
    all_goals fin_cases x3 <;> first | exact absurd e6 (by decide) | skip
    all_goals fin_cases y4 <;> first | exact absurd e7 (by decide) | skip
    all_goals decide
  rcases hcases with h | h | h | h
  · exact no_0303 h0 h1 a h
  · exact no_2121 h0 h1 a h
  · exact no_0303 h0 h1 b h
  · exact no_2121 h0 h1 (b + 1) h

theorem OMA.solution : type_of% @OMA.S_mo_455840.main := by
  intro u h0 h1 i j heq
  have hpar : i % 2 = j % 2 := by
    rcases Nat.even_or_odd i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases Nat.even_or_odd j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · omega
    · exfalso
      exact not_even_odd_match h0 h1 a b (by simpa [two_mul] using heq)
    · exfalso
      refine not_even_odd_match h0 h1 b a (fun m hm => ?_)
      have h := heq m hm
      rw [← two_mul] at h
      exact h.symm
    · omega
  refine ⟨hpar, ?_⟩
  have h0ij : u i = u j := by simpa using heq 0 (by omega)
  rcases Nat.even_or_odd i with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rcases Nat.even_or_odd j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have hi : (a + a) / 2 = a := by omega
      have hj : (b + b) / 2 = b := by omega
      rw [hi, hj]
      apply sub0_inj
      dsimp only
      rw [← h0 a, ← h0 b]
      simpa [two_mul] using h0ij
    · omega
  · rcases Nat.even_or_odd j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · omega
    · have hi : (2 * a + 1) / 2 = a := by omega
      have hj : (2 * b + 1) / 2 = b := by omega
      rw [hi, hj]
      apply sub1_inj
      dsimp only
      rw [← h1 a, ← h1 b]
      exact h0ij
