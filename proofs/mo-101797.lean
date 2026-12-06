import OMAStatements.S_mo_101797

theorem OMA.mo_101797_even (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (b : A) (t : B) (e : (A × A) ≃ B)
    (he : ∀ p : A × A, e p = algebraMap A B p.1 + t * algebraMap A B p.2)
    (ht : t ^ 2 = algebraMap A B b) (j : ℕ) (x y : A) :
    t ^ (2 * j) * e (x, y) = e (b ^ j * x, b ^ j * y) := by
  rw [he, he, pow_mul, ht]
  simp only [map_mul, map_pow]
  ring

theorem OMA.mo_101797_odd (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (b : A) (t : B) (e : (A × A) ≃ B)
    (he : ∀ p : A × A, e p = algebraMap A B p.1 + t * algebraMap A B p.2)
    (ht : t ^ 2 = algebraMap A B b) (j : ℕ) (x y : A) :
    t ^ (2 * j + 1) * e (x, y) = e (b ^ (j + 1) * y, b ^ j * x) := by
  rw [he, he, pow_succ, pow_mul, ht]
  simp only [map_mul, map_pow]
  linear_combination (algebraMap A B b) ^ j * algebraMap A B y * ht

theorem OMA.solution : type_of% @OMA.S_mo_101797.main := by
  intro A B _ _ _ b t e he ht m c
  constructor
  · rintro ⟨a, ha⟩ i
    have h := ha i
    obtain ⟨p, hp⟩ := e.surjective (a i)
    obtain ⟨x, y⟩ := p
    rw [← hp] at h
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (i : ℕ)
    · rw [hj, OMA.mo_101797_even A B b t e he ht] at h
      have h2 := e.injective h
      rw [← h2, hj]
      have h3 : (2 * j + 1) / 2 = j := by omega
      have h4 : (2 * j) / 2 = j := by omega
      rw [h3, h4]
      exact ⟨Dvd.intro _ rfl, Dvd.intro _ rfl⟩
    · rw [hj, OMA.mo_101797_odd A B b t e he ht] at h
      have h2 := e.injective h
      rw [← h2, hj]
      have h3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have h4 : (2 * j + 1) / 2 = j := by omega
      rw [h3, h4]
      exact ⟨Dvd.intro _ rfl, Dvd.intro _ rfl⟩
  · intro h
    have key : ∀ i : Fin (m + 1), ∃ a : B, t ^ (i : ℕ) * a = e (c i) := by
      intro i
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h i
      have hc : c i = ((c i).1, (c i).2) := rfl
      obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (i : ℕ)
      · rw [hj] at hx hy
        have h3 : (2 * j + 1) / 2 = j := by omega
        have h4 : (2 * j) / 2 = j := by omega
        rw [h3] at hx
        rw [h4] at hy
        refine ⟨e (x, y), ?_⟩
        rw [hj, OMA.mo_101797_even A B b t e he ht, hc, hx, hy]
      · rw [hj] at hx hy
        have h3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        have h4 : (2 * j + 1) / 2 = j := by omega
        rw [h3] at hx
        rw [h4] at hy
        refine ⟨e (y, x), ?_⟩
        rw [hj, OMA.mo_101797_odd A B b t e he ht, hc, hx, hy]
    choose a ha using key
    exact ⟨a, ha⟩
