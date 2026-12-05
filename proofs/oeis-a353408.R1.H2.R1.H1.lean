import OMAReductions.R_oeis_a353408_R1_H2_R1

open OMA.S_oeis_a353408

private lemma next_eq_of_bounds (l : List ℕ) (k : ℕ)
    (hk : k.Prime ∧ k ∉ l ∧ (l.headD 0 + k).primeFactorsList.length = 2)
    (hlt : ∀ m < k, ¬ (m.Prime ∧ m ∉ l ∧ (l.headD 0 + m).primeFactorsList.length = 2)) :
    next l = k := by
  unfold next
  exact IsLeast.csInf_eq ⟨hk, fun m hm => not_lt.mp (fun h => hlt m h hm)⟩

private lemma pf_len_eq (n : ℕ) (l : List ℕ) (hprod : l.prod = n)
    (hp : ∀ p ∈ l, p.Prime) : n.primeFactorsList.length = l.length := by
  have hperm := Nat.primeFactorsList_unique hprod hp
  exact hperm.length_eq.symm

private lemma pf_5 : (5 : ℕ).primeFactorsList.length = 1 :=
  pf_len_eq 5 [5] (by decide) (by intro p hp; simp at hp; subst hp; decide)

private lemma pf_7 : (7 : ℕ).primeFactorsList.length = 1 :=
  pf_len_eq 7 [7] (by decide) (by intro p hp; simp at hp; subst hp; decide)

private lemma pf_8 : (8 : ℕ).primeFactorsList.length = 3 :=
  pf_len_eq 8 [2, 2, 2] (by decide) (by intro p hp; simp at hp; subst hp; decide)

private lemma pf_9 : (9 : ℕ).primeFactorsList.length = 2 :=
  pf_len_eq 9 [3, 3] (by decide) (by intro p hp; simp at hp; subst hp; decide)

private lemma pf_10 : (10 : ℕ).primeFactorsList.length = 2 :=
  pf_len_eq 10 [2, 5] (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)

private lemma pf_14 : (14 : ℕ).primeFactorsList.length = 2 :=
  pf_len_eq 14 [2, 7] (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)

private lemma terms_one : terms 1 = [7, 2] := by
  change next [2] :: [2] = [7, 2]
  have h : next [2] = 7 := by
    apply next_eq_of_bounds [2] 7
    · exact ⟨by decide, by decide, by simpa using pf_9⟩
    · intro m hm
      interval_cases m
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨_, h, _⟩ => h (by decide)
      · exact fun ⟨_, _, h⟩ => by simp [pf_5] at h
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨_, _, h⟩ => by simp [pf_7] at h
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
  rw [h]

private lemma terms_two : terms 2 = [3, 7, 2] := by
  change next (terms 1) :: terms 1 = [3, 7, 2]
  rw [terms_one]
  have h : next [7, 2] = 3 := by
    apply next_eq_of_bounds [7, 2] 3
    · exact ⟨by decide, by decide, by simpa using pf_10⟩
    · intro m hm
      interval_cases m
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨_, h, _⟩ => h (by decide)
  rw [h]

private lemma terms_three : terms 3 = [11, 3, 7, 2] := by
  change next (terms 2) :: terms 2 = [11, 3, 7, 2]
  rw [terms_two]
  have h : next [3, 7, 2] = 11 := by
    apply next_eq_of_bounds [3, 7, 2] 11
    · exact ⟨by decide, by decide, by simpa using pf_14⟩
    · intro m hm
      interval_cases m
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨_, h, _⟩ => h (by decide)
      · exact fun ⟨_, h, _⟩ => h (by decide)
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨_, _, h⟩ => by simp [pf_8] at h
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨_, h, _⟩ => h (by decide)
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
      · exact fun ⟨h, _, _⟩ => absurd h (by decide)
  rw [h]

theorem OMA.solution : OMA.R_oeis_a353408_R1_H2_R1.H1 := by
  refine ⟨4, by decide, ?_⟩
  simp [a, terms_three]
