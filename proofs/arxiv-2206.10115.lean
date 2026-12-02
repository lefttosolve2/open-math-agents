import OMAStatements.S_arxiv_2206_10115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10115.main := by
  intro R _ _ F _hmono hex hunit hmul
  classical
  -- uniqueness of degree
  have huniq : ∀ (a : R) (i j : ℕ), OMA.S_arxiv_2206_10115.HasDegree F a i →
      OMA.S_arxiv_2206_10115.HasDegree F a j → i = j := by
    intro a i j hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hi.2.1 (hj.2.2 i h)
    · exact h
    · exact absurd hj.2.1 (hi.2.2 j h)
  -- existence of degree
  have hdeg : ∀ a : R, a ≠ 0 → ∃ i, OMA.S_arxiv_2206_10115.HasDegree F a i := by
    intro a ha
    refine ⟨Nat.find (hex a), ha, Nat.find_spec (hex a), fun j hj => Nat.find_min (hex a) hj⟩
  have hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hdeg a h.1
    obtain ⟨j, hj⟩ := hdeg b h.2
    exact (hmul a b i j hi hj).1 hab
  -- degree of one
  have hone : OMA.S_arxiv_2206_10115.HasDegree F (1 : R) 0 := by
    obtain ⟨d, hd⟩ := hdeg 1 one_ne_zero
    have h2 := hmul 1 1 d d hd hd
    rw [one_mul] at h2
    have := huniq 1 d (d + d) hd h2
    have hd0 : d = 0 := by omega
    rw [hd0] at hd
    exact hd
  -- units have degree zero
  have hunit0 : ∀ (u : R) (i : ℕ), IsUnit u → OMA.S_arxiv_2206_10115.HasDegree F u i → i = 0 := by
    intro u i hu hi
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hv
      exact zero_ne_one hv
    obtain ⟨j, hj⟩ := hdeg v hv0
    have h2 := hmul u v i j hi hj
    rw [hv] at h2
    have := huniq 1 0 (i + j) hone h2
    omega
  -- positive degree for non-units
  have hpos : ∀ (a : R) (i : ℕ), ¬ IsUnit a → OMA.S_arxiv_2206_10115.HasDegree F a i → 1 ≤ i := by
    intro a i hna hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      exact absurd (hunit a hi.1 hi.2.1) hna
    · exact h
  -- degree of products of lists
  have hlist : ∀ xs : List R, (∀ x ∈ xs, Irreducible x) →
      ∃ d, OMA.S_arxiv_2206_10115.HasDegree F xs.prod d ∧ xs.length ≤ d := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨0, by simpa using hone, le_refl _⟩
    | cons x xs ih =>
      intro hx
      obtain ⟨d, hd, hl⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
      have hxi := hx x (List.mem_cons_self)
      have hx0 : x ≠ 0 := hxi.ne_zero
      obtain ⟨e, he⟩ := hdeg x hx0
      have he1 := hpos x e hxi.not_isUnit he
      refine ⟨e + d, ?_, ?_⟩
      · rw [List.prod_cons]
        exact hmul x xs.prod e d he hd
      · simp only [List.length_cons]
        omega
  refine ⟨hdom, fun a ha => ⟨?_, ?_⟩⟩
  · -- existence
    have key : ∀ (d : ℕ) (a : R), OMA.S_arxiv_2206_10115.HasDegree F a d → ¬ IsUnit a →
        ∃ xs : List R, (∀ x ∈ xs, Irreducible x) ∧ xs.prod = a := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro a hd hna
        by_cases hirr : Irreducible a
        · exact ⟨[a], by simpa using hirr, by simp⟩
        · rw [irreducible_iff] at hirr
          push Not at hirr
          obtain ⟨b, c, hbc, hb, hc⟩ := hirr hna
          have hb0 : b ≠ 0 := by
            rintro rfl
            exact hd.1 (by rw [hbc, zero_mul])
          have hc0 : c ≠ 0 := by
            rintro rfl
            exact hd.1 (by rw [hbc, mul_zero])
          obtain ⟨i, hi⟩ := hdeg b hb0
          obtain ⟨j, hj⟩ := hdeg c hc0
          have hij := hmul b c i j hi hj
          rw [← hbc] at hij
          have hdij := huniq a d (i + j) hd hij
          have hi1 := hpos b i hb hi
          have hj1 := hpos c j hc hj
          obtain ⟨xs, hxs, hxp⟩ := ih i (by omega) b hi hb
          obtain ⟨ys, hys, hyp⟩ := ih j (by omega) c hj hc
          refine ⟨xs ++ ys, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact hxs x h
            · exact hys x h
          · rw [List.prod_append, hxp, hyp, hbc]
    intro hna
    obtain ⟨d, hd⟩ := hdeg a ha
    exact key d a hd hna
  · obtain ⟨d, hd⟩ := hdeg a ha
    refine ⟨d, fun xs hxs hprod => ?_⟩
    obtain ⟨e, he, hl⟩ := hlist xs hxs
    rw [hprod] at he
    have := huniq a d e hd he
    omega

