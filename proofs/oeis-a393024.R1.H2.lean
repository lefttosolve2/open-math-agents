import OMAReductions.R_oeis_a393024_R1

open OMA.S_oeis_a393024

theorem a393_ofList (L : List (ℕ × ℕ)) (hne : 0 < L.length) (hpos : ∀ p ∈ L, 0 < p.1 ∧ 1 < p.2)
    (hpw : L.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2))
    (hfirst : L[0].1 = 1 → ∀ y : ℕ, 1 < y → (∀ h1 : 1 < L.length, L[1].2 < y) → L[0].2 ≤ y) :
    IsTerm (L.map (fun p => p.1 ^ p.2)).sum := by
  refine ⟨L.length, hne, fun i => L[i.1].1, fun i => L[i.1].2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (hpos _ (List.getElem_mem _)).1
  · intro i j hij; exact (List.pairwise_iff_getElem.1 hpw i j i.2 j.2 hij).1
  · intro i j hij; exact (List.pairwise_iff_getElem.1 hpw i j i.2 j.2 hij).2
  · intro i; exact (hpos _ (List.getElem_mem _)).2
  · exact hfirst
  · exact Fin.sum_univ_fun_getElem L (fun p => p.1 ^ p.2)

theorem OMA.solution : OMA.R_oeis_a393024_R1.H2 := by
  intro r b hb hr ⟨u, l, hl, hpw, hsum⟩
  have hlt : ∀ p ∈ l, p.1 < b := by
    intro p hp
    have h1 : p.1 ^ p.2 ≤ (l.map (fun p => p.1 ^ p.2)).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩)
    have h2 : p.1 ^ 3 ≤ p.1 ^ p.2 := Nat.pow_le_pow_right (by have := (hl p hp).1; omega) (hl p hp).2
    by_contra hc
    have h3 : b ^ 3 ≤ p.1 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  set L0 := l ++ [(b, 2)] with hL0
  have hL0len : 0 < L0.length := by simp [L0]
  have hL0pos : ∀ p ∈ L0, 1 < p.1 ∧ 1 < p.2 := by
    intro p hp
    simp only [L0, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · have := hl p hp; omega
    · exact ⟨hb, by omega⟩
  have hL0pw : L0.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) := by
    rw [List.pairwise_append]
    refine ⟨hpw, by simp, ?_⟩
    intro a ha c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨hlt a ha, by have := (hl a ha).2; simp; omega⟩
  have hL0sum : (L0.map (fun p => p.1 ^ p.2)).sum = (l.map (fun p => p.1 ^ p.2)).sum + b ^ 2 := by
    simp [L0]
  fin_cases u
  · simp at hsum
    have := a393_ofList L0 hL0len (fun p hp => ⟨by have := (hL0pos p hp).1; omega, (hL0pos p hp).2⟩) hL0pw
      (fun h => by have := (hL0pos _ (List.getElem_mem hL0len)).1; omega)
    rw [hL0sum, hsum] at this
    exact this
  · simp at hsum
    set e := (L0[0]'hL0len).2 + 1 with he
    have hpos : ∀ p ∈ (1, e) :: L0, 0 < p.1 ∧ 1 < p.2 := by
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨by simp, ?_⟩
        have := (hL0pos _ (List.getElem_mem hL0len)).2
        simp only [e]; omega
      · have := hL0pos p hp; omega
    have hpw' : ((1, e) :: L0).Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) := by
      rw [List.pairwise_cons]
      refine ⟨?_, hL0pw⟩
      intro a ha
      refine ⟨(hL0pos a ha).1, ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simp only [e]; omega
      · have := (List.pairwise_iff_getElem.1 hL0pw 0 i hL0len hi h0).2
        simp only [e]; omega
    have := a393_ofList ((1, e) :: L0) (by simp) hpos hpw'
      (fun _ y _ hy => by
        have := hy (by simp; omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this ⊢
        simp only [e]; omega)
    simp only [List.map_cons, List.sum_cons] at this
    rw [hL0sum] at this
    rw [← hsum]
    simpa [Nat.add_assoc] using this
