import OMAStatements.S_mo_116789

theorem OMA.zero_one_aux (t : Multiset ℤ) (h : ∀ x ∈ t, x = 0 ∨ x = 1) :
    t.sum = (Multiset.count 1 t : ℤ) ∧
      Multiset.card t = Multiset.count 0 t + Multiset.count 1 t := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    obtain ⟨h1, h2⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rcases h x (Multiset.mem_cons_self x t) with rfl | rfl
    · constructor
      · simp only [Multiset.sum_cons, zero_add,
          Multiset.count_cons_of_ne (show (1 : ℤ) ≠ 0 by norm_num)]
        exact h1
      · simp only [Multiset.card_cons, Multiset.count_cons_self,
          Multiset.count_cons_of_ne (show (1 : ℤ) ≠ 0 by norm_num)]
        omega
    · constructor
      · simp only [Multiset.sum_cons, Multiset.count_cons_self]
        rw [h1]
        push_cast
        ring
      · simp only [Multiset.card_cons, Multiset.count_cons_self,
          Multiset.count_cons_of_ne (show (0 : ℤ) ≠ 1 by norm_num)]
        omega

theorem OMA.core_aux (n a b : ℕ) (ha : a < n) (hb : b < n) (t : Multiset ℤ)
    (ht : t ≤ Multiset.replicate a 0 + Multiset.replicate b 1)
    (hc : Multiset.card t = n) : ¬ (n : ℤ) ∣ t.sum := by
  have hmem : ∀ x ∈ t, x = 0 ∨ x = 1 := by
    intro x hx
    have hx' := Multiset.mem_of_le ht hx
    rw [Multiset.mem_add] at hx'
    rcases hx' with h | h
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
  obtain ⟨hs, hcard⟩ := OMA.zero_one_aux t hmem
  have h0 : Multiset.count 0 t ≤ a := by
    have h := Multiset.count_le_of_le (0 : ℤ) ht
    simpa [Multiset.count_replicate] using h
  have h1 : Multiset.count 1 t ≤ b := by
    have h := Multiset.count_le_of_le (1 : ℤ) ht
    simpa [Multiset.count_replicate] using h
  rw [hs]
  intro hd
  have hd' : n ∣ Multiset.count 1 t := by exact_mod_cast hd
  have hpos : 0 < Multiset.count 1 t := by omega
  have hle := Nat.le_of_dvd hpos hd'
  omega

theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  constructor
  · refine ⟨by omega, ?_⟩
    intro s hs
    obtain ⟨t, hts, htc, htd⟩ := Int.erdos_ginzburg_ziv (n := n) (s := s.toEnumFinset)
      (fun p => p.1 0) (by simp [hs])
    refine ⟨t.1.map Prod.fst, Multiset.map_fst_le_of_subset_toEnumFinset hts,
      by simpa using htc, ?_⟩
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have h := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0) (t.1.map Prod.fst)
    rw [Multiset.map_map] at h
    have h' : (t.1.map Prod.fst).sum 0 = ∑ p ∈ t, p.1 0 := h
    rw [h']
    exact htd
  · rintro m ⟨hm0, hm⟩
    by_contra hlt
    have hlt' : m < 2 * n - 1 := not_le.mp hlt
    obtain ⟨t, hts, htc, htd⟩ := hm
      (Multiset.replicate (min m (n - 1)) (fun _ => 0) +
        Multiset.replicate (m - min m (n - 1)) (fun _ => 1))
      (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)
    have hle : t.map (fun f : Fin 1 → ℤ => f 0) ≤
        Multiset.replicate (min m (n - 1)) 0 + Multiset.replicate (m - min m (n - 1)) 1 := by
      have h := Multiset.map_le_map (f := fun f : Fin 1 → ℤ => f 0) hts
      simpa using h
    have hsum : (t.map (fun f : Fin 1 → ℤ => f 0)).sum = t.sum 0 :=
      (map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0) t).symm
    refine OMA.core_aux n (min m (n - 1)) (m - min m (n - 1)) (by omega) (by omega) _ hle
      (by simpa using htc) ?_
    rw [hsum]
    exact htd 0
