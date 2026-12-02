import OMAStatements.S_mo_116789
import Mathlib

open OMA.S_mo_116789

lemma OMA.mem_aux (n : ℕ) (hn : 0 < n) : Forces n 1 (2 * n - 1) := by
  classical
  intro s hs
  obtain ⟨t, hts, htc, htd⟩ := Int.erdos_ginzburg_ziv (s := s.toEnumFinset) (n := n)
    (fun p => p.1 0) (by rw [Multiset.card_toEnumFinset]; simp [hs])
  refine ⟨t.val.map Prod.fst, ?_, ?_, ?_⟩
  · calc t.val.map Prod.fst ≤ (s.toEnumFinset).val.map Prod.fst :=
          Multiset.map_le_map (Multiset.le_iff_subset t.nodup |>.mpr hts)
      _ = s := Multiset.map_toEnumFinset_fst s
  · simpa using htc
  · intro i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    have := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0) (t.val.map Prod.fst)
    simp only [Pi.evalAddMonoidHom_apply, Multiset.map_map, Function.comp_def] at this
    rw [this]
    exact htd

lemma OMA.lb_aux (n : ℕ) (hn : 0 < n) (m : ℕ) (hm : 0 < m) (hF : Forces n 1 m) : 2 * n - 1 ≤ m := by
  by_contra hlt
  by_cases hmn : m < n
  · obtain ⟨t, hts, htc, -⟩ := hF (Multiset.replicate m 0) (by simp)
    have := Multiset.card_le_card hts
    simp at this
    omega
  · have hmn := not_lt.mp hmn
    set s : Multiset (Fin 1 → ℤ) := Multiset.replicate (n - 1) 0 + Multiset.replicate (m - n + 1) (fun _ => 1)
      with hs
    obtain ⟨t, hts, htc, htd⟩ := hF s (by simp [hs]; omega)
    have hz : ∀ x ∈ t, x = 0 ∨ x = (fun _ => 1) := by
      intro x hx
      have := Multiset.mem_of_le hts hx
      rw [hs, Multiset.mem_add] at this
      rcases this with h | h
      · exact Or.inl (Multiset.eq_of_mem_replicate h)
      · exact Or.inr (Multiset.eq_of_mem_replicate h)
    have hsplit := Multiset.filter_add_not (fun x : Fin 1 → ℤ => x = 0) t
    have hu : Multiset.card (t.filter (fun x : Fin 1 → ℤ => x = 0)) ≤ n - 1 := by
      have := Multiset.card_le_card (Multiset.monotone_filter_left (p := fun x : Fin 1 → ℤ => x = 0) hts)
      have e : Multiset.card (s.filter (fun x : Fin 1 → ℤ => x = 0)) = n - 1 := by
        rw [hs, Multiset.filter_add]
        have h1 : (Multiset.replicate (m - n + 1) (fun _ : Fin 1 => (1 : ℤ))).filter (fun x : Fin 1 → ℤ => x = 0) = 0 := by
          apply Multiset.filter_eq_nil.mpr
          intro x hx
          rw [Multiset.eq_of_mem_replicate hx]
          intro h
          have := congrFun h 0
          simp at this
        rw [h1, Multiset.filter_eq_self.mpr (fun x hx => Multiset.eq_of_mem_replicate hx)]
        simp
      omega
    have hw : Multiset.card (t.filter (fun x : Fin 1 → ℤ => ¬ x = 0)) ≤ m - n + 1 := by
      have := Multiset.card_le_card (Multiset.monotone_filter_left (p := fun x : Fin 1 → ℤ => ¬ x = 0) hts)
      have e : Multiset.card (s.filter (fun x : Fin 1 → ℤ => ¬ x = 0)) = m - n + 1 := by
        rw [hs, Multiset.filter_add]
        have h1 : (Multiset.replicate (n - 1) (0 : Fin 1 → ℤ)).filter (fun x : Fin 1 → ℤ => ¬ x = 0) = 0 := by
          apply Multiset.filter_eq_nil.mpr
          intro x hx
          rw [Multiset.eq_of_mem_replicate hx]
          simp
        have h2 : (Multiset.replicate (m - n + 1) (fun _ : Fin 1 => (1 : ℤ))).filter (fun x : Fin 1 → ℤ => ¬ x = 0) = Multiset.replicate (m - n + 1) (fun _ : Fin 1 => (1 : ℤ)) := by
          apply Multiset.filter_eq_self.mpr
          intro x hx
          rw [Multiset.eq_of_mem_replicate hx]
          intro h
          have := congrFun h 0
          simp at this
        rw [h1, h2]
        simp
      omega
    have hcard : Multiset.card (t.filter (fun x : Fin 1 → ℤ => x = 0)) +
        Multiset.card (t.filter (fun x : Fin 1 → ℤ => ¬ x = 0)) = n := by
      rw [← htc, ← Multiset.card_add, hsplit]
    have hwpos : 0 < Multiset.card (t.filter (fun x : Fin 1 → ℤ => ¬ x = 0)) := by omega
    have hu0 : (t.filter (fun x : Fin 1 → ℤ => x = 0)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      exact (Multiset.mem_filter.mp hx).2
    have hw1 : t.filter (fun x : Fin 1 → ℤ => ¬ x = 0) =
        Multiset.replicate (Multiset.card (t.filter (fun x : Fin 1 → ℤ => ¬ x = 0))) (fun _ => (1 : ℤ)) := by
      apply Multiset.eq_replicate.mpr
      refine ⟨rfl, fun x hx => ?_⟩
      obtain ⟨hxt, hx0⟩ := Multiset.mem_filter.mp hx
      rcases hz x hxt with h | h
      · exact absurd h hx0
      · exact h
    have hd := htd 0
    rw [← hsplit, Multiset.sum_add, hu0, zero_add, hw1] at hd
    simp at hd
    have := Int.le_of_dvd (by exact_mod_cast hwpos) hd
    omega

theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  refine ⟨⟨by omega, OMA.mem_aux n hn⟩, fun m ⟨hm, hF⟩ => OMA.lb_aux n hn m hm hF⟩
