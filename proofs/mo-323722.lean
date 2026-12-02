import OMAStatements.S_mo_323722
import Mathlib

theorem OMA.aux_323722 (s : Multiset (ℤ × ℤ)) (h : ∀ d ∈ s, d.1 ≤ d.2) :
    (Multiset.card s : ℤ) ≤ (s.map (fun d => d.2 - d.1 + 1)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    push_cast
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_323722.main := by
  intro n hn m
  constructor
  · rintro ⟨s, hs, hle, hsum⟩
    have h := OMA.aux_323722 s hle
    rw [hsum, hs] at h
    have hmn : m ≤ n := by exact_mod_cast h
    refine ⟨?_, hmn⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [Multiset.card_eq_zero] at hs
      subst hs
      simp at hsum
      omega
    · exact h0
  · rintro ⟨h1, h2⟩
    refine ⟨((0 : ℤ), ((n : ℤ) - m)) ::ₘ Multiset.replicate (m - 1) ((0 : ℤ), (0 : ℤ)), ?_, ?_, ?_⟩
    · simp
      omega
    · intro d hd
      rw [Multiset.mem_cons] at hd
      rcases hd with hd | hd
      · subst hd
        simp
        exact_mod_cast h2
      · have := Multiset.eq_of_mem_replicate hd
        subst this
        simp
    · simp [Multiset.map_replicate, Multiset.sum_replicate]
      push_cast [Nat.cast_sub h1]
      ring
