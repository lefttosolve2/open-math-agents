import OMAStatements.S_mo_117562
import Mathlib.Tactic

/-!
# Proof of mo-117562

Proves `OMA.S_mo_117562.main` for the transposition graphs `G_2 ≃ K_2` and `G_3 ≃ K_{3,3}`
by explicitly enumerating the 2 permutations of `Fin 2` and the 6 permutations of `Fin 3`
(via `Equiv.ext` and injectivity on `s 0, s 1, s 2`) and evaluating `Equiv.Perm.sign`
on `1` and products of `Equiv.swap`.
-/

namespace OMA.Proof.mo_117562

open OMA.S_mo_117562

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma perm2_cases (s : Equiv.Perm (Fin 2)) : s = 1 ∨ s = Equiv.swap 0 1 := by
  rcases fin2_cases (s 0) with h0 | h0
  · left
    ext x
    fin_cases x
    · simp [h0]
    · have hne : s 1 ≠ s 0 := s.injective.ne (by decide)
      rw [h0] at hne
      rcases fin2_cases (s 1) with h1 | h1
      · exact absurd h1 hne
      · simp [h1]
  · right
    ext x
    fin_cases x
    · simp [h0]
    · have hne : s 1 ≠ s 0 := s.injective.ne (by decide)
      rw [h0] at hne
      rcases fin2_cases (s 1) with h1 | h1
      · simp [h1]
      · exact absurd h1 hne

private lemma perm3_cases (s : Equiv.Perm (Fin 3)) :
    s = 1 ∨ s = Equiv.swap 0 1 ∨ s = Equiv.swap 0 2 ∨ s = Equiv.swap 1 2 ∨
    s = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ s = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  have h01 : s 0 ≠ s 1 := s.injective.ne (by decide)
  have h02 : s 0 ≠ s 2 := s.injective.ne (by decide)
  have h12 : s 1 ≠ s 2 := s.injective.ne (by decide)
  rcases fin3_cases (s 0) with hs0 | hs0 | hs0 <;>
    rcases fin3_cases (s 1) with hs1 | hs1 | hs1 <;>
    rcases fin3_cases (s 2) with hs2 | hs2 | hs2 <;>
    simp only [hs0, hs1, hs2, ne_eq, not_true_eq_false] at h01 h02 h12 <;>
    try contradiction
  · left; ext x; fin_cases x <;> simp [hs0, hs1, hs2]
  · right; right; right; left; ext x; fin_cases x <;> simp [hs0, hs1, hs2, Equiv.swap_apply_def]
  · right; left; ext x; fin_cases x <;> simp [hs0, hs1, hs2, Equiv.swap_apply_def]
  · right; right; right; right; left; ext x; fin_cases x <;>
      simp [hs0, hs1, hs2, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  · right; right; right; right; right; ext x; fin_cases x <;>
      simp [hs0, hs1, hs2, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  · right; right; left; ext x; fin_cases x <;> simp [hs0, hs1, hs2, Equiv.swap_apply_def]

end OMA.Proof.mo_117562

open OMA.Proof.mo_117562 OMA.S_mo_117562 in
theorem OMA.solution : type_of% @OMA.S_mo_117562.main := by
  have hsw01 : (Equiv.swap (0 : Fin 3) 1).sign = -1 := Equiv.Perm.sign_swap (by decide)
  have hsw02 : (Equiv.swap (0 : Fin 3) 2).sign = -1 := Equiv.Perm.sign_swap (by decide)
  have hsw12 : (Equiv.swap (1 : Fin 3) 2).sign = -1 := Equiv.Perm.sign_swap (by decide)
  have hc1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).sign = 1 := by
    simp [Equiv.Perm.sign_mul, hsw01, hsw12]
  have hc2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).sign = 1 := by
    simp [Equiv.Perm.sign_mul, hsw01, hsw12]
  have hne_sign : ∀ {a b : Equiv.Perm (Fin 3)}, a.sign ≠ b.sign → a ≠ b :=
    fun h hEq => h (congrArg Equiv.Perm.sign hEq)
  have h1c1 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 := by
    intro h; have := congrArg (fun p => p 0) h; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at this
  have h1c2 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
    intro h; have := congrArg (fun p => p 0) h; simp [Equiv.Perm.mul_apply] at this
  have hc12 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
    intro h; have := congrArg (fun p => p 0) h; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at this
  have hsw01_02 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2 := by
    intro h; have := congrArg (fun p => p 0) h; simp at this
  have hsw01_12 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 := by
    intro h; have := congrArg (fun p => p 0) h; simp [Equiv.swap_apply_def] at this
  have hsw02_12 : Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 1 2 := by
    intro h; have := congrArg (fun p => p 0) h; simp [Equiv.swap_apply_def] at this
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Fintype.card_perm, Fintype.card_fin]; decide
  · intro s t
    rcases perm2_cases s with rfl | rfl <;> rcases perm2_cases t with rfl | rfl
    · constructor
      · rintro ⟨i, j, hij, heq⟩
        have hev : (1 : Equiv.Perm (Fin 2)).sign = (Equiv.swap i j).sign := by
          simpa using congrArg Equiv.Perm.sign heq
        rw [Equiv.Perm.sign_one, Equiv.Perm.sign_swap hij] at hev
        norm_num at hev
      · intro h; exact absurd rfl h
    · constructor
      · intro _ h; have := congrArg (fun p => p 0) h; simp at this
      · intro _; exact ⟨0, 1, by decide, by simp⟩
    · constructor
      · intro _ h; have := congrArg (fun p => p 0) h; simp at this
      · intro _; exact ⟨0, 1, by decide, by simp⟩
    · constructor
      · rintro ⟨i, j, hij, heq⟩
        have hev := congrArg Equiv.Perm.sign heq
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij] at hev
        have hs : (Equiv.swap (0 : Fin 2) 1).sign = -1 := Equiv.Perm.sign_swap (by decide)
        rw [hs] at hev
        norm_num at hev
      · intro h; exact absurd rfl h
  · have hfilt : (Finset.univ.filter (fun s : Equiv.Perm (Fin 3) => Equiv.Perm.sign s = 1)) =
        {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases perm3_cases s with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · constructor
        · intro h; rw [hsw01] at h; exact absurd h (by decide)
        · rintro (h | h | h)
          · exact absurd h (hne_sign (by rw [Equiv.Perm.sign_one, hsw01]; decide))
          · exact absurd h (hne_sign (by rw [hsw01, hc1]; decide))
          · exact absurd h (hne_sign (by rw [hsw01, hc2]; decide))
      · constructor
        · intro h; rw [hsw02] at h; exact absurd h (by decide)
        · rintro (h | h | h)
          · exact absurd h (hne_sign (by rw [Equiv.Perm.sign_one, hsw02]; decide))
          · exact absurd h (hne_sign (by rw [hsw02, hc1]; decide))
          · exact absurd h (hne_sign (by rw [hsw02, hc2]; decide))
      · constructor
        · intro h; rw [hsw12] at h; exact absurd h (by decide)
        · rintro (h | h | h)
          · exact absurd h (hne_sign (by rw [Equiv.Perm.sign_one, hsw12]; decide))
          · exact absurd h (hne_sign (by rw [hsw12, hc1]; decide))
          · exact absurd h (hne_sign (by rw [hsw12, hc2]; decide))
      · simp [hc1]
      · simp [hc2]
    rw [hfilt, Finset.card_insert_of_notMem (by simp [h1c1, h1c2]),
      Finset.card_insert_of_notMem (by simp [hc12]), Finset.card_singleton]
  · have hfilt : (Finset.univ.filter (fun s : Equiv.Perm (Fin 3) => Equiv.Perm.sign s = -1)) =
        {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases perm3_cases s with rfl | rfl | rfl | rfl | rfl | rfl
      · constructor
        · intro h; rw [Equiv.Perm.sign_one] at h; exact absurd h (by decide)
        · rintro (h | h | h)
          · exact absurd h (hne_sign (by rw [Equiv.Perm.sign_one, hsw01]; decide))
          · exact absurd h (hne_sign (by rw [Equiv.Perm.sign_one, hsw02]; decide))
          · exact absurd h (hne_sign (by rw [Equiv.Perm.sign_one, hsw12]; decide))
      · simp [hsw01]
      · simp [hsw02]
      · simp [hsw12]
      · constructor
        · intro h; rw [hc1] at h; exact absurd h (by decide)
        · rintro (h | h | h)
          · exact absurd h (hne_sign (by rw [hc1, hsw01]; decide))
          · exact absurd h (hne_sign (by rw [hc1, hsw02]; decide))
          · exact absurd h (hne_sign (by rw [hc1, hsw12]; decide))
      · constructor
        · intro h; rw [hc2] at h; exact absurd h (by decide)
        · rintro (h | h | h)
          · exact absurd h (hne_sign (by rw [hc2, hsw01]; decide))
          · exact absurd h (hne_sign (by rw [hc2, hsw02]; decide))
          · exact absurd h (hne_sign (by rw [hc2, hsw12]; decide))
    rw [hfilt, Finset.card_insert_of_notMem (by simp [hsw01_02, hsw01_12]),
      Finset.card_insert_of_notMem (by simp [hsw02_12]), Finset.card_singleton]
  · intro s t
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> rw [h] <;> decide
    · intro hneq
      rcases perm3_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases perm3_cases t with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Equiv.Perm.sign_one, hsw01, hsw02, hsw12, hc1, hc2, ne_eq,
          not_true_eq_false] at hneq <;>
        try contradiction
      · exact ⟨0, 1, by decide, by simp⟩
      · exact ⟨0, 2, by decide, by simp⟩
      · exact ⟨1, 2, by decide, by simp⟩
      · exact ⟨0, 1, by decide, by simp⟩
      · exact ⟨1, 2, by decide, by ext x; fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
      · exact ⟨0, 2, by decide, by ext x; fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
      · exact ⟨0, 2, by decide, by simp⟩
      · exact ⟨0, 1, by decide, by ext x; fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
      · exact ⟨1, 2, by decide, by ext x; fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
      · exact ⟨1, 2, by decide, by simp⟩
      · exact ⟨0, 2, by decide, by ext x; fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
      · exact ⟨0, 1, by decide, by ext x; fin_cases x <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]⟩
      · exact ⟨1, 2, by decide, by ext x; fin_cases x <;> simp [Equiv.swap_apply_def]⟩
      · exact ⟨0, 1, by decide, by ext x; fin_cases x <;> simp [Equiv.swap_apply_def]⟩
      · exact ⟨0, 2, by decide, by ext x; fin_cases x <;> simp [Equiv.swap_apply_def]⟩
      · exact ⟨0, 2, by decide, by ext x; fin_cases x <;> simp [Equiv.swap_apply_def]⟩
      · exact ⟨1, 2, by decide, by ext x; fin_cases x <;> simp [Equiv.swap_apply_def]⟩
      · exact ⟨0, 1, by decide, by ext x; fin_cases x <;> simp [Equiv.swap_apply_def]⟩
