import OMAStatements.S_arxiv_2312_12779
import Mathlib

open OMA.S_arxiv_2312_12779

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  set N2 : ℤ := ((N ^ 2 : ℕ) : ℤ) with hN2
  have hN2' : N2 = (N : ℤ) ^ 2 := by rw [hN2]; push_cast; ring
  set S : Finset (ℤ × ℤ × ℤ) :=
    ((Finset.Ico 0 (N : ℤ)) ×ˢ (Finset.Ico 0 N2) ×ˢ (Finset.Ico 0 (N : ℤ))).filter
      (fun t => t.2.1 + (t.2.2 - t.1) ^ 2 < N2) with hS
  have hcard : (incidences N).card = S.card := by
    refine Finset.card_bij (fun p _ => (p.1.1, p.1.2, p.2.1)) ?_ ?_ ?_
    · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ hp
      simp only [incidences, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩, h9⟩ := hp
      refine ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩, ?_⟩
      linarith
    · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ hp ⟨⟨x1', y1'⟩, ⟨x2', y2'⟩⟩ hp' h
      simp only [incidences, Finset.mem_filter] at hp hp'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have : y2 = y2' := by linarith [hp.2, hp'.2]
      rw [this]
    · rintro ⟨x1, y1, x2⟩ ht
      simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
      obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩, h7⟩ := ht
      refine ⟨((x1, y1), (x2, y1 + (x2 - x1) ^ 2)), ?_, rfl⟩
      simp only [incidences, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      refine ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, by positivity, h7⟩, by ring⟩
  rw [hcard]
  constructor
  · rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    set M : ℤ := ((N : ℤ) + 1) / 2 with hM
    have hM1 : (N : ℤ) ≤ 2 * M := by omega
    have hM2 : 2 * M ≤ (N : ℤ) + 1 := by omega
    have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hpos
    set T : Finset (ℤ × ℤ × ℤ) :=
      (Finset.Ico 0 M) ×ˢ (Finset.Ico 0 (N2 - (M - 1) ^ 2)) ×ˢ (Finset.Ico 0 M) with hT
    have hsub : T ⊆ S := by
      rintro ⟨x1, y1, x2⟩ ht
      simp only [hT, Finset.mem_product, Finset.mem_Ico] at ht
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := ht
      simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      have hsq : (x2 - x1) ^ 2 ≤ (M - 1) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      refine ⟨⟨⟨h1, by linarith⟩, ⟨h3, ?_⟩, h5, by linarith⟩, by linarith⟩
      nlinarith [sq_nonneg (M - 1)]
    have hTc : (T.card : ℤ) = M * (N2 - (M - 1) ^ 2) * M := by
      have e1 : 0 ≤ M := by omega
      have e2 : 0 ≤ N2 - (M - 1) ^ 2 := by
        rw [hN2']; nlinarith
      simp only [hT, Finset.card_product, Int.card_Ico, sub_zero]
      push_cast
      rw [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e2]
      ring
    have hle := Finset.card_le_card hsub
    have key : ((N ^ 4 : ℕ) : ℤ) ≤ 8 * (T.card : ℤ) := by
      rw [hTc, hN2']
      push_cast
      have h4M : (N : ℤ) ^ 2 ≤ 4 * M ^ 2 := by nlinarith
      have h4X : 3 * (N : ℤ) ^ 2 ≤ 4 * ((N : ℤ) ^ 2 - (M - 1) ^ 2) := by nlinarith
      nlinarith [mul_le_mul h4M h4X (by positivity) (by positivity)]
    have : ((N ^ 4 : ℕ) : ℤ) ≤ 8 * (S.card : ℤ) := by
      have : (T.card : ℤ) ≤ S.card := by exact_mod_cast hle
      linarith
    exact_mod_cast this
  · calc S.card ≤ ((Finset.Ico 0 (N : ℤ)) ×ˢ (Finset.Ico 0 N2) ×ˢ (Finset.Ico 0 (N : ℤ))).card :=
          Finset.card_filter_le _ _
      _ = N ^ 4 := by
          simp only [Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast, hN2]
          ring
