import OMAStatements.S_arxiv_2312_12779
import Mathlib

open OMA.S_arxiv_2312_12779

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  constructor
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hN2 := Nat.one_le_pow 2 N hN
    let S : Finset (ℕ × ℕ × ℕ) :=
      (Finset.range ((N + 1) / 2)) ×ˢ ((Finset.range ((N + 1) / 2)) ×ˢ (Finset.range ((N ^ 2 + 1) / 2)))
    let f : ℕ × ℕ × ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun t =>
      (((t.1 : ℤ), (t.2.2 : ℤ)),
        ((t.2.1 : ℤ), (t.2.2 : ℤ) + ((t.2.1 : ℤ) - (t.1 : ℤ)) ^ 2))
    have h_card : S.card ≤ (incidences N).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · rintro ⟨x1, x2, y1⟩ ht
        simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ht
        obtain ⟨hx1, hx2, hy1⟩ := ht
        have hd : (2 * ((x2 : ℤ) - x1)) ^ 2 ≤ ((N : ℤ) - 1) ^ 2 := sq_le_sq' (by omega) (by omega)
        have h4 : 2 * (y1 : ℤ) + 1 ≤ (N : ℤ) ^ 2 := by exact_mod_cast (show 2 * y1 + 1 ≤ N ^ 2 by omega)
        simp only [incidences, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, grid,
          Finset.mem_Ico, f]
        push_cast
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, by ring⟩ <;>
          first | omega | positivity | nlinarith [sq_nonneg (N : ℤ)]
      · rintro ⟨x1, x2, y1⟩ _ ⟨x1', x2', y1'⟩ _ h
        simp only [f, Prod.mk.injEq, Nat.cast_inj] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := h
        rfl
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (show N ≤ 2 * ((N + 1) / 2) by omega)
      (show N ≤ 2 * ((N + 1) / 2) by omega)) (show N ^ 2 ≤ 2 * ((N ^ 2 + 1) / 2) by omega)
    simp [S] at h_card
    nlinarith
  · let T := (grid N) ×ˢ (Finset.Ico (0 : ℤ) (N : ℤ))
    have h_card : (incidences N).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1)) ?_ ?_
      · intro p hp
        simp only [incidences, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, grid] at hp
        simp only [T, Finset.mem_coe, Finset.mem_product, grid]
        exact ⟨hp.1.1, hp.1.2.1⟩
      · rintro ⟨p1, p21, p22⟩ hp ⟨q1, q21, q22⟩ hq h
        simp only [incidences, Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at hp hq h
        obtain ⟨rfl, rfl⟩ := h
        have : p22 = q22 := by linarith [hp.2, hq.2]
        rw [this]
    have hT_card : T.card = N ^ 4 := by
      simp only [T, grid, Finset.card_product, Int.card_Ico, Int.toNat_natCast, sub_zero]
      ring
    linarith
