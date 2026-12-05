import OMAStatements.S_arxiv_2312_12779
import Mathlib

open OMA.S_arxiv_2312_12779 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  have hcast : ((N ^ 2 : ℕ) : ℤ) = (N : ℤ) ^ 2 := by push_cast; ring
  have hN0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
  have hmem : ∀ p : (ℤ × ℤ) × (ℤ × ℤ), p ∈ incidences N ↔
      ((0 ≤ p.1.1 ∧ p.1.1 < (N : ℤ)) ∧ (0 ≤ p.1.2 ∧ p.1.2 < (N : ℤ) ^ 2)) ∧
      ((0 ≤ p.2.1 ∧ p.2.1 < (N : ℤ)) ∧ (0 ≤ p.2.2 ∧ p.2.2 < (N : ℤ) ^ 2)) ∧
      p.2.2 - p.1.2 = (p.2.1 - p.1.1) ^ 2 := by
    intro p
    simp only [incidences, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, hcast]
    tauto
  constructor
  · obtain ⟨h, hh⟩ : ∃ h : ℕ, h = (N + 1) / 2 := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (N ^ 2 + 1) / 2 := ⟨_, rfl⟩
    have hh1 : N ≤ 2 * h := by omega
    have hh2 : 2 * h ≤ N + 1 := by omega
    have hk1 : N ^ 2 ≤ 2 * k := by omega
    have hk2 : 2 * k ≤ N ^ 2 + 1 := by omega
    have hh2z : 2 * (h : ℤ) ≤ (N : ℤ) + 1 := by exact_mod_cast hh2
    have hk2z : 2 * (k : ℤ) ≤ (N : ℤ) ^ 2 + 1 := by exact_mod_cast hk2
    have hcard : ((Finset.Ico (0 : ℤ) h) ×ˢ (Finset.Ico (0 : ℤ) h) ×ˢ
        (Finset.Ico (0 : ℤ) k)).card ≤ (incidences N).card := by
      apply Finset.card_le_card_of_injOn
        (fun t : ℤ × ℤ × ℤ => ((t.1, t.2.2), (t.2.1, t.2.2 + (t.2.1 - t.1) ^ 2)))
      · rintro ⟨x1, x2, y1⟩ ht
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at ht
        obtain ⟨⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩, hy1a, hy1b⟩ := ht
        show ((x1, y1), (x2, y1 + (x2 - x1) ^ 2)) ∈ incidences N
        rw [hmem]
        dsimp only
        have hsq : (2 * (x2 - x1)) ^ 2 ≤ ((N : ℤ) - 1) ^ 2 := by
          apply sq_le_sq' <;> linarith
        refine ⟨⟨⟨hx1a, by linarith⟩, hy1a, by linarith⟩,
          ⟨⟨hx2a, by linarith⟩, by nlinarith [sq_nonneg (x2 - x1)], ?_⟩, by ring⟩
        nlinarith [hsq, sq_nonneg (N : ℤ)]
      · rintro ⟨x1, x2, y1⟩ _ ⟨x1', x2', y1'⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl, _⟩ := heq
        rfl
    have hT : ((Finset.Ico (0 : ℤ) h) ×ˢ (Finset.Ico (0 : ℤ) h) ×ˢ
        (Finset.Ico (0 : ℤ) k)).card = h * (h * k) := by
      rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico]
      simp
    rw [hT] at hcard
    calc N ^ 4 = N * (N * N ^ 2) := by ring
      _ ≤ (2 * h) * ((2 * h) * (2 * k)) := Nat.mul_le_mul hh1 (Nat.mul_le_mul hh1 hk1)
      _ = 8 * (h * (h * k)) := by ring
      _ ≤ 8 * (incidences N).card := Nat.mul_le_mul_left 8 hcard
  · have hcard : (incidences N).card ≤ ((Finset.Ico (0 : ℤ) N) ×ˢ (Finset.Ico (0 : ℤ) N) ×ˢ
        (Finset.Ico (0 : ℤ) ((N ^ 2 : ℕ) : ℤ))).card := by
      apply Finset.card_le_card_of_injOn
        (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1.1, p.2.1, p.1.2))
      · intro p hp
        have hp' := (hmem p).1 hp
        show (p.1.1, p.2.1, p.1.2) ∈ (Finset.Ico (0 : ℤ) N) ×ˢ (Finset.Ico (0 : ℤ) N) ×ˢ
          (Finset.Ico (0 : ℤ) ((N ^ 2 : ℕ) : ℤ))
        simp only [Finset.mem_product, Finset.mem_Ico, hcast]
        tauto
      · intro p hp q hq heq
        have hp' := (hmem p).1 hp
        have hq' := (hmem q).1 hq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨e1, e2, e3⟩ := heq
        have e4 : p.2.2 = q.2.2 := by
          have a := hp'.2.2
          have b := hq'.2.2
          rw [e1, e2, e3] at a
          linarith
        exact Prod.ext (Prod.ext e1 e3) (Prod.ext e2 e4)
    have hT : ((Finset.Ico (0 : ℤ) N) ×ˢ (Finset.Ico (0 : ℤ) N) ×ˢ
        (Finset.Ico (0 : ℤ) ((N ^ 2 : ℕ) : ℤ))).card = N * (N * N ^ 2) := by
      rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico]
      simp only [sub_zero, Int.toNat_natCast]
    rw [hT] at hcard
    calc (incidences N).card ≤ N * (N * N ^ 2) := hcard
      _ = N ^ 4 := by ring
