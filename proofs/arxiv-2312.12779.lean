import OMAStatements.S_arxiv_2312_12779
import Mathlib

/-!
Upper bound: an incidence is determined by `(x, y, x')`, since `y' = y + (x' - x) ^ 2`, so the
map `((x, y), (x', y')) ↦ (x, y, x')` injects the incidences into a box with `N ^ 4` points.
Lower bound: with `h = (N + 1) / 2` and `M = N ^ 2 - (h - 1) ^ 2`, every triple `(x, x', y)`
in `[0, h) × [0, h) × [0, M)` gives the incidence `((x, y), (x', y + (x' - x) ^ 2))`, and these
are distinct; finally `N ^ 4 ≤ 8 * h ^ 2 * M` since `N ≤ 2 h` and `2 (h - 1) < N`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  have hmem : ∀ p : (ℤ × ℤ) × (ℤ × ℤ), p ∈ OMA.S_arxiv_2312_12779.incidences N ↔
      (((0 ≤ p.1.1 ∧ p.1.1 < N) ∧ (0 ≤ p.1.2 ∧ p.1.2 < (N : ℤ) ^ 2)) ∧
      ((0 ≤ p.2.1 ∧ p.2.1 < N) ∧ (0 ≤ p.2.2 ∧ p.2.2 < (N : ℤ) ^ 2))) ∧
      p.2.2 - p.1.2 = (p.2.1 - p.1.1) ^ 2 := by
    intro p
    simp only [OMA.S_arxiv_2312_12779.incidences, OMA.S_arxiv_2312_12779.grid,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Nat.cast_pow]
  have hup : (OMA.S_arxiv_2312_12779.incidences N).card ≤ N ^ 4 := by
    have h1 := Finset.card_le_card_of_injOn (s := OMA.S_arxiv_2312_12779.incidences N)
      (t := Finset.Ico 0 (N : ℤ) ×ˢ Finset.Ico 0 ((N ^ 2 : ℕ) : ℤ) ×ˢ Finset.Ico 0 (N : ℤ))
      (fun p => (p.1.1, p.1.2, p.2.1)) (fun p hp => by
        rw [Finset.mem_coe, hmem] at hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Nat.cast_pow]
        exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2.1⟩)
      (fun p hp q hq hpq => by
        rw [Finset.mem_coe, hmem] at hp hq
        obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
        obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := q
        simp only [Prod.mk.injEq] at hpq hp hq
        obtain ⟨rfl, rfl, rfl⟩ := hpq
        have : d = d' := by linarith [hp.2, hq.2]
        rw [this])
    simp only [Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast] at h1
    exact h1.trans (le_of_eq (by ring))
  refine ⟨?_, hup⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  set h := (N + 1) / 2 with hh
  have hh1 : N ≤ 2 * h := by omega
  have hh2 : 2 * h ≤ N + 1 := by omega
  have hh3 : 1 ≤ h := by omega
  have n1 : (N : ℤ) ≤ 2 * h := by exact_mod_cast hh1
  have n2 : 2 * (h : ℤ) ≤ N + 1 := by exact_mod_cast hh2
  have n3 : (1 : ℤ) ≤ h := by exact_mod_cast hh3
  have n0 : (0 : ℤ) ≤ N := by positivity
  set n : ℤ := (N : ℤ) with hn
  set k : ℤ := (h : ℤ) with hk
  set Mz : ℤ := n ^ 2 - (k - 1) ^ 2 with hMz
  have hA : 0 ≤ 4 * k ^ 2 - n ^ 2 := by nlinarith
  have hB : 4 * (k - 1) ^ 2 ≤ n ^ 2 := by nlinarith
  have hC : 0 ≤ n ^ 2 - 2 * (k - 1) ^ 2 := by nlinarith [sq_nonneg (k - 1)]
  have hMz0 : 0 ≤ Mz := by nlinarith [sq_nonneg (k - 1)]
  have h2 := Finset.card_le_card_of_injOn (t := OMA.S_arxiv_2312_12779.incidences N)
    (s := Finset.Ico 0 k ×ˢ Finset.Ico 0 k ×ˢ Finset.Ico 0 Mz)
    (fun q => ((q.1, q.2.2), (q.2.1, q.2.2 + (q.2.1 - q.1) ^ 2))) (fun q hq => by
      obtain ⟨x, x', y⟩ := q
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at hq
      obtain ⟨⟨hx0, hx1⟩, ⟨hx'0, hx'1⟩, ⟨hy0, hy1⟩⟩ := hq
      rw [Finset.mem_coe, hmem]
      dsimp only
      have hd : (x' - x) ^ 2 ≤ (k - 1) ^ 2 := by
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ k - 1 - (x' - x) by linarith)
          (show (0 : ℤ) ≤ k - 1 + (x' - x) by linarith)]
      refine ⟨⟨⟨⟨hx0, by linarith⟩, ⟨hy0, by linarith [sq_nonneg (k - 1)]⟩⟩, ⟨⟨hx'0, by linarith⟩,
        ⟨by positivity, by linarith⟩⟩⟩, by ring⟩)
    (fun p _ q _ hpq => by
      obtain ⟨x, x', y⟩ := p
      obtain ⟨a, a', b⟩ := q
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := hpq
      rfl)
  simp only [Finset.card_product, Int.card_Ico, sub_zero, hk, Int.toNat_natCast] at h2
  have hc : ((N ^ 4 : ℕ) : ℤ) ≤ ((8 * (h * (h * Mz.toNat)) : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hMz0]
    nlinarith [mul_nonneg hA hMz0, mul_nonneg (sq_nonneg n) hC]
  have hc' : N ^ 4 ≤ 8 * (h * (h * Mz.toNat)) := by exact_mod_cast hc
  exact hc'.trans (Nat.mul_le_mul_left 8 h2)
