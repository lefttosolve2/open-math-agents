import OMAStatements.S_arxiv_2312_12779
import Mathlib

open OMA.S_arxiv_2312_12779

theorem OMA.upperB (N : ℕ) : (incidences N).card ≤ N ^ 4 := by
  have h1 : (incidences N).card ≤ (grid N ×ˢ Finset.Ico (0:ℤ) N).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1))
    · intro p hp
      simp only [incidences, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hp ⊢
      tauto
    · intro p hp q hq hpq
      simp only [incidences, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hp hq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨e1, e2⟩ := hpq
      have e3 : p.2.2 = q.2.2 := by
        have := hp.2; have := hq.2; rw [e1, e2] at *; linarith
      exact Prod.ext e1 (Prod.ext e2 e3)
  have h2 : (grid N ×ˢ Finset.Ico (0:ℤ) N).card = N ^ 4 := by
    have e : ((N:ℤ)^2).toNat = N^2 := by rw [← Nat.cast_pow, Int.toNat_natCast]
    simp [grid, Finset.card_product, e]
    ring
  omega

theorem OMA.lowerB (N h k : ℕ) (hh : h ≤ N) (hk : (h - 1) ^ 2 + k ≤ N ^ 2) :
    h * h * k ≤ (incidences N).card := by
  have h1 : (Finset.range h ×ˢ Finset.range h ×ˢ Finset.range k).card ≤ (incidences N).card := by
    apply Finset.card_le_card_of_injOn
      (fun x => (((x.1 : ℤ), (x.2.2 : ℤ)), ((x.2.1 : ℤ), (x.2.2 : ℤ) + ((x.2.1 : ℤ) - x.1) ^ 2)))
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_range, Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx
      obtain ⟨ha, hb, hc⟩ := hx
      have h1 : 1 ≤ h := by omega
      have hk' : ((h:ℤ) - 1) ^ 2 + k ≤ (N:ℤ) ^ 2 := by
        have := hk
        zify [h1] at this
        exact this
      have ha' : (x.1 : ℤ) < h := by exact_mod_cast ha
      have hb' : (x.2.1 : ℤ) < h := by exact_mod_cast hb
      have hc' : (x.2.2 : ℤ) < k := by exact_mod_cast hc
      have hN : (h:ℤ) ≤ N := by exact_mod_cast hh
      have a0 : (0:ℤ) ≤ x.1 := by positivity
      have b0 : (0:ℤ) ≤ x.2.1 := by positivity
      have c0 : (0:ℤ) ≤ x.2.2 := by positivity
      have sq : ((x.2.1 : ℤ) - x.1) ^ 2 ≤ ((h:ℤ) - 1) ^ 2 := by
        apply sq_le_sq'
        · linarith
        · linarith
      have s0 := sq_nonneg ((h:ℤ) - 1)
      simp only [incidences, grid, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Set.mem_setOf_eq]
      push_cast
      refine ⟨⟨⟨⟨a0, by linarith⟩, c0, by linarith⟩, ⟨b0, by linarith⟩, by positivity, by linarith⟩, by ring⟩
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨⟨e1, e2⟩, e3, _⟩ := hxy
      have : x.1 = y.1 := by exact_mod_cast e1
      have : x.2.1 = y.2.1 := by exact_mod_cast e3
      have : x.2.2 = y.2.2 := by exact_mod_cast e2
      exact Prod.ext (by assumption) (Prod.ext (by assumption) (by assumption))
  simpa [Finset.card_product, mul_assoc] using h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  refine ⟨?_, OMA.upperB N⟩
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rcases m with _ | j
    · simp
    · have := OMA.lowerB (2 * (j + 1)) (j + 1) (3 * j ^ 2 + 8 * j + 4) (by omega)
        (by rw [Nat.add_sub_cancel]; nlinarith)
      nlinarith
  · have := OMA.lowerB (2 * m + 1) (m + 1) (3 * m ^ 2 + 4 * m + 1) (by omega)
      (by rw [Nat.add_sub_cancel]; nlinarith)
    nlinarith
