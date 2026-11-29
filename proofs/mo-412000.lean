import OMAStatements.S_mo_412000
import Mathlib

namespace OMA.P412000
open OMA.S_mo_412000

lemma bound (m n : ℕ) (h : Good m n) : n ≤ 9 * (m * m) := by
  obtain ⟨A, hA, hc, hcov⟩ := h
  have hsub : Finset.Icc 1 n ⊆ Finset.image
      (fun p : ℕ × ℕ × ℤ × ℤ => (p.2.2.1 * p.1 + p.2.2.2 * p.2.1).toNat)
      (A ×ˢ A ×ˢ ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)) := by
    intro b hb
    obtain ⟨x, hx, y, hy, l1, hl1, l2, hl2, he⟩ := hcov b hb
    rw [Finset.mem_image]
    refine ⟨(x, y, l1, l2), ?_, ?_⟩
    · simp only [Finset.mem_product]; exact ⟨hx, hy, hl1, hl2⟩
    · simp only; rw [← he]; simp
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := A ×ˢ A ×ˢ ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ))
      (f := fun p : ℕ × ℕ × ℤ × ℤ => (p.2.2.1 * p.1 + p.2.2.2 * p.2.1).toNat)
  simp only [Finset.card_product, Nat.card_Icc, hc] at h1 h2
  have : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
  rw [this] at h2
  calc n ≤ m * (m * (3 * 3)) := by simpa using h1.trans h2
    _ = 9 * (m * m) := by ring

lemma two_no : ∀ x ∈ Finset.range 37, ∀ y ∈ Finset.range 37,
    ¬ (∀ b ∈ Finset.Icc (1 : ℕ) 7, ∃ x' ∈ ({x, y} : Finset ℕ), ∃ y' ∈ ({x, y} : Finset ℕ),
      ∃ l1 ∈ ({-1, 0, 1} : Finset ℤ), ∃ l2 ∈ ({-1, 0, 1} : Finset ℤ),
        (b : ℤ) = l1 * x' + l2 * y') := by decide +kernel

lemma one_no : ∀ x ∈ Finset.range 10,
    ¬ (∀ b ∈ Finset.Icc (1 : ℕ) 3, ∃ x' ∈ ({x} : Finset ℕ), ∃ y' ∈ ({x} : Finset ℕ),
      ∃ l1 ∈ ({-1, 0, 1} : Finset ℤ), ∃ l2 ∈ ({-1, 0, 1} : Finset ℤ),
        (b : ℤ) = l1 * x' + l2 * y') := by decide +kernel


end OMA.P412000

open OMA.S_mo_412000 OMA.P412000

theorem OMA.solution : type_of% @OMA.S_mo_412000.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨{1}, by decide, by decide, by unfold Covers; decide⟩
  · intro n hn
    have hb := bound 1 n hn
    by_contra hlt
    obtain ⟨A, hA, hc, hcov⟩ := hn
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hc
    have hx : x ∈ Finset.range 10 := by
      have := hA (Finset.mem_singleton_self x); rw [Finset.mem_Icc] at this
      simp only [Finset.mem_range]; omega
    exact one_no x hx (fun b hb' => hcov b (by simp only [Finset.mem_Icc] at hb' ⊢; omega))
  · exact ⟨{2, 3}, by decide, by decide, by unfold Covers; decide⟩
  · intro n hn
    have hb := bound 2 n hn
    by_contra hlt
    obtain ⟨A, hA, hc, hcov⟩ := hn
    obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 hc
    have hx : x ∈ Finset.range 37 := by
      have := hA (by simp : x ∈ ({x, y} : Finset ℕ)); rw [Finset.mem_Icc] at this
      simp only [Finset.mem_range]; omega
    have hy : y ∈ Finset.range 37 := by
      have := hA (by simp : y ∈ ({x, y} : Finset ℕ)); rw [Finset.mem_Icc] at this
      simp only [Finset.mem_range]; omega
    exact two_no x hx y hy (fun b hb' => hcov b (by simp only [Finset.mem_Icc] at hb' ⊢; omega))
