import OMAStatements.S_arxiv_2610_40245
import Mathlib

namespace OMA.P_arxiv_2610_40245
open OMA.S_arxiv_2610_40245

theorem memS (k : ℕ) (a : ℤ) : a ∈ S k ↔ a ≠ 1 ∧ 0 ≤ a ∧ a ≤ k := by
  simp [S]

noncomputable def T (t : ℤ) : Finset ℤ := (Finset.Icc 0 t).filter (fun a => a ≠ 1 ∧ a ≠ t - 1)

theorem P_eq (m n : ℕ) (t : ℤ) (hm : t ≤ m) (hn : t ≤ n) : P m n t = (T t).card := by
  unfold P T
  apply Finset.card_bij' (fun p _ => p.1) (fun a _ => (a, t - a))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, memS] at hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [Finset.mem_filter, Finset.mem_product, memS]
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact Prod.ext rfl (by simp only; omega)
  · intro a _; rfl

theorem set_eq (t : ℤ) :
    Set.ncard {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.1 ≠ 1 ∧ 0 ≤ p.2 ∧ p.2 ≠ 1 ∧ p.1 + p.2 = t} =
      (T t).card := by
  have h : {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.1 ≠ 1 ∧ 0 ≤ p.2 ∧ p.2 ≠ 1 ∧ p.1 + p.2 = t} =
      ↑((T t).image (fun a => (a, t - a))) := by
    ext ⟨a, b⟩
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, T,
      Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a, by omega, rfl, by omega⟩
    · rintro ⟨c, hc, rfl, rfl⟩; omega
  rw [h, Set.ncard_coe_finset, Finset.card_image_of_injective]
  intro a b hab
  exact (Prod.mk.inj hab).1

theorem T_big (t : ℤ) (ht : 3 ≤ t) : ((T t).card : ℤ) = t - 1 := by
  have e : T t = ((Finset.Icc 0 t).erase 1).erase (t - 1) := by
    ext a; simp only [T, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]; omega
  rw [e, Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_Icc]; omega),
    Finset.card_erase_of_mem (by simp only [Finset.mem_Icc]; omega), Int.card_Icc]
  omega

end OMA.P_arxiv_2610_40245

open OMA.S_arxiv_2610_40245 OMA.P_arxiv_2610_40245 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40245.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n i₁ i₂ h1 h2
    rw [memS] at h1 h2
    omega
  · intro m n t ht
    unfold P
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_product, memS] at hp
    omega
  · intro m n t hm hn
    rw [P_eq m n t hm hn, set_eq]
    refine ⟨rfl, ?_, ?_, ?_, fun ht => T_big t ht⟩
    · rintro rfl
      have : T 0 = {0} := by
        ext a; simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [this]; rfl
    · rintro rfl
      have : T 1 = ∅ := by
        ext a; simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [this]; rfl
    · rintro rfl
      have : T 2 = {0, 2} := by
        ext a; simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [this]; rfl
