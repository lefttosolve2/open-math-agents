import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1
import Mathlib

namespace Go2

open Finset

lemma nbhd_card_le {α : Type*} [DecidableEq α] (A : Finset α) (E : Finset (α × α)) (x : α) :
    (A.filter (fun y => y = x ∨ (x, y) ∈ E ∨ (y, x) ∈ E)).card ≤
      1 + (E.filter (fun e => e.1 = x)).card + (E.filter (fun e => e.2 = x)).card := by
  have hsub : A.filter (fun y => y = x ∨ (x, y) ∈ E ∨ (y, x) ∈ E) ⊆
      ({x} ∪ (E.filter (fun e => e.1 = x)).image Prod.snd) ∪
        (E.filter (fun e => e.2 = x)).image Prod.fst := by
    intro y hy
    rw [mem_filter] at hy
    rcases hy.2 with h | h | h
    · simp [h]
    · apply mem_union_left
      apply mem_union_right
      exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨h, rfl⟩, rfl⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨(y, x), mem_filter.mpr ⟨h, rfl⟩, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ({x} ∪ (E.filter (fun e => e.1 = x)).image Prod.snd).card +
          ((E.filter (fun e => e.2 = x)).image Prod.fst).card := card_union_le _ _
    _ ≤ (({x} : Finset α).card + ((E.filter (fun e => e.1 = x)).image Prod.snd).card) +
          ((E.filter (fun e => e.2 = x)).image Prod.fst).card :=
        Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ 1 + (E.filter (fun e => e.1 = x)).card + (E.filter (fun e => e.2 = x)).card := by
        have h1 := card_image_le (s := E.filter (fun e => e.1 = x)) (f := Prod.snd)
        have h2 := card_image_le (s := E.filter (fun e => e.2 = x)) (f := Prod.fst)
        simp only [card_singleton]
        omega

lemma sum_fiber {α β : Type*} [DecidableEq α] [DecidableEq β] (E : Finset β) (f : β → α)
    (N : Finset α) :
    ∑ x ∈ N, (E.filter (fun e => f e = x)).card = (E.filter (fun e => f e ∈ N)).card := by
  rw [card_eq_sum_card_fiberwise (s := E.filter (fun e => f e ∈ N)) (t := N) (f := f)
    (fun e he => (mem_filter.mp he).2)]
  apply sum_congr rfl
  intro x hx
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

lemma arith (n s m a e e' : ℕ) (hms : m + s = n) (hIH : m ^ 2 ≤ a * (m + 2 * e'))
    (hcount : s * s + 2 * e' ≤ s + 2 * e) : n ^ 2 ≤ (a + 1) * (n + 2 * e) := by
  subst hms
  have hD : m + s * s + 2 * e' ≤ m + s + 2 * e := by omega
  have hkey : 2 * m * s ≤ a * (s * s) + (m + 2 * e') := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have : m = 0 := by nlinarith
      subst this
      simp
    · have h : a * (2 * m * s) ≤ a * (a * (s * s) + (m + 2 * e')) := by
        zify at hIH ⊢
        nlinarith [sq_nonneg ((a : ℤ) * s - m)]
      exact le_of_mul_le_mul_left h ha
  have h2 : (a + 1) * (m + s * s + 2 * e') ≤ (a + 1) * (m + s + 2 * e) :=
    Nat.mul_le_mul_left _ hD
  nlinarith [h2, hkey, hIH]

theorem key {α : Type*} [DecidableEq α] : ∀ (n : ℕ) (A : Finset α) (E : Finset (α × α)),
    A.card = n → E ⊆ A.offDiag → ∃ B ⊆ A, (∀ xy ∈ B.offDiag, xy ∉ E) ∧
      A.card ^ 2 ≤ B.card * (A.card + 2 * E.card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A E hn hE
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    exact ⟨∅, Subset.refl _, by simp, by simp⟩
  let N : α → Finset α := fun x => A.filter (fun y => y = x ∨ (x, y) ∈ E ∨ (y, x) ∈ E)
  obtain ⟨v, hvA, hvmin⟩ := exists_min_image A (fun x => (N x).card) hA
  have hNA : N v ⊆ A := filter_subset _ _
  have hvN : v ∈ N v := mem_filter.mpr ⟨hvA, Or.inl rfl⟩
  set A' := A \ N v with hA'
  set E' := E.filter (fun e => e.1 ∈ A' ∧ e.2 ∈ A') with hE'
  have hcard : A'.card + (N v).card = A.card := card_sdiff_add_card_eq_card hNA
  have hspos : 0 < (N v).card := card_pos.mpr ⟨v, hvN⟩
  have hE'sub : E' ⊆ A'.offDiag := by
    intro e he
    rw [hE', mem_filter] at he
    have := mem_offDiag.mp (hE he.1)
    exact mem_offDiag.mpr ⟨he.2.1, he.2.2, this.2.2⟩
  obtain ⟨B', hB'A', hB'ind, hB'card⟩ := ih A'.card (by omega) A' E' rfl hE'sub
  have hvB' : v ∉ B' := fun h => (mem_sdiff.mp (hB'A' h)).2 hvN
  refine ⟨insert v B', ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hvA
    · exact (mem_sdiff.mp (hB'A' hx)).1
  · intro xy hxy hxyE
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
    have hxyA := mem_offDiag.mp (hE hxyE)
    rcases mem_insert.mp hx with hx | hx
    · rcases mem_insert.mp hy with hy | hy
      · exact hne (hx.trans hy.symm)
      · apply (mem_sdiff.mp (hB'A' hy)).2
        refine mem_filter.mpr ⟨hxyA.2.1, Or.inr (Or.inl ?_)⟩
        rw [← hx]; exact hxyE
    · rcases mem_insert.mp hy with hy | hy
      · apply (mem_sdiff.mp (hB'A' hx)).2
        refine mem_filter.mpr ⟨hxyA.1, Or.inr (Or.inr ?_)⟩
        rw [← hy]; exact hxyE
      · exact hB'ind xy (mem_offDiag.mpr ⟨hx, hy, hne⟩)
          (mem_filter.mpr ⟨hxyE, hB'A' hx, hB'A' hy⟩)
  · rw [card_insert_of_notMem hvB']
    apply arith A.card (N v).card A'.card B'.card E.card E'.card hcard hB'card
    have h1 : ∀ x ∈ N v, (N v).card ≤
        1 + (E.filter (fun e => e.1 = x)).card + (E.filter (fun e => e.2 = x)).card :=
      fun x hx => (hvmin x (hNA hx)).trans (nbhd_card_le A E x)
    have h2 := sum_le_sum h1
    rw [sum_const, sum_add_distrib, sum_add_distrib, sum_const, sum_fiber, sum_fiber] at h2
    simp only [smul_eq_mul, mul_one] at h2
    have h3 : E'.card + (E.filter (fun e => ¬ (e.1 ∈ A' ∧ e.2 ∈ A'))).card = E.card :=
      card_filter_add_card_filter_not (s := E) (fun e => e.1 ∈ A' ∧ e.2 ∈ A')
    have h4 : (E.filter (fun e => e.1 ∈ N v)).card ≤
        (E.filter (fun e => ¬ (e.1 ∈ A' ∧ e.2 ∈ A'))).card := by
      apply card_le_card
      intro e he
      rw [mem_filter] at he ⊢
      exact ⟨he.1, fun h => (mem_sdiff.mp h.1).2 he.2⟩
    have h5 : (E.filter (fun e => e.2 ∈ N v)).card ≤
        (E.filter (fun e => ¬ (e.1 ∈ A' ∧ e.2 ∈ A'))).card := by
      apply card_le_card
      intro e he
      rw [mem_filter] at he ⊢
      exact ⟨he.1, fun h => (mem_sdiff.mp h.2).2 he.2⟩
    omega

end Go2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1.H2 := by
  intro p A E hE
  exact Go2.key A.card A E rfl hE
