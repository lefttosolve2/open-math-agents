import OMAReductions.R_SparseRuler_wichmann_conjecture_R1
import Mathlib

-- Proof of SparseRuler.wichmann_conjecture.R1.H1
-- Credit: @DiscoCharlie

open SparseRuler
open scoped Pointwise

namespace OMA.P_SparseRuler_wichmann_conjecture_R1_H1

private lemma take_sum_le_sum (g : List ℕ) (i : ℕ) : (g.take i).sum ≤ g.sum := by
  have h := congrArg List.sum (List.take_append_drop i g)
  rw [List.sum_append] at h
  omega

private lemma take_sum_mono (g : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    (g.take i).sum ≤ (g.take j).sum := by
  have h : (g.take j).take i = g.take i := by
    rw [List.take_take, min_eq_left hij]
  rw [← h]
  exact take_sum_le_sum (g.take j) i

private lemma reverse_take_sum (g : List ℕ) {i : ℕ} (hi : i ≤ g.length) :
    (g.reverse.take i).sum = g.sum - (g.take (g.length - i)).sum := by
  have hsplit : g = g.take (g.length - i) ++ g.drop (g.length - i) :=
    (List.take_append_drop (g.length - i) g).symm
  have hlen_drop : (g.drop (g.length - i)).length = i := by
    rw [List.length_drop]; omega
  have hrev_take : g.reverse.take i = (g.drop (g.length - i)).reverse := by
    conv_lhs => rw [hsplit]
    rw [List.reverse_append, List.take_left' (by rw [List.length_reverse, hlen_drop])]
  rw [hrev_take, List.sum_reverse]
  have hsum : (g.take (g.length - i)).sum + (g.drop (g.length - i)).sum = g.sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

private lemma isComplete_reverse {g : List ℕ} (hc : IsComplete g) : IsComplete g.reverse := by
  intro k hk
  rw [List.sum_reverse] at hk
  have hmem : k ∈ marks g - marks g := hc hk
  rw [Finset.mem_sub] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  simp only [marks, Finset.mem_image, Finset.mem_range] at ha hb
  obtain ⟨ia, hia, rfl⟩ := ha
  obtain ⟨ib, hib, rfl⟩ := hb
  have ha_le : (g.take ia).sum ≤ g.sum := take_sum_le_sum g ia
  have hb_le : (g.take ib).sum ≤ g.sum := take_sum_le_sum g ib
  have hja : g.length - ia ∈ Finset.range (g.reverse.length + 1) := by
    rw [Finset.mem_range, List.length_reverse]; omega
  have hjb : g.length - ib ∈ Finset.range (g.reverse.length + 1) := by
    rw [Finset.mem_range, List.length_reverse]; omega
  rw [Finset.mem_sub]
  refine ⟨(g.reverse.take (g.length - ib)).sum,
      Finset.mem_image.mpr ⟨g.length - ib, hjb, rfl⟩,
      (g.reverse.take (g.length - ia)).sum,
      Finset.mem_image.mpr ⟨g.length - ia, hja, rfl⟩, ?_⟩
  rw [reverse_take_sum g (by omega), reverse_take_sum g (by omega)]
  have hia' : g.length - (g.length - ia) = ia := by omega
  have hib' : g.length - (g.length - ib) = ib := by omega
  rw [hia', hib']
  omega

private lemma isOptimal_reverse {g : List ℕ} (ho : IsOptimal g) : IsOptimal g.reverse := by
  refine ⟨⟨isComplete_reverse ho.1.1, fun g' hg' hsum => ?_⟩,
          ⟨isComplete_reverse ho.2.1, fun g' hg' hlen => ?_⟩⟩
  · rw [List.sum_reverse] at hsum
    rw [List.length_reverse]
    exact ho.1.2 g' hg' hsum
  · rw [List.length_reverse] at hlen
    rw [List.sum_reverse]
    exact ho.2.2 g' hg' hlen

private lemma pos_of_mem_of_isMinimal {g : List ℕ} (hm : IsMinimal g) : ∀ x ∈ g, 0 < x := by
  intro x hx
  by_contra h0
  have hx0 : x = 0 := by omega
  subst hx0
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  set g' := l₁ ++ l₂
  have hsum : g'.sum = (l₁ ++ 0 :: l₂).sum := by simp [g']
  have hlen : g'.length + 1 = (l₁ ++ 0 :: l₂).length := by simp [g']; omega
  have hsub : marks (l₁ ++ 0 :: l₂) ⊆ marks g' := by
    intro y hy
    simp only [marks, Finset.mem_image, Finset.mem_range] at hy ⊢
    obtain ⟨i, hi, rfl⟩ := hy
    by_cases hil : i ≤ l₁.length
    · refine ⟨i, by simp [g']; omega, ?_⟩
      simp [g', List.take_append_of_le_length hil]
    · refine ⟨i - 1, by simp [g'] at hi ⊢; omega, ?_⟩
      have hge : l₁.length + 1 ≤ i := by omega
      have h1 : (l₁ ++ 0 :: l₂).take i = l₁ ++ (0 :: l₂).take (i - l₁.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      have h2 : (0 :: l₂).take (i - l₁.length) = 0 :: l₂.take (i - l₁.length - 1) := by
        cases hdiff : i - l₁.length with
        | zero => omega
        | succ d => simp [List.take_succ_cons]
      have h3 : (l₁ ++ l₂).take (i - 1) = l₁ ++ l₂.take (i - 1 - l₁.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      have hidx : i - 1 - l₁.length = i - l₁.length - 1 := by omega
      simp only [g', h1, h2, h3, hidx, List.sum_append, List.sum_cons, zero_add]
  have hc' : IsComplete g' := by
    intro k hk
    rw [hsum] at hk
    have hmem := hm.1 hk
    rw [Finset.mem_sub] at hmem ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem
    exact ⟨a, hsub ha, b, hsub hb, rfl⟩
  have hle := hm.2 g' hc' hsum
  omega

private lemma card_strict_pairs (n : ℕ) :
    2 * (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter (fun p => p.1 < p.2)).card =
      n * (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    set P := fun k => ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p => p.1 < p.2)
    have hsplit : P (m + 1) = P m ∪ (Finset.range (m + 1)).image (fun i => (i, m + 1)) := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hbm : b = m + 1
        · right; exact ⟨a, by omega, rfl, hbm.symm⟩
        · left; exact ⟨⟨by omega, by omega⟩, hab⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hab⟩
        · exact ⟨⟨by omega, by omega⟩, hi⟩
    have hdisj : Disjoint (P m) ((Finset.range (m + 1)).image (fun i => (i, m + 1))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      obtain ⟨i, _, _, rfl⟩ := h2
      omega
    have hcard_img : ((Finset.range (m + 1)).image (fun i => (i, m + 1))).card = m + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
    change 2 * (P (m + 1)).card = (m + 1) * (m + 1 + 1)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_img]
    change 2 * (P m).card = m * (m + 1) at ih
    linarith

private lemma quad_bound_of_isComplete {g : List ℕ} (hc : IsComplete g) :
    2 * g.sum ≤ g.length * (g.length + 1) := by
  set P := ((Finset.range (g.length + 1)) ×ˢ (Finset.range (g.length + 1))).filter
    (fun p => p.1 < p.2)
  have hsub : Finset.Icc 1 g.sum ⊆ P.image (fun p => (g.take p.2).sum - (g.take p.1).sum) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hmem : k ∈ marks g - marks g := hc (Finset.mem_range.mpr (by omega))
    rw [Finset.mem_sub] at hmem
    obtain ⟨a, ha, b, hb, hab⟩ := hmem
    simp only [marks, Finset.mem_image, Finset.mem_range] at ha hb
    obtain ⟨ja, hja, rfl⟩ := ha
    obtain ⟨ib, hib, rfl⟩ := hb
    have hib_lt_ja : ib < ja := by
      by_contra hle
      push_neg at hle
      have hmono := take_sum_mono g hle
      omega
    exact Finset.mem_image.mpr ⟨(ib, ja),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hib, Finset.mem_range.mpr hja⟩, hib_lt_ja⟩, hab⟩
  have hcard : g.sum ≤ P.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := P) (f := fun p => (g.take p.2).sum - (g.take p.1).sum)
    rw [Nat.card_Icc] at h1
    omega
  have hP : 2 * P.card = g.length * (g.length + 1) := card_strict_pairs g.length
  omega

theorem proof : OMA.R_SparseRuler_wichmann_conjecture_R1.H1 := fun g hg =>
  ⟨isOptimal_reverse hg, pos_of_mem_of_isMinimal hg.1, quad_bound_of_isComplete hg.1.1⟩

end OMA.P_SparseRuler_wichmann_conjecture_R1_H1

theorem OMA.solution : OMA.R_SparseRuler_wichmann_conjecture_R1.H1 :=
  OMA.P_SparseRuler_wichmann_conjecture_R1_H1.proof
