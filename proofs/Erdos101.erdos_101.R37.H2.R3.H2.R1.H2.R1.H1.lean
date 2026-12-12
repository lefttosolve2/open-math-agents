import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R1
import Mathlib
namespace OMAProof86286H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R1.H1 := by
  intro δ hδ
  refine ⟨δ ^ 2 / 2, by positivity, ⌈2 / δ ^ 2⌉₊ + 1, ?_⟩
  intro n hM A B C hA hB hC T hT hTcard
  classical
  have hn2 : 2 / δ ^ 2 ≤ (n : ℝ) := by
    have h1 : 2 / δ ^ 2 ≤ (⌈2 / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / δ ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hM
    push_cast at h2
    linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn2
  set Y := B ×ˢ C with hY
  have hYcard : (Y.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : Y.card ≤ n * n := by
      rw [hY, Finset.card_product]; exact Nat.mul_le_mul hB hC
    have h' : (Y.card : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast this
    nlinarith
  have hTsub : T ⊆ A ×ˢ Y := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hT t ht
    exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩
  have hTle : (T.card : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h1 : T.card ≤ A.card * Y.card := by
      rw [← Finset.card_product]; exact Finset.card_le_card hTsub
    have h2 : ((A.card * Y.card : ℕ) : ℝ) ≤ n * n ^ 2 := by
      push_cast
      exact mul_le_mul (by exact_mod_cast hA) hYcard (by positivity) (by positivity)
    have h3 : (T.card : ℝ) ≤ ((A.card * Y.card : ℕ) : ℝ) := by exact_mod_cast h1
    nlinarith
  set deg : (ℝ × ℝ) × (ℝ × ℝ) → ℕ := fun y => (A.filter (fun a => (a, y) ∈ T)).card with hdeg
  have hsumdeg : T.card ≤ ∑ y ∈ Y, deg y := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y)
      (fun a ha => (Finset.mem_product.mp (hTsub ha)).2)]
    refine Finset.sum_le_sum (fun y _ => ?_)
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hTsub ha'.1)).1, ?_⟩
      have : (a.1, y) = a := Prod.ext rfl ha'.2.symm
      rw [this]; exact ha'.1
    · intro a ha b hb hab
      exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  set Q' := (A ×ˢ (A ×ˢ Y)).filter
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (q.1, q.2.2) ∈ T ∧ (q.2.1, q.2.2) ∈ T)
    with hQ'
  have hQ'sum : ∑ y ∈ Y, deg y ^ 2 ≤ Q'.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => q.2.2)
      (t := Y) (fun q hq => (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).2)]
    refine Finset.sum_le_sum (fun y hy => ?_)
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun aa => (aa.1, aa.2, y)) ?_ ?_
    · intro aa haa
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp haa
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨h1'.1, Finset.mem_product.mpr ⟨h2'.1, hy⟩⟩, h1'.2, h2'.2⟩, rfl⟩
    · intro aa _ bb _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  set Q := Q'.filter (fun q => q.1 ≠ q.2.1) with hQ
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q')
    (p := fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => q.1 ≠ q.2.1)
  have hdiag : (Q'.filter (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => ¬ q.1 ≠ q.2.1)).card
      ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.1, q.2.2)) ?_ ?_
    · intro q hq
      exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2).1
    · intro q hq r hr h
      simp only [Prod.mk.injEq] at h
      have e1 : q.1 = q.2.1 := not_not.mp (Finset.mem_filter.mp hq).2
      have e2 : r.1 = r.2.1 := not_not.mp (Finset.mem_filter.mp hr).2
      exact Prod.ext h.1 (Prod.ext (by rw [← e1, ← e2, h.1]) h.2)
  have hCS : ((∑ y ∈ Y, deg y : ℕ) : ℝ) ^ 2 ≤ (Y.card : ℝ) * ∑ y ∈ Y, ((deg y : ℕ) : ℝ) ^ 2 := by
    push_cast
    exact sq_sum_le_card_mul_sum_sq
  have hS2 : δ ^ 2 * (n : ℝ) ^ 4 ≤ ∑ y ∈ Y, ((deg y : ℕ) : ℝ) ^ 2 := by
    have hE' : δ * (n : ℝ) ^ 3 ≤ ((∑ y ∈ Y, deg y : ℕ) : ℝ) :=
      hTcard.trans (by exact_mod_cast hsumdeg)
    have hsq : (δ * (n : ℝ) ^ 3) ^ 2 ≤ ((∑ y ∈ Y, deg y : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE' 2
    have hS0 : 0 ≤ ∑ y ∈ Y, ((deg y : ℕ) : ℝ) ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have h3 : (δ * (n : ℝ) ^ 3) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ y ∈ Y, ((deg y : ℕ) : ℝ) ^ 2 :=
      hsq.trans (hCS.trans (mul_le_mul_of_nonneg_right hYcard hS0))
    have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h4 : (n : ℝ) ^ 2 * (δ ^ 2 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 2 * ∑ y ∈ Y, ((deg y : ℕ) : ℝ) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_left h4 hn2pos
  refine ⟨Q, ?_, ?_⟩
  · have e1 : ∑ y ∈ Y, ((deg y : ℕ) : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
      have := Nat.cast_le (α := ℝ) |>.mpr hQ'sum
      push_cast at this; exact this
    have e2 : (Q.card : ℝ) + (Q'.filter (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
        ¬ q.1 ≠ q.2.1)).card = Q'.card := by exact_mod_cast hsplit
    have e3 : ((Q'.filter (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
        ¬ q.1 ≠ q.2.1)).card : ℝ) ≤ T.card := by exact_mod_cast hdiag
    have e4 : (n : ℝ) ^ 3 ≤ δ ^ 2 / 2 * (n : ℝ) ^ 4 := by
      have : 2 ≤ δ ^ 2 * n := by
        have := (div_le_iff₀ (by positivity : (0:ℝ) < δ ^ 2)).mp hn2; linarith
      have h5 : (n : ℝ) ^ 3 * 2 ≤ (n : ℝ) ^ 3 * (δ ^ 2 * n) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    linarith
  · intro q hq
    obtain ⟨hq1, hne⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hq1
    exact ⟨hne, h1, h2⟩

end OMAProof86286H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R1.H1 := OMAProof86286H1.main
