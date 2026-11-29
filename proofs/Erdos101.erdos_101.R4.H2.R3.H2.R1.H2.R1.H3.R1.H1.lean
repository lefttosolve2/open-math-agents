import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib
namespace OMAProof81982H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro V s t u hst htu A hA B tips
  set T3 := (A ×ˢ (A ×ˢ A)).filter (fun p =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1 ∧
      (∃ a ∈ V, a 0 < s ∧ a ∈ p.1 ∧ a ∈ p.2.1) ∧
      (∃ b ∈ V, s < b 0 ∧ b 0 < t ∧ b ∈ p.2.1 ∧ b ∈ p.2.2) ∧
      (∃ d ∈ V, u < d 0 ∧ d ∈ p.2.2 ∧ d ∈ p.1)) with hT3
  have hline : ∀ L ∈ A, ∀ x y : ℝ², x ∈ L → y ∈ L → x ≠ y → line[ℝ, x, y] = L := by
    intro L hL x y hx hy hxy
    obtain ⟨x0, y0, rfl⟩ := hA L hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
  have hex : ∀ p ∈ T3, ∃ a b d : ℝ², (a ∈ V ∧ a 0 < s ∧ a ∈ p.1 ∧ a ∈ p.2.1) ∧
      (b ∈ V ∧ s < b 0 ∧ b 0 < t ∧ b ∈ p.2.1 ∧ b ∈ p.2.2) ∧
      (d ∈ V ∧ u < d 0 ∧ d ∈ p.2.2 ∧ d ∈ p.1) := by
    intro p hp
    obtain ⟨-, -, -, -, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨d, hd, hd'⟩⟩ := Finset.mem_filter.mp hp
    exact ⟨a, b, d, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hd, hd'⟩⟩
  choose! aF bF dF hspec using hex
  have hA3 : ∀ p ∈ T3, p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ A := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).1
    simp only [Finset.mem_product] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hL1 : ∀ p ∈ T3, line[ℝ, aF p, dF p] = p.1 := by
    intro p hp
    obtain ⟨⟨_, ha0, ha1, _⟩, _, ⟨_, hd0, _, hd1⟩⟩ := hspec p hp
    exact hline _ (hA3 p hp).1 _ _ ha1 hd1 (fun h => by rw [h] at ha0; linarith)
  have hL2 : ∀ p ∈ T3, line[ℝ, aF p, bF p] = p.2.1 := by
    intro p hp
    obtain ⟨⟨_, ha0, _, ha2⟩, ⟨_, hb0, _, hb1, _⟩, _⟩ := hspec p hp
    exact hline _ (hA3 p hp).2.1 _ _ ha2 hb1 (fun h => by rw [h] at ha0; linarith)
  have hL3 : ∀ p ∈ T3, line[ℝ, bF p, dF p] = p.2.2 := by
    intro p hp
    obtain ⟨_, ⟨_, _, hb0, _, hb2⟩, ⟨_, hd0, hd2, _⟩⟩ := hspec p hp
    exact hline _ (hA3 p hp).2.2 _ _ hb2 hd2 (fun h => by rw [h] at hb0; linarith)
  have hle : T3.card ≤ (B.sigma tips).card := by
    apply Finset.card_le_card_of_injOn (fun p => (⟨(aF p, dF p), bF p⟩ : Σ _e : ℝ² × ℝ², ℝ²))
    · intro p hp
      have hp' := Finset.mem_coe.mp hp
      obtain ⟨⟨haV, ha0, _, _⟩, ⟨hbV, hb0, hb1, _, _⟩, ⟨hdV, hd0, _, _⟩⟩ := hspec p hp'
      rw [Finset.mem_coe, Finset.mem_sigma]
      constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haV, hdV⟩, ha0, hd0,
          by rw [hL1 p hp']; exact (hA3 p hp').1⟩
      · exact Finset.mem_filter.mpr ⟨hbV, hb0, hb1, by rw [hL2 p hp']; exact (hA3 p hp').2.1,
          by rw [hL3 p hp']; exact (hA3 p hp').2.2⟩
    · intro p hp p' hp' he
      have hp1 := Finset.mem_coe.mp hp
      have hp2 := Finset.mem_coe.mp hp'
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at he
      obtain ⟨⟨ha, hd⟩, hb⟩ := he
      have e1 : p.1 = p'.1 := by rw [← hL1 p hp1, ← hL1 p' hp2, ha, hd]
      have e2 : p.2.1 = p'.2.1 := by rw [← hL2 p hp1, ← hL2 p' hp2, ha, hb]
      have e3 : p.2.2 = p'.2.2 := by rw [← hL3 p hp1, ← hL3 p' hp2, hb, hd]
      exact Prod.ext e1 (Prod.ext e2 e3)
  rw [Finset.card_sigma] at hle
  have : (T3.card : ℝ) ≤ ((∑ e ∈ B, (tips e).card : ℕ) : ℝ) := by exact_mod_cast hle
  rw [Nat.cast_sum] at this
  exact this

end OMAProof81982H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1.H1 := OMAProof81982H1.main
