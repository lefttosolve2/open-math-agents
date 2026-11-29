import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1
import Mathlib


open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1.H1 := by
  classical
  intro T B h
  have hex : ∀ p ∈ T \ B, ∃ t : ℝ² × ℝ² × ℝ² × ℝ²,
      t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2.1 ∈ B ∧ t.2.2.2 ∈ B ∧
      t.1 ≠ t.2.1 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.2.1, t.2.2.2] ∧
      p ∈ line[ℝ, t.1, t.2.1] ∧ p ∈ line[ℝ, t.2.2.1, t.2.2.2] := by
    intro p hp
    rcases h p hp with ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hpab, hpcd⟩
    exact ⟨(a, b, c, d), ha, hb, hc, hd, hab, hcd, hne, hpab, hpcd⟩
  let pick (p : ℝ²) : ℝ² × ℝ² × ℝ² × ℝ² :=
    if hp : p ∈ T \ B then Classical.choose (hex p hp) else (p, p, p, p)
  have hpick (p : ℝ²) (hp : p ∈ T \ B) : pick p = Classical.choose (hex p hp) := by
    unfold pick
    rw [dif_pos hp]
  let box : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := B.product (B.product (B.product B))
  have hmap : Set.MapsTo pick ((T \ B : Finset ℝ²) : Set ℝ²) (box : Set _) := by
    intro p hp
    have hp' : p ∈ T \ B := Finset.mem_coe.mp hp
    rw [hpick p hp']
    have hs := Classical.choose_spec (hex p hp')
    rw [Finset.mem_coe]
    exact Finset.mem_product.mpr ⟨hs.1, Finset.mem_product.mpr ⟨hs.2.1,
      Finset.mem_product.mpr ⟨hs.2.2.1, hs.2.2.2.1⟩⟩⟩
  have hinj : Set.InjOn pick ((T \ B : Finset ℝ²) : Set ℝ²) := by
    intro p1 hp1 p2 hp2 heq
    have hp1' : p1 ∈ T \ B := Finset.mem_coe.mp hp1
    have hp2' : p2 ∈ T \ B := Finset.mem_coe.mp hp2
    by_contra hne
    have heqc : Classical.choose (hex p2 hp2') = Classical.choose (hex p1 hp1') := by
      rw [← hpick p2 hp2', ← hpick p1 hp1']
      exact heq.symm
    have s1 := Classical.choose_spec (hex p1 hp1')
    have s2 := Classical.choose_spec (hex p2 hp2')
    rw [heqc] at s2
    rcases s1 with ⟨-, -, -, -, -, -, hlines, hp1ab, hp1cd⟩
    rcases s2 with ⟨-, -, -, -, -, -, -, hp2ab, hp2cd⟩
    have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1ab hp2ab hne
    have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1cd hp2cd hne
    exact hlines (e1.symm.trans e2)
  have hle : (T \ B).card ≤ box.card := Finset.card_le_card_of_injOn pick hmap hinj
  have hbox : box.card = B.card ^ 4 := by
    unfold box
    rw [Finset.card_product, Finset.card_product, Finset.card_product]
    calc
      B.card * (B.card * (B.card * B.card)) = ((B.card * B.card) * B.card) * B.card := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ = ((B.card ^ 2) * B.card) * B.card := by rw [← Nat.pow_two]
      _ = (B.card ^ 3) * B.card := by rw [← Nat.pow_succ]
      _ = B.card ^ 4 := by rw [← Nat.pow_succ]
  rw [hbox] at hle
  exact hle
