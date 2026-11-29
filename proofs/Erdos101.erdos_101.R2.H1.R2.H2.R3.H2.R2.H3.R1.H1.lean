import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R2.H3.R1.H1`

The parameters avoid `0` and `1` because the three parts are disjoint. If two of the three lines
coincide, two distinct shared points force all three to coincide; the one-point-per-part
condition then gives `w3 = x`, `w2 = y`, `w1 = z`, and uniqueness of affine coordinates
on `line[x, y]` gives `t1 = t2 = t3`, so the ratio is `1`.
-/

namespace OMAProof54653H1

open EuclideanGeometry
open scoped Classical

lemma aff_unique {x y : ℝ²} (hxy : x ≠ y) {s t : ℝ}
    (h : (1 - s) • x + s • y = (1 - t) • x + t • y) : s = t := by
  have h2 : (s - t) • (y - x) = 0 := by
    have e : (s - t) • (y - x) = ((1 - s) • x + s • y) - ((1 - t) • x + t • y) := by module
    rw [e, h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd (sub_eq_zero.mp h3).symm hxy

lemma same_line {S : Set ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) (hM : M ∈ linesWithPointsFor 4 S) {p q : ℝ²}
    (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M) (hne : p ≠ q) : L = M := by
  have h1 : line[ℝ, p, q] = L := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne
  have h2 : line[ℝ, p, q] = M := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hM
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpM hqM hne
  exact h1.symm.trans h2

lemma uniq {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (h : (V.filter (fun p => p ∈ L)).card = 1)
    {p q : ℝ²} (hp : p ∈ V) (hq : q ∈ V) (hpL : p ∈ L) (hqL : q ∈ L) : p = q := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have h1 : p ∈ V.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
  have h2 : q ∈ V.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hq, hqL⟩
  rw [ha, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

lemma ne_of_disj {A B : Finset ℝ²} (h : Disjoint A B) {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ B) :
    a ≠ b := by
  rintro rfl
  exact Finset.disjoint_left.mp h ha hb

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1.H1 := by
  intro S V0 V1 V2 _ _ _ d01 d02 d12 L1 L2 L3 hL1 hL2 hL3 a01 a11 a21 a02 a12 a22 a03 a13 a23
    x hx y hy z hz w1 hw1 w2 hw2 w3 hw3 hxL1 hyL1 hw1L1 hxL2 hw2L2 hzL2 hw3L3 hyL3 hzL3
    t1 t2 t3 e1 e2 e3
  have hxy : x ≠ y := ne_of_disj d01 hx hy
  have hxz : x ≠ z := ne_of_disj d02 hx hz
  have hyz : y ≠ z := ne_of_disj d12 hy hz
  have ht1 : t1 ≠ 0 := by
    intro h
    have : w1 = x := by rw [e1, h]; simp
    exact ne_of_disj d02 hx hw1 this.symm
  have ht1' : 1 - t1 ≠ 0 := by
    intro h
    have h' : t1 = 1 := by linarith
    have : w1 = y := by rw [e1, h']; simp
    exact ne_of_disj d12 hy hw1 this.symm
  have ht2 : 1 - t2 ≠ 0 := by
    intro h
    have h' : t2 = 1 := by linarith
    have : z = w2 := by rw [e2, h']; simp
    exact ne_of_disj d12 hw2 hz this.symm
  have ht3 : t3 ≠ 0 := by
    intro h
    have : z = w3 := by rw [e3, h]; simp
    exact ne_of_disj d02 hw3 hz this.symm
  refine ⟨div_ne_zero (mul_ne_zero ht2 (div_ne_zero ht1 ht1')) ht3, ?_⟩
  intro hcase
  have key : w3 = x ∧ w2 = y ∧ w1 = z := by
    rcases hcase with h | h | h
    · have hw2L1 : w2 ∈ L1 := h ▸ hw2L2
      have hzL1 : z ∈ L1 := h ▸ hzL2
      have h31 : L3 = L1 := same_line hL3 hL1 hyL3 hzL3 hyL1 hzL1 hyz
      have hw3L1 : w3 ∈ L1 := h31 ▸ hw3L3
      exact ⟨uniq a01 hw3 hx hw3L1 hxL1, uniq a11 hw2 hy hw2L1 hyL1, uniq a21 hw1 hz hw1L1 hzL1⟩
    · have hw3L1 : w3 ∈ L1 := h ▸ hw3L3
      have hzL1 : z ∈ L1 := h ▸ hzL3
      have h21 : L2 = L1 := same_line hL2 hL1 hxL2 hzL2 hxL1 hzL1 hxz
      have hw2L1 : w2 ∈ L1 := h21 ▸ hw2L2
      exact ⟨uniq a01 hw3 hx hw3L1 hxL1, uniq a11 hw2 hy hw2L1 hyL1, uniq a21 hw1 hz hw1L1 hzL1⟩
    · have hw3L2 : w3 ∈ L2 := h ▸ hw3L3
      have hyL2 : y ∈ L2 := h ▸ hyL3
      have h12 : L1 = L2 := same_line hL1 hL2 hxL1 hyL1 hxL2 hyL2 hxy
      have hw1L2 : w1 ∈ L2 := h12 ▸ hw1L1
      exact ⟨uniq a02 hw3 hx hw3L2 hxL2, uniq a12 hw2 hy hw2L2 hyL2, uniq a22 hw1 hz hw1L2 hzL2⟩
  obtain ⟨h3, h2, h1⟩ := key
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  have t12 : t1 = t2 := aff_unique hxy (e1.symm.trans e2)
  have t13 : t1 = t3 := aff_unique hxy (e1.symm.trans e3)
  rw [← t12, ← t13]
  field_simp

end OMAProof54653H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1.H1 := OMAProof54653H1.main
