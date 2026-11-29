import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3
-- Every finite planar set has at most |T| / 4 vertical and at most |T| / 4 horizontal
-- four-point lines: lines of a parallel class are pairwise disjoint on T.
-- Credit: @ling200168

open EuclideanGeometry Finset
open scoped Classical

namespace Scratch

lemma vsub_apply (a b : ℝ²) (i : Fin 2) : (a -ᵥ b) i = a i - b i := by simp

lemma smul_apply (c : ℝ) (v : ℝ²) (i : Fin 2) : (c • v) i = c * v i := by simp

/-! ### First coordinate -/

lemma fst_eq_of_pair {a b : ℝ²} (hab : a ≠ b) {p q : ℝ²}
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) (hpq : p ≠ q) (hx : p 0 = q 0) :
    a 0 = b 0 := by
  have hdir : (line[ℝ, a, b]).direction = Submodule.span ℝ {a -ᵥ b} := by
    rw [direction_affineSpan, vectorSpan_pair]
  have hv : q -ᵥ p ∈ (line[ℝ, a, b]).direction := AffineSubspace.vsub_mem_direction hq hp
  rw [hdir, Submodule.mem_span_singleton] at hv
  obtain ⟨r, hr⟩ := hv
  have hrne : r ≠ 0 := by
    intro h0
    have hz : q -ᵥ p = 0 := by rw [← hr, h0, zero_smul]
    exact hpq (vsub_eq_zero_iff_eq.mp hz).symm
  have h1 : r * (a 0 - b 0) = 0 := by
    have h2 := congrArg (fun v : ℝ² => v 0) hr
    rw [smul_apply, vsub_apply, vsub_apply] at h2
    rw [hx, sub_self] at h2
    exact h2
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h hrne
  · linarith

lemma fst_eq_of_mem {a b : ℝ²} (h0 : a 0 = b 0) {z : ℝ²}
    (hz : z ∈ line[ℝ, a, b]) : z 0 = a 0 := by
  have hdir : (line[ℝ, a, b]).direction = Submodule.span ℝ {a -ᵥ b} := by
    rw [direction_affineSpan, vectorSpan_pair]
  have hv : z -ᵥ a ∈ (line[ℝ, a, b]).direction :=
    AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair _ _ _)
  rw [hdir, Submodule.mem_span_singleton] at hv
  obtain ⟨s, hs⟩ := hv
  have h2 : s * (a 0 - b 0) = z 0 - a 0 := by
    have h3 := congrArg (fun v : ℝ² => v 0) hs
    rw [smul_apply, vsub_apply, vsub_apply] at h3
    exact h3
  rw [h0, sub_self, mul_zero] at h2
  linarith

lemma dir_iff {a b : ℝ²} (hab : a ≠ b) (h0 : a 0 = b 0) {v : ℝ²} :
    v ∈ (line[ℝ, a, b]).direction ↔ v 0 = 0 := by
  have hdir : (line[ℝ, a, b]).direction = Submodule.span ℝ {a -ᵥ b} := by
    rw [direction_affineSpan, vectorSpan_pair]
  have hv1 : (a -ᵥ b) 1 ≠ 0 := by
    intro h
    apply hab
    have hz : a -ᵥ b = 0 := by
      ext i
      fin_cases i
      · rw [vsub_apply]; simp [h0]
      · rw [vsub_apply]; exact h
    exact vsub_eq_zero_iff_eq.mp hz
  rw [hdir, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [smul_apply, vsub_apply]; simp [h0]
  · intro hv
    refine ⟨v 1 / (a -ᵥ b) 1, ?_⟩
    ext i
    fin_cases i
    · rw [smul_apply, vsub_apply]; simp [h0, hv]
    · rw [smul_apply, vsub_apply]; exact div_mul_cancel₀ (v 1) hv1

lemma line_eq_of_common {a b a' b' : ℝ²} (hab : a ≠ b) (hab' : a' ≠ b')
    (h0 : a 0 = b 0) (h0' : a' 0 = b' 0) {t : ℝ²}
    (ht : t ∈ line[ℝ, a, b]) (ht' : t ∈ line[ℝ, a', b']) :
    line[ℝ, a, b] = line[ℝ, a', b'] := by
  have hd : (line[ℝ, a, b]).direction = (line[ℝ, a', b']).direction := by
    ext v
    rw [dir_iff hab h0, dir_iff hab' h0']
  exact AffineSubspace.ext_of_direction_eq hd ⟨t, ht, ht'⟩

/-! ### Second coordinate -/

lemma snd_eq_of_pair {a b : ℝ²} (hab : a ≠ b) {p q : ℝ²}
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) (hpq : p ≠ q) (hx : p 1 = q 1) :
    a 1 = b 1 := by
  have hdir : (line[ℝ, a, b]).direction = Submodule.span ℝ {a -ᵥ b} := by
    rw [direction_affineSpan, vectorSpan_pair]
  have hv : q -ᵥ p ∈ (line[ℝ, a, b]).direction := AffineSubspace.vsub_mem_direction hq hp
  rw [hdir, Submodule.mem_span_singleton] at hv
  obtain ⟨r, hr⟩ := hv
  have hrne : r ≠ 0 := by
    intro h0
    have hz : q -ᵥ p = 0 := by rw [← hr, h0, zero_smul]
    exact hpq (vsub_eq_zero_iff_eq.mp hz).symm
  have h1 : r * (a 1 - b 1) = 0 := by
    have h2 := congrArg (fun v : ℝ² => v 1) hr
    rw [smul_apply, vsub_apply, vsub_apply] at h2
    rw [hx, sub_self] at h2
    exact h2
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h hrne
  · linarith

lemma dir_iff_1 {a b : ℝ²} (hab : a ≠ b) (h0 : a 1 = b 1) {v : ℝ²} :
    v ∈ (line[ℝ, a, b]).direction ↔ v 1 = 0 := by
  have hdir : (line[ℝ, a, b]).direction = Submodule.span ℝ {a -ᵥ b} := by
    rw [direction_affineSpan, vectorSpan_pair]
  have hv0 : (a -ᵥ b) 0 ≠ 0 := by
    intro h
    apply hab
    have hz : a -ᵥ b = 0 := by
      ext i
      fin_cases i
      · rw [vsub_apply]; exact h
      · rw [vsub_apply]; simp [h0]
    exact vsub_eq_zero_iff_eq.mp hz
  rw [hdir, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [smul_apply, vsub_apply]; simp [h0]
  · intro hv
    refine ⟨v 0 / (a -ᵥ b) 0, ?_⟩
    ext i
    fin_cases i
    · rw [smul_apply, vsub_apply]; exact div_mul_cancel₀ (v 0) hv0
    · rw [smul_apply, vsub_apply]; simp [h0, hv]

lemma line_eq_of_common_1 {a b a' b' : ℝ²} (hab : a ≠ b) (hab' : a' ≠ b')
    (h0 : a 1 = b 1) (h0' : a' 1 = b' 1) {t : ℝ²}
    (ht : t ∈ line[ℝ, a, b]) (ht' : t ∈ line[ℝ, a', b']) :
    line[ℝ, a, b] = line[ℝ, a', b'] := by
  have hd : (line[ℝ, a, b]).direction = (line[ℝ, a', b']).direction := by
    ext v
    rw [dir_iff_1 hab h0, dir_iff_1 hab' h0']
  exact AffineSubspace.ext_of_direction_eq hd ⟨t, ht, ht'⟩

/-! ### Counting -/

lemma gen_pair (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ A) : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ line[ℝ, a, b] = L := by
  have hgen : L ∈ {x | ∃ p ∈ (T : Set ℝ²), ∃ q ∈ (T : Set ℝ²), ∃ (_ : p ≠ q), line[ℝ, p, q] = x} := by
    have h := (hA L hL).1
    simpa [linesWithPointsFor] using h
  obtain ⟨a, ha, b, hb, hab, hline⟩ := hgen
  exact ⟨a, ha, b, hb, hab, hline⟩

lemma card_four (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ A) : (T.filter (fun p => p ∈ L)).card = 4 := by
  have h4 : ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 := (hA L hL).2
  have hEq : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = ((L : Set ℝ²) ∩ (T : Set ℝ²)) := by
    ext x
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_coe]
    tauto
  rw [← hEq, Set.ncard_coe_finset] at h4
  exact h4

theorem vertical_bound (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ T.card := by
  classical
  set V := A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) with hV
  have hdisj : ∀ L1 ∈ V, ∀ L2 ∈ V, L1 ≠ L2 →
      Disjoint (T.filter (fun p => p ∈ L1)) (T.filter (fun p => p ∈ L2)) := by
    intro L1 h1 L2 h2 hne
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst hxy
    have h1A : L1 ∈ A := (Finset.mem_filter.mp h1).1
    have h2A : L2 ∈ A := (Finset.mem_filter.mp h2).1
    obtain ⟨a1, ha1, b1, hb1, hab1, hL1⟩ := gen_pair T A hA h1A
    obtain ⟨a2, ha2, b2, hb2, hab2, hL2⟩ := gen_pair T A hA h2A
    have hx1 : x ∈ line[ℝ, a1, b1] := by rw [hL1]; exact (Finset.mem_filter.mp hx).2
    have hx2 : x ∈ line[ℝ, a2, b2] := by rw [hL2]; exact (Finset.mem_filter.mp hy).2
    have hc1 : ∃ p ∈ T, ∃ q ∈ T, p ∈ L1 ∧ q ∈ L1 ∧ p ≠ q ∧ p 0 = q 0 := (Finset.mem_filter.mp h1).2
    obtain ⟨p1, hp1, q1, hq1, hp1L, hq1L, hpq1, hx0⟩ := hc1
    have hp1' : p1 ∈ line[ℝ, a1, b1] := by rw [hL1]; exact hp1L
    have hq1' : q1 ∈ line[ℝ, a1, b1] := by rw [hL1]; exact hq1L
    have h0a : a1 0 = b1 0 := fst_eq_of_pair hab1 hp1' hq1' hpq1 hx0
    have hc2 : ∃ p ∈ T, ∃ q ∈ T, p ∈ L2 ∧ q ∈ L2 ∧ p ≠ q ∧ p 0 = q 0 := (Finset.mem_filter.mp h2).2
    obtain ⟨p2, hp2, q2, hq2, hp2L, hq2L, hpq2, hx0'⟩ := hc2
    have hp2' : p2 ∈ line[ℝ, a2, b2] := by rw [hL2]; exact hp2L
    have hq2' : q2 ∈ line[ℝ, a2, b2] := by rw [hL2]; exact hq2L
    have h0b : a2 0 = b2 0 := fst_eq_of_pair hab2 hp2' hq2' hpq2 hx0'
    exact hne (by rw [← hL1, ← hL2]; exact line_eq_of_common hab1 hab2 h0a h0b hx1 hx2)
  have hcard : ∀ L ∈ V, (T.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    exact card_four T A hA (Finset.mem_filter.mp hL).1
  have hbi : (V.biUnion (fun L => T.filter (fun p => p ∈ L))).card
      = ∑ L ∈ V, (T.filter (fun p => p ∈ L)).card := by
    rw [Finset.card_biUnion]
    intro L hL L' hL' hne
    exact hdisj L hL L' hL' hne
  have hsum : ∑ L ∈ V, (T.filter (fun p => p ∈ L)).card = V.card * 4 := by
    rw [Finset.sum_congr rfl hcard]
    simp
  have hsub : V.biUnion (fun L => T.filter (fun p => p ∈ L)) ⊆ T := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_filter] at hx
    obtain ⟨L, -, hxT, -⟩ := hx
    exact hxT
  have hle := Finset.card_le_card hsub
  rw [hbi, hsum] at hle
  omega

theorem horizontal_bound (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ T.card := by
  classical
  set V := A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1) with hV
  have hdisj : ∀ L1 ∈ V, ∀ L2 ∈ V, L1 ≠ L2 →
      Disjoint (T.filter (fun p => p ∈ L1)) (T.filter (fun p => p ∈ L2)) := by
    intro L1 h1 L2 h2 hne
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst hxy
    have h1A : L1 ∈ A := (Finset.mem_filter.mp h1).1
    have h2A : L2 ∈ A := (Finset.mem_filter.mp h2).1
    obtain ⟨a1, ha1, b1, hb1, hab1, hL1⟩ := gen_pair T A hA h1A
    obtain ⟨a2, ha2, b2, hb2, hab2, hL2⟩ := gen_pair T A hA h2A
    have hx1 : x ∈ line[ℝ, a1, b1] := by rw [hL1]; exact (Finset.mem_filter.mp hx).2
    have hx2 : x ∈ line[ℝ, a2, b2] := by rw [hL2]; exact (Finset.mem_filter.mp hy).2
    have hc1 : ∃ p ∈ T, ∃ q ∈ T, p ∈ L1 ∧ q ∈ L1 ∧ p ≠ q ∧ p 1 = q 1 := (Finset.mem_filter.mp h1).2
    obtain ⟨p1, hp1, q1, hq1, hp1L, hq1L, hpq1, hx0⟩ := hc1
    have hp1' : p1 ∈ line[ℝ, a1, b1] := by rw [hL1]; exact hp1L
    have hq1' : q1 ∈ line[ℝ, a1, b1] := by rw [hL1]; exact hq1L
    have h0a : a1 1 = b1 1 := snd_eq_of_pair hab1 hp1' hq1' hpq1 hx0
    have hc2 : ∃ p ∈ T, ∃ q ∈ T, p ∈ L2 ∧ q ∈ L2 ∧ p ≠ q ∧ p 1 = q 1 := (Finset.mem_filter.mp h2).2
    obtain ⟨p2, hp2, q2, hq2, hp2L, hq2L, hpq2, hx0'⟩ := hc2
    have hp2' : p2 ∈ line[ℝ, a2, b2] := by rw [hL2]; exact hp2L
    have hq2' : q2 ∈ line[ℝ, a2, b2] := by rw [hL2]; exact hq2L
    have h0b : a2 1 = b2 1 := snd_eq_of_pair hab2 hp2' hq2' hpq2 hx0'
    exact hne (by rw [← hL1, ← hL2]; exact line_eq_of_common_1 hab1 hab2 h0a h0b hx1 hx2)
  have hcard : ∀ L ∈ V, (T.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    exact card_four T A hA (Finset.mem_filter.mp hL).1
  have hbi : (V.biUnion (fun L => T.filter (fun p => p ∈ L))).card
      = ∑ L ∈ V, (T.filter (fun p => p ∈ L)).card := by
    rw [Finset.card_biUnion]
    intro L hL L' hL' hne
    exact hdisj L hL L' hL' hne
  have hsum : ∑ L ∈ V, (T.filter (fun p => p ∈ L)).card = V.card * 4 := by
    rw [Finset.sum_congr rfl hcard]
    simp
  have hsub : V.biUnion (fun L => T.filter (fun p => p ∈ L)) ⊆ T := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_filter] at hx
    obtain ⟨L, -, hxT, -⟩ := hx
    exact hxT
  have hle := Finset.card_le_card hsub
  rw [hbi, hsum] at hle
  omega



end Scratch

open Scratch in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1 := by
  intro T A hA
  exact ⟨vertical_bound T A hA, horizontal_bound T A hA⟩
