import OMAReductions.R_Erdos101_erdos_101_R4

/-!
# Separated common secants and pierced trisecants

Bisect the points at a median first coordinate, distributing ties to balance the sizes.
A crossing four-point line is a common secant or a trisecant pierced by the opposite half.
Each retained line keeps its four colors on restriction to a child.
The two local estimates below concern only those crossing lines. The proof sums their
contributions down the bisection tree: the sum of the two squared child sizes is at
most three quarters of the squared parent size. Small terminal sets cost only a linear
error by pair counting.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Common secants of the two separated sets. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ X Y : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    ∀ c : ℝ² → Fin 4, N ≤ (X ∪ Y).card → Disjoint X Y →
    ((∀ x ∈ X, ∀ y ∈ Y, x 0 ≤ y 0) ∨ (∀ y ∈ Y, ∀ x ∈ X, y 0 ≤ x 0)) →
    X.card ≤ Y.card + 1 → Y.card ≤ X.card + 1 →
    NonCollinearFor 5 ((X ∪ Y : Finset ℝ²) : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 ((X ∪ Y : Finset ℝ²) : Set ℝ²) ∧
      (∀ i, ∃ p ∈ X ∪ Y, p ∈ L ∧ c p = i) ∧
      (X.filter (fun p => p ∈ L)).card = 2 ∧ (Y.filter (fun p => p ∈ L)).card = 2) →
    (A.card : ℝ) ≤ δ * ((X ∪ Y).card : ℝ)^2

/-- Trisecants of one set incident to a point of the other. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ X Y : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    ∀ c : ℝ² → Fin 4, N ≤ (X ∪ Y).card → Disjoint X Y →
    ((∀ x ∈ X, ∀ y ∈ Y, x 0 ≤ y 0) ∨ (∀ y ∈ Y, ∀ x ∈ X, y 0 ≤ x 0)) →
    X.card ≤ Y.card + 1 → Y.card ≤ X.card + 1 →
    NonCollinearFor 5 ((X ∪ Y : Finset ℝ²) : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 ((X ∪ Y : Finset ℝ²) : Set ℝ²) ∧
      (∀ i, ∃ p ∈ X ∪ Y, p ∈ L ∧ c p = i) ∧
      (X.filter (fun p => p ∈ L)).card = 3 ∧ (Y.filter (fun p => p ∈ L)).card = 1) →
    (A.card : ℝ) ≤ δ * ((X ∪ Y).card : ℝ)^2

lemma cut (k : ℕ) (S : Finset ℝ²) (hk : k ≤ S.card) :
    ∃ X Y, X ∪ Y = S ∧ Disjoint X Y ∧ X.card = k ∧ (∀ x ∈ X, ∀ y ∈ Y, x 0 ≤ y 0) := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅, S, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => p 0)
      (Finset.card_pos.mp (by omega))
    have hcard := Finset.card_erase_add_one hp
    obtain ⟨X, Y, hU, hd, hx, hs⟩ := ih (S.erase p) (by omega)
    have hsub : X ∪ Y ⊆ S.erase p := hU.le
    have hpx : p ∉ X := fun h => Finset.notMem_erase _ _ (hsub (Finset.mem_union_left _ h))
    have hpy : p ∉ Y := fun h => Finset.notMem_erase _ _ (hsub (Finset.mem_union_right _ h))
    refine ⟨insert p X, Y, by rw [Finset.insert_union, hU, Finset.insert_erase hp],
      Finset.disjoint_insert_left.mpr ⟨hpy, hd⟩, by simp [hpx, hx], ?_⟩
    intro x h y hy
    rcases Finset.mem_insert.mp h with rfl | hx'
    · exact hmin y (Finset.mem_erase.mp (hsub (Finset.mem_union_right _ hy))).2
    · exact hs x hx' y hy

lemma restrict_line {V S : Finset ℝ²} (hSV : S ⊆ V) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (hs : (S.filter (fun p => p ∈ L)).card = 4) :
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  apply R_Erdos101_erdos_101_R4.line_mem_four_of_subset hSV hL
  have he : S.filter (fun p => p ∈ L) = V.filter (fun p => p ∈ L) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hSV)
      (by rw [R_Erdos101_erdos_101_R4.four_points hL]; exact hs.ge)
  intro p hp
  rw [← he] at hp
  exact (Finset.mem_filter.mp hp).1

lemma global_bound (h1 : H1) (h2 : H2) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ V : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²), ∀ c : ℝ² → Fin 4,
      NonCollinearFor 5 (V : Set ℝ²) →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (∀ L ∈ A, ∀ i, ∃ p ∈ V, p ∈ L ∧ c p = i) →
      (A.card : ℝ) ≤ ε * (V.card : ℝ)^2 + M * (V.card : ℝ) := by
  classical
  obtain ⟨N₁, secants⟩ := h1 (ε / 12) (by positivity)
  obtain ⟨N₂, trisecants⟩ := h2 (ε / 12) (by positivity)
  let M := max 2 (max N₁ N₂)
  refine ⟨M, ?_⟩
  intro V
  induction hn : V.card using Nat.strong_induction_on generalizing V with
  | h n ih =>
    intro A c cap lines colors
    by_cases small : n ≤ M
    · have hb := R_Erdos101_erdos_101_R4.pair_bound lines
      have hnat : A.card ≤ M * n := by
        rw [hn] at hb
        have := Nat.mul_le_mul small (Nat.sub_le n 1)
        omega
      have hr : (A.card : ℝ) ≤ (M : ℝ) * n := by exact_mod_cast hnat
      linarith only [hr, mul_nonneg hε.le (sq_nonneg (n : ℝ))]
    have hn₁ : N₁ ≤ n := by dsimp [M] at small; omega
    have hn₂ : N₂ ≤ n := by dsimp [M] at small; omega
    have hnlarge : 2 ≤ n := by dsimp [M] at small; omega
    obtain ⟨X,Y,hU,hd,hx,hs⟩ := cut (n / 2) V (by omega)
    have hsum : X.card + Y.card = n := by rw [← Finset.card_union_of_disjoint hd, hU, hn]
    have b₁ : X.card ≤ Y.card + 1 := by omega
    have b₂ : Y.card ≤ X.card + 1 := by omega
    have hX : X ⊆ V := hU ▸ Finset.subset_union_left
    have hY : Y ⊆ V := hU ▸ Finset.subset_union_right
    let B (j : ℕ) := A.filter (fun L => (X.filter (fun p => p ∈ L)).card = j)
    have spec (j) (L) (hb : L ∈ B j) :
        L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (X.filter (fun p => p ∈ L)).card = j ∧ (Y.filter (fun p => p ∈ L)).card + j = 4 := by
      obtain ⟨ha,hj⟩ := Finset.mem_filter.mp hb
      have htot := R_Erdos101_erdos_101_R4.four_points (lines L ha)
      rw [← hU, Finset.filter_union, Finset.card_union_of_disjoint
        (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))] at htot
      change (X.filter (fun p => p ∈ L)).card = j at hj
      exact ⟨lines L ha, hj, by omega⟩
    have inherit_color (S : Finset ℝ²) (hS : S ⊆ V) (L) (hA : L ∈ A)
        (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (i : Fin 4) :
        ∃ p ∈ S, p ∈ L ∧ c p = i := by
      obtain ⟨p, hp, hpL, hcol⟩ := colors L hA i
      have he : S.filter (fun p => p ∈ L) = V.filter (fun p => p ∈ L) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hS)
          (by rw [R_Erdos101_erdos_101_R4.four_points hL,
            R_Erdos101_erdos_101_R4.four_points (lines L hA)])
      have hmem : p ∈ S.filter (fun q => q ∈ L) := by rw [he]; exact Finset.mem_filter.mpr ⟨hp,hpL⟩
      exact ⟨p, (Finset.mem_filter.mp hmem).1, hpL, hcol⟩
    have innerX := ih X.card (by omega) X rfl (B 4) c (cap.subset (Finset.coe_subset.mpr hX))
      (fun L hb => restrict_line hX (spec 4 L hb).1 (spec 4 L hb).2.1)
      (fun L hb => inherit_color X hX L (Finset.mem_filter.mp hb).1
        (restrict_line hX (spec 4 L hb).1 (spec 4 L hb).2.1))
    have innerY := ih Y.card (by omega) Y rfl (B 0) c (cap.subset (Finset.coe_subset.mpr hY))
      (fun L hb => restrict_line hY (spec 0 L hb).1 (by simpa using (spec 0 L hb).2.2))
      (fun L hb => inherit_color Y hY L (Finset.mem_filter.mp hb).1
        (restrict_line hY (spec 0 L hb).1 (by simpa using (spec 0 L hb).2.2)))
    have middle := secants X Y (B 2) c (hU ▸ hn ▸ hn₁) hd (Or.inl hs) b₁ b₂ (hU ▸ cap)
      (fun L hb => ⟨hU ▸ (spec 2 L hb).1,
        by simpa only [hU] using colors L (Finset.mem_filter.mp hb).1,
        (spec 2 L hb).2.1, by have := (spec 2 L hb).2.2; omega⟩)
    have left := trisecants X Y (B 3) c (hU ▸ hn ▸ hn₂) hd (Or.inl hs) b₁ b₂ (hU ▸ cap)
      (fun L hb => ⟨hU ▸ (spec 3 L hb).1,
        by simpa only [hU] using colors L (Finset.mem_filter.mp hb).1,
        (spec 3 L hb).2.1, by have := (spec 3 L hb).2.2; omega⟩)
    have hU' : Y ∪ X = V := (Finset.union_comm ..).trans hU
    have right := trisecants Y X (B 1) c (hU' ▸ hn ▸ hn₂) hd.symm (Or.inr hs) b₂ b₁ (hU' ▸ cap)
      (fun L hb => ⟨hU' ▸ (spec 1 L hb).1,
        by simpa only [hU'] using colors L (Finset.mem_filter.mp hb).1,
        by have := (spec 1 L hb).2.2; omega, (spec 1 L hb).2.1⟩)
    rw [hU, hn] at middle left
    rw [hU', hn] at right
    have total := Finset.sum_card_fiberwise_eq_card_filter A (Finset.range 5)
      (fun L : AffineSubspace ℝ ℝ² => (X.filter (fun p => p ∈ L)).card)
    have hall (L) (hL : L ∈ A) : (X.filter (fun p => p ∈ L)).card ∈ Finset.range 5 := by
      have hs' := spec ((X.filter (fun p => p ∈ L)).card) L (Finset.mem_filter.mpr ⟨hL, rfl⟩)
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.filter_true_of_mem hall] at total
    change (∑ j ∈ Finset.range 5, (B j).card) = A.card at total
    simp [Finset.sum_range_succ] at total
    have split : (X.card : ℝ) + Y.card = n := by exact_mod_cast hsum
    have bx : 4 * (X.card : ℝ) ≤ 3 * n := by exact_mod_cast (show 4 * X.card ≤ 3*n by omega)
    have by' : 4 * (Y.card : ℝ) ≤ 3 * n := by exact_mod_cast (show 4 * Y.card ≤ 3*n by omega)
    have contract : (X.card : ℝ)^2 + (Y.card : ℝ)^2 ≤ 3/4 * (n : ℝ)^2 := by
      linarith only [mul_le_mul_of_nonneg_right bx (Nat.cast_nonneg (α := ℝ) X.card),
        mul_le_mul_of_nonneg_right by' (Nat.cast_nonneg (α := ℝ) Y.card),
        congrArg (fun t : ℝ => t * n) split]
    have total' : ((B 0).card : ℝ) + (B 1).card + (B 2).card + (B 3).card + (B 4).card = A.card := by
      exact_mod_cast total
    linarith only [innerX, innerY, middle, left, right, total',
      mul_le_mul_of_nonneg_left contract hε.le, congrArg (fun t : ℝ => M*t) split]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4.H2 := by
  intro h1 h2 η hη
  obtain ⟨M, hM⟩ := global_bound h1 h2 (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M : ℝ) / η)
  refine ⟨N, ?_⟩
  classical
  intro V V0 V1 V2 V3 hn cap s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 _ _ _ _ A hA _
  let c (p : ℝ²) : Fin 4 := if p ∈ V0 then 0 else if p ∈ V1 then 1 else if p ∈ V2 then 2 else 3
  have palette (L) (hL : L ∈ A) (i : Fin 4) : ∃ p ∈ V, p ∈ L ∧ c p = i := by
    obtain ⟨_, e0, e1, e2, e3⟩ := hA L hL
    have pick (S : Finset ℝ²) (e : (S.filter (fun p => p ∈ L)).card = 1) : ∃ p ∈ S, p ∈ L := by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (S.filter (fun p => p ∈ L)).card by omega)
      exact ⟨p, Finset.mem_filter.mp hp⟩
    fin_cases i
    · obtain ⟨p,hp,hL'⟩ := pick V0 e0
      exact ⟨p,s0 hp,hL',by simp [c,hp]⟩
    · obtain ⟨p,hp,hL'⟩ := pick V1 e1
      exact ⟨p,s1 hp,hL',by simp [c,hp,Finset.disjoint_right.mp d01 hp]⟩
    · obtain ⟨p,hp,hL'⟩ := pick V2 e2
      exact ⟨p,s2 hp,hL',by simp [c,hp,Finset.disjoint_right.mp d02 hp,Finset.disjoint_right.mp d12 hp]⟩
    · obtain ⟨p,hp,hL'⟩ := pick V3 e3
      exact ⟨p,s3 hp,hL',by simp [c,Finset.disjoint_right.mp d03 hp,Finset.disjoint_right.mp d13 hp,
        Finset.disjoint_right.mp d23 hp]⟩
  have hlt : 2 * (M : ℝ) < (V.card : ℝ) * η := (div_lt_iff₀ hη).mp
    (hN.trans_le (Nat.cast_le.mpr hn))
  have hv : 0 < (V.card : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hη.le
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hb := hM V A c cap (fun L hL => (hA L hL).1) palette
  linarith only [hb, mul_lt_mul_of_pos_right hlt hv]

end OMA.R_Erdos101_erdos_101_R4_H2_R1
