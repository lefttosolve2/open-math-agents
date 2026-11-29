import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R7.H2.R1.H2.R3.H1
-- Credit: @trnorga

-- line_eq_of_two_pts and card_inter_eq_four are reproduced from @DPS0340's merged proof of
-- Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R2.H1.

open EuclideanGeometry Finset
open scoped Classical

namespace OMA.HD
lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

lemma card_inter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

end OMA.HD

lemma OMA.lines4_erase {S : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 ((S.erase p : Finset ℝ²) : Set ℝ²) := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at hL ⊢
  obtain ⟨⟨x, hx, y, hy, hxy, rfl⟩, hc⟩ := hL
  have hxp : x ≠ p := fun e => hp (e ▸ left_mem_affineSpan_pair ℝ x y)
  have hyp : y ≠ p := fun e => hp (e ▸ right_mem_affineSpan_pair ℝ x y)
  refine ⟨⟨x, by simp [hx, hxp], y, by simp [hy, hyp], hxy, rfl⟩, ?_⟩
  have : ((line[ℝ, x, y] : Set ℝ²) ∩ ↑(S.erase p)) = (line[ℝ, x, y] : Set ℝ²) ∩ ↑S := by
    ext z; simp only [Set.mem_inter_iff, Finset.coe_erase, Set.mem_diff, Finset.mem_coe,
      Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun e => hp (e ▸ h1)⟩
  rw [this]; exact hc

lemma OMA.prune (τ : ℝ) (hτ : 0 ≤ τ) : ∀ (n : ℕ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    S.card = n → (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ S' ⊆ S, ∃ A' ⊆ A, (A.card : ℝ) ≤ (A'.card : ℝ) + τ * (S.card : ℝ) ∧
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
      (∀ p ∈ S', τ ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S A hn hA
  by_cases hgood : ∀ p ∈ S, τ ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
  · refine ⟨S, subset_rfl, A, subset_rfl, ?_, hA, hgood⟩
    have : (0 : ℝ) ≤ τ * S.card := mul_nonneg hτ (Nat.cast_nonneg _)
    linarith
  push Not at hgood
  obtain ⟨p, hp, hlt⟩ := hgood
  set A1 := A.filter (fun L => p ∉ L)
  have hA1 : ∀ L ∈ A1, L ∈ linesWithPointsFor 4 ((S.erase p : Finset ℝ²) : Set ℝ²) := fun L hL =>
    OMA.lines4_erase (hA L (Finset.mem_filter.1 hL).1) (Finset.mem_filter.1 hL).2
  have hcard : (S.erase p).card < n := by
    have := Finset.card_pos.2 ⟨p, hp⟩
    rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨S', hS', A', hA', hineq, h2, h3⟩ := ih _ hcard (S.erase p) A1 rfl hA1
  refine ⟨S', hS'.trans (Finset.erase_subset _ _), A', hA'.trans (Finset.filter_subset _ _),
    ?_, h2, h3⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun L => p ∈ L)
  have hS1 : ((S.erase p).card : ℝ) + 1 = S.card := by
    rw [Finset.card_erase_of_mem hp]
    have : 1 ≤ S.card := Finset.card_pos.2 ⟨p, hp⟩
    rw [Nat.cast_sub this]; ring
  have hsplitR : (A.card : ℝ) = ((A.filter (fun L => p ∈ L)).card : ℝ) + (A1.card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  nlinarith


lemma OMA.deg3 {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card := by
  set F := A.filter (fun L => p ∈ L)
  let g : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
  have hg : ∀ L ∈ F, (g L).card = 3 := fun L hL => by
    have h4 := OMA.HD.card_inter_eq_four (hA L (mem_filter.1 hL).1)
    rw [card_erase_of_mem (mem_filter.2 ⟨hp, (mem_filter.1 hL).2⟩), h4]
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint g := by
    intro L1 h1 L2 h2 hne
    rw [Function.onFun, disjoint_left]
    intro x hx1 hx2
    obtain ⟨hxp, hx1⟩ := mem_erase.1 hx1
    obtain ⟨-, hx2⟩ := mem_erase.1 hx2
    rw [Finset.mem_coe] at h1 h2
    exact hne (OMA.HD.line_eq_of_two_pts (hA L1 (mem_filter.1 h1).1) (hA L2 (mem_filter.1 h2).1)
      (Ne.symm hxp) (mem_filter.1 h1).2 (mem_filter.1 hx1).2 (mem_filter.1 h2).2 (mem_filter.1 hx2).2)
  have hsub : F.biUnion g ⊆ S.erase p := fun x hx => by
    obtain ⟨L, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨hxp, hx⟩ := mem_erase.1 hx
    exact mem_erase.2 ⟨hxp, (mem_filter.1 hx).1⟩
  have := card_le_card hsub
  rw [card_biUnion hdisj, sum_congr rfl hg, sum_const, smul_eq_mul, card_erase_of_mem hp] at this
  have := card_pos.2 ⟨p, hp⟩
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.H1 := by
  intro ρ hρ hρ1 W L _ hL hcard
  have hτ : (0 : ℝ) ≤ ρ * W.card := by positivity
  obtain ⟨W', hW', L', hL', hineq, h4, hdeg⟩ := OMA.prune (ρ * W.card) hτ _ W L rfl hL
  refine ⟨W', L', hW', hL', h4, by nlinarith, ?_, hdeg⟩
  have hinc : ∑ p ∈ W', (L'.filter (fun l => p ∈ l)).card = 4 * L'.card := by
    calc ∑ p ∈ W', (L'.filter (fun l => p ∈ l)).card
        = ∑ l ∈ L', (W'.filter (fun p => p ∈ l)).card := by
          simp only [card_filter]; exact sum_comm
      _ = ∑ _l ∈ L', 4 := sum_congr rfl fun l hl => OMA.HD.card_inter_eq_four (h4 l hl)
      _ = 4 * L'.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hb : ∀ p ∈ W', 3 * (L'.filter (fun l => p ∈ l)).card ≤ W'.card := fun p hp => by
    have := OMA.deg3 h4 hp; omega
  have h12 : 12 * L'.card ≤ W'.card * W'.card := by
    have : ∑ p ∈ W', 3 * (L'.filter (fun l => p ∈ l)).card ≤ ∑ _p ∈ W', W'.card := sum_le_sum hb
    rw [← mul_sum, hinc, sum_const, smul_eq_mul] at this
    omega
  have h12R : 12 * (L'.card : ℝ) ≤ (W'.card : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h12
  nlinarith
