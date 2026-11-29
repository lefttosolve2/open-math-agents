import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R7.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R7.H2.R1.H2.R3
-- Credit: @tarnhold

/-! Iterative complete-4-line minimum-degree core peeling for `Erdos101.R7.H2.R1.H2.R3.H1`. -/

open EuclideanGeometry
open scoped Classical

private lemma line_mem_erase_of_notMem {W : Finset ℝ²} {l : AffineSubspace ℝ ℝ²} {p : ℝ²}
    (hl : l ∈ linesWithPointsFor 4 (W : Set ℝ²)) (hp : p ∉ l) :
    l ∈ linesWithPointsFor 4 ((W.erase p : Finset ℝ²) : Set ℝ²) := by
  have hinter : (l : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ (W : Set ℝ²) := by
    ext q
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨hql, _, hqW⟩
      exact ⟨hql, hqW⟩
    · rintro ⟨hql, hqW⟩
      refine ⟨hql, fun hqp => hp (hqp ▸ hql), hqW⟩
  have hcard : ((l : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²)).ncard = 4 := by
    rw [hinter]
    exact hl.2
  have hfin : ((l : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²)).Finite :=
    (W.erase p).finite_toSet.subset Set.inter_subset_right
  have h2 : 1 < ((W.erase p).filter (fun q => q ∈ l)).card := by
    have heq : (((W.erase p).filter (fun q => q ∈ l) : Finset ℝ²) : Set ℝ²) =
        (l : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²) := by
      ext q
      simp [and_comm]
    rw [← Set.ncard_coe_finset, heq, hcard]
    decide
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  obtain ⟨haW, hal⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbW, hbl⟩ := Finset.mem_filter.mp hb
  obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := hl
  have hline : line[ℝ, a, b] = line[ℝ, u, v] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hal hbl hab
  refine ⟨⟨a, haW, b, hbW, hab, hline⟩, hcard⟩

private lemma peel_core (t : ℝ) (ht : 0 ≤ t) :
    ∀ n : ℕ, ∀ (W' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
      W'.card = n →
      (∀ l ∈ L', l ∈ linesWithPointsFor 4 (W' : Set ℝ²)) →
      ∃ (W'' : Finset ℝ²) (L'' : Finset (AffineSubspace ℝ ℝ²)),
        W'' ⊆ W' ∧ L'' ⊆ L' ∧
        (∀ l ∈ L'', l ∈ linesWithPointsFor 4 (W'' : Set ℝ²)) ∧
        (L'.card : ℝ) - (L''.card : ℝ) ≤ t * ((W'.card : ℝ) - (W''.card : ℝ)) ∧
        (∀ p ∈ W'', t ≤ ((L''.filter (fun l => p ∈ l)).card : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W' L' hcard hL'
    by_cases hall : ∀ p ∈ W', t ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)
    · exact ⟨W', L', Finset.Subset.refl _, Finset.Subset.refl _, hL', by simp, hall⟩
    · push Not at hall
      obtain ⟨p, hpW', hpdeg⟩ := hall
      let W1 : Finset ℝ² := W'.erase p
      let L1 : Finset (AffineSubspace ℝ ℝ²) := L'.filter (fun l => p ∉ l)
      have hW1_lt : W1.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hpW'
      have hL1_four : ∀ l ∈ L1, l ∈ linesWithPointsFor 4 (W1 : Set ℝ²) := by
        intro l hl
        obtain ⟨hlL', hpl⟩ := Finset.mem_filter.mp hl
        exact line_mem_erase_of_notMem (hL' l hlL') hpl
      obtain ⟨W'', L'', hW''1, hL''1, hL''four, hloss, hmindeg⟩ :=
        ih W1.card hW1_lt W1 L1 rfl hL1_four
      refine ⟨W'', L'', hW''1.trans (Finset.erase_subset p W'),
        hL''1.trans (Finset.filter_subset _ L'), hL''four, ?_, hmindeg⟩
      have hsplit_L : (L'.filter (fun l => p ∈ l)).card + L1.card = L'.card :=
        Finset.card_filter_add_card_filter_not (s := L') (p := fun l => p ∈ l)
      have hsplit_W : W1.card + 1 = W'.card := Finset.card_erase_add_one hpW'
      have hsplit_Lr : ((L'.filter (fun l => p ∈ l)).card : ℝ) + (L1.card : ℝ) = (L'.card : ℝ) := by
        exact_mod_cast hsplit_L
      have hsplit_Wr : (W1.card : ℝ) + 1 = (W'.card : ℝ) := by
        exact_mod_cast hsplit_W
      nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.H1 := by
  intro ρ hρ _ W L _ hL hLcard
  let t : ℝ := ρ * (W.card : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨W', L', hW'W, hL'L, hL'four, hloss, hmindeg⟩ :=
    peel_core t ht W.card W L rfl hL
  have hL'_ge : (2 * ρ) * (W.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hW'_nn : (0 : ℝ) ≤ (W'.card : ℝ) := Nat.cast_nonneg _
    have h1 : t * ((W.card : ℝ) - (W'.card : ℝ)) ≤ t * (W.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) ht
    have h2 : t * (W.card : ℝ) = ρ * (W.card : ℝ) ^ 2 := by dsimp [t]; ring
    linarith
  have hpack := OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.four_line_pair_packing hL'four
  have h12 : 12 * L'.card ≤ W'.card * W'.card := by
    calc
      12 * L'.card ≤ W'.card * (W'.card - 1) := hpack
      _ ≤ W'.card * W'.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h12r : 12 * (L'.card : ℝ) ≤ (W'.card : ℝ) ^ 2 := by
    have h' : ((12 * L'.card : ℕ) : ℝ) ≤ ((W'.card * W'.card : ℕ) : ℝ) := by exact_mod_cast h12
    push_cast at h'
    linarith [sq (W'.card : ℝ)]
  have hW'_sq : (24 * ρ) * (W.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ^ 2 := by linarith
  exact ⟨W', L', hW'W, hL'L, hL'four, hL'_ge, hW'_sq, hmindeg⟩
