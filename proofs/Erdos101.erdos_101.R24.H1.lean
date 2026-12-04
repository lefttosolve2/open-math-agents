import OMAReductions.R_Erdos101_erdos_101_R24

/-!
# Step Erdos101.erdos_101.R24.H1

Balanced `(2, 2)` chord-matched core with minimum-degree pruning at density `3 η / 16`.

A uniformly random two-colouring of `S` balances each four-point line with probability `6 / 16 = 3 / 8`,
so some colouring balances at least `(3 / 8) |B|` lines (pure double counting, no probability theory).
Deleting, for every vertex of current degree `< d`, all its incident lines (a greedy `d`-core) removes
fewer than `d * |S|` lines, and leaves a sub-family `B'` in which every used point has degree `≥ d`,
where `d = (3 η / 16) |S|`.  With `d * |S| = (3 η / 16) |S|²`, the surviving count is at least
`(3 / 8) η |S|² - (3 η / 16) |S|² = (3 η / 16) |S|²`.  The two colour classes restricted to `B'`
give `SL`, `SR`.
-/

namespace OMA.Erdos101R24

open scoped Classical Finset BigOperators EuclideanGeometry
open EuclideanGeometry

noncomputable section

/-- The four points of `S` lying on `L`. -/
def TL (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
  S.filter (fun p => p ∈ L)

/-- The points of `S` lying on some line of `E`. -/
def V (S : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²)) : Finset ℝ² :=
  E.biUnion (fun L => TL S L)

/-- Number of lines of `B` that are balanced by the colouring whose red set is `X`. -/
def balCount (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (X : Finset ℝ²) : ℕ :=
  (B.filter (fun L => (X ∩ TL S L).card = 2)).card

/-- Minimum-degree predicate for a sub-family `E` over the point set `S`. -/
def minDeg (S : Finset ℝ²) (d : ℝ) (E : Finset (AffineSubspace ℝ ℝ²)) : Prop :=
  ∀ p ∈ V S E, d ≤ ((E.filter (fun L => p ∈ L)).card : ℝ)

lemma TL_subset (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : TL S L ⊆ S := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1

lemma V_subset (S : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²)) : V S E ⊆ S := by
  intro p hp
  simp only [V, Finset.mem_biUnion] at hp
  obtain ⟨L, _, hpL⟩ := hp
  exact (Finset.mem_filter.mp hpL).1

lemma mem_V {S : Finset ℝ²} {E : Finset (AffineSubspace ℝ ℝ²)} {p : ℝ²} :
    p ∈ V S E ↔ ∃ L ∈ E, p ∈ S ∧ p ∈ L := by
  simp only [V, Finset.mem_biUnion, TL, Finset.mem_filter]

/-- Sum of `0/1` indicators equals the cardinality of the filtered set. -/
lemma indicator_sum_eq_card {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (∑ x ∈ s, if p x then (1 : ℕ) else 0) = (s.filter p).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- A single four-point line is balanced by exactly `6 * 2 ^ (|S| - 4)` subsets of `S`. -/
lemma perLineCount (S T : Finset ℝ²) (hTS : T ⊆ S) (hT : T.card = 4) :
    (S.powerset.filter (fun X => (X ∩ T).card = 2)).card = 6 * 2 ^ (S.card - 4) := by
  let prod : Finset (Finset ℝ² × Finset ℝ²) :=
    (T.powerset.filter (fun Y => Y.card = 2)) ×ˢ (S \ T).powerset
  let g : Finset ℝ² × Finset ℝ² → Finset ℝ² := fun YZ => YZ.1 ∪ YZ.2
  have hinter : ∀ {Y Z : Finset ℝ²}, Y ⊆ T → Z ⊆ S \ T → (Y ∪ Z) ∩ T = Y := by
    intro Y Z hY hZ
    ext a
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hYZ, haT⟩
      rcases hYZ with ha | ha
      · exact ha
      · exact absurd haT (Finset.mem_sdiff.mp (hZ ha)).2
    · intro ha
      exact ⟨Or.inl ha, hY ha⟩
  have hsdiff : ∀ {Y Z : Finset ℝ²}, Y ⊆ T → Z ⊆ S \ T → (Y ∪ Z) \ T = Z := by
    intro Y Z hY hZ
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hYZ, haT⟩
      rcases hYZ with ha | ha
      · exact absurd (hY ha) haT
      · exact ha
    · intro ha
      exact ⟨Or.inr ha, (Finset.mem_sdiff.mp (hZ ha)).2⟩
  have himg : S.powerset.filter (fun X => (X ∩ T).card = 2) = prod.image g := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_product,
      prod, g]
    constructor
    · rintro ⟨hXS, hXc⟩
      refine ⟨(X ∩ T, X \ T), ⟨⟨Finset.inter_subset_right, hXc⟩, ?_⟩, ?_⟩
      · intro a ha
        exact Finset.mem_sdiff.mpr ⟨hXS (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
      · ext a
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro ha
          by_cases h : a ∈ T
          · exact Or.inl ⟨ha, h⟩
          · exact Or.inr ⟨ha, h⟩
    · rintro ⟨⟨Y, Z⟩, ⟨⟨hYT, hYc⟩, hZ⟩, hYX⟩
      have hYT' : Y ⊆ T := hYT
      have hZS : Z ⊆ S \ T := hZ
      rw [← hYX]
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases Finset.mem_union.mp ha with h | h
        · exact hTS (hYT' h)
        · exact (Finset.mem_sdiff.mp (hZS h)).1
      · rw [hinter hYT' hZS, hYc]
  have hinj : Set.InjOn g (prod : Set (Finset ℝ² × Finset ℝ²)) := by
    intro YZ1 hP1 YZ2 hP2 heq
    simp only [Finset.mem_coe, prod, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
      at hP1 hP2
    obtain ⟨⟨hY1T, _⟩, hZ1⟩ := hP1
    obtain ⟨⟨hY2T, _⟩, hZ2⟩ := hP2
    simp only [g] at heq
    have hYeq : YZ1.1 = YZ2.1 := by
      rw [← hinter hY1T hZ1, heq, hinter hY2T hZ2]
    have hZeq : YZ1.2 = YZ2.2 := by
      rw [← hsdiff hY1T hZ1, heq, hsdiff hY2T hZ2]
    exact Prod.ext hYeq hZeq
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powerset]
  have h1 : (T.powerset.filter (fun Y => Y.card = 2)).card = 6 := by
    have hlen : T.powerset.filter (fun Y => Y.card = 2) = T.powersetCard 2 := by
      ext Y
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    rw [hlen, Finset.card_powersetCard, hT]
    decide
  have h2 : (2 : ℕ) ^ (S \ T).card = 2 ^ (S.card - 4) := by
    rw [Finset.card_sdiff_of_subset hTS, hT]
  rw [h1, h2]

/-- Total count of balanced incidences, summed over all subsets of `S`. -/
lemma sum_balCount (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (h4 : ∀ L ∈ B, (TL S L).card = 4) :
    (∑ X ∈ S.powerset, balCount S B X) = B.card * (6 * 2 ^ (S.card - 4)) := by
  have hstep : (∑ X ∈ S.powerset, balCount S B X)
      = ∑ X ∈ S.powerset, ∑ L ∈ B, (if (X ∩ TL S L).card = 2 then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro X _
    unfold balCount
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hstep, Finset.sum_comm]
  have hinner : ∀ L ∈ B,
      (∑ X ∈ S.powerset, (if (X ∩ TL S L).card = 2 then (1 : ℕ) else 0))
        = 6 * 2 ^ (S.card - 4) := by
    intro L hL
    rw [indicator_sum_eq_card]
    exact perLineCount S (TL S L) (TL_subset S L) (h4 L hL)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  simp

/-- Existence of a colouring balancing at least `(3/8) |B|` lines. -/
lemma exists_balanced (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ) (hη : 0 < η)
    (h4 : ∀ L ∈ B, (TL S L).card = 4)
    (hB : η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ)) (hn4 : 4 ≤ S.card) :
    ∃ X ⊆ S, (3 / 8) * (B.card : ℝ) ≤ (balCount S B X : ℝ) := by
  have htotalR : (∑ X ∈ S.powerset, (balCount S B X : ℝ))
      = (B.card : ℝ) * (6 * (2 : ℝ) ^ (S.card - 4)) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (sum_balCount S B h4)
    push_cast at h
    simpa using h
  have hc : (6 : ℝ) * (2 : ℝ) ^ (S.card - 4) = (3 / 8) * (2 : ℝ) ^ S.card := by
    have hpc : (2 : ℝ) ^ S.card = (2 : ℝ) ^ (S.card - 4) * 2 ^ 4 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpc]
    ring
  have hne : (S.powerset).Nonempty := ⟨∅, by simp⟩
  have hle_sum : (∑ X ∈ S.powerset, (3 / 8) * (B.card : ℝ))
      ≤ ∑ X ∈ S.powerset, (balCount S B X : ℝ) := by
    have hsumf : (∑ X ∈ S.powerset, (3 / 8) * (B.card : ℝ))
        = (3 / 8) * (B.card : ℝ) * (2 : ℝ) ^ S.card := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
      push_cast
      ring
    have hsumg : (∑ X ∈ S.powerset, (balCount S B X : ℝ))
        = (3 / 8) * (B.card : ℝ) * (2 : ℝ) ^ S.card := by
      rw [htotalR, hc]
      ring
    rw [hsumf, hsumg]
  obtain ⟨X, hXmem, hXle⟩ := Finset.exists_le_of_sum_le hne hle_sum
  exact ⟨X, Finset.mem_powerset.mp hXmem, hXle⟩

/-- Greedy `d`-core: a sub-family with minimum degree `≥ d` losing `≤ d * |V|` lines. -/
lemma core_exists_aux (S : Finset ℝ²) (d : ℝ) (hd : 0 < d) :
    ∀ (N : ℕ) (E : Finset (AffineSubspace ℝ ℝ²)), E.card ≤ N →
      ∃ E' ⊆ E, minDeg S d E' ∧
        ((E.card : ℝ) - (E'.card : ℝ) ≤ d * ((V S E).card : ℝ)) := by
  intro N
  induction N with
  | zero =>
    intro E hE
    have hE0 : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hE)
    subst hE0
    refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · intro p hp
      simp [V] at hp
    · simp only [Finset.card_empty, Nat.cast_zero, sub_self]
      exact mul_nonneg (le_of_lt hd) (Nat.cast_nonneg _)
  | succ N ih =>
    intro E hE
    by_cases hsmall : E.card ≤ N
    · exact ih E hsmall
    · push_neg at hsmall
      have hEcard : E.card = N + 1 := by omega
      by_cases hA : ∀ p ∈ V S E, d ≤ ((E.filter (fun L => p ∈ L)).card : ℝ)
      · refine ⟨E, Finset.Subset.refl E, hA, ?_⟩
        have hnn : (0 : ℝ) ≤ d * ((V S E).card : ℝ) :=
          mul_nonneg (le_of_lt hd) (Nat.cast_nonneg _)
        simpa using hnn
      · push_neg at hA
        obtain ⟨p, hpV, hpd⟩ := hA
        have hpVE : p ∈ V S E := hpV
        rw [mem_V] at hpV
        obtain ⟨Lp, hLpE, hpS, hpLp⟩ := hpV
        have hdegpos : 0 < (E.filter (fun L => p ∈ L)).card := by
          rw [Finset.card_pos]
          exact ⟨Lp, Finset.mem_filter.mpr ⟨hLpE, hpLp⟩⟩
        set E1 : Finset (AffineSubspace ℝ ℝ²) := E.filter (fun L => ¬ p ∈ L) with hE1def
        have hpart : (E.filter (fun L => p ∈ L)).card + E1.card = E.card := by
          rw [hE1def, Finset.card_filter_add_card_filter_not]
        have hE1le : E1.card ≤ N := by omega
        obtain ⟨E', hE'sub, hE'deg, hE'bound⟩ := ih E1 hE1le
        have hpVE1 : p ∉ V S E1 := by
          rw [mem_V]
          rintro ⟨L, hL, _, hpL⟩
          rw [hE1def] at hL
          exact (Finset.mem_filter.mp hL).2 hpL
        have hVsub : V S E1 ⊆ V S E := by
          intro q hq
          rw [mem_V] at hq ⊢
          obtain ⟨L, hL, hqS, hqL⟩ := hq
          rw [hE1def] at hL
          exact ⟨L, (Finset.mem_filter.mp hL).1, hqS, hqL⟩
        have hssub : V S E1 ⊂ V S E :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hVsub, fun hEq => hpVE1 (hEq.symm ▸ hpVE)⟩
        have hcardlt : (V S E1).card < (V S E).card := Finset.card_lt_card hssub
        have hVle : ((V S E1).card : ℝ) ≤ ((V S E).card : ℝ) - 1 := by
          have hnat : (V S E1).card + 1 ≤ (V S E).card := hcardlt
          have h2 : ((V S E1).card : ℝ) + 1 ≤ ((V S E).card : ℝ) := by exact_mod_cast hnat
          linarith
        have hdegeq : (E.card : ℝ)
            = (E1.card : ℝ) + ((E.filter (fun L => p ∈ L)).card : ℝ) := by
          have : E.card = (E.filter (fun L => p ∈ L)).card + E1.card := hpart.symm
          have hcast : (E.card : ℝ)
              = ((E.filter (fun L => p ∈ L)).card : ℝ) + (E1.card : ℝ) := by
            exact_mod_cast this
          rw [hcast]; ring
        have hE1sub : E1 ⊆ E := by rw [hE1def]; exact Finset.filter_subset _ _
        refine ⟨E', hE'sub.trans hE1sub, hE'deg, ?_⟩
        have hcombine : (E.card : ℝ) - (E'.card : ℝ)
            = ((E.filter (fun L => p ∈ L)).card : ℝ)
              + ((E1.card : ℝ) - (E'.card : ℝ)) := by
          rw [hdegeq]; ring
        rw [hcombine]
        have hdegR : ((E.filter (fun L => p ∈ L)).card : ℝ) < d := hpd
        have hmul : d * ((V S E1).card : ℝ) ≤ d * ((V S E).card : ℝ) - d := by
          have h0 := mul_le_mul_of_nonneg_left hVle (le_of_lt hd)
          have heq : d * (((V S E).card : ℝ) - 1) = d * ((V S E).card : ℝ) - d := by ring
          linarith
        have hle2 : ((E.filter (fun L => p ∈ L)).card : ℝ) + d * ((V S E1).card : ℝ)
            ≤ d * ((V S E).card : ℝ) := by linarith
        linarith [hE'bound, hle2]

theorem h1_main : OMA.R_Erdos101_erdos_101_R24.H1 := by
  intro S B η hη h4 hB
  by_cases hS0 : S.card = 0
  · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
    refine ⟨∅, ∅, ∅, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hSempty]
  · have hBne : B ≠ ∅ := by
      intro hB0
      have hle : η * (S.card : ℝ) ^ 2 ≤ 0 := by
        have := hB; rw [hB0] at this
        simpa using this
      have hpos : 0 < η * (S.card : ℝ) ^ 2 := by
        have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
        positivity
      linarith
    obtain ⟨L0, hL0⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
    have hn4 : 4 ≤ S.card := by
      have hc := h4 L0 hL0
      have hle := Finset.card_filter_le S (fun p => p ∈ L0)
      omega
    obtain ⟨X, hXsub, hXbal⟩ := exists_balanced S B η hη h4 hB hn4
    have hXbal' : (3 / 8) * (η * (S.card : ℝ) ^ 2) ≤ (balCount S B X : ℝ) := by
      have h2 : (3 / 8) * (η * (S.card : ℝ) ^ 2) ≤ (3 / 8) * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_left hB (by norm_num)
      linarith
    have hdpos : 0 < (3 * η / 16) * (S.card : ℝ) := by
      have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
      positivity
    set d : ℝ := (3 * η / 16) * (S.card : ℝ) with hd
    set Bbal : Finset (AffineSubspace ℝ ℝ²) := B.filter (fun L => (X ∩ TL S L).card = 2)
      with hBbal
    have hBbal_sub : Bbal ⊆ B := by rw [hBbal]; exact Finset.filter_subset _ _
    have hbalcard : balCount S B X = Bbal.card := by
      unfold balCount
      rw [← hBbal]
    have hbalcardR : (balCount S B X : ℝ) = (Bbal.card : ℝ) := by rw [hbalcard]
    obtain ⟨B', hB'sub, hB'deg, hB'bound⟩ := core_exists_aux S d hdpos Bbal.card Bbal le_rfl
    have hVbal_le : ((V S Bbal).card : ℝ) ≤ (S.card : ℝ) := by
      have h := Finset.card_le_card (V_subset S Bbal)
      exact_mod_cast h
    have hstep1 : (B'.card : ℝ) ≥ (Bbal.card : ℝ) - d * (S.card : ℝ) := by
      have hmul : d * ((V S Bbal).card : ℝ) ≤ d * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hVbal_le (le_of_lt hdpos)
      linarith [hB'bound, hmul]
    have hdn : d * (S.card : ℝ) = (3 * η / 16) * (S.card : ℝ) ^ 2 := by
      rw [hd]; ring
    have hbal_ge : (Bbal.card : ℝ) ≥ (3 / 8) * (η * (S.card : ℝ) ^ 2) := by
      rw [← hbalcardR]; exact hXbal'
    have hB'lower : (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := by
      nlinarith [hstep1, hbal_ge, hdn]
    -- Build SL, SR.
    set SL : Finset ℝ² := X ∩ V S B' with hSL
    set SR : Finset ℝ² := V S B' \ X with hSR
    have hSLsub : SL ⊆ S := by
      rw [hSL]
      intro q hq
      exact hXsub (Finset.mem_inter.mp hq).1
    have hSRsub : SR ⊆ S := by
      rw [hSR]
      intro q hq
      exact V_subset S B' (Finset.mem_sdiff.mp hq).1
    have hdisj : Disjoint SL SR := by
      rw [hSL, hSR]
      refine Finset.disjoint_left.mpr ?_
      intro q hq1 hq2
      rw [Finset.mem_inter] at hq1
      rw [Finset.mem_sdiff] at hq2
      exact hq2.2 hq1.1
    have hB'subB : B' ⊆ B := hB'sub.trans hBbal_sub
    have hcond6 : ∀ L ∈ B',
        (SL.filter (fun q => q ∈ L)).card = 2 ∧ (SR.filter (fun q => q ∈ L)).card = 2 := by
      intro L hL
      have hLbal : L ∈ Bbal := hB'sub hL
      rw [hBbal] at hLbal
      have hLcard : (X ∩ TL S L).card = 2 := (Finset.mem_filter.mp hLbal).2
      have hTLcard : (TL S L).card = 4 := show (TL S L).card = 4 from h4 L (hB'subB hL)
      constructor
      · have hSLf : SL.filter (fun q => q ∈ L) = X ∩ TL S L := by
          rw [hSL]
          ext q
          simp only [Finset.mem_filter, Finset.mem_inter, mem_V, TL]
          constructor
          · rintro ⟨⟨hqX, hqV⟩, hqL⟩
            exact ⟨hqX, hXsub hqX, hqL⟩
          · rintro ⟨hqX, hqS, hqL⟩
            exact ⟨⟨hqX, ⟨L, hL, hqS, hqL⟩⟩, hqL⟩
        rw [hSLf, hLcard]
      · have hSRf : SR.filter (fun q => q ∈ L) = TL S L \ X := by
          rw [hSR]
          ext q
          simp only [Finset.mem_filter, Finset.mem_sdiff, mem_V, TL]
          constructor
          · rintro ⟨⟨hqV, hqX⟩, hqL⟩
            obtain ⟨L', _, hqS, _⟩ := hqV
            exact ⟨⟨hqS, hqL⟩, hqX⟩
          · rintro ⟨⟨hqS, hqL⟩, hqX⟩
            exact ⟨⟨⟨L, hL, hqS, hqL⟩, hqX⟩, hqL⟩
        rw [hSRf]
        have hEq : TL S L \ X = TL S L \ (X ∩ TL S L) := by
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_inter]
          tauto
        rw [hEq, Finset.card_sdiff_of_subset Finset.inter_subset_right, hTLcard, hLcard]
    have hSLSR : SL ∪ SR = V S B' := by
      rw [hSL, hSR]
      ext q
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hcond7 : ∀ p ∈ SL ∪ SR,
        (3 * η / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp
      rw [hSLSR] at hp
      have h2 := hB'deg p hp
      rw [hd] at h2
      exact h2
    exact ⟨SL, SR, B', hSLsub, hSRsub, hdisj, hB'subB, hB'lower, hcond6, hcond7⟩

end

end OMA.Erdos101R24

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R24.H1 := OMA.Erdos101R24.h1_main
