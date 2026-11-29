import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2

/-!
# Melchior Pair-Counting, Minimum-Degree Core Extraction, and Density Regime Split
for `Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R1.H3.R2.H2`

1. **Unconditional closure of small densities `1 ≤ s ≤ 3`**:
   Combining the Melchior premise `(linesWithPointsFor 4 T).ncard ≤ (linesWithPointsFor 2 T).ncard`
   (for `5 ≤ T.card`) with disjoint ordered-pair counting in `T.«offDiag»` across `2`-point and
   `4`-point lines proves `14 * A.card ≤ T.card * (T.card - 1) < T.card ^ 2`, settling `1 ≤ s ≤ 3`
   inline (`4 * s ≤ 12 < 14`).
2. **Unconditional closure of `C = 0` and anchor-size bounds**:
   Any nonempty `T` with `B`-line generation forces `B.Nonempty` (closing `C = 0`), and choosing
   `4 * C ≤ T.card` ensures `2 * B.card ≤ T.card`.
3. **Iterative minimum-degree oblique core extraction**:
   Any counterexample `A` with `T.card ^ 2 ≤ 4 * s * A.card` admits a core `U ⊆ T` and `L ⊆ A`
   disjoint from `B` (forcing `3 ≤ B.card`) such that `T.card ≤ 8 * s * U.card`,
   `T.card ^ 2 ≤ 8 * s * L.card`, `12 * L.card ≤ U.card * (U.card - 1)`, every `l ∈ L` is an
   oblique `4`-point line of both `T` and `U` avoiding `B`, and every `p ∈ U` has degree
   `T.card ≤ 8 * s * (L.filter (p ∈ ·)).card`.
4. **Sharp core-density split (`2 * U.card ≤ T.card` vs `T.card < 2 * U.card`)**:
   In the sparse core `2 * U.card ≤ T.card`, `3 * T.card ^ 2 ≤ 2 * s * U.card * (U.card - 1)`
   automatically forces `7 ≤ s` (closing `s = 4, 5, 6` in the sparse branch).
-/

-- Credit: @LiJiaHua1024

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R2

open EuclideanGeometry Finset
open scoped Classical

private lemma k_lines_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithPointsFor k (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma k_points {k : ℕ} {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = k := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {k : ℕ} {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma line_mem_four_of_subset {V S : Finset ℝ²} (hVS : V ⊆ S)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ V) :
    L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  have hcardS : (S.filter (fun p => p ∈ L)).card = 4 := k_points hL
  have hflt : V.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpV, hpL⟩
      exact ⟨hVS hpV, hpL⟩
    · rintro ⟨hpS, hpL⟩
      exact ⟨hsub (Finset.mem_filter.mpr ⟨hpS, hpL⟩), hpL⟩
  have hgt : 1 < (S.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.«one_lt_card».«mp» hgt
  have hpV : p ∈ V := hsub hp
  have hqV : q ∈ V := hsub hq
  have hpL : p ∈ L := (Finset.mem_filter.«mp» hp).2
  have hqL : q ∈ L := (Finset.mem_filter.«mp» hq).2
  refine ⟨⟨p, hpV, q, hqV, hne, line_through hL hpL hqL hne⟩, ?_⟩
  have he : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext r
    simp [and_comm]
  rw [← he, Set.ncard_coe_finset, hflt, hcardS]

private lemma fourteen_mul_card_le_offDiag {T : Finset ℝ²}
    (hmel : (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    14 * A.card ≤ T.card * (T.card - 1) := by
  let f2 := k_lines_finite 2 T
  let f4 := k_lines_finite 4 T
  let L2 : Finset (AffineSubspace ℝ ℝ²) := f2.«toFinset»
  let L4 : Finset (AffineSubspace ℝ ℝ²) := f4.«toFinset»
  have hL2_card : L2.card = (linesWithPointsFor 2 (T : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset, f2.coe_toFinset]
  have hL4_card : L4.card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset, f4.coe_toFinset]
  have hA_le : A.card ≤ L4.card := by
    apply Finset.card_le_card
    intro L hL
    exact f4.mem_toFinset.mpr (hA4 L hL)
  have hdisj24 : Disjoint L2 L4 := by
    apply Finset.disjoint_left.mpr
    intro L h2 h4
    have c2 := k_points (f2.mem_toFinset.«mp» h2)
    have c4 := k_points (f4.mem_toFinset.«mp» h4)
    omega
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (T.filter (fun p => p ∈ L)).«offDiag»
  have hP2 : ∀ L ∈ L2, (P L).card = 2 := by
    intro L hL
    dsimp only [P]
    rw [Finset.«offDiag_card», k_points (f2.mem_toFinset.«mp» hL)]
  have hP4 : ∀ L ∈ L4, (P L).card = 12 := by
    intro L hL
    dsimp only [P]
    rw [Finset.«offDiag_card», k_points (f4.mem_toFinset.«mp» hL)]
  have hspan : ∀ L ∈ L2 ∪ L4, ∀ {p q : ℝ²}, p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hne
    rcases Finset.mem_union.«mp» hL with h2 | h4
    · exact line_through (f2.mem_toFinset.«mp» h2) hp hq hne
    · exact line_through (f4.mem_toFinset.«mp» h4) hp hq hne
  have hdisjP : ((L2 ∪ L4 : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L1 hL1 L2' hL2' hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpqne⟩ := Finset.mem_offDiag.«mp» hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.«mp» hpq2
    have e1 := hspan L1 hL1 (Finset.mem_filter.«mp» hp1).2 (Finset.mem_filter.«mp» hq1).2 hpqne
    have e2 := hspan L2' hL2' (Finset.mem_filter.«mp» hp2).2 (Finset.mem_filter.«mp» hq2).2 hpqne
    exact hne (e1.symm.trans e2)
  have hsubP : (L2 ∪ L4).«biUnion» P ⊆ T.«offDiag» := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.«mp» hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.«mp» hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.«mp» hp).1, (Finset.mem_filter.«mp» hq).1, hne⟩
  have hc := Finset.card_le_card hsubP
  rw [Finset.card_biUnion hdisjP, Finset.sum_union hdisj24,
    Finset.sum_congr rfl hP2, Finset.sum_congr rfl hP4,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    Finset.«offDiag_card», ← Nat.mul_sub_one] at hc
  omega

private lemma core_functional (T : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) (m : ℕ) :
    ∃ A' ⊆ G, m * G.card ≤ m * A'.card + T.card * T.card ∧
      ∀ p ∈ T, (∃ L ∈ A', p ∈ L) → T.card ≤ m * (A'.filter (fun L => p ∈ L)).card := by
  let V : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun L' => T.filter (fun p => ∃ L ∈ L', p ∈ L)
  let f : Finset (AffineSubspace ℝ ℝ²) → ℤ :=
    fun L' => (m : ℤ) * (L'.card : ℤ) - (T.card : ℤ) * ((V L').card : ℤ)
  obtain ⟨Ls, hLs, hmax⟩ := Finset.exists_max_image G.powerset f
    ⟨G, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [Finset.mem_powerset] at hLs
  refine ⟨Ls, hLs, ?_, ?_⟩
  · have h1 : (m : ℤ) * (G.card : ℤ) - (T.card : ℤ) * ((V G).card : ℤ)
        ≤ (m : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
      hmax G (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    have hV' : ((V G).card : ℤ) ≤ (T.card : ℤ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have a : (T.card : ℤ) * ((V G).card : ℤ) ≤ (T.card : ℤ) * (T.card : ℤ) :=
      mul_le_mul_of_nonneg_left hV' (Nat.cast_nonneg _)
    have b : (0 : ℤ) ≤ (T.card : ℤ) * ((V Ls).card : ℤ) := by positivity
    have hgoal : (m : ℤ) * (G.card : ℤ) ≤ (m : ℤ) * (Ls.card : ℤ) + (T.card : ℤ) * (T.card : ℤ) := by
      linarith
    exact_mod_cast hgoal
  · intro p hpT hex
    have hpV : p ∈ V Ls := Finset.mem_filter.mpr ⟨hpT, hex⟩
    have h2 : (m : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ)
        - (T.card : ℤ) * ((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ)
        ≤ (m : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
      hmax _ (Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hLs))
    have hVsub : V (Ls.filter (fun L => ¬ p ∈ L)) ⊆ (V Ls).erase p := by
      intro q hq
      obtain ⟨hqT, L, hL, hqL⟩ := Finset.mem_filter.«mp» hq
      obtain ⟨hLs', hpL⟩ := Finset.mem_filter.«mp» hL
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqT, L, hLs', hqL⟩⟩
      rintro rfl
      exact hpL hqL
    have hVc : (V (Ls.filter (fun L => ¬ p ∈ L))).card + 1 ≤ (V Ls).card := by
      have h3 := Finset.card_le_card hVsub
      rw [Finset.card_erase_of_mem hpV] at h3
      have h4 : 0 < (V Ls).card := Finset.card_pos.mpr ⟨p, hpV⟩
      omega
    have hsplit : (Ls.filter (fun L => p ∈ L)).card + (Ls.filter (fun L => ¬ p ∈ L)).card
        = Ls.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun x _ h1 h2 => h2 h1))]
      congr 1
      ext L
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hVc' : ((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ) + 1 ≤ ((V Ls).card : ℤ) := by
      exact_mod_cast hVc
    have hsplit' : ((Ls.filter (fun L => p ∈ L)).card : ℤ)
        + ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ) = (Ls.card : ℤ) := by
      exact_mod_cast hsplit
    have hT : (T.card : ℤ) * (((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ) + 1)
        ≤ (T.card : ℤ) * ((V Ls).card : ℤ) :=
      mul_le_mul_of_nonneg_left hVc' (Nat.cast_nonneg _)
    have e : (m : ℤ) * (Ls.card : ℤ) = (m : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ)
        + (m : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ) := by
      rw [← hsplit']
      ring
    have hfin : (T.card : ℤ) ≤ (m : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ) := by
      linarith
    exact_mod_cast hfin

private lemma extract_core (m : ℕ) (T : Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ l ∈ A, l ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hdense : T.card ^ 2 ≤ m * A.card) :
    ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ L ⊆ A ∧ T.card ≤ 2 * m * U.card ∧ T.card ^ 2 ≤ 2 * m * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      (∀ p ∈ U, T.card ≤ 2 * m * (L.filter (p ∈ ·)).card) := by
  obtain ⟨A', hA'A, hsize, hdeg⟩ := core_functional T A (2 * m)
  have hLsize : T.card ^ 2 ≤ 2 * m * A'.card := by
    have e : 2 * m * A.card = 2 * (m * A.card) := by ring
    rw [sq] at hdense ⊢
    omega
  have hUmem : ∀ L ∈ A', ∀ p ∈ T, p ∈ L → p ∈ T.filter (fun p => ∃ L ∈ A', p ∈ L) :=
    fun L hL p hpT hpL => Finset.mem_filter.mpr ⟨hpT, L, hL, hpL⟩
  refine ⟨T.filter (fun p => ∃ L ∈ A', p ∈ L), A', Finset.filter_subset _ _, hA'A, ?_, hLsize,
    ?_, ?_⟩
  · by_cases hT : T.card = 0
    · rw [hT]
      exact Nat.«zero_le» _
    · have hA'pos : 0 < A'.card := by
        rcases Nat.eq_zero_or_pos A'.card with h | h
        · rw [h, sq] at hLsize
          have : 0 < T.card * T.card := Nat.mul_pos (Nat.pos_of_ne_zero hT) (Nat.pos_of_ne_zero hT)
          omega
        · exact h
      obtain ⟨L0, hL0⟩ := Finset.card_pos.«mp» hA'pos
      have h4 := k_points (hA L0 (hA'A hL0))
      obtain ⟨p, hp⟩ := Finset.card_pos.«mp» (by omega : 0 < (T.filter (fun p => p ∈ L0)).card)
      obtain ⟨hpT, hpL0⟩ := Finset.mem_filter.«mp» hp
      have hd := hdeg p hpT ⟨L0, hL0, hpL0⟩
      have key : ∀ L : AffineSubspace ℝ ℝ², ∃ q : ℝ², L ∈ A'.filter (fun L => p ∈ L) →
          (q ∈ T ∧ q ∈ L ∧ q ≠ p) := by
        intro L
        by_cases hL : L ∈ A'.filter (fun L => p ∈ L)
        · have h4' := k_points (hA L (hA'A (Finset.mem_filter.«mp» hL).1))
          obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne
            (by omega : 1 < (T.filter (fun p => p ∈ L)).card) p
          exact ⟨q, fun _ => ⟨(Finset.mem_filter.«mp» hq).1, (Finset.mem_filter.«mp» hq).2, hqp⟩⟩
        · exact ⟨p, fun h => absurd h hL⟩
      choose f hf using key
      have hle : (A'.filter (fun L => p ∈ L)).card ≤ (T.filter (fun p => ∃ L ∈ A', p ∈ L)).card := by
        apply Finset.card_le_card_of_injOn f
        · intro L hL
          have h := hf L hL
          exact hUmem L (Finset.mem_filter.«mp» hL).1 (f L) h.1 h.2.1
        · intro L1 h1 L2 h2 h12
          have g1 := hf L1 h1
          have g2 := hf L2 h2
          have m1 := Finset.mem_filter.«mp» (Finset.mem_coe.«mp» h1)
          have m2 := Finset.mem_filter.«mp» (Finset.mem_coe.«mp» h2)
          rw [← line_through (hA L1 (hA'A m1.1)) m1.2 g1.2.1 (Ne.symm g1.2.2),
            ← line_through (hA L2 (hA'A m2.1)) m2.2 g2.2.1 (Ne.symm g2.2.2), h12]
      exact hd.trans (Nat.mul_le_mul_left _ hle)
  · intro L hL
    exact line_mem_four_of_subset (Finset.filter_subset _ _) (hA L (hA'A hL))
      (fun p hp => hUmem L hL p (Finset.mem_filter.«mp» hp).1 (Finset.mem_filter.«mp» hp).2)
  · intro p hp
    obtain ⟨hpT, hex⟩ := Finset.mem_filter.«mp» hp
    exact hdeg p hpT hex

private lemma disjoint_U_B {s : ℕ} {T B U : Finset ℝ²} (hT1 : 1 ≤ T.card)
    {L : Finset (AffineSubspace ℝ ℝ²)}
    (hLdisj : ∀ l ∈ L, ∀ b ∈ B, b ∉ l)
    (hdeg : ∀ p ∈ U, T.card ≤ 8 * s * (L.filter (p ∈ ·)).card) :
    Disjoint U B := by
  apply Finset.disjoint_left.mpr
  intro p hpU hpB
  have hpos : 0 < (L.filter (p ∈ ·)).card := by
    by_contra h0
    have hcard0 : (L.filter (p ∈ ·)).card = 0 := by omega
    have hle := hdeg p hpU
    rw [hcard0, mul_zero] at hle
    omega
  obtain ⟨l, hl⟩ := Finset.card_pos.«mp» hpos
  obtain ⟨hlL, hpl⟩ := Finset.mem_filter.«mp» hl
  exact hLdisj l hlL p hpB hpl

private lemma card_B_ge_three {s : ℕ} {T B U : Finset ℝ²} (hT1 : 1 ≤ T.card)
    (hUT : U ⊆ T) (hUcard : T.card ≤ 8 * s * U.card) (hdisj : Disjoint U B)
    (hgen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    3 ≤ B.card := by
  have hUne : U.Nonempty := by
    apply Finset.card_pos.«mp»
    by_contra h0
    have hcard0 : U.card = 0 := by omega
    rw [hcard0, mul_zero] at hUcard
    omega
  obtain ⟨p, hpU⟩ := hUne
  have hpB : p ∉ B := Finset.disjoint_left.«mp» hdisj hpU
  rcases hgen p (hUT hpU) with hpB' | ⟨a, haB, b, hbB, c, hcB, d, hdB, hab, hcd, hline, _, _⟩
  · exact absurd hpB' hpB
  · by_cases hc : c ≠ a ∧ c ≠ b
    · have hsub : ({a, b, c} : Finset ℝ²) ⊆ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard : ({a, b, c} : Finset ℝ²).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hc.2.symm]
        · simp [hab, hc.1.symm]
      calc 3 = ({a, b, c} : Finset ℝ²).card := hcard.symm
        _ ≤ B.card := Finset.card_le_card hsub
    · by_cases hd : d ≠ a ∧ d ≠ b
      · have hsub : ({a, b, d} : Finset ℝ²) ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard : ({a, b, d} : Finset ℝ²).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hd.2.symm]
          · simp [hab, hd.1.symm]
        calc 3 = ({a, b, d} : Finset ℝ²).card := hcard.symm
          _ ≤ B.card := Finset.card_le_card hsub
      · exfalso
        have hc' : c = a ∨ c = b := by tauto
        have hd' : d = a ∨ d = b := by tauto
        rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
        · exact hcd rfl
        · exact hline rfl
        · exact hline (by rw [Set.pair_comm])
        · exact hcd rfl

private lemma twelve_card_le_offDiag {U : Finset ℝ²}
    {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    12 * L.card ≤ U.card * (U.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun l => (U.filter (fun p => p ∈ l)).«offDiag»
  have hdisj : (L : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro l1 hl1 l2 hl2 hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpqne⟩ := Finset.mem_offDiag.«mp» hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.«mp» hpq2
    have h1 := line_through (hL4 l1 hl1) (Finset.mem_filter.«mp» hp1).2 (Finset.mem_filter.«mp» hq1).2 hpqne
    have h2 := line_through (hL4 l2 hl2) (Finset.mem_filter.«mp» hp2).2 (Finset.mem_filter.«mp» hq2).2 hpqne
    exact hne (h1.symm.trans h2)
  have h12 : ∀ l ∈ L, (pairs l).card = 12 := by
    intro l hl
    dsimp only [pairs]
    rw [Finset.«offDiag_card», k_points (hL4 l hl)]
  have hsub : L.«biUnion» pairs ⊆ U.«offDiag» := by
    intro pq hpq
    obtain ⟨l, _, hpql⟩ := Finset.mem_biUnion.«mp» hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.«mp» hpql
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.«mp» hp).1, (Finset.mem_filter.«mp» hq).1, hne⟩
  have hoff : U.«offDiag».card = U.card * (U.card - 1) := by
    rw [Finset.«offDiag_card», Nat.mul_sub_left_distrib, mul_one]
  calc 12 * L.card = ∑ _l ∈ L, 12 := by simp [mul_comm]
    _ = ∑ l ∈ L, (pairs l).card := Finset.sum_congr rfl (fun l hl => (h12 l hl).symm)
    _ = (L.«biUnion» pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.«offDiag».card := Finset.card_le_card hsub
    _ = U.card * (U.card - 1) := hoff

/-- Sparse oblique core impossibility (`2 * U.card ≤ T.card`), needed only for `7 ≤ s` and `1 ≤ C`. -/
def H1 : Prop :=
  ∀ s C : ℕ, 7 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
    B ⊆ T → 3 ≤ B.card → 2 * B.card ≤ T.card → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ Disjoint U B ∧ 2 * U.card ≤ T.card ∧
      T.card ≤ 8 * s * U.card ∧ T.card ^ 2 ≤ 8 * s * L.card ∧
      12 * L.card ≤ U.card * (U.card - 1) ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        (∀ b ∈ B, b ∉ l) ∧ ∀ p ∈ U, ∀ q ∈ U, p ∈ l → q ∈ l → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
      (∀ p ∈ U, T.card ≤ 8 * s * (L.filter (p ∈ ·)).card)

/-- Dense oblique core impossibility (`T.card < 2 * U.card`), for `4 ≤ s` and `1 ≤ C`. -/
def H2 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
    B ⊆ T → 3 ≤ B.card → 2 * B.card ≤ T.card → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ Disjoint U B ∧ T.card < 2 * U.card ∧
      T.card ≤ 8 * s * U.card ∧ T.card ^ 2 ≤ 8 * s * L.card ∧
      12 * L.card ≤ U.card * (U.card - 1) ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        (∀ b ∈ B, b ∉ l) ∧ ∀ p ∈ U, ∀ q ∈ U, p ∈ l → q ∈ l → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
      (∀ p ∈ U, T.card ≤ 8 * s * (L.filter (p ∈ ·)).card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2.H2 := by
  intro h1 h2 s C hs
  by_cases hs4 : 4 ≤ s
  · by_cases hC1 : 1 ≤ C
    · obtain ⟨N2, hH2⟩ := h2 s C hs4 hC1
      by_cases hs7 : 7 ≤ s
      · obtain ⟨N1, hH1⟩ := h1 s C hs7 hC1
        refine ⟨max (max 5 (4 * C)) (max N1 N2), ?_⟩
        intro T B hT hNC hmel hBT hBC hgen hdel A hA
        have hT5 : 5 ≤ T.card := le_trans (le_trans (le_max_left 5 _) (le_max_left _ _)) hT
        have hT1 : 1 ≤ T.card := by omega
        have hT4C : 4 * C ≤ T.card := le_trans (le_trans (le_max_right 5 _) (le_max_left _ _)) hT
        have hTN1 : N1 ≤ T.card := le_trans (le_trans (le_max_left N1 N2) (le_max_right _ _)) hT
        have hTN2 : N2 ≤ T.card := le_trans (le_trans (le_max_right N1 N2) (le_max_right _ _)) hT
        have h2B : 2 * B.card ≤ T.card := by nlinarith
        by_contra hnot
        have hge : T.card ^ 2 ≤ 4 * s * A.card := by omega
        obtain ⟨U, L, hUT, hLA, hTU, hTL, hL4U, hdeg⟩ :=
          extract_core (4 * s) T A (fun l hl => (hA l hl).1) hge
        have h8 : 2 * (4 * s) = 8 * s := by ring
        rw [h8] at hTU hTL
        have hdeg8 : ∀ p ∈ U, T.card ≤ 8 * s * (L.filter (p ∈ ·)).card := by
          intro p hp
          have hd := hdeg p hp
          rwa [h8] at hd
        have hdisj : Disjoint U B :=
          disjoint_U_B hT1 (fun l hl => (hA l (hLA hl)).2.1) hdeg8
        have hB3 : 3 ≤ B.card := card_B_ge_three hT1 hUT hTU hdisj hgen
        have h12 : 12 * L.card ≤ U.card * (U.card - 1) := twelve_card_le_offDiag hL4U
        have hLprops : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ (∀ b ∈ B, b ∉ l) ∧
            ∀ p ∈ U, ∀ q ∈ U, p ∈ l → q ∈ l → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1 := by
          intro l hl
          obtain ⟨hl4T, hlB, hobl⟩ := hA l (hLA hl)
          exact ⟨hl4T, hL4U l hl, hlB, fun p hp q hq hpl hql hpq =>
            hobl p (hUT hp) q (hUT hq) hpl hql hpq⟩
        by_cases hsparse : 2 * U.card ≤ T.card
        · exact hH1 T B hTN1 hNC (hmel hT5) hBT hB3 h2B hBC hgen hdel
            ⟨U, L, hUT, hdisj, hsparse, hTU, hTL, h12, hLprops, hdeg8⟩
        · exact hH2 T B hTN2 hNC (hmel hT5) hBT hB3 h2B hBC hgen hdel
            ⟨U, L, hUT, hdisj, by omega, hTU, hTL, h12, hLprops, hdeg8⟩
      · refine ⟨max (max 5 (4 * C)) N2, ?_⟩
        intro T B hT hNC hmel hBT hBC hgen hdel A hA
        have hT5 : 5 ≤ T.card := le_trans (le_trans (le_max_left 5 _) (le_max_left _ _)) hT
        have hT1 : 1 ≤ T.card := by omega
        have hT4C : 4 * C ≤ T.card := le_trans (le_trans (le_max_right 5 _) (le_max_left _ _)) hT
        have hTN2 : N2 ≤ T.card := le_trans (le_max_right _ _) hT
        have h2B : 2 * B.card ≤ T.card := by nlinarith
        by_contra hnot
        have hge : T.card ^ 2 ≤ 4 * s * A.card := by omega
        obtain ⟨U, L, hUT, hLA, hTU, hTL, hL4U, hdeg⟩ :=
          extract_core (4 * s) T A (fun l hl => (hA l hl).1) hge
        have h8 : 2 * (4 * s) = 8 * s := by ring
        rw [h8] at hTU hTL
        have hdeg8 : ∀ p ∈ U, T.card ≤ 8 * s * (L.filter (p ∈ ·)).card := by
          intro p hp
          have hd := hdeg p hp
          rwa [h8] at hd
        have hdisj : Disjoint U B :=
          disjoint_U_B hT1 (fun l hl => (hA l (hLA hl)).2.1) hdeg8
        have hB3 : 3 ≤ B.card := card_B_ge_three hT1 hUT hTU hdisj hgen
        have h12 : 12 * L.card ≤ U.card * (U.card - 1) := twelve_card_le_offDiag hL4U
        have hLprops : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ (∀ b ∈ B, b ∉ l) ∧
            ∀ p ∈ U, ∀ q ∈ U, p ∈ l → q ∈ l → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1 := by
          intro l hl
          obtain ⟨hl4T, hlB, hobl⟩ := hA l (hLA hl)
          exact ⟨hl4T, hL4U l hl, hlB, fun p hp q hq hpl hql hpq =>
            hobl p (hUT hp) q (hUT hq) hpl hql hpq⟩
        have hdense : T.card < 2 * U.card := by
          by_contra hle
          have h2U : 2 * U.card ≤ T.card := by omega
          have hUpos : 1 ≤ U.card := by
            by_contra h0
            have hc0 : U.card = 0 := by omega
            rw [hc0, mul_zero] at hTU
            omega
          have h3T : 3 * T.card ^ 2 ≤ 2 * s * (U.card * (U.card - 1)) := by
            have h12T : 4 * (3 * T.card ^ 2) ≤ 4 * (2 * s * (U.card * (U.card - 1))) := by
              calc 4 * (3 * T.card ^ 2) = 12 * T.card ^ 2 := by ring
                _ ≤ 12 * (8 * s * L.card) := Nat.mul_le_mul_left 12 hTL
                _ = 8 * s * (12 * L.card) := by ring
                _ ≤ 8 * s * (U.card * (U.card - 1)) := Nat.mul_le_mul_left (8 * s) h12
                _ = 4 * (2 * s * (U.card * (U.card - 1))) := by ring
            exact Nat.«le_of_mul_le_mul_left» h12T (by decide)
          have h4U : 4 * U.card ^ 2 ≤ T.card ^ 2 := by nlinarith
          have hlt : U.card * (U.card - 1) < U.card ^ 2 := by
            rw [sq]
            exact Nat.mul_lt_mul_of_pos_left (Nat.«sub_lt» hUpos Nat.«one_pos») hUpos
          have hs6 : 2 * s ≤ 12 := by omega
          have hmul : 2 * s * (U.card * (U.card - 1)) ≤ 12 * (U.card * (U.card - 1)) :=
            Nat.mul_le_mul_right _ hs6
          have hlt12 : 12 * (U.card * (U.card - 1)) < 12 * U.card ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hlt (by decide)
          omega
        exact hH2 T B hTN2 hNC (hmel hT5) hBT hB3 h2B hBC hgen hdel
          ⟨U, L, hUT, hdisj, hdense, hTU, hTL, h12, hLprops, hdeg8⟩
    · refine ⟨1, ?_⟩
      intro T B hT _ _ _ hBC hgen _ _ _
      exfalso
      have hCz : C = 0 := by omega
      rw [hCz, zero_mul] at hBC
      have hB0 : B.card = 0 := by nlinarith
      have hBempty : B = ∅ := Finset.card_eq_zero.«mp» hB0
      obtain ⟨p, hpT⟩ := Finset.card_pos.«mp» (by omega : 0 < T.card)
      rcases hgen p hpT with hpB | ⟨a, haB, _⟩
      · rw [hBempty] at hpB; exact Finset.«notMem_empty» p hpB
      · rw [hBempty] at haB; exact Finset.«notMem_empty» a haB
  · refine ⟨5, ?_⟩
    intro T B hT5 _ hmel _ _ _ _ A hA
    have h14 : 14 * A.card ≤ T.card * (T.card - 1) :=
      fourteen_mul_card_le_offDiag (hmel hT5) (fun L hL => (hA L hL).1)
    have hsA : 4 * s * A.card ≤ 14 * A.card := Nat.mul_le_mul_right A.card (by omega)
    have hlt : T.card * (T.card - 1) < T.card * T.card :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [pow_two]
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R2
