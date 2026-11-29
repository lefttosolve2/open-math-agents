import OMAReductions.R_Erdos101_erdos_101_R17

/-!
# Proof of `Erdos101.erdos_101.R17.H1` (Quartic Cauchy–Schwarz 4-Star Supersaturation)

Proves that any finite point set `S ⊆ ℝ²` with `|S| ≥ N(δ)` and at least `δ |S|²` four-point
lines contains at least `c(δ) |S|⁵` rich 4-stars `(b, a₁, a₂, a₃, a₄)`.
-/

open EuclideanGeometry Finset
open scoped Classical

private lemma line_eq_of_mem_of_ne {a b u v : ℝ²} (huv : u ≠ v)
    (hu : u ∈ line[ℝ, a, b]) (hv : v ∈ line[ℝ, a, b]) :
    line[ℝ, u, v] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hu hv huv

private lemma filter_mem_line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hnc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← hcoe, Set.ncard_coe_finset] at hnc
  exact hnc

private lemma cs_sq_sum_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * (∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have hinner : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      calc ∑ y ∈ s, (f x - f y) ^ 2
          = ∑ y ∈ s, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) :=
            Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ _y ∈ s, (f x) ^ 2) - (∑ y ∈ s, 2 * f x * f y) + ∑ y ∈ s, (f y) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
            simp [Finset.mul_sum, mul_assoc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith

private lemma linesWithPointsFor_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun e => line[ℝ, e.1, e.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
  exact (Finset.finite_toSet _).subset hsub

private lemma pow4_sum_le_card_cube_mul_sum_pow4 {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ x ∈ s, (f x) ^ 4 := by
  have h1 := cs_sq_sum_le (s := s) (f := f)
  have h2 := cs_sq_sum_le (s := s) (f := fun x => (f x) ^ 2)
  have h2' : (∑ x ∈ s, (f x) ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 4 := by
    have hsum : ∑ x ∈ s, ((f x) ^ 2) ^ 2 = ∑ x ∈ s, (f x) ^ 4 :=
      Finset.sum_congr rfl fun x _ => by ring
    rwa [hsum] at h2
  have h1sq : ((∑ x ∈ s, f x) ^ 2) ^ 2 ≤ ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  calc (∑ x ∈ s, f x) ^ 4 = ((∑ x ∈ s, f x) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2) ^ 2 := h1sq
    _ = (s.card : ℝ) ^ 2 * (∑ x ∈ s, (f x) ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 4) :=
        mul_le_mul_of_nonneg_left h2' (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ x ∈ s, (f x) ^ 4 := by ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17.H1 := by
  intro δ hδ
  refine ⟨10368 * δ ^ 4, by positivity, ⌈1 / δ ^ 4⌉₊ + 1, ?_⟩
  intro S hSN hdense
  set n : ℕ := S.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1 ≤ n := le_trans (by omega) hSN
    exact Nat.cast_pos.mpr h1
  have hn_d4 : 1 ≤ δ ^ 4 * (n : ℝ) := by
    have h1 : (⌈1 / δ ^ 4⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) hSN)
    have h2 : 1 / δ ^ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    rwa [div_le_iff₀ (pow_pos hδ 4), mul_comm] at h2
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (linesWithPointsFor_finite S).toFinset
  have hL4_card : (L4.card : ℝ) = ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    have h := Set.ncard_eq_toFinset_card (linesWithPointsFor 4 (S : Set ℝ²)) (linesWithPointsFor_finite S)
    exact_mod_cast h.symm
  let E : Finset (ℝ² × ℝ²) :=
    (S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hE_card : 12 * L4.card ≤ E.card := by
    have hdisj : (L4 : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => ((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)) := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := Finset.mem_filter.mp he1
      have h2 := Finset.mem_filter.mp he2
      have hp1 := Finset.mem_product.mp h1.1
      have hp2 := Finset.mem_product.mp h2.1
      have hL1m : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL1
      have hL2m : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL2
      obtain ⟨⟨a1, _, b1, _, _, rfl⟩, _⟩ := hL1m
      obtain ⟨⟨a2, _, b2, _, _, rfl⟩, _⟩ := hL2m
      have heq1 := line_eq_of_mem_of_ne h1.2 (Finset.mem_filter.mp hp1.1).2 (Finset.mem_filter.mp hp1.2).2
      have heq2 := line_eq_of_mem_of_ne h1.2 (Finset.mem_filter.mp hp2.1).2 (Finset.mem_filter.mp hp2.2).2
      exact hne (heq1.symm.trans heq2)
    have hsub : L4.biUnion (fun L => ((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)) ⊆ E := by
      intro e he
      obtain ⟨L, hL, heL⟩ := Finset.mem_biUnion.mp he
      have hLm : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL
      have h1 := Finset.mem_filter.mp heL
      have hp := Finset.mem_product.mp h1.1
      have ha := Finset.mem_filter.mp hp.1
      have hb := Finset.mem_filter.mp hp.2
      have hLm_save := hLm
      obtain ⟨⟨a0, _, b0, _, _, rfl⟩, _⟩ := hLm
      have hleq := line_eq_of_mem_of_ne h1.2 ha.2 hb.2
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha.1, hb.1⟩, h1.2, hleq.symm ▸ hLm_save⟩
    have hcard_each : ∀ L ∈ L4,
        (((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)).card = 12 := by
      intro L hL
      set P := S.filter (· ∈ L)
      have hP4 : P.card = 4 := filter_mem_line_card_eq_four ((Set.Finite.mem_toFinset _).mp hL)
      have hsplit : ((P ×ˢ P).filter (fun e => e.1 ≠ e.2)).card +
          ((P ×ˢ P).filter (fun e => ¬ e.1 ≠ e.2)).card = (P ×ˢ P).card :=
        Finset.card_filter_add_card_filter_not _
      have hdiag : ((P ×ˢ P).filter (fun e => ¬ e.1 ≠ e.2)).card = P.card := by
        have heq : (P ×ˢ P).filter (fun e => ¬ e.1 ≠ e.2) = P.image (fun x => (x, x)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
          · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
      rw [Finset.card_product, hdiag, hP4] at hsplit
      omega
    calc 12 * L4.card = ∑ _L ∈ L4, 12 := by simp [mul_comm]
      _ = ∑ L ∈ L4, (((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2)).card :=
          (Finset.sum_congr rfl hcard_each).symm
      _ = (L4.biUnion (fun L => ((S.filter (· ∈ L)) ×ˢ (S.filter (· ∈ L))).filter (fun e => e.1 ≠ e.2))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ E.card := Finset.card_le_card hsub
  have hE_ge : 12 * δ * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have h1 : 12 * (L4.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hE_card
    rw [hL4_card] at h1
    linarith
  have hE_le : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : E.card ≤ (S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product] at h1
    have h2 : (E.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa [sq] using h2
  let N : ℝ² → Finset ℝ² := fun b =>
    S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hsum_N : ∑ b ∈ S, (N b).card = E.card := by
    have h1 : E.card = ∑ b ∈ S, (E.filter (fun e => e.2 = b)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, E, Finset.mem_product]
        constructor
        · rintro ⟨⟨ha, hb⟩, hne, hL⟩; exact ⟨b, hb, ⟨⟨ha, hb⟩, hne, hL⟩, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro e he1 he2
        exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
    rw [h1]
    refine Finset.sum_congr rfl fun b hb => ?_
    have heq : E.filter (fun e => e.2 = b) = (N b).image (fun a => (a, b)) := by
      ext ⟨a, b'⟩
      simp only [Finset.mem_filter, E, Finset.mem_product, N, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, hne, hL⟩, rfl⟩; exact ⟨a, ⟨ha, hne, hL⟩, rfl, rfl⟩
      · rintro ⟨x, ⟨hx, hne, hL⟩, rfl, rfl⟩; exact ⟨⟨⟨hx, hb⟩, hne, hL⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
  have hpow4 : 20736 * δ ^ 4 * (n : ℝ) ^ 5 ≤ ∑ b ∈ S, ((N b).card : ℝ) ^ 4 := by
    have hc := pow4_sum_le_card_cube_mul_sum_pow4 S (fun b => ((N b).card : ℝ))
    have hsum_eq : ∑ b ∈ S, ((N b).card : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_N
    rw [hsum_eq] at hc
    have hpow : (12 * δ * (n : ℝ) ^ 2) ^ 4 ≤ (E.card : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hE_ge 4
    have hmul : (n : ℝ) ^ 3 * (20736 * δ ^ 4 * (n : ℝ) ^ 5) ≤
        (n : ℝ) ^ 3 * ∑ b ∈ S, ((N b).card : ℝ) ^ 4 := by
      have : (n : ℝ) ^ 3 * (20736 * δ ^ 4 * (n : ℝ) ^ 5) = (12 * δ * (n : ℝ) ^ 2) ^ 4 := by ring
      rw [this]
      exact hpow.trans hc
    exact le_of_mul_le_mul_left hmul (pow_pos hn_pos 3)
  let Star4 : Finset (ℝ² × ℝ² × ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q =>
      let (b, a1, a2, a3, a4) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b])
  let Sb : ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) := fun b =>
    ((N b) ×ˢ (N b) ×ˢ (N b) ×ˢ (N b)).filter (fun t =>
      let (a1, a2, a3, a4) := t
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b])
  have hSb_inj : ∑ b ∈ S, (Sb b).card ≤ Star4.card := by
    have hdisj : (S : Set ℝ²).PairwiseDisjoint (fun b => (Sb b).image (fun t => (b, t.1, t.2.1, t.2.2.1, t.2.2.2))) := by
      intro b1 _ b2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hq2
      exact hne (congrArg Prod.fst h2).symm
    have hsub : S.biUnion (fun b => (Sb b).image (fun t => (b, t.1, t.2.1, t.2.2.1, t.2.2.2))) ⊆ Star4 := by
      intro q hq
      obtain ⟨b, hb, hq'⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨⟨a1, a2, a3, a4⟩, ht, rfl⟩ := Finset.mem_image.mp hq'
      have htf := Finset.mem_filter.mp ht
      have hp1 := Finset.mem_product.mp htf.1
      have hp2 := Finset.mem_product.mp hp1.2
      have hp3 := Finset.mem_product.mp hp2.2
      have h1 := Finset.mem_filter.mp hp1.1
      have h2 := Finset.mem_filter.mp hp2.1
      have h3 := Finset.mem_filter.mp hp3.1
      have h4 := Finset.mem_filter.mp hp3.2
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨hb, h1.1, h2.1, h3.1, h4.1⟩, h1.2.1, h2.2.1, h3.2.1, h4.2.1,
        h1.2.2, h2.2.2, h3.2.2, h4.2.2,
        htf.2.1, htf.2.2.1, htf.2.2.2.1, htf.2.2.2.2.1, htf.2.2.2.2.2.1, htf.2.2.2.2.2.2⟩
    calc ∑ b ∈ S, (Sb b).card
        = ∑ b ∈ S, ((Sb b).image (fun t => (b, t.1, t.2.1, t.2.2.1, t.2.2.2))).card := by
          refine Finset.sum_congr rfl fun b _ => (Finset.card_image_of_injective _ ?_).symm
          rintro ⟨w1, x1, y1, z1⟩ ⟨w2, x2, y2, z2⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 h.2.2.2.2))
      _ = (S.biUnion (fun b => (Sb b).image (fun t => (b, t.1, t.2.1, t.2.2.1, t.2.2.2)))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ Star4.card := Finset.card_le_card hsub
  have hSb_lb : ∀ b ∈ S, ((N b).card : ℝ) ^ 4 - 24 * ((N b).card : ℝ) ^ 3 ≤ ((Sb b).card : ℝ) := by
    intro b _
    set M := N b
    let Bad := (M ×ˢ M ×ˢ M ×ˢ M).filter (fun t => ¬ (let (a1, a2, a3, a4) := t
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b]))
    have hsplit : (Sb b).card + Bad.card = (M ×ˢ M ×ˢ M ×ˢ M).card :=
      Finset.card_filter_add_card_filter_not _
    have hpair_bad : ∀ p ∈ M, (S.filter (· ∈ line[ℝ, p, b])).card = 4 := fun p hp =>
      filter_mem_line_card_eq_four (Finset.mem_filter.mp hp).2.2
    have hbound_biUnion : ∀ (g : (ℝ² × ℝ² × ℝ²) → ℝ² → ℝ² × ℝ² × ℝ² × ℝ²)
        (pick : (ℝ² × ℝ² × ℝ²) → ℝ²),
        (∀ u ∈ M ×ˢ M ×ˢ M, pick u ∈ M) →
        ((M ×ˢ M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, pick u, b])).image (g u))).card ≤
          4 * M.card ^ 3 := by
      intro g pick hpick
      calc ((M ×ˢ M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, pick u, b])).image (g u))).card
          ≤ ∑ u ∈ M ×ˢ M ×ˢ M, ((S.filter (· ∈ line[ℝ, pick u, b])).image (g u)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ M ×ˢ M ×ˢ M, 4 := by
            refine Finset.sum_le_sum fun u hu => ?_
            exact (Finset.card_image_le).trans (hpair_bad (pick u) (hpick u hu)).le
        _ = 4 * M.card ^ 3 := by
            simp [Finset.card_product, pow_succ, pow_zero, mul_comm]
    let B12 := (M ×ˢ M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, u.1, b])).image (fun y => (u.1, y, u.2.1, u.2.2)))
    let B13 := (M ×ˢ M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, u.1, b])).image (fun y => (u.1, u.2.1, y, u.2.2)))
    let B14 := (M ×ˢ M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, u.1, b])).image (fun y => (u.1, u.2.1, u.2.2, y)))
    let B23 := (M ×ˢ M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, u.2.1, b])).image (fun y => (u.1, u.2.1, y, u.2.2)))
    let B24 := (M ×ˢ M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, u.2.1, b])).image (fun y => (u.1, u.2.1, u.2.2, y)))
    let B34 := (M ×ˢ M ×ˢ M).biUnion (fun u => (S.filter (· ∈ line[ℝ, u.2.2, b])).image (fun y => (u.1, u.2.1, u.2.2, y)))
    have hB12 : B12.card ≤ 4 * M.card ^ 3 := hbound_biUnion _ (fun u => u.1) (fun u hu => (Finset.mem_product.mp hu).1)
    have hB13 : B13.card ≤ 4 * M.card ^ 3 := hbound_biUnion _ (fun u => u.1) (fun u hu => (Finset.mem_product.mp hu).1)
    have hB14 : B14.card ≤ 4 * M.card ^ 3 := hbound_biUnion _ (fun u => u.1) (fun u hu => (Finset.mem_product.mp hu).1)
    have hB23 : B23.card ≤ 4 * M.card ^ 3 := hbound_biUnion _ (fun u => u.2.1) (fun u hu => (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1)
    have hB24 : B24.card ≤ 4 * M.card ^ 3 := hbound_biUnion _ (fun u => u.2.1) (fun u hu => (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1)
    have hB34 : B34.card ≤ 4 * M.card ^ 3 := hbound_biUnion _ (fun u => u.2.2) (fun u hu => (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2)
    have hbad_sub : Bad ⊆ ((B12 ∪ B13) ∪ (B14 ∪ B23)) ∪ (B24 ∪ B34) := by
      intro ⟨a1, a2, a3, a4⟩ ht
      have htf := Finset.mem_filter.mp ht
      have hp1 := Finset.mem_product.mp htf.1
      have hp2 := Finset.mem_product.mp hp1.2
      have hp3 := Finset.mem_product.mp hp2.2
      have ha1 := hp1.1; have ha2 := hp2.1; have ha3 := hp3.1; have ha4 := hp3.2
      have h2S : a2 ∈ S := (Finset.mem_filter.mp ha2).1
      have h3S : a3 ∈ S := (Finset.mem_filter.mp ha3).1
      have h4S : a4 ∈ S := (Finset.mem_filter.mp ha4).1
      by_cases h12 : line[ℝ, a1, b] = line[ℝ, a2, b]
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        refine Finset.mem_biUnion.mpr ⟨(a1, a3, a4), Finset.mem_product.mpr ⟨ha1, Finset.mem_product.mpr ⟨ha3, ha4⟩⟩,
          Finset.mem_image.mpr ⟨a2, Finset.mem_filter.mpr ⟨h2S, ?_⟩, rfl⟩⟩
        rw [h12]; exact left_mem_affineSpan_pair ℝ a2 b
      · by_cases h13 : line[ℝ, a1, b] = line[ℝ, a3, b]
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          refine Finset.mem_biUnion.mpr ⟨(a1, a2, a4), Finset.mem_product.mpr ⟨ha1, Finset.mem_product.mpr ⟨ha2, ha4⟩⟩,
            Finset.mem_image.mpr ⟨a3, Finset.mem_filter.mpr ⟨h3S, ?_⟩, rfl⟩⟩
          rw [h13]; exact left_mem_affineSpan_pair ℝ a3 b
        · by_cases h14 : line[ℝ, a1, b] = line[ℝ, a4, b]
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
            refine Finset.mem_biUnion.mpr ⟨(a1, a2, a3), Finset.mem_product.mpr ⟨ha1, Finset.mem_product.mpr ⟨ha2, ha3⟩⟩,
              Finset.mem_image.mpr ⟨a4, Finset.mem_filter.mpr ⟨h4S, ?_⟩, rfl⟩⟩
            rw [h14]; exact left_mem_affineSpan_pair ℝ a4 b
          · by_cases h23 : line[ℝ, a2, b] = line[ℝ, a3, b]
            · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
              refine Finset.mem_biUnion.mpr ⟨(a1, a2, a4), Finset.mem_product.mpr ⟨ha1, Finset.mem_product.mpr ⟨ha2, ha4⟩⟩,
                Finset.mem_image.mpr ⟨a3, Finset.mem_filter.mpr ⟨h3S, ?_⟩, rfl⟩⟩
              rw [h23]; exact left_mem_affineSpan_pair ℝ a3 b
            · by_cases h24 : line[ℝ, a2, b] = line[ℝ, a4, b]
              · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
                refine Finset.mem_biUnion.mpr ⟨(a1, a2, a3), Finset.mem_product.mpr ⟨ha1, Finset.mem_product.mpr ⟨ha2, ha3⟩⟩,
                  Finset.mem_image.mpr ⟨a4, Finset.mem_filter.mpr ⟨h4S, ?_⟩, rfl⟩⟩
                rw [h24]; exact left_mem_affineSpan_pair ℝ a4 b
              · have h34 : line[ℝ, a3, b] = line[ℝ, a4, b] := by
                  by_contra hne; exact htf.2 ⟨h12, h13, h14, h23, h24, hne⟩
                refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
                refine Finset.mem_biUnion.mpr ⟨(a1, a2, a3), Finset.mem_product.mpr ⟨ha1, Finset.mem_product.mpr ⟨ha2, ha3⟩⟩,
                  Finset.mem_image.mpr ⟨a4, Finset.mem_filter.mpr ⟨h4S, ?_⟩, rfl⟩⟩
                rw [h34]; exact left_mem_affineSpan_pair ℝ a4 b
    have hbad_le : Bad.card ≤ 24 * M.card ^ 3 := by
      have h1 := Finset.card_le_card hbad_sub
      have u1 := Finset.card_union_le ((B12 ∪ B13) ∪ (B14 ∪ B23)) (B24 ∪ B34)
      have u2 := Finset.card_union_le (B12 ∪ B13) (B14 ∪ B23)
      have u3 := Finset.card_union_le B12 B13
      have u4 := Finset.card_union_le B14 B23
      have u5 := Finset.card_union_le B24 B34
      omega
    rw [Finset.card_product, Finset.card_product, Finset.card_product] at hsplit
    have hsplitR : ((Sb b).card : ℝ) + (Bad.card : ℝ) = (M.card : ℝ) ^ 4 := by
      have : ((M.card * (M.card * (M.card * M.card)) : ℕ) : ℝ) = (M.card : ℝ) ^ 4 := by push_cast; ring
      rw [← this]
      exact_mod_cast hsplit
    have hbadR : (Bad.card : ℝ) ≤ 24 * (M.card : ℝ) ^ 3 := by exact_mod_cast hbad_le
    linarith
  have hsum_cube : ∑ b ∈ S, ((N b).card : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    have h1 : ∑ b ∈ S, ((N b).card : ℝ) ^ 3 ≤ ∑ b ∈ S, (n : ℝ) ^ 2 * ((N b).card : ℝ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hle : ((N b).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hsq : ((N b).card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
      nlinarith [Nat.cast_nonneg (α := ℝ) (N b).card]
    rw [← Finset.mul_sum] at h1
    have hsum_eq : ∑ b ∈ S, ((N b).card : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_N
    rw [hsum_eq] at h1
    have h2 : (n : ℝ) ^ 2 * (E.card : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hE_le (sq_nonneg _)
    nlinarith
  have hsum_Star4 : ∑ b ∈ S, ((N b).card : ℝ) ^ 4 - 24 * ∑ b ∈ S, ((N b).card : ℝ) ^ 3 ≤ (Star4.card : ℝ) := by
    have h1 : ∑ b ∈ S, (((N b).card : ℝ) ^ 4 - 24 * ((N b).card : ℝ) ^ 3) ≤ ∑ b ∈ S, ((Sb b).card : ℝ) :=
      Finset.sum_le_sum hSb_lb
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : ∑ b ∈ S, ((Sb b).card : ℝ) ≤ (Star4.card : ℝ) := by exact_mod_cast hSb_inj
    exact h1.trans h2
  have h24n4 : 24 * (n : ℝ) ^ 4 ≤ 10368 * δ ^ 4 * (n : ℝ) ^ 5 := by
    have h1 : 24 * (n : ℝ) ^ 4 ≤ 24 * (δ ^ 4 * (n : ℝ)) * (n : ℝ) ^ 4 := by
      nlinarith [pow_nonneg hn_pos.le 4]
    nlinarith [pow_nonneg hn_pos.le 5, pow_nonneg hδ.le 4]
  change 10368 * δ ^ 4 * (n : ℝ) ^ 5 ≤ (Star4.card : ℝ)
  linarith
