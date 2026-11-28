import OMAReductions.R_Erdos101_erdos_101_R4

/-!
# Rainbow four-partite regularization via 4-coloring averaging and iterative peeling

Double counting the linear-degree pencils yields at least `(τ/4) * |V|^2` four-point
lines of `V`. Averaging over all `4^|V|` colorings `f : V → Fin 4` produces pairwise
disjoint color classes with at least `(3/32) * (τ/4) * |V|^2 = (3 τ / 128) * |V|^2`
rainbow four-point lines. Iterative minimum-degree peeling across all four parts then
deletes points of degree below `(3 τ / 256) * |V|` together with their incident lines,
preserving the rainbow condition and keeping at least `(3 τ / 256) * |V|^2` lines.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101R4H1Proof

private lemma four_lines_finite (V : Finset ℝ²) :
    (linesWithPointsFor 4 (V : Set ℝ²)).Finite := by
  apply (V.finite_toSet.image2 (fun p q => line[ℝ, p, q]) V.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (V.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((V.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma card_rainbow4_colorings (V U : Finset ℝ²) (hUV : U ⊆ V) (hU : U.card = 4) :
    24 * 4 ^ (V.card - 4) ≤
      (Finset.univ.filter (fun f : V → Fin 4 =>
        ∀ i : Fin 4, (U.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1)).card := by
  let eU : U ≃ Fin 4 := Finset.equivFinOfCardEq hU
  let R : Finset ℝ² := V \ U
  have hRcard : R.card = V.card - 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUV, hU]
  let φ : Equiv.Perm (Fin 4) × (R → Fin 4) → (V → Fin 4) := fun ⟨σ, g⟩ ⟨p, hp⟩ =>
    if hpU : p ∈ U then σ (eU ⟨p, hpU⟩) else g ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpU⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨σ1, g1⟩ ⟨σ2, g2⟩ heq
    have hσ : σ1 = σ2 := by
      refine Equiv.ext fun j => ?_
      let x := eU.symm j
      have hxV : x.1 ∈ V := hUV x.2
      have h1 := congrFun heq ⟨x.1, hxV⟩
      simp only [φ, dif_pos x.2] at h1
      simpa [x] using h1
    have hg : g1 = g2 := by
      funext ⟨p, hpR⟩
      have hpV : p ∈ V := (Finset.mem_sdiff.mp hpR).1
      have hpNotU : p ∉ U := (Finset.mem_sdiff.mp hpR).2
      have h1 := congrFun heq ⟨p, hpV⟩
      simp only [φ, dif_neg hpNotU] at h1
      exact h1
    exact Prod.ext hσ hg
  have hφ_mem : ∀ z : Equiv.Perm (Fin 4) × (R → Fin 4),
      φ z ∈ Finset.univ.filter (fun f : V → Fin 4 =>
        ∀ i : Fin 4, (U.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1) := by
    rintro ⟨σ, g⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    let x := eU.symm (σ.symm i)
    have hfilt : U.filter (fun p => ∃ h : p ∈ V, φ (σ, g) ⟨p, h⟩ = i) = {x.1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hpU, _, hf⟩
        simp only [φ, dif_pos hpU] at hf
        have h1 : eU ⟨p, hpU⟩ = σ.symm i := by
          apply σ.injective
          simpa using hf
        have h2 : (⟨p, hpU⟩ : U) = x := by
          apply eU.injective
          simpa [x] using h1
        exact congrArg Subtype.val h2
      · rintro rfl
        refine ⟨x.2, hUV x.2, ?_⟩
        simp [φ, dif_pos x.2, x]
    rw [hfilt, Finset.card_singleton]
  have hle : Fintype.card (Equiv.Perm (Fin 4) × (R → Fin 4)) ≤
      (Finset.univ.filter (fun f : V → Fin 4 =>
        ∀ i : Fin 4, (U.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1)).card := by
    have himg : Finset.univ.image φ ⊆ Finset.univ.filter (fun f : V → Fin 4 =>
        ∀ i : Fin 4, (U.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1) := by
      intro f hf
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
      exact hφ_mem z
    calc Fintype.card (Equiv.Perm (Fin 4) × (R → Fin 4))
        = (Finset.univ : Finset (Equiv.Perm (Fin 4) × (R → Fin 4))).card := rfl
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ _ := Finset.card_le_card himg
  have hcard_prod : Fintype.card (Equiv.Perm (Fin 4) × (R → Fin 4)) = 24 * 4 ^ (V.card - 4) := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, hRcard]
    norm_num [Nat.factorial]
  omega

private lemma exists_rainbow4_coloring (V : Finset ℝ²) (hV4 : 4 ≤ V.card)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    ∃ f : V → Fin 4,
      3 * A.card ≤ 32 * (A.filter (fun L =>
        ∀ i : Fin 4, ((V.filter (fun p => p ∈ L)).filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1)).card := by
  let good : (V → Fin 4) → AffineSubspace ℝ ℝ² → Prop := fun f L =>
    ∀ i : Fin 4, ((V.filter (fun p => p ∈ L)).filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1
  let F : Finset (V → Fin 4) := Finset.univ
  have hFne : F.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hswap : (∑ f ∈ F, (A.filter (fun L => good f L)).card) =
      ∑ L ∈ A, (F.filter (fun f => good f L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun f L => good f L)
  have hsum_ge : A.card * (24 * 4 ^ (V.card - 4)) ≤
      ∑ f ∈ F, (A.filter (fun L => good f L)).card := by
    rw [hswap]
    calc A.card * (24 * 4 ^ (V.card - 4))
        = ∑ _L ∈ A, (24 * 4 ^ (V.card - 4)) := by simp
      _ ≤ ∑ L ∈ A, (F.filter (fun f => good f L)).card :=
          Finset.sum_le_sum fun L hL =>
            card_rainbow4_colorings V (V.filter (fun p => p ∈ L)) (Finset.filter_subset _ V)
              (four_points (hA L hL))
  obtain ⟨f, _, hf_max⟩ := Finset.exists_max_image F (fun f => (A.filter (fun L => good f L)).card) hFne
  have hsum_le : (∑ g ∈ F, (A.filter (fun L => good g L)).card) ≤
      F.card * (A.filter (fun L => good f L)).card := by
    calc (∑ g ∈ F, (A.filter (fun L => good g L)).card)
        ≤ ∑ _g ∈ F, (A.filter (fun L => good f L)).card := Finset.sum_le_sum fun g hg => hf_max g hg
      _ = F.card * (A.filter (fun L => good f L)).card := by simp
  have hFcard : F.card = 256 * 4 ^ (V.card - 4) := by
    have h1 : F.card = 4 ^ V.card := by simp [F]
    rw [h1]
    have hsplit : V.card = 4 + (V.card - 4) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  have hpow_pos : 0 < 4 ^ (V.card - 4) := by positivity
  have hineq : A.card * (24 * 4 ^ (V.card - 4)) ≤
      (256 * 4 ^ (V.card - 4)) * (A.filter (fun L => good f L)).card := by
    rw [← hFcard]
    exact hsum_ge.trans hsum_le
  have hineq2 : 8 * 4 ^ (V.card - 4) * (3 * A.card) ≤
      8 * 4 ^ (V.card - 4) * (32 * (A.filter (fun L => good f L)).card) := by
    linarith
  exact ⟨f, Nat.le_of_mul_le_mul_left hineq2 (by positivity)⟩

private lemma filter_erase_inter_of_not_mem {W U : Finset ℝ²} {p : ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hpL : p ∉ L) :
    ((W.erase p ∩ U).filter (fun q => q ∈ L)) = (W ∩ U).filter (fun q => q ∈ L) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨⟨_, hqW⟩, hqU⟩, hqL⟩
    exact ⟨⟨hqW, hqU⟩, hqL⟩
  · rintro ⟨⟨hqW, hqU⟩, hqL⟩
    refine ⟨⟨⟨?_, hqW⟩, hqU⟩, hqL⟩
    rintro rfl
    exact hpL hqL

private lemma rainbow_core {S V0 V1 V2 V3 : Finset ℝ²}
    (hV0S : V0 ⊆ S) (hV1S : V1 ⊆ S) (hV2S : V2 ⊆ S) (hV3S : V3 ⊆ S)
    {B : Finset (AffineSubspace ℝ ℝ²)} {η : ℝ} (hη : 0 < η)
    (hBdense : 2 * η * (S.card : ℝ) ^ 2 ≤ B.card)
    (hBrainbow : ∀ L ∈ B,
      (V0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧
      (V3.filter (fun p => p ∈ L)).card = 1) :
    ∃ W0 W1 W2 W3 : Finset ℝ², W0 ⊆ V0 ∧ W1 ⊆ V1 ∧ W2 ⊆ V2 ∧ W3 ⊆ V3 ∧
      ∃ B' ⊆ B, η * (S.card : ℝ) ^ 2 ≤ B'.card ∧
        (∀ L ∈ B',
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) ∧
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B'.filter (fun L => p ∈ L)).card) := by
  let U := V0 ∪ V1 ∪ V2 ∪ V3
  have hUS : U ⊆ S := by
    intro p hp
    simp only [U, Finset.mem_union] at hp
    rcases hp with ((hp0 | hp1) | hp2) | hp3
    · exact hV0S hp0
    · exact hV1S hp1
    · exact hV2S hp2
    · exact hV3S hp3
  have peel : ∀ k : ℕ, ∀ W : Finset ℝ², W.card = k → W ⊆ U →
      ∀ C : Finset (AffineSubspace ℝ ℝ²), C ⊆ B →
        (B.card : ℝ) ≤ (C.card : ℝ) + (η * S.card) * ((U.card - W.card : ℕ) : ℝ) →
        (∀ L ∈ C,
          ((W ∩ V0).filter (fun p => p ∈ L)).card = 1 ∧
          ((W ∩ V1).filter (fun p => p ∈ L)).card = 1 ∧
          ((W ∩ V2).filter (fun p => p ∈ L)).card = 1 ∧
          ((W ∩ V3).filter (fun p => p ∈ L)).card = 1) →
        ∃ W' ⊆ W, ∃ C' ⊆ C,
          (B.card : ℝ) ≤ (C'.card : ℝ) + (η * S.card) * ((U.card - W'.card : ℕ) : ℝ) ∧
          (∀ L ∈ C',
            ((W' ∩ V0).filter (fun p => p ∈ L)).card = 1 ∧
            ((W' ∩ V1).filter (fun p => p ∈ L)).card = 1 ∧
            ((W' ∩ V2).filter (fun p => p ∈ L)).card = 1 ∧
            ((W' ∩ V3).filter (fun p => p ∈ L)).card = 1) ∧
          (∀ p ∈ W', η * S.card ≤ (C'.filter (fun L => p ∈ L)).card) := by
    intro k
    induction k with
    | zero =>
      intro W hWcard _ C _ hinv hrb
      refine ⟨W, Finset.Subset.rfl, C, Finset.Subset.rfl, hinv, hrb, ?_⟩
      intro p hp
      exact absurd hp (by rw [Finset.card_eq_zero.mp hWcard]; simp)
    | succ k ih =>
      intro W hWcard hWU C hCB hinv hrb
      by_cases hdeg : ∀ p ∈ W, η * S.card ≤ (C.filter (fun L => p ∈ L)).card
      · exact ⟨W, Finset.Subset.rfl, C, Finset.Subset.rfl, hinv, hrb, hdeg⟩
      · push Not at hdeg
        obtain ⟨p, hpW, hpdeg⟩ := hdeg
        let W1 := W.erase p
        let C1 := C.filter (fun L => p ∉ L)
        have hW1card : W1.card = k := by
          dsimp [W1]
          rw [Finset.card_erase_of_mem hpW, hWcard]
          omega
        have hW1U : W1 ⊆ U := (Finset.erase_subset p W).trans hWU
        have hC1B : C1 ⊆ B := (Finset.filter_subset _ C).trans hCB
        have hWUcard : W.card ≤ U.card := Finset.card_le_card hWU
        have hdiffNat : U.card - W1.card = (U.card - W.card) + 1 := by omega
        have hdiffR : ((U.card - W1.card : ℕ) : ℝ) = ((U.card - W.card : ℕ) : ℝ) + 1 := by
          exact_mod_cast hdiffNat
        have hCsplit : (C.filter (fun L => p ∈ L)).card + C1.card = C.card := by
          dsimp [C1]
          exact Finset.card_filter_add_card_filter_not (s := C) (fun L => p ∈ L)
        have hCsplitR : ((C.filter (fun L => p ∈ L)).card : ℝ) + (C1.card : ℝ) = (C.card : ℝ) := by
          exact_mod_cast hCsplit
        have hinv1 : (B.card : ℝ) ≤ (C1.card : ℝ) + (η * S.card) * ((U.card - W1.card : ℕ) : ℝ) := by
          rw [hdiffR]
          nlinarith only [hinv, hCsplitR, hpdeg]
        have hrb1 : ∀ L ∈ C1,
            ((W1 ∩ V0).filter (fun q => q ∈ L)).card = 1 ∧
            ((W1 ∩ V1).filter (fun q => q ∈ L)).card = 1 ∧
            ((W1 ∩ V2).filter (fun q => q ∈ L)).card = 1 ∧
            ((W1 ∩ V3).filter (fun q => q ∈ L)).card = 1 := by
          intro L hL
          obtain ⟨hLC, hpL⟩ := Finset.mem_filter.mp hL
          obtain ⟨h0, h1, h2, h3⟩ := hrb L hLC
          dsimp [W1]
          rw [filter_erase_inter_of_not_mem hpL, filter_erase_inter_of_not_mem hpL,
              filter_erase_inter_of_not_mem hpL, filter_erase_inter_of_not_mem hpL]
          exact ⟨h0, h1, h2, h3⟩
        obtain ⟨W', hW'W1, C', hC'C1, hinv', hrb', hdeg'⟩ :=
          ih W1 hW1card hW1U C1 hC1B hinv1 hrb1
        exact ⟨W', hW'W1.trans (Finset.erase_subset p W),
          C', hC'C1.trans (Finset.filter_subset _ C), hinv', hrb', hdeg'⟩
  have hUV0 : U ∩ V0 = V0 := Finset.inter_eq_right.mpr (by
    intro p hp; simp only [U, Finset.mem_union]; left; left; left; exact hp)
  have hUV1 : U ∩ V1 = V1 := Finset.inter_eq_right.mpr (by
    intro p hp; simp only [U, Finset.mem_union]; left; left; right; exact hp)
  have hUV2 : U ∩ V2 = V2 := Finset.inter_eq_right.mpr (by
    intro p hp; simp only [U, Finset.mem_union]; left; right; exact hp)
  have hUV3 : U ∩ V3 = V3 := Finset.inter_eq_right.mpr (by
    intro p hp; simp only [U, Finset.mem_union]; right; exact hp)
  have hrb0 : ∀ L ∈ B,
      ((U ∩ V0).filter (fun p => p ∈ L)).card = 1 ∧
      ((U ∩ V1).filter (fun p => p ∈ L)).card = 1 ∧
      ((U ∩ V2).filter (fun p => p ∈ L)).card = 1 ∧
      ((U ∩ V3).filter (fun p => p ∈ L)).card = 1 := by
    rw [hUV0, hUV1, hUV2, hUV3]
    exact hBrainbow
  obtain ⟨W', hW'U, B', hB'B, hinv', hrb', hdeg'⟩ :=
    peel U.card U rfl Finset.Subset.rfl B Finset.Subset.rfl (by simp) hrb0
  refine ⟨W' ∩ V0, W' ∩ V1, W' ∩ V2, W' ∩ V3,
    Finset.inter_subset_right, Finset.inter_subset_right,
    Finset.inter_subset_right, Finset.inter_subset_right,
    B', hB'B, ?_, hrb', ?_⟩
  · have hdiffle : U.card - W'.card ≤ S.card :=
      (Nat.sub_le U.card W'.card).trans (Finset.card_le_card hUS)
    have hdiffleR : ((U.card - W'.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hdiffle
    have hmul : (η * (S.card : ℝ)) * ((U.card - W'.card : ℕ) : ℝ) ≤
        (η * (S.card : ℝ)) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hdiffleR (by positivity)
    nlinarith only [hBdense, hinv', hmul]
  · intro p hp
    simp only [Finset.mem_union, Finset.mem_inter] at hp
    have hpW' : p ∈ W' := by rcases hp with ((h | h) | h) | h <;> exact h.1
    exact hdeg' p hpW'

end Erdos101R4H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4.H1 := by
  intro τ hτ
  let η : ℝ := 3 * τ / 256
  have hη : 0 < η := by positivity
  refine ⟨η, hη, 4, ?_⟩
  intro V hV4 _hnc hpencils
  let A0 := (Erdos101R4H1Proof.four_lines_finite V).toFinset
  have hA0_mem : ∀ L ∈ A0, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun L hL => (Set.Finite.mem_toFinset _).mp hL
  -- Step 1: Double count incidences to get 4 * |A0| ≥ τ * |V|^2.
  have hA0_dense : τ * (V.card : ℝ) ^ 2 ≤ 4 * (A0.card : ℝ) := by
    have hswap : (∑ L ∈ A0, (V.filter (fun p => p ∈ L)).card) =
        ∑ p ∈ V, (A0.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    have hlhs : ∑ L ∈ A0, (V.filter (fun p => p ∈ L)).card = 4 * A0.card := by
      have : ∑ L ∈ A0, (V.filter (fun p => p ∈ L)).card = ∑ _L ∈ A0, 4 :=
        Finset.sum_congr rfl fun L hL => Erdos101R4H1Proof.four_points (hA0_mem L hL)
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrhs : τ * (V.card : ℝ) ^ 2 ≤ ∑ p ∈ V, ((A0.filter (fun L => p ∈ L)).card : ℝ) := by
      calc τ * (V.card : ℝ) ^ 2
          = ∑ _p ∈ V, (τ * (V.card : ℝ)) := by simp [sq]; ring
        _ ≤ ∑ p ∈ V, ((A0.filter (fun L => p ∈ L)).card : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨Ap, hAp_card, hAp_mem⟩ := hpencils p hp
            have hsub : Ap ⊆ A0.filter (fun L => p ∈ L) := by
              intro L hL
              exact Finset.mem_filter.mpr
                ⟨(Set.Finite.mem_toFinset _).mpr (hAp_mem L hL).2, (hAp_mem L hL).1⟩
            have hle : (Ap.card : ℝ) ≤ ((A0.filter (fun L => p ∈ L)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            exact hAp_card.trans hle
    have heqR : (4 : ℝ) * (A0.card : ℝ) = ∑ p ∈ V, ((A0.filter (fun L => p ∈ L)).card : ℝ) := by
      have h1 : 4 * A0.card = ∑ p ∈ V, (A0.filter (fun L => p ∈ L)).card := hlhs.symm.trans hswap
      exact_mod_cast h1
    linarith
  -- Step 2: 4-coloring averaging gives ≥ 2 * η * |V|^2 rainbow four-point lines.
  obtain ⟨f, hf⟩ := Erdos101R4H1Proof.exists_rainbow4_coloring V hV4 A0 hA0_mem
  let U : Fin 4 → Finset ℝ² := fun i => V.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)
  let A1 := A0.filter (fun L =>
    ∀ i : Fin 4, ((V.filter (fun p => p ∈ L)).filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)).card = 1)
  have hU_sub : ∀ i, U i ⊆ V := fun i => Finset.filter_subset _ V
  have hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
    obtain ⟨_, _, hfi⟩ := Finset.mem_filter.mp hpi
    obtain ⟨_, _, hfj⟩ := Finset.mem_filter.mp hpj
    exact hij (hfi.symm.trans hfj)
  have hU_filt_eq : ∀ i (L : AffineSubspace ℝ ℝ²),
      (U i).filter (fun p => p ∈ L) =
      (V.filter (fun p => p ∈ L)).filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i) := by
    intro i L
    ext p
    simp only [U, Finset.mem_filter]
    tauto
  have hA1_dense : 2 * η * (V.card : ℝ) ^ 2 ≤ (A1.card : ℝ) := by
    have hfR : (3 : ℝ) * (A0.card : ℝ) ≤ (32 : ℝ) * (A1.card : ℝ) := by exact_mod_cast hf
    dsimp [η]
    linarith
  have hA1_rb : ∀ L ∈ A1,
      ((U 0).filter (fun p => p ∈ L)).card = 1 ∧
      ((U 1).filter (fun p => p ∈ L)).card = 1 ∧
      ((U 2).filter (fun p => p ∈ L)).card = 1 ∧
      ((U 3).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    have hrain := (Finset.mem_filter.mp hL).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hU_filt_eq 0 L]; exact hrain 0
    · rw [hU_filt_eq 1 L]; exact hrain 1
    · rw [hU_filt_eq 2 L]; exact hrain 2
    · rw [hU_filt_eq 3 L]; exact hrain 3
  -- Step 3: Iterative 4-part minimum-degree peeling.
  obtain ⟨W0, W1, W2, W3, hW0, hW1, hW2, hW3, A, hAA1, hAdense, hArb, hAdeg⟩ :=
    Erdos101R4H1Proof.rainbow_core (hU_sub 0) (hU_sub 1) (hU_sub 2) (hU_sub 3) hη hA1_dense hA1_rb
  refine ⟨W0, W1, W2, W3,
    hW0.trans (hU_sub 0), hW1.trans (hU_sub 1), hW2.trans (hU_sub 2), hW3.trans (hU_sub 3),
    (hU_disj 0 1 (by decide)).mono hW0 hW1,
    (hU_disj 0 2 (by decide)).mono hW0 hW2,
    (hU_disj 0 3 (by decide)).mono hW0 hW3,
    (hU_disj 1 2 (by decide)).mono hW1 hW2,
    (hU_disj 1 3 (by decide)).mono hW1 hW3,
    (hU_disj 2 3 (by decide)).mono hW2 hW3,
    A, hAdense, ?_, hAdeg⟩
  intro L hL
  obtain ⟨h0, h1, h2, h3⟩ := hArb L hL
  exact ⟨hA0_mem L (Finset.mem_filter.mp (hAA1 hL)).1, h0, h1, h2, h3⟩
