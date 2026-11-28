import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1

-- Problem: Erdos101.erdos_101.R3.H2.R1.H1
-- Credit: @mijuny

namespace Erdos101R3H2R1H1Aux

open EuclideanGeometry
open scoped Classical

lemma rainbow_averaging {α β : Type*} (S : Finset α) (A : Finset β) (k : ℕ) (hk : 0 < k)
    (pts : β → Fin k → S) (hinj : ∀ L ∈ A, Function.Injective (pts L)) :
    ∃ c : S → Fin k, A.card ≤ k ^ k * (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcount_L : ∀ L ∈ A,
      ((Finset.univ : Finset (S → Fin k)).filter (fun c => ∀ i : Fin k, c (pts L i) = i)).card =
        k ^ (S.card - k) := by
    intro L hL
    let U : Finset S := Finset.univ.image (pts L)
    have hUcard : U.card = k := by
      rw [Finset.card_image_of_injective _ (hinj L hL), Finset.card_univ, Fintype.card_fin]
    have hcompl : Fintype.card {x : S // x ∉ U} = S.card - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hUcard]
    let e : {c : S → Fin k // ∀ i : Fin k, c (pts L i) = i} ≃ ({x : S // x ∉ U} → Fin k) :=
      { toFun := fun c x => c.1 x.1
        invFun := fun g =>
          ⟨fun s => if h : ∃ i : Fin k, pts L i = s then Classical.choose h
            else g ⟨s, fun hs => h (by
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
              exact ⟨i, hi⟩)⟩,
           fun i => by
             dsimp only
             have hex : ∃ j : Fin k, pts L j = pts L i := ⟨i, rfl⟩
             rw [dif_pos hex]
             exact hinj L hL (Classical.choose_spec hex)⟩
        left_inv := fun c => by
          apply Subtype.ext
          funext s
          dsimp only
          by_cases h : ∃ i : Fin k, pts L i = s
          · rw [dif_pos h]
            exact (c.2 (Classical.choose h)).symm.trans (congrArg c.1 (Classical.choose_spec h))
          · rw [dif_neg h]
        right_inv := fun g => by
          funext x
          dsimp only
          have h : ¬ ∃ i : Fin k, pts L i = x.1 := by
            rintro ⟨i, hi⟩
            exact x.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          rw [dif_neg h] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, hcompl, Fintype.card_fin]
  have hsum :
      k ^ k * ∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card =
        A.card * Fintype.card (S → Fin k) := by
    have hswap :
        (∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card) =
          ∑ L ∈ A, ((Finset.univ : Finset (S → Fin k)).filter
            (fun c => ∀ i : Fin k, c (pts L i) = i)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (Finset.univ : Finset (S → Fin k))) (t := A)
        (r := fun (c : S → Fin k) (L : β) => ∀ i : Fin k, c (pts L i) = i)
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ L ∈ A,
        k ^ k * ((Finset.univ : Finset (S → Fin k)).filter
          (fun c => ∀ i : Fin k, c (pts L i) = i)).card = Fintype.card (S → Fin k) := by
      intro L hL
      rw [hcount_L L hL, ← pow_add]
      have hk_le : k ≤ S.card := by
        have := Fintype.card_le_of_injective (pts L) (hinj L hL)
        simpa using this
      rw [Nat.add_sub_of_le hk_le, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image (Finset.univ : Finset (S → Fin k))
    (fun c => (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  have hle : ∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card ≤
      Fintype.card (S → Fin k) * (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card := by
    calc ∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card
        ≤ ∑ _c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card :=
          Finset.sum_le_sum fun c _ => hc₀ c (Finset.mem_univ c)
      _ = Fintype.card (S → Fin k) * (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card := by
          simp
  have hpos : 0 < Fintype.card (S → Fin k) := Fintype.card_pos
  have hmul : A.card * Fintype.card (S → Fin k) ≤
      (k ^ k * (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card) * Fintype.card (S → Fin k) := by
    calc A.card * Fintype.card (S → Fin k)
        = k ^ k * ∑ c : S → Fin k, (A.filter (fun L => ∀ i : Fin k, c (pts L i) = i)).card := hsum.symm
      _ ≤ k ^ k * (Fintype.card (S → Fin k) *
            (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card) := Nat.mul_le_mul_left _ hle
      _ = (k ^ k * (A.filter (fun L => ∀ i : Fin k, c₀ (pts L i) = i)).card) *
            Fintype.card (S → Fin k) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

end Erdos101R3H2R1H1Aux

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1.H1 := by
  classical
  intro τ hτ
  refine ⟨τ / 2048, by positivity, 0, ?_⟩
  intro V _ _ hstars
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · refine ⟨∅, ∅, ∅, ∅, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      ∅, by simp, by simp, by simp⟩
  obtain ⟨v₀, hv₀⟩ := hVne
  let Aall := (OMA.R_Erdos101_erdos_101_R3_H2_R1.four_lines_finite V).toFinset
  have hAall : ∀ L ∈ Aall, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL =>
    (OMA.R_Erdos101_erdos_101_R3_H2_R1.four_lines_finite V).mem_toFinset.mp hL
  have hAall_card : (τ / 4) * (V.card : ℝ) ^ 2 ≤ (Aall.card : ℝ) := by
    have hcount : (∑ p ∈ V, (Aall.filter (fun L => p ∈ L)).card) =
        ∑ L ∈ Aall, (V.filter (fun p => p ∈ L)).card :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)).symm
    have hrhs : (∑ L ∈ Aall, (V.filter (fun p => p ∈ L)).card) = 4 * Aall.card := by
      have hterm : ∀ L ∈ Aall, (V.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
        OMA.R_Erdos101_erdos_101_R3_H2_R1.four_points (hAall L hL)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hlhs : τ * (V.card : ℝ) ^ 2 ≤ ∑ p ∈ V, ((Aall.filter (fun L => p ∈ L)).card : ℝ) := by
      calc τ * (V.card : ℝ) ^ 2 = ∑ _p ∈ V, (τ * (V.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ V, ((Aall.filter (fun L => p ∈ L)).card : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨Ap, hApcard, hAp⟩ := hstars p hp
            have hsub : Ap ⊆ Aall.filter (fun L => p ∈ L) := fun L hL =>
              Finset.mem_filter.mpr
                ⟨(OMA.R_Erdos101_erdos_101_R3_H2_R1.four_lines_finite V).mem_toFinset.mpr (hAp L hL).2,
                  (hAp L hL).1⟩
            exact hApcard.trans (by exact_mod_cast Finset.card_le_card hsub)
    have hcast : (∑ p ∈ V, ((Aall.filter (fun L => p ∈ L)).card : ℝ)) = 4 * (Aall.card : ℝ) := by
      have : (∑ p ∈ V, (Aall.filter (fun L => p ∈ L)).card) = 4 * Aall.card := hcount.trans hrhs
      exact_mod_cast this
    linarith
  let pts : AffineSubspace ℝ ℝ² → Fin 4 → V := fun L =>
    if hL : L ∈ Aall then
      let e := (V.filter (fun p => p ∈ L)).equivFinOfCardEq
        (OMA.R_Erdos101_erdos_101_R3_H2_R1.four_points (hAall L hL))
      fun i => ⟨(e.symm i).1, (Finset.mem_filter.mp (e.symm i).2).1⟩
    else fun _ => ⟨v₀, hv₀⟩
  have hpts_inj : ∀ L ∈ Aall, Function.Injective (pts L) := by
    intro L hL i j hij
    simp only [pts, dif_pos hL] at hij
    let e := (V.filter (fun p => p ∈ L)).equivFinOfCardEq
      (OMA.R_Erdos101_erdos_101_R3_H2_R1.four_points (hAall L hL))
    have hv : (e.symm i).1 = (e.symm j).1 := congrArg (fun x : V => x.1) hij
    exact e.symm.injective (Subtype.ext hv)
  have hpts_mem : ∀ L ∈ Aall, ∀ i : Fin 4, (pts L i).1 ∈ L := by
    intro L hL i
    simp only [pts, dif_pos hL]
    let e := (V.filter (fun p => p ∈ L)).equivFinOfCardEq
      (OMA.R_Erdos101_erdos_101_R3_H2_R1.four_points (hAall L hL))
    exact (Finset.mem_filter.mp (e.symm i).2).2
  obtain ⟨c, hc⟩ := Erdos101R3H2R1H1Aux.rainbow_averaging V Aall 4 (by omega) pts hpts_inj
  let U0 := V.filter (fun p => ∃ hp : p ∈ V, c ⟨p, hp⟩ = 0)
  let V1 := V.filter (fun p => ∃ hp : p ∈ V, c ⟨p, hp⟩ = 1)
  let V2 := V.filter (fun p => ∃ hp : p ∈ V, c ⟨p, hp⟩ = 2)
  let V3 := V.filter (fun p => ∃ hp : p ∈ V, c ⟨p, hp⟩ = 3)
  let B := Aall.filter (fun L => ∀ i : Fin 4, c (pts L i) = i)
  have hB_rainbow : ∀ L ∈ B,
      (U0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧
      (V3.filter (fun p => p ∈ L)).card = 1 := by
    intro L hLB
    obtain ⟨hLA, hcol⟩ := Finset.mem_filter.mp hLB
    have hfour := OMA.R_Erdos101_erdos_101_R3_H2_R1.four_points (hAall L hLA)
    have hsub_im : Finset.univ.image (fun i : Fin 4 => (pts L i).1) = V.filter (fun p => p ∈ L) := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_filter.mpr ⟨(pts L i).2, hpts_mem L hLA i⟩
      · rw [hfour, Finset.card_image_of_injective _ (fun i j h => hpts_inj L hLA (Subtype.ext h)),
          Finset.card_univ, Fintype.card_fin]
    have hmem_iff : ∀ p, p ∈ V ∧ p ∈ L ↔ ∃ i : Fin 4, (pts L i).1 = p := by
      intro p
      rw [← Finset.mem_filter, ← hsub_im, Finset.mem_image]
      simp
    have hcard_one : ∀ j : Fin 4,
        ((V.filter (fun p => ∃ hp : p ∈ V, c ⟨p, hp⟩ = j)).filter (fun p => p ∈ L)).card = 1 := by
      intro j
      have heq : (V.filter (fun p => ∃ hp : p ∈ V, c ⟨p, hp⟩ = j)).filter (fun p => p ∈ L) =
          {(pts L j).1} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hpV, _, hcp⟩, hpL⟩
          obtain ⟨i, rfl⟩ := (hmem_iff p).mp ⟨hpV, hpL⟩
          have hci : c (pts L i) = j := by simpa using hcp
          rw [(hcol i).symm.trans hci]
        · rintro rfl
          exact ⟨⟨(pts L j).2, (pts L j).2, hcol j⟩, hpts_mem L hLA j⟩
      rw [heq, Finset.card_singleton]
    exact ⟨hcard_one 0, hcard_one 1, hcard_one 2, hcard_one 3⟩
  set η : ℝ := τ / 2048
  let V0 := U0.filter (fun p => η * (V.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ))
  let A := B.filter (fun L => ∃ p ∈ V0, p ∈ L)
  have hdisj_color : ∀ (a b : Fin 4), a ≠ b →
      Disjoint (V.filter (fun p => ∃ hp : p ∈ V, c ⟨p, hp⟩ = a))
        (V.filter (fun p => ∃ hp : p ∈ V, c ⟨p, hp⟩ = b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hp2
    exact hab (hc1.symm.trans hc2)
  have hV0_U0 : V0 ⊆ U0 := Finset.filter_subset _ _
  have hV0_V : V0 ⊆ V := hV0_U0.trans (Finset.filter_subset _ _)
  refine ⟨V0, V1, V2, V3,
    hV0_V, Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    (hdisj_color 0 1 (by decide)).mono_left hV0_U0,
    (hdisj_color 0 2 (by decide)).mono_left hV0_U0,
    (hdisj_color 0 3 (by decide)).mono_left hV0_U0,
    hdisj_color 1 2 (by decide),
    hdisj_color 1 3 (by decide),
    hdisj_color 2 3 (by decide),
    A, ?_, ?_, ?_⟩
  · have hB_lb : (τ / 1024) * (V.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
      have hcR : (Aall.card : ℝ) ≤ 256 * (B.card : ℝ) := by
        have : Aall.card ≤ 256 * B.card := by simpa using hc
        exact_mod_cast this
      linarith
    let BadU := U0.filter (fun p => ¬ η * (V.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ))
    have hloss_sub : B \ A ⊆ BadU.biUnion (fun p => B.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨hLB, hLA⟩ := Finset.mem_sdiff.mp hL
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [(hB_rainbow L hLB).1]; omega)
      obtain ⟨hpU0, hpL⟩ := Finset.mem_filter.mp hp
      have hp_not_V0 : p ∉ V0 := fun hpV0 => hLA (Finset.mem_filter.mpr ⟨hLB, ⟨p, hpV0, hpL⟩⟩)
      have hpBad : p ∈ BadU := by
        refine Finset.mem_filter.mpr ⟨hpU0, fun hge => hp_not_V0 (Finset.mem_filter.mpr ⟨hpU0, hge⟩)⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpBad, Finset.mem_filter.mpr ⟨hLB, hpL⟩⟩
    have hloss_card : ((B \ A).card : ℝ) ≤ η * (V.card : ℝ) ^ 2 := by
      have h1 : (B \ A).card ≤ ∑ p ∈ BadU, (B.filter (fun L => p ∈ L)).card :=
        (Finset.card_le_card hloss_sub).trans Finset.card_biUnion_le
      have h1R : ((B \ A).card : ℝ) ≤ ∑ p ∈ BadU, ((B.filter (fun L => p ∈ L)).card : ℝ) := by
        exact_mod_cast h1
      have h2 : ∑ p ∈ BadU, ((B.filter (fun L => p ∈ L)).card : ℝ) ≤
          ∑ _p ∈ BadU, (η * (V.card : ℝ)) :=
        Finset.sum_le_sum fun p hp => le_of_lt (not_le.mp (Finset.mem_filter.mp hp).2)
      have hBad_le : (BadU.card : ℝ) ≤ (V.card : ℝ) := by
        have : BadU.card ≤ V.card := Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        exact_mod_cast this
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h3 : (BadU.card : ℝ) * (η * (V.card : ℝ)) ≤ (V.card : ℝ) * (η * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hBad_le (by positivity)
      linarith
    have hA_sub_B : A ⊆ B := Finset.filter_subset _ _
    have hdiff : (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hA_sub_B
    have hdiffR : ((B \ A).card : ℝ) + (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hdiff
    dsimp [η] at hloss_card ⊢
    linarith
  · intro L hLA
    obtain ⟨hLB, p, hpV0, hpL⟩ := Finset.mem_filter.mp hLA
    obtain ⟨hU0c, hV1c, hV2c, hV3c⟩ := hB_rainbow L hLB
    have hV0_eq : V0.filter (fun q => q ∈ L) = U0.filter (fun q => q ∈ L) := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.filter_subset_filter _ hV0_U0
      · rw [hU0c]
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpV0, hpL⟩⟩
    exact ⟨hAall L (Finset.mem_filter.mp hLB).1, by rw [hV0_eq, hU0c], hV1c, hV2c, hV3c⟩
  · intro p hpV0
    have hdeg_eq : A.filter (fun L => p ∈ L) = B.filter (fun L => p ∈ L) := by
      ext L
      simp only [A, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hLB, _⟩, hpL⟩
        exact ⟨hLB, hpL⟩
      · rintro ⟨hLB, hpL⟩
        exact ⟨⟨hLB, ⟨p, hpV0, hpL⟩⟩, hpL⟩
    rw [hdeg_eq]
    exact (Finset.mem_filter.mp hpV0).2
