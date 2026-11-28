import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1
-- Credit: @SlipstreamAI

/-!
# Four-partite rainbow extraction with linearly dense pencils

From a finite set `V` of points in `ℝ²` in which every point lies on at least `τ |V|`
four-point lines of `V`, we extract pairwise disjoint subsets `V0, V1, V2, V3 ⊆ V` and a
family `A` of at least `η |V|^2` four-point lines of `V` (with `η = τ / 128`) such that
every line in `A` meets each `Vi` in exactly one point and every point of `V0` lies on at
least `η |V|` lines of `A`.

Method:
1. Double-counting incidences yields `|F| ≥ (τ / 4) |V|^2` four-point lines.
2. Averaging over all `4^{|V|}` colorings `f : V → Fin 4`, each four-point line is rainbow
   for exactly `24 * 4^{|V| - 4}` colorings, giving a coloring with at least
   `(3 / 32) |F| ≥ (3 τ / 128) |V|^2` rainbow lines `A0`.
3. Deleting points of color class `0` of degree `< η |V|` in `A0` removes at most
   `|V| * η |V| = (τ / 128) |V|^2` lines and preserves the degree of every surviving point
   in `V0` because each rainbow line meets color class `0` in a single point.
-/

namespace OMA.P_Erdos101_R3_H2_R1_H1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R1 (four_lines_finite four_points)

private def isRainbow (V : Finset ℝ²) (f : {p // p ∈ V} → Fin 4) (S : Finset ℝ²) : Prop :=
  ∀ i : Fin 4, (V.attach.filter (fun p => p.1 ∈ S ∧ f p = i)).card = 1

private noncomputable def colorPart (V : Finset ℝ²) (f : {p // p ∈ V} → Fin 4) (i : Fin 4) : Finset ℝ² :=
  (V.attach.filter (fun p => f p = i)).image Subtype.val

private lemma colorPart_subset (V : Finset ℝ²) (f : {p // p ∈ V} → Fin 4) (i : Fin 4) :
    colorPart V f i ⊆ V := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact q.2

private lemma colorPart_disjoint (V : Finset ℝ²) (f : {p // p ∈ V} → Fin 4) {i j : Fin 4}
    (hij : i ≠ j) : Disjoint (colorPart V f i) (colorPart V f j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  obtain ⟨qi, hqi, rfl⟩ := Finset.mem_image.mp hpi
  obtain ⟨qj, hqj, hqeq⟩ := Finset.mem_image.mp hpj
  have heq : qi = qj := Subtype.ext hqeq.symm
  rw [heq] at hqi
  exact hij ((Finset.mem_filter.mp hqi).2.symm.trans (Finset.mem_filter.mp hqj).2)

private lemma colorPart_filter_card (V : Finset ℝ²) (f : {p // p ∈ V} → Fin 4) (i : Fin 4)
    (L : AffineSubspace ℝ ℝ²) :
    ((colorPart V f i).filter (fun p => p ∈ L)).card =
      (V.attach.filter (fun p => p.1 ∈ V.filter (fun q => q ∈ L) ∧ f p = i)).card := by
  have heq : (colorPart V f i).filter (fun p => p ∈ L) =
      (V.attach.filter (fun p => p.1 ∈ V.filter (fun q => q ∈ L) ∧ f p = i)).image Subtype.val := by
    ext p
    simp only [colorPart, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨q, hqf, rfl⟩, hpL⟩
      exact ⟨q, ⟨⟨q.2, hpL⟩, hqf⟩, rfl⟩
    · rintro ⟨q, ⟨⟨_, hqL⟩, hqf⟩, rfl⟩
      exact ⟨⟨q, hqf, rfl⟩, hqL⟩
  rw [heq, Finset.card_image_of_injective _ Subtype.val_injective]

private lemma card_rainbow_colorings {V S : Finset ℝ²} (hSV : S ⊆ V) (hS : S.card = 4) :
    ((Finset.univ : Finset ({p // p ∈ V} → Fin 4)).filter (fun f => isRainbow V f S)).card =
      24 * 4 ^ (V.card - 4) := by
  let eS : {p // p ∈ S} ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hS])
  let toFun : {f : {p // p ∈ V} → Fin 4 // isRainbow V f S} →
      Equiv.Perm (Fin 4) × ({p // p ∈ V \ S} → Fin 4) := fun ⟨f, hf⟩ =>
    let g : Fin 4 → Fin 4 := fun j => f ⟨(eS.symm j).1, hSV (eS.symm j).2⟩
    have hsurj : Function.Surjective g := by
      intro i
      have hcard := hf i
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.zero_lt_one)
      obtain ⟨_, hpS, hpi⟩ := Finset.mem_filter.mp hp
      refine ⟨eS ⟨p.1, hpS⟩, ?_⟩
      change f ⟨(eS.symm (eS ⟨p.1, hpS⟩)).1, _⟩ = i
      simp only [Equiv.symm_apply_apply]
      exact hpi
    (Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
      fun p => f ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩)
  let invFun : Equiv.Perm (Fin 4) × ({p // p ∈ V \ S} → Fin 4) →
      {f : {p // p ∈ V} → Fin 4 // isRainbow V f S} := fun ⟨σ, h⟩ =>
    let f : {p // p ∈ V} → Fin 4 := fun p =>
      if hp : p.1 ∈ S then σ (eS ⟨p.1, hp⟩) else h ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, hp⟩⟩
    ⟨f, fun i => by
      let q : {p // p ∈ V} := ⟨(eS.symm (σ.symm i)).1, hSV (eS.symm (σ.symm i)).2⟩
      have hset : V.attach.filter (fun p => p.1 ∈ S ∧ f p = i) = {q} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hpS, hfp⟩
          have h1 : σ (eS ⟨p.1, hpS⟩) = i := by simpa [f, hpS] using hfp
          have h2 : eS ⟨p.1, hpS⟩ = σ.symm i := (Equiv.eq_symm_apply σ).mpr h1
          have h3 : (⟨p.1, hpS⟩ : {x // x ∈ S}) = eS.symm (σ.symm i) :=
            (Equiv.eq_symm_apply eS).mpr h2
          exact Subtype.ext (show p.1 = q.1 from congrArg (Subtype.val : {x // x ∈ S} → ℝ²) h3)
        · rintro rfl
          have hqS : q.1 ∈ S := (eS.symm (σ.symm i)).2
          refine ⟨hqS, ?_⟩
          simp [f, q, hqS]
      rw [hset, Finset.card_singleton]⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨f, hf⟩
    apply Subtype.ext
    funext p
    by_cases hp : p.1 ∈ S
    · simp only [invFun, toFun, dif_pos hp]
      have : (eS.symm (eS ⟨p.1, hp⟩)).1 = p.1 := by simp
      exact congrArg f (Subtype.ext this)
    · simp only [invFun, toFun, dif_neg hp]
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨σ, h⟩
    apply Prod.ext
    · ext j
      simp [toFun, invFun]
    · funext p
      have hpS : p.1 ∉ S := (Finset.mem_sdiff.mp p.2).2
      simp [toFun, invFun, hpS]
  have e : {f : {p // p ∈ V} → Fin 4 // isRainbow V f S} ≃
      Equiv.Perm (Fin 4) × ({p // p ∈ V \ S} → Fin 4) :=
    ⟨toFun, invFun, hleft, hright⟩
  have hcard1 : ((Finset.univ : Finset ({p // p ∈ V} → Fin 4)).filter (fun f => isRainbow V f S)).card =
      Fintype.card {f : {p // p ∈ V} → Fin 4 // isRainbow V f S} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hSV, hS]
  norm_num

private lemma exists_good_coloring {V : Finset ℝ²} (hV4 : 4 ≤ V.card)
    {F : Finset (AffineSubspace ℝ ℝ²)}
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    ∃ f : {p // p ∈ V} → Fin 4,
      3 * F.card ≤ 32 * (F.filter (fun L => isRainbow V f (V.filter (fun p => p ∈ L)))).card := by
  let U : Finset ({p // p ∈ V} → Fin 4) := Finset.univ
  have hUcard : U.card = 4 ^ V.card := by
    change Fintype.card ({p // p ∈ V} → Fin 4) = 4 ^ V.card
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hUne : U.Nonempty := Finset.univ_nonempty
  have hsum : ∑ f ∈ U, (F.filter (fun L => isRainbow V f (V.filter (fun p => p ∈ L)))).card =
      F.card * (24 * 4 ^ (V.card - 4)) := by
    have hswap : ∑ f ∈ U, (F.filter (fun L => isRainbow V f (V.filter (fun p => p ∈ L)))).card =
        ∑ L ∈ F, (U.filter (fun f => isRainbow V f (V.filter (fun p => p ∈ L)))).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun f L => isRainbow V f (V.filter (fun p => p ∈ L)))
    rw [hswap]
    have hterm : ∀ L ∈ F, (U.filter (fun f => isRainbow V f (V.filter (fun p => p ∈ L)))).card =
        24 * 4 ^ (V.card - 4) := fun L hL =>
      card_rainbow_colorings (Finset.filter_subset _ V) (four_points (hF L hL))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hpow : 4 ^ 4 * 4 ^ (V.card - 4) = 4 ^ V.card := by
    rw [← pow_add, Nat.add_sub_of_le hV4]
  have h256 : ∑ f ∈ U, (32 * (F.filter (fun L => isRainbow V f (V.filter (fun p => p ∈ L)))).card) =
      U.card * (3 * F.card) := by
    rw [← Finset.mul_sum, hsum, hUcard]
    have h8 : 32 * (F.card * (24 * 4 ^ (V.card - 4))) =
        3 * F.card * (4 ^ 4 * 4 ^ (V.card - 4)) := by ring
    rw [h8, hpow, mul_comm]
  by_contra hcon
  push Not at hcon
  have hlt : ∑ f ∈ U, (32 * (F.filter (fun L => isRainbow V f (V.filter (fun p => p ∈ L)))).card) <
      ∑ _f ∈ U, (3 * F.card) :=
    Finset.sum_lt_sum_of_nonempty hUne (fun f _ => hcon f)
  rw [Finset.sum_const, smul_eq_mul, h256] at hlt
  exact lt_irrefl _ hlt

theorem step_proof : OMA.R_Erdos101_erdos_101_R3_H2_R1.H1 := by
  intro τ hτ
  refine ⟨τ / 128, by positivity, 4, ?_⟩
  intro V hV4 _ hdeg
  let F : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite V).toFinset
  have hFmem : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL =>
    (Set.Finite.mem_toFinset _).mp hL
  -- Step 1: Double-count incidences to lower-bound |F|.
  have hFdeg : ∀ p ∈ V, τ * (V.card : ℝ) ≤ ((F.filter (fun L => p ∈ L)).card : ℝ) := by
    intro p hp
    obtain ⟨Ap, hApcard, hAp⟩ := hdeg p hp
    have hsub : Ap ⊆ F.filter (fun L => p ∈ L) := by
      intro L hL
      exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (hAp L hL).2, (hAp L hL).1⟩
    exact hApcard.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hinc : 4 * F.card = ∑ p ∈ V, (F.filter (fun L => p ∈ L)).card := by
    have hswap : ∑ L ∈ F, (V.filter (fun p => p ∈ L)).card =
        ∑ p ∈ V, (F.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    rw [← hswap]
    calc 4 * F.card = ∑ _L ∈ F, 4 := by simp [mul_comm]
      _ = ∑ L ∈ F, (V.filter (fun p => p ∈ L)).card :=
          Finset.sum_congr rfl fun L hL => (four_points (hFmem L hL)).symm
  have hFcard : τ * (V.card : ℝ) ^ 2 ≤ 4 * (F.card : ℝ) := by
    have h1 : τ * (V.card : ℝ) ^ 2 = ∑ _p ∈ V, (τ * (V.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ _p ∈ V, (τ * (V.card : ℝ)) ≤ ∑ p ∈ V, ((F.filter (fun L => p ∈ L)).card : ℝ) :=
      Finset.sum_le_sum fun p hp => hFdeg p hp
    have h3 : (∑ p ∈ V, ((F.filter (fun L => p ∈ L)).card : ℝ)) = 4 * (F.card : ℝ) := by
      exact_mod_cast hinc.symm
    linarith
  -- Step 2: Random 4-coloring yields a rainbow subfamily A0 of size ≥ (3/32) |F|.
  obtain ⟨f, hf⟩ := exists_good_coloring hV4 hFmem
  let U0 := colorPart V f 0
  let V1 := colorPart V f 1
  let V2 := colorPart V f 2
  let V3 := colorPart V f 3
  let A0 := F.filter (fun L => isRainbow V f (V.filter (fun p => p ∈ L)))
  have hA0sub : A0 ⊆ F := Finset.filter_subset _ F
  have hA0rain : ∀ L ∈ A0, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (U0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧
      (V3.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨hLF, hLr⟩ := Finset.mem_filter.mp hL
    refine ⟨hFmem L hLF, ?_, ?_, ?_, ?_⟩
    · rw [colorPart_filter_card]; exact hLr 0
    · rw [colorPart_filter_card]; exact hLr 1
    · rw [colorPart_filter_card]; exact hLr 2
    · rw [colorPart_filter_card]; exact hLr 3
  -- Step 3: One-step degree pruning on color class 0.
  let η : ℝ := τ / 128
  let V0 := U0.filter (fun p => η * (V.card : ℝ) ≤ ((A0.filter (fun L => p ∈ L)).card : ℝ))
  let A := A0.filter (fun L => ∃ p ∈ V0, p ∈ L)
  have hV0U0 : V0 ⊆ U0 := Finset.filter_subset _ U0
  have hU0V : U0 ⊆ V := colorPart_subset V f 0
  refine ⟨V0, V1, V2, V3, hV0U0.trans hU0V, colorPart_subset V f 1, colorPart_subset V f 2,
    colorPart_subset V f 3,
    (colorPart_disjoint V f (by decide : (0 : Fin 4) ≠ 1)).mono_left hV0U0,
    (colorPart_disjoint V f (by decide : (0 : Fin 4) ≠ 2)).mono_left hV0U0,
    (colorPart_disjoint V f (by decide : (0 : Fin 4) ≠ 3)).mono_left hV0U0,
    colorPart_disjoint V f (by decide : (1 : Fin 4) ≠ 2),
    colorPart_disjoint V f (by decide : (1 : Fin 4) ≠ 3),
    colorPart_disjoint V f (by decide : (2 : Fin 4) ≠ 3),
    A, ?_, ?_, ?_⟩
  · -- Lower bound on A.card
    have hrem_sub : A0 \ A ⊆ (U0 \ V0).biUnion (fun p => A0.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨hLA0, hLnA⟩ := Finset.mem_sdiff.mp hL
      have hU0L := (hA0rain L hLA0).2.1
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (U0.filter (fun p => p ∈ L)).card)
      obtain ⟨hpU0, hpL⟩ := Finset.mem_filter.mp hp
      have hpnotV0 : p ∉ V0 := fun hpV0 =>
        hLnA (Finset.mem_filter.mpr ⟨hLA0, p, hpV0, hpL⟩)
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpU0, hpnotV0⟩,
        Finset.mem_filter.mpr ⟨hLA0, hpL⟩⟩
    have hrem_card : ((A0 \ A).card : ℝ) ≤ η * (V.card : ℝ) ^ 2 := by
      have h1 : (A0 \ A).card ≤ ∑ p ∈ U0 \ V0, (A0.filter (fun L => p ∈ L)).card :=
        (Finset.card_le_card hrem_sub).trans Finset.card_biUnion_le
      have h1r : ((A0 \ A).card : ℝ) ≤ ∑ p ∈ U0 \ V0, ((A0.filter (fun L => p ∈ L)).card : ℝ) := by
        exact_mod_cast h1
      have h2 : ∑ p ∈ U0 \ V0, ((A0.filter (fun L => p ∈ L)).card : ℝ) ≤
          ∑ _p ∈ U0 \ V0, (η * (V.card : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpU0, hpnotV0⟩ := Finset.mem_sdiff.mp hp
        by_contra hge
        push Not at hge
        exact hpnotV0 (Finset.mem_filter.mpr ⟨hpU0, hge.le⟩)
      have h3 : (∑ _p ∈ U0 \ V0, (η * (V.card : ℝ))) = ((U0 \ V0).card : ℝ) * (η * (V.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : ((U0 \ V0).card : ℝ) ≤ (V.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset.trans hU0V))
      have hηV : 0 ≤ η * (V.card : ℝ) := by positivity
      calc ((A0 \ A).card : ℝ)
          ≤ ((U0 \ V0).card : ℝ) * (η * (V.card : ℝ)) := h1r.trans (h2.trans_eq h3)
        _ ≤ (V.card : ℝ) * (η * (V.card : ℝ)) := mul_le_mul_of_nonneg_right h4 hηV
        _ = η * (V.card : ℝ) ^ 2 := by ring
    have hA_add : (A.card : ℝ) + ((A0 \ A).card : ℝ) = (A0.card : ℝ) := by
      have hsub : A ⊆ A0 := Finset.filter_subset _ A0
      have hnat : (A0 \ A).card + A.card = A0.card := Finset.card_sdiff_add_card_eq_card hsub
      have hnat' : A.card + (A0 \ A).card = A0.card := by omega
      exact_mod_cast hnat'
    have hfr : (3 : ℝ) * (F.card : ℝ) ≤ 32 * (A0.card : ℝ) := by exact_mod_cast hf
    dsimp only [η] at hrem_card ⊢
    linarith
  · -- Rainbow property for every L ∈ A
    intro L hL
    obtain ⟨hLA0, p0, hp0V0, hp0L⟩ := Finset.mem_filter.mp hL
    obtain ⟨hLF, hU0card, hV1card, hV2card, hV3card⟩ := hA0rain L hLA0
    refine ⟨hLF, ?_, hV1card, hV2card, hV3card⟩
    have hsub : V0.filter (fun p => p ∈ L) ⊆ U0.filter (fun p => p ∈ L) :=
      Finset.filter_subset_filter _ hV0U0
    have hle : (V0.filter (fun p => p ∈ L)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq hU0card
    have hpos : 0 < (V0.filter (fun p => p ∈ L)).card :=
      Finset.card_pos.mpr ⟨p0, Finset.mem_filter.mpr ⟨hp0V0, hp0L⟩⟩
    omega
  · -- Degree preservation for every p ∈ V0
    intro p hpV0
    have hdeg0 : η * (V.card : ℝ) ≤ ((A0.filter (fun L => p ∈ L)).card : ℝ) :=
      (Finset.mem_filter.mp hpV0).2
    have heq : A.filter (fun L => p ∈ L) = A0.filter (fun L => p ∈ L) := by
      ext L
      simp only [A, Finset.mem_filter]
      exact ⟨fun ⟨⟨hLA0, _⟩, hpL⟩ => ⟨hLA0, hpL⟩, fun ⟨hLA0, hpL⟩ => ⟨⟨hLA0, p, hpV0, hpL⟩, hpL⟩⟩
    rw [heq]
    exact hdeg0

end OMA.P_Erdos101_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1.H1 :=
  OMA.P_Erdos101_R3_H2_R1_H1.step_proof
