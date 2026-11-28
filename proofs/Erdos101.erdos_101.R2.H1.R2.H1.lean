import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R2
-- Credit: @SlipstreamAI

/-!
# Four-partite rainbow extraction from dense four-point line configurations

From a finite set `S` of planar points with at least `δ |S|^2` four-point lines, we extract
pairwise disjoint subsets `V0, V1, V2, V3 ⊆ S` and a family `A` of at least `(3 δ / 32) |S|^2`
four-point lines of `S`, each meeting every `Vi` in a single point.

Method: average over all `4^{|S|}` colorings `f : S → Fin 4`. Each four-point line is rainbow
for exactly `24 * 4^{|S| - 4}` colorings, so some coloring yields at least `(3 / 32)` of all
four-point lines as rainbow lines.
-/

namespace OMA.P_Erdos101_R2_H1_R2_H1

open EuclideanGeometry
open scoped Classical

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private def isRainbow (S : Finset ℝ²) (f : {p // p ∈ S} → Fin 4) (T : Finset ℝ²) : Prop :=
  ∀ i : Fin 4, (S.attach.filter (fun p => p.1 ∈ T ∧ f p = i)).card = 1

private noncomputable def colorPart (S : Finset ℝ²) (f : {p // p ∈ S} → Fin 4) (i : Fin 4) : Finset ℝ² :=
  (S.attach.filter (fun p => f p = i)).image Subtype.val

private lemma colorPart_subset (S : Finset ℝ²) (f : {p // p ∈ S} → Fin 4) (i : Fin 4) :
    colorPart S f i ⊆ S := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact q.2

private lemma colorPart_disjoint (S : Finset ℝ²) (f : {p // p ∈ S} → Fin 4) {i j : Fin 4}
    (hij : i ≠ j) : Disjoint (colorPart S f i) (colorPart S f j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  obtain ⟨qi, hqi, rfl⟩ := Finset.mem_image.mp hpi
  obtain ⟨qj, hqj, hqeq⟩ := Finset.mem_image.mp hpj
  have heq : qi = qj := Subtype.ext hqeq.symm
  rw [heq] at hqi
  exact hij ((Finset.mem_filter.mp hqi).2.symm.trans (Finset.mem_filter.mp hqj).2)

private lemma colorPart_filter_card (S : Finset ℝ²) (f : {p // p ∈ S} → Fin 4) (i : Fin 4)
    (L : AffineSubspace ℝ ℝ²) :
    ((colorPart S f i).filter (fun p => p ∈ L)).card =
      (S.attach.filter (fun p => p.1 ∈ S.filter (fun q => q ∈ L) ∧ f p = i)).card := by
  have heq : (colorPart S f i).filter (fun p => p ∈ L) =
      (S.attach.filter (fun p => p.1 ∈ S.filter (fun q => q ∈ L) ∧ f p = i)).image Subtype.val := by
    ext p
    simp only [colorPart, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨q, hqf, rfl⟩, hpL⟩
      exact ⟨q, ⟨⟨q.2, hpL⟩, hqf⟩, rfl⟩
    · rintro ⟨q, ⟨⟨_, hqL⟩, hqf⟩, rfl⟩
      exact ⟨⟨q, hqf, rfl⟩, hqL⟩
  rw [heq, Finset.card_image_of_injective _ Subtype.val_injective]

private lemma card_rainbow_colorings {S T : Finset ℝ²} (hTS : T ⊆ S) (hT : T.card = 4) :
    ((Finset.univ : Finset ({p // p ∈ S} → Fin 4)).filter (fun f => isRainbow S f T)).card =
      24 * 4 ^ (S.card - 4) := by
  let eT : {p // p ∈ T} ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hT])
  let toFun : {f : {p // p ∈ S} → Fin 4 // isRainbow S f T} →
      Equiv.Perm (Fin 4) × ({p // p ∈ S \ T} → Fin 4) := fun ⟨f, hf⟩ =>
    let g : Fin 4 → Fin 4 := fun j => f ⟨(eT.symm j).1, hTS (eT.symm j).2⟩
    have hsurj : Function.Surjective g := by
      intro i
      have hcard := hf i
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.zero_lt_one)
      obtain ⟨_, hpT, hpi⟩ := Finset.mem_filter.mp hp
      refine ⟨eT ⟨p.1, hpT⟩, ?_⟩
      change f ⟨(eT.symm (eT ⟨p.1, hpT⟩)).1, _⟩ = i
      simp only [Equiv.symm_apply_apply]
      exact hpi
    (Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
      fun p => f ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩)
  let invFun : Equiv.Perm (Fin 4) × ({p // p ∈ S \ T} → Fin 4) →
      {f : {p // p ∈ S} → Fin 4 // isRainbow S f T} := fun ⟨σ, h⟩ =>
    let f : {p // p ∈ S} → Fin 4 := fun p =>
      if hp : p.1 ∈ T then σ (eT ⟨p.1, hp⟩) else h ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, hp⟩⟩
    ⟨f, fun i => by
      let q : {p // p ∈ S} := ⟨(eT.symm (σ.symm i)).1, hTS (eT.symm (σ.symm i)).2⟩
      have hset : S.attach.filter (fun p => p.1 ∈ T ∧ f p = i) = {q} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hpT, hfp⟩
          have h1 : σ (eT ⟨p.1, hpT⟩) = i := by simpa [f, hpT] using hfp
          have h2 : eT ⟨p.1, hpT⟩ = σ.symm i := (Equiv.eq_symm_apply σ).mpr h1
          have h3 : (⟨p.1, hpT⟩ : {x // x ∈ T}) = eT.symm (σ.symm i) :=
            (Equiv.eq_symm_apply eT).mpr h2
          exact Subtype.ext (show p.1 = q.1 from congrArg (Subtype.val : {x // x ∈ T} → ℝ²) h3)
        · rintro rfl
          have hqT : q.1 ∈ T := (eT.symm (σ.symm i)).2
          refine ⟨hqT, ?_⟩
          simp [f, q, hqT]
      rw [hset, Finset.card_singleton]⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨f, hf⟩
    apply Subtype.ext
    funext p
    by_cases hp : p.1 ∈ T
    · simp only [invFun, toFun, dif_pos hp]
      have : (eT.symm (eT ⟨p.1, hp⟩)).1 = p.1 := by simp
      exact congrArg f (Subtype.ext this)
    · simp only [invFun, toFun, dif_neg hp]
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨σ, h⟩
    apply Prod.ext
    · ext j
      simp [toFun, invFun]
    · funext p
      have hpT : p.1 ∉ T := (Finset.mem_sdiff.mp p.2).2
      simp [toFun, invFun, hpT]
  have e : {f : {p // p ∈ S} → Fin 4 // isRainbow S f T} ≃
      Equiv.Perm (Fin 4) × ({p // p ∈ S \ T} → Fin 4) :=
    ⟨toFun, invFun, hleft, hright⟩
  have hcard1 : ((Finset.univ : Finset ({p // p ∈ S} → Fin 4)).filter (fun f => isRainbow S f T)).card =
      Fintype.card {f : {p // p ∈ S} → Fin 4 // isRainbow S f T} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hTS, hT]
  norm_num

private lemma exists_good_coloring {S : Finset ℝ²} (hS4 : 4 ≤ S.card)
    {F : Finset (AffineSubspace ℝ ℝ²)}
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ f : {p // p ∈ S} → Fin 4,
      3 * F.card ≤ 32 * (F.filter (fun L => isRainbow S f (S.filter (fun p => p ∈ L)))).card := by
  let U : Finset ({p // p ∈ S} → Fin 4) := Finset.univ
  have hUcard : U.card = 4 ^ S.card := by
    change Fintype.card ({p // p ∈ S} → Fin 4) = 4 ^ S.card
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hsum : ∑ f ∈ U, (F.filter (fun L => isRainbow S f (S.filter (fun p => p ∈ L)))).card =
      F.card * (24 * 4 ^ (S.card - 4)) := by
    have hswap : ∑ f ∈ U, (F.filter (fun L => isRainbow S f (S.filter (fun p => p ∈ L)))).card =
        ∑ L ∈ F, (U.filter (fun f => isRainbow S f (S.filter (fun p => p ∈ L)))).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun f L => isRainbow S f (S.filter (fun p => p ∈ L)))
    rw [hswap]
    have hterm : ∀ L ∈ F, (U.filter (fun f => isRainbow S f (S.filter (fun p => p ∈ L)))).card =
        24 * 4 ^ (S.card - 4) := fun L hL =>
      card_rainbow_colorings (Finset.filter_subset _ S) (four_points (hF L hL))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hpow : 4 ^ 4 * 4 ^ (S.card - 4) = 4 ^ S.card := by
    rw [← pow_add, Nat.add_sub_of_le hS4]
  have h256 : ∑ f ∈ U, (32 * (F.filter (fun L => isRainbow S f (S.filter (fun p => p ∈ L)))).card) =
      U.card * (3 * F.card) := by
    rw [← Finset.mul_sum, hsum, hUcard]
    have h8 : 32 * (F.card * (24 * 4 ^ (S.card - 4))) =
        3 * F.card * (4 ^ 4 * 4 ^ (S.card - 4)) := by ring
    rw [h8, hpow, mul_comm]
  by_contra hcon
  push Not at hcon
  have hlt : ∑ f ∈ U, (32 * (F.filter (fun L => isRainbow S f (S.filter (fun p => p ∈ L)))).card) <
      ∑ _f ∈ U, (3 * F.card) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hcon f)
  rw [Finset.sum_const, smul_eq_mul, h256] at hlt
  exact lt_irrefl _ hlt

theorem step_proof : OMA.R_Erdos101_erdos_101_R2_H1_R2.H1 := by
  intro δ hδ
  refine ⟨3 * δ / 32, by positivity, 4, ?_⟩
  intro S hS4 _ hdense
  let F : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite S).toFinset
  have hFmem : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    (Set.Finite.mem_toFinset _).mp hL
  have hFncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = F.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  obtain ⟨f, hf⟩ := exists_good_coloring hS4 hFmem
  let V0 := colorPart S f 0
  let V1 := colorPart S f 1
  let V2 := colorPart S f 2
  let V3 := colorPart S f 3
  let A := F.filter (fun L => isRainbow S f (S.filter (fun p => p ∈ L)))
  refine ⟨V0, V1, V2, V3,
    colorPart_subset S f 0, colorPart_subset S f 1, colorPart_subset S f 2, colorPart_subset S f 3,
    colorPart_disjoint S f (by decide : (0 : Fin 4) ≠ 1),
    colorPart_disjoint S f (by decide : (0 : Fin 4) ≠ 2),
    colorPart_disjoint S f (by decide : (0 : Fin 4) ≠ 3),
    colorPart_disjoint S f (by decide : (1 : Fin 4) ≠ 2),
    colorPart_disjoint S f (by decide : (1 : Fin 4) ≠ 3),
    colorPart_disjoint S f (by decide : (2 : Fin 4) ≠ 3),
    A, ?_, ?_⟩
  · have hfr : (3 : ℝ) * (F.card : ℝ) ≤ 32 * (A.card : ℝ) := by exact_mod_cast hf
    rw [hFncard] at hdense
    linarith
  · intro L hL
    obtain ⟨hLF, hLr⟩ := Finset.mem_filter.mp hL
    refine ⟨hFmem L hLF, ?_, ?_, ?_, ?_⟩
    · rw [colorPart_filter_card]; exact hLr 0
    · rw [colorPart_filter_card]; exact hLr 1
    · rw [colorPart_filter_card]; exact hLr 2
    · rw [colorPart_filter_card]; exact hLr 3

end OMA.P_Erdos101_R2_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2.H1 :=
  OMA.P_Erdos101_R2_H1_R2_H1.step_proof
