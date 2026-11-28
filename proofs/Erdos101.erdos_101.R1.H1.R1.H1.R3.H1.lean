import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3
import Mathlib

/-!
# Pre-verified proof of PR #41725 H1 (`Erdos101.erdos_101.R1.H1.R1.H1.R3.H1`)
Anchor sampling via minimum-degree core pruning and finite product-space second moment.
Credit: @DPS0340
-/

namespace Scratch41725H1

open EuclideanGeometry
open scoped Classical Finset

private lemma line_eq_of_mem_pair {a b p q : ℝ²} (hp : p ∈ line[ℝ, a, b])
    (hq : q ∈ line[ℝ, a, b]) (hne : p ≠ q) : line[ℝ, p, q] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma min_degree_core {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (P : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hPU : ∀ L ∈ A, P L ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) (hAcard : δ * (U.card : ℝ) ^ 2 ≤ A.card) :
    ∃ S' ⊆ U, ∃ A' ⊆ A,
      (δ / 2) * (U.card : ℝ) ^ 2 ≤ A'.card ∧
      (∀ L ∈ A', P L ⊆ S') ∧
      (∀ p ∈ S', (δ / 2) * (U.card : ℝ) ≤ (A'.filter (fun L => p ∈ P L)).card) := by
  let η : ℝ := δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  let Aind (X : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter (fun L => P L ⊆ X)
  let valid (X : Finset ℝ²) : Prop :=
    η * (U.card : ℝ) ^ 2 ≤ (Aind X).card - η * (U.card : ℝ) * (X.card : ℝ)
  have hAindU : Aind U = A := by
    ext L
    simp only [Aind, Finset.mem_filter, and_iff_left_iff_imp]
    exact hPU L
  have hvalidU : valid U := by
    dsimp [valid, η]
    rw [hAindU]
    nlinarith
  let C := U.powerset.filter valid
  have hCne : C.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self U, hvalidU⟩⟩
  obtain ⟨S', hS'C, hS'min⟩ := Finset.exists_min_image C Finset.card hCne
  obtain ⟨hS'pow, hS'valid⟩ := Finset.mem_filter.mp hS'C
  have hS'sub : S' ⊆ U := Finset.mem_powerset.mp hS'pow
  refine ⟨S', hS'sub, Aind S', Finset.filter_subset _ A, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ η * (U.card : ℝ) * (S'.card : ℝ) := by positivity
    dsimp [valid, η] at hS'valid hnn ⊢
    linarith
  · intro L hL
    exact (Finset.mem_filter.mp hL).2
  · intro p hpS'
    by_contra hlt
    push Not at hlt
    let X := S'.erase p
    have hXsub : X ⊆ U := (Finset.erase_subset p S').trans hS'sub
    have hXcard_nat : X.card + 1 = S'.card := by
      have hpos : 0 < S'.card := Finset.card_pos.mpr ⟨p, hpS'⟩
      rw [Finset.card_erase_of_mem hpS']
      omega
    have hXcard_real : (X.card : ℝ) + 1 = (S'.card : ℝ) := by exact_mod_cast hXcard_nat
    have hsubA : Aind S' ⊆ Aind X ∪ (Aind S').filter (fun L => p ∈ P L) := by
      intro L hL
      by_cases hpP : p ∈ P L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hpP⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, ?_⟩)
        intro q hq
        have hqS' : q ∈ S' := (Finset.mem_filter.mp hL).2 hq
        have hqp : q ≠ p := fun heq => hpP (heq ▸ hq)
        exact Finset.mem_erase.mpr ⟨hqp, hqS'⟩
    have hcard_le : (Aind S').card ≤ (Aind X).card + ((Aind S').filter (fun L => p ∈ P L)).card :=
      (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
    have hcard_real : ((Aind S').card : ℝ) ≤
        ((Aind X).card : ℝ) + (((Aind S').filter (fun L => p ∈ P L)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hvalidX : valid X := by
      dsimp [valid, η] at hS'valid ⊢
      nlinarith
    have hXC : X ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXsub, hvalidX⟩
    have hle : S'.card ≤ X.card := hS'min X hXC
    omega

private lemma chebyshev_pairs {U : Finset ℝ²} {D : ℕ} (hD : 0 < D)
    {I : Finset (AffineSubspace ℝ ℝ²)}
    (pair : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hsub : ∀ L ∈ I, pair L ⊆ U)
    (hcard : ∀ L ∈ I, (pair L).card = 2)
    (hdisj : (I : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pair)
    (hM : 64 * D ^ 2 ≤ I.card) :
    let Ω := ↥U → Fin D
    let B (f : Ω) : Finset ℝ² := U.filter (fun u => ∃ h : u ∈ U, f ⟨u, h⟩ = ⟨0, hD⟩)
    32 * (Finset.univ.filter (fun f : Ω => (I.filter (fun L => pair L ⊆ B f)).card < 2)).card ≤
      Fintype.card Ω := by
  intro Ω B
  have hB_cnt : ∀ R : Finset ℝ², R ⊆ U →
      D ^ R.card * (Finset.univ.filter (fun f : Ω => R ⊆ B f)).card = Fintype.card Ω := by
    intro R hRU
    let ι : (↥(U \ R) → Fin D) → Ω := fun g x =>
      if hx : (x : ℝ²) ∈ R then ⟨0, hD⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have himg : Finset.univ.image ι = Finset.univ.filter (fun f : Ω => R ⊆ B f) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨g, rfl⟩ u huR
        refine Finset.mem_filter.mpr ⟨hRU huR, hRU huR, ?_⟩
        simp only [ι, dif_pos huR]
      · intro hRB
        refine ⟨fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, ?_⟩
        funext x
        by_cases hxR : (x : ℝ²) ∈ R
        · simp only [ι, dif_pos hxR]
          have hmem := Finset.mem_filter.mp (hRB hxR)
          exact hmem.2.2.symm
        · simp only [ι, dif_neg hxR]
    have hcard_f : (Finset.univ.filter (fun f : Ω => R ⊆ B f)).card = D ^ (U \ R).card := by
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
      simp [Fintype.card_fin]
    have hadd : R.card + (U \ R).card = U.card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card hRU
    rw [hcard_f, ← pow_add, hadd]
    simp [Ω, Fintype.card_fin]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hD2pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  let ind (L : AffineSubspace ℝ ℝ²) (f : Ω) : ℝ := if pair L ⊆ B f then 1 else 0
  let X (f : Ω) : ℝ := ∑ L ∈ I, ind L f
  have hX_eq : ∀ f : Ω, X f = ((I.filter (fun L => pair L ⊆ B f)).card : ℝ) := by
    intro f
    simp only [X, ind, Finset.sum_boole]
  have hsum_ind : ∀ L ∈ I, ∑ f : Ω, ind L f = (Fintype.card Ω : ℝ) / (D : ℝ) ^ 2 := by
    intro L hL
    have hc := hB_cnt (pair L) (hsub L hL)
    rw [hcard L hL] at hc
    have hcR : (D : ℝ) ^ 2 * ((Finset.univ.filter (fun f : Ω => pair L ⊆ B f)).card : ℝ) =
        (Fintype.card Ω : ℝ) := by exact_mod_cast hc
    simp only [ind, Finset.sum_boole]
    field_simp [hDpos.ne']
    linarith
  have hsum_pair : ∀ L₁ ∈ I, ∀ L₂ ∈ I, L₁ ≠ L₂ →
      ∑ f : Ω, ind L₁ f * ind L₂ f = (Fintype.card Ω : ℝ) / (D : ℝ) ^ 4 := by
    intro L₁ hL₁ L₂ hL₂ hne
    have hU12 : pair L₁ ∪ pair L₂ ⊆ U := Finset.union_subset (hsub L₁ hL₁) (hsub L₂ hL₂)
    have hd12 : Disjoint (pair L₁) (pair L₂) := hdisj hL₁ hL₂ hne
    have hc4 : (pair L₁ ∪ pair L₂).card = 4 := by
      rw [Finset.card_union_of_disjoint hd12, hcard L₁ hL₁, hcard L₂ hL₂]
    have hc := hB_cnt (pair L₁ ∪ pair L₂) hU12
    rw [hc4] at hc
    have hcR : (D : ℝ) ^ 4 * ((Finset.univ.filter (fun f : Ω => pair L₁ ∪ pair L₂ ⊆ B f)).card : ℝ) =
        (Fintype.card Ω : ℝ) := by exact_mod_cast hc
    have hprod_eq : ∀ f : Ω, ind L₁ f * ind L₂ f = if pair L₁ ∪ pair L₂ ⊆ B f then (1 : ℝ) else 0 := by
      intro f
      simp only [ind, Finset.union_subset_iff]
      split_ifs <;> simp_all
    simp_rw [hprod_eq]
    simp only [Finset.sum_boole]
    field_simp [hDpos.ne']
    linarith
  have hEX : ∑ f : Ω, X f = (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2) := by
    dsimp only [X]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun L hL => hsum_ind L hL]
    simp
  have hEX2 : ∑ f : Ω, (X f) ^ 2 ≤
      (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2) +
      (I.card : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) := by
    have hexpand : ∑ f : Ω, (X f) ^ 2 =
        ∑ L₁ ∈ I, ∑ L₂ ∈ I, ∑ f : Ω, ind L₁ f * ind L₂ f := by
      calc ∑ f : Ω, (X f) ^ 2
          = ∑ f : Ω, ∑ L₁ ∈ I, ∑ L₂ ∈ I, ind L₁ f * ind L₂ f := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [sq, Finset.sum_mul_sum]
        _ = ∑ L₁ ∈ I, ∑ f : Ω, ∑ L₂ ∈ I, ind L₁ f * ind L₂ f := Finset.sum_comm
        _ = ∑ L₁ ∈ I, ∑ L₂ ∈ I, ∑ f : Ω, ind L₁ f * ind L₂ f :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexpand]
    have hinner : ∀ L₁ ∈ I,
        ∑ L₂ ∈ I, ∑ f : Ω, ind L₁ f * ind L₂ f ≤
          (Fintype.card Ω : ℝ) / (D : ℝ) ^ 2 +
          (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) := by
      intro L₁ hL₁
      rw [← Finset.add_sum_erase _ _ hL₁]
      have hdiag : ∑ f : Ω, ind L₁ f * ind L₁ f = (Fintype.card Ω : ℝ) / (D : ℝ) ^ 2 := by
        have hsq : ∀ f : Ω, ind L₁ f * ind L₁ f = ind L₁ f := by
          intro f; dsimp only [ind]; split_ifs <;> ring
        simp_rw [hsq]
        exact hsum_ind L₁ hL₁
      have hoff : ∑ L₂ ∈ I.erase L₁, ∑ f : Ω, ind L₁ f * ind L₂ f =
          ((I.erase L₁).card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) := by
        rw [Finset.sum_congr rfl fun L₂ hL₂ =>
          hsum_pair L₁ hL₁ L₂ (Finset.mem_of_mem_erase hL₂) (Finset.ne_of_mem_erase hL₂).symm]
        simp
      rw [hdiag, hoff]
      have hle_card : ((I.erase L₁).card : ℝ) ≤ (I.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset L₁ I)
      have hnn : 0 ≤ (Fintype.card Ω : ℝ) / (D : ℝ) ^ 4 := by positivity
      nlinarith
    calc ∑ L₁ ∈ I, ∑ L₂ ∈ I, ∑ f : Ω, ind L₁ f * ind L₂ f
        ≤ ∑ _L₁ ∈ I, ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2 +
            (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4)) :=
          Finset.sum_le_sum hinner
      _ = (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2) +
          (I.card : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) := by
          simp; ring
  let μ : ℝ := (I.card : ℝ) / (D : ℝ) ^ 2
  have hμ64 : 64 ≤ μ := by
    have hMR : 64 * (D : ℝ) ^ 2 ≤ (I.card : ℝ) := by exact_mod_cast hM
    dsimp only [μ]
    rw [le_div_iff₀ hD2pos]
    exact hMR
  have hvar : ∑ f : Ω, (X f - μ) ^ 2 ≤ (Fintype.card Ω : ℝ) * μ := by
    have hexp : ∑ f : Ω, (X f - μ) ^ 2 =
        (∑ f : Ω, (X f) ^ 2) - 2 * μ * (∑ f : Ω, X f) + (Fintype.card Ω : ℝ) * μ ^ 2 := by
      have h1 : ∀ f : Ω, (X f - μ) ^ 2 = (X f) ^ 2 - 2 * μ * X f + μ ^ 2 := fun f => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [hexp, hEX]
    dsimp only [μ] at hEX2 ⊢
    have hcancel :
        (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2) +
          (I.card : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) -
        2 * ((I.card : ℝ) / (D : ℝ) ^ 2) * ((I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2)) +
        (Fintype.card Ω : ℝ) * ((I.card : ℝ) / (D : ℝ) ^ 2) ^ 2 =
        (Fintype.card Ω : ℝ) * ((I.card : ℝ) / (D : ℝ) ^ 2) := by
      field_simp [hDpos.ne']
      ring
    linarith
  let Bad := Finset.univ.filter (fun f : Ω => (I.filter (fun L => pair L ⊆ B f)).card < 2)
  have hbad_sum : (Bad.card : ℝ) * (μ - 1) ^ 2 ≤ ∑ f : Ω, (X f - μ) ^ 2 := by
    calc (Bad.card : ℝ) * (μ - 1) ^ 2
        = ∑ _f ∈ Bad, (μ - 1) ^ 2 := by simp
      _ ≤ ∑ f ∈ Bad, (X f - μ) ^ 2 := by
          apply Finset.sum_le_sum
          intro f hf
          have hlt2 : (I.filter (fun L => pair L ⊆ B f)).card < 2 := (Finset.mem_filter.mp hf).2
          have hle1 : X f ≤ 1 := by
            rw [hX_eq f]
            have : (I.filter (fun L => pair L ⊆ B f)).card ≤ 1 := by omega
            exact_mod_cast this
          nlinarith
      _ ≤ ∑ f : Ω, (X f - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun f => sq_nonneg _
  have h32 : 32 * (Bad.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    have hquad : 32 * μ ≤ (μ - 1) ^ 2 := by nlinarith
    have h0 : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
    have hμpos : 0 < μ := by linarith
    have hmul : 32 * (Bad.card : ℝ) * μ ≤ (Fintype.card Ω : ℝ) * μ := by
      calc 32 * (Bad.card : ℝ) * μ
          = (Bad.card : ℝ) * (32 * μ) := by ring
        _ ≤ (Bad.card : ℝ) * (μ - 1) ^ 2 := mul_le_mul_of_nonneg_left hquad h0
        _ ≤ (Fintype.card Ω : ℝ) * μ := hbad_sum.trans hvar
    nlinarith
  exact_mod_cast h32

private lemma markov_sample_size {U : Finset ℝ²} {D n : ℕ} (hDpos : 0 < D) (hn_pos : 0 < n)
    (hUn : U.card ≤ n) :
    let Ω := ↥U → Fin D
    let B (f : Ω) : Finset ℝ² := U.filter (fun u => ∃ h : u ∈ U, f ⟨u, h⟩ = ⟨0, hDpos⟩)
    4 * (Finset.univ.filter (fun f : Ω => ¬ ((B f).card * D ≤ 4 * n))).card ≤ Fintype.card Ω := by
  intro Ω B
  have hB_sum : ∑ f : Ω, (B f).card * D = U.card * Fintype.card Ω := by
    have h1 : ∀ u ∈ U, D * (Finset.univ.filter (fun f : Ω => u ∈ B f)).card = Fintype.card Ω := by
      intro u huU
      let ι : (↥(U.erase u) → Fin D) → Ω := fun g x =>
        if hx : (x : ℝ²) = u then ⟨0, hDpos⟩
        else g ⟨x, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
      have hinj : Function.Injective ι := by
        intro g₁ g₂ h
        funext y
        have hy := Finset.mem_erase.mp y.2
        have hx := congr_fun h ⟨y.1, hy.2⟩
        simp only [ι, dif_neg hy.1] at hx
        exact hx
      have himg : Finset.univ.image ι = Finset.univ.filter (fun f : Ω => u ∈ B f) := by
        ext f
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨g, rfl⟩
          refine Finset.mem_filter.mpr ⟨huU, huU, ?_⟩
          simp only [ι, dif_pos rfl]
        · intro huB
          refine ⟨fun y => f ⟨y.1, (Finset.mem_erase.mp y.2).2⟩, ?_⟩
          funext x
          by_cases hxu : (x : ℝ²) = u
          · simp only [ι, dif_pos hxu]
            have hmem := Finset.mem_filter.mp huB
            have hx_eq : x = ⟨u, huU⟩ := Subtype.ext hxu
            rw [hx_eq]
            exact hmem.2.2.symm
          · simp only [ι, dif_neg hxu]
      have hc : (Finset.univ.filter (fun f : Ω => u ∈ B f)).card = D ^ (U.erase u).card := by
        rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
        simp [Fintype.card_fin]
      have hadd : 1 + (U.erase u).card = U.card := by
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
        rw [Finset.card_erase_of_mem huU]
        omega
      rw [hc, show D * D ^ (U.erase u).card = D ^ (1 + (U.erase u).card) by rw [pow_add, pow_one], hadd]
      simp [Ω, Fintype.card_fin]
    have hbip : (∑ u ∈ U, (Finset.univ.filter (fun f : Ω => u ∈ B f)).card) =
        ∑ f : Ω, (U.filter (fun u => u ∈ B f)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun u f => u ∈ B f)
    have hfltB : ∀ f : Ω, U.filter (fun u => u ∈ B f) = B f := fun f => by
      ext u; simp only [Finset.mem_filter, B]; tauto
    calc ∑ f : Ω, (B f).card * D
        = D * ∑ f : Ω, (B f).card := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = D * ∑ f : Ω, (U.filter (fun u => u ∈ B f)).card := by simp_rw [hfltB]
      _ = D * ∑ u ∈ U, (Finset.univ.filter (fun f : Ω => u ∈ B f)).card := by rw [hbip]
      _ = ∑ u ∈ U, D * (Finset.univ.filter (fun f : Ω => u ∈ B f)).card := Finset.mul_sum ..
      _ = ∑ _u ∈ U, Fintype.card Ω := Finset.sum_congr rfl h1
      _ = U.card * Fintype.card Ω := by simp
  let Big := Finset.univ.filter (fun f : Ω => ¬ ((B f).card * D ≤ 4 * n))
  have h1 : Big.card * (4 * n) ≤ ∑ f ∈ Big, (B f).card * D := by
    calc Big.card * (4 * n)
        = ∑ _f ∈ Big, (4 * n) := by simp
      _ ≤ ∑ f ∈ Big, (B f).card * D := by
          apply Finset.sum_le_sum
          intro f hf
          have hnot := (Finset.mem_filter.mp hf).2
          omega
  have h2 : ∑ f ∈ Big, (B f).card * D ≤ ∑ f : Ω, (B f).card * D :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h3 : Big.card * (4 * n) ≤ n * Fintype.card Ω := by
    calc Big.card * (4 * n)
        ≤ U.card * Fintype.card Ω := (h1.trans h2).trans_eq hB_sum
      _ ≤ n * Fintype.card Ω := Nat.mul_le_mul_right _ hUn
  have h4 : n * (4 * Big.card) ≤ n * Fintype.card Ω := by linarith
  exact Nat.le_of_mul_le_mul_left h4 hn_pos

private lemma exists_good_sample {Ω : Type*} [Fintype Ω] (hΩpos : 0 < Fintype.card Ω)
    {A' : Finset (AffineSubspace ℝ ℝ²)} (hA'pos : 0 < A'.card)
    (Fgen : Ω → Finset (AffineSubspace ℝ ℝ²)) (hFsub : ∀ f, Fgen f ⊆ A')
    (Pgood : Ω → Prop)
    (hBig_le : 4 * (Finset.univ.filter (fun f : Ω => ¬ Pgood f)).card ≤ Fintype.card Ω)
    (hline_good : ∀ L ∈ A', 7 * Fintype.card Ω ≤ 8 * (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card) :
    ∃ f : Ω, Pgood f ∧ A'.card ≤ 2 * (Fgen f).card := by
  let Good := Finset.univ.filter Pgood
  let Big := Finset.univ.filter (fun f : Ω => ¬ Pgood f)
  have hF_sum : 7 * A'.card * Fintype.card Ω ≤ 8 * ∑ f : Ω, (Fgen f).card := by
    have hbip : (∑ L ∈ A', (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card) =
        ∑ f : Ω, (A'.filter (fun L => L ∈ Fgen f)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => L ∈ Fgen f)
    have hfltF : ∀ f : Ω, A'.filter (fun L => L ∈ Fgen f) = Fgen f := fun f => by
      ext L; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hFsub f h, h⟩⟩
    calc 7 * A'.card * Fintype.card Ω
        = ∑ _L ∈ A', 7 * Fintype.card Ω := by simp; ring
      _ ≤ ∑ L ∈ A', 8 * (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card :=
          Finset.sum_le_sum hline_good
      _ = 8 * ∑ L ∈ A', (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card := by rw [Finset.mul_sum]
      _ = 8 * ∑ f : Ω, (A'.filter (fun L => L ∈ Fgen f)).card := by rw [hbip]
      _ = 8 * ∑ f : Ω, (Fgen f).card := by simp_rw [hfltF]
  have hsum_split : ∑ f : Ω, (Fgen f).card =
      (∑ f ∈ Good, (Fgen f).card) + (∑ f ∈ Big, (Fgen f).card) := by
    simpa [Good, Big] using
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Ω))
        (p := Pgood) (f := fun f : Ω => (Fgen f).card)).symm
  have hBig_F : ∑ f ∈ Big, (Fgen f).card ≤ Big.card * A'.card := by
    calc ∑ f ∈ Big, (Fgen f).card
        ≤ ∑ _f ∈ Big, A'.card := Finset.sum_le_sum fun f _ => Finset.card_le_card (hFsub f)
      _ = Big.card * A'.card := by simp
  have hGood_sum : 5 * A'.card * Fintype.card Ω ≤ 8 * ∑ f ∈ Good, (Fgen f).card := by
    have h1 : 8 * ∑ f ∈ Big, (Fgen f).card ≤ 2 * A'.card * Fintype.card Ω := by
      calc 8 * ∑ f ∈ Big, (Fgen f).card
          ≤ 8 * (Big.card * A'.card) := Nat.mul_le_mul_left 8 hBig_F
        _ = 2 * A'.card * (4 * Big.card) := by ring
        _ ≤ 2 * A'.card * Fintype.card Ω := Nat.mul_le_mul_left _ hBig_le
    nlinarith
  by_contra h
  push Not at h
  have hle : 8 * ∑ f ∈ Good, (Fgen f).card ≤ 4 * Good.card * A'.card := by
    calc 8 * ∑ f ∈ Good, (Fgen f).card
        = 4 * ∑ f ∈ Good, (2 * (Fgen f).card) := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * ∑ _f ∈ Good, A'.card :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun f hf => Nat.le_of_lt (h f (Finset.mem_filter.mp hf).2))
      _ = 4 * Good.card * A'.card := by simp; ring
  have hGood_le : Good.card ≤ Fintype.card Ω := by
    simpa using Finset.card_le_card (Finset.subset_univ Good)
  have h54 : 5 * A'.card * Fintype.card Ω ≤ 4 * A'.card * Fintype.card Ω := by
    calc 5 * A'.card * Fintype.card Ω
        ≤ 4 * Good.card * A'.card := hGood_sum.trans hle
      _ = 4 * A'.card * Good.card := by ring
      _ ≤ 4 * A'.card * Fintype.card Ω := Nat.mul_le_mul_left _ hGood_le
  have hprod_pos : 0 < A'.card * Fintype.card Ω := Nat.mul_pos hA'pos hΩpos
  nlinarith

private lemma card_lines_le_sq {W : Finset ℝ²} {F : Finset (AffineSubspace ℝ ℝ²)}
    (hpair_ex : ∀ L ∈ F, ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ line[ℝ, a, b] = L) :
    F.card ≤ W.card ^ 2 := by
  let φ : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : L ∈ F then ((hpair_ex L h).choose, (hpair_ex L h).choose_spec.2.choose) else (0, 0)
  have hmaps : ∀ L ∈ F, φ L ∈ W ×ˢ W := by
    intro L hL
    simp only [φ, dif_pos hL]
    exact Finset.mem_product.mpr ⟨(hpair_ex L hL).choose_spec.1,
      (hpair_ex L hL).choose_spec.2.choose_spec.1⟩
  have hinj : Set.InjOn φ (F : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h₁ : L₁ ∈ F := hL₁
    have h₂ : L₂ ∈ F := hL₂
    simp only [φ, dif_pos h₁, dif_pos h₂] at heq
    have hline1 := (hpair_ex L₁ h₁).choose_spec.2.choose_spec.2.2
    have hline2 := (hpair_ex L₂ h₂).choose_spec.2.choose_spec.2.2
    have hspan : line[ℝ, (hpair_ex L₁ h₁).choose, (hpair_ex L₁ h₁).choose_spec.2.choose] =
        line[ℝ, (hpair_ex L₂ h₂).choose, (hpair_ex L₂ h₂).choose_spec.2.choose] :=
      congrArg (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) heq
    exact hline1.symm.trans (hspan.trans hline2)
  calc F.card ≤ (W ×ˢ W).card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ = W.card ^ 2 := by rw [Finset.card_product, sq]

theorem h1 :
    ∀ δ : ℝ, 0 < δ → ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧ ∃ C N : ℕ,
      ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (U.card : ℝ)^2 ≤ A.card →
        (∀ L ∈ A, (∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ L = line[ℝ, a, b]) ∧
          3 ≤ (U.filter (fun p => p ∈ L)).card) →
        ∃ W B : Finset ℝ², W ⊆ U ∧ B ⊆ W ∧
          ρ * (U.card : ℝ) ≤ W.card ∧ (B.card : ℝ)^2 ≤ (C : ℝ) * W.card ∧
          ∃ A' : Finset (AffineSubspace ℝ ℝ²), A' ⊆ A ∧ η * (W.card : ℝ)^2 ≤ A'.card ∧
            (∀ L ∈ A', 3 ≤ (W.filter (fun p => p ∈ L)).card) ∧
            ∀ p ∈ W, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
              a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
              p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
  intro δ hδ
  let ρ : ℝ := δ / 4
  let η : ℝ := δ / 4
  let K : ℕ := Nat.ceil (128 / δ) + 1
  let C0 : ℕ := 256 * K ^ 2
  let M_inv : ℕ := Nat.ceil (4 / δ) + 1
  let C : ℕ := C0 * M_inv
  let N : ℕ := (2 * K) ^ 2
  refine ⟨ρ, η, by dsimp [ρ]; positivity, by dsimp [η]; positivity, C, N, ?_⟩
  intro U hUN _ A hAcard hA
  let n : ℕ := U.card
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_sq : 128 ≤ δ * (K : ℝ) ^ 2 := by
    have h1 : 128 / δ ≤ (K : ℝ) := by
      have := Nat.le_ceil (128 / δ)
      dsimp only [K]; push_cast; linarith
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hK_le_sq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have h2 : 128 ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    nlinarith
  have hn_pos : 0 < n := by
    have : 0 < (2 * K) ^ 2 := by positivity
    omega
  -- Choose 3 distinct points P L ⊆ U ∩ L on each L ∈ A
  let P (L : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
    if h : L ∈ A then (Finset.exists_subset_card_eq (hA L h).2).choose else ∅
  have hPsub : ∀ L ∈ A, P L ⊆ U.filter (fun p => p ∈ L) := fun L hL => by
    simp only [P, dif_pos hL]
    exact (Finset.exists_subset_card_eq (hA L hL).2).choose_spec.1
  have hPcard : ∀ L ∈ A, (P L).card = 3 := fun L hL => by
    simp only [P, dif_pos hL]
    exact (Finset.exists_subset_card_eq (hA L hL).2).choose_spec.2
  have hPU : ∀ L ∈ A, P L ⊆ U := fun L hL => (hPsub L hL).trans (Finset.filter_subset _ U)
  have hline_eq : ∀ L ∈ A, ∀ {p q : ℝ²}, p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hne
    obtain ⟨a, _, b, _, _, hLeq⟩ := (hA L hL).1
    have hp' : p ∈ line[ℝ, a, b] := hLeq ▸ hp
    have hq' : q ∈ line[ℝ, a, b] := hLeq ▸ hq
    exact (line_eq_of_mem_pair hp' hq' hne).trans hLeq.symm
  -- Step 1: Pass to minimum-degree core (S', A')
  obtain ⟨S', hS'U, A', hA'A, hA'card, hA'sub, hA'deg⟩ := min_degree_core P hPU hδ hAcard
  have hA'pos : 0 < A'.card := by
    have hposR : (0 : ℝ) < (A'.card : ℝ) := by
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have : 0 < (δ / 2) * (n : ℝ) ^ 2 := by positivity
      linarith
    exact_mod_cast hposR
  -- Step 2: Sampling parameter D = sqrt(n) / K
  let D : ℕ := Nat.sqrt n / K
  have hsqrt_ge : 2 * K ≤ Nat.sqrt n := (Nat.le_sqrt).mpr (by
    dsimp only [n, N] at hUN ⊢
    nlinarith)
  have hD_ge2 : 2 ≤ D := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hDpos : 0 < D := by omega
  have hKD_le : K * D ≤ Nat.sqrt n := Nat.mul_div_le (Nat.sqrt n) K
  have hD2_le : 64 * D ^ 2 ≤ (δ / 2) * (n : ℝ) := by
    have h1 : (K * D) ^ 2 ≤ n := by rw [sq]; exact (Nat.le_sqrt).mp hKD_le
    have h1R : (K : ℝ) ^ 2 * (D : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : ((K * D) ^ 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [show ((K * D) ^ 2 : ℝ) = (K : ℝ) ^ 2 * (D : ℝ) ^ 2 by ring]
    nlinarith
  have hn_le_KD : n ≤ 16 * K ^ 2 * D ^ 2 := by
    have h1 : Nat.sqrt n < K * (D + 1) := by
      have hlt := Nat.lt_mul_div_succ (Nat.sqrt n) (by omega : 0 < K)
      simpa [D, mul_comm] using hlt
    have h2 : Nat.sqrt n ≤ 2 * K * D := by nlinarith
    have h3 : n < (Nat.sqrt n + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt n
      nlinarith
    have h4 : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
    have h5 : (Nat.sqrt n + 1) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h4 2
    nlinarith
  -- Step 3: Product space Ω = (↥U → Fin D)
  let Ω := ↥U → Fin D
  let B (f : Ω) : Finset ℝ² := U.filter (fun u => ∃ h : u ∈ U, f ⟨u, h⟩ = ⟨0, hDpos⟩)
  let Wgen (f : Ω) : Finset ℝ² :=
    U.filter (fun p => p ∈ B f ∨ ∃ a ∈ B f, ∃ b ∈ B f, ∃ c ∈ B f, ∃ d ∈ B f,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
  let Fgen (f : Ω) : Finset (AffineSubspace ℝ ℝ²) :=
    A'.filter (fun L => P L ⊆ Wgen f)
  have hΩpos : 0 < Fintype.card Ω := by
    simp only [Ω, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_pos hDpos
  -- Step 4: Every p ∈ S' fails to lie in Wgen f for at most |Ω| / 32 colorings f
  have hpt_bad : ∀ p ∈ S',
      32 * (Finset.univ.filter (fun f : Ω => p ∉ Wgen f)).card ≤ Fintype.card Ω := by
    intro p hpS'
    let I := A'.filter (fun L => p ∈ P L)
    have hIcard : 64 * D ^ 2 ≤ I.card := by
      have hd : (δ / 2) * (n : ℝ) ≤ (I.card : ℝ) := hA'deg p hpS'
      have h64 : (64 * D ^ 2 : ℝ) ≤ (I.card : ℝ) := by linarith
      exact_mod_cast h64
    let pair (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (P L).erase p
    have hpair_sub : ∀ L ∈ I, pair L ⊆ U := fun L hL =>
      (Finset.erase_subset p (P L)).trans (hPU L (hA'A (Finset.mem_filter.mp hL).1))
    have hpair_card : ∀ L ∈ I, (pair L).card = 2 := by
      intro L hL
      obtain ⟨hLA', hpPL⟩ := Finset.mem_filter.mp hL
      rw [Finset.card_erase_of_mem hpPL, hPcard L (hA'A hLA')]
    have hpair_disj : (I : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pair := by
      intro L₁ hL₁ L₂ hL₂ hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
      obtain ⟨hqp, hq1P⟩ := Finset.mem_erase.mp hq1
      have hq2P := (Finset.mem_erase.mp hq2).2
      have hL1A : L₁ ∈ A := hA'A (Finset.mem_filter.mp hL₁).1
      have hL2A : L₂ ∈ A := hA'A (Finset.mem_filter.mp hL₂).1
      have hpL1 : p ∈ L₁ := (Finset.mem_filter.mp (hPsub L₁ hL1A (Finset.mem_filter.mp hL₁).2)).2
      have hpL2 : p ∈ L₂ := (Finset.mem_filter.mp (hPsub L₂ hL2A (Finset.mem_filter.mp hL₂).2)).2
      have hqL1 : q ∈ L₁ := (Finset.mem_filter.mp (hPsub L₁ hL1A hq1P)).2
      have hqL2 : q ∈ L₂ := (Finset.mem_filter.mp (hPsub L₂ hL2A hq2P)).2
      have h1 := hline_eq L₁ hL1A hpL1 hqL1 hqp.symm
      have h2 := hline_eq L₂ hL2A hpL2 hqL2 hqp.symm
      exact hne (h1.symm.trans h2)
    have hcheb := chebyshev_pairs hDpos pair hpair_sub hpair_card hpair_disj hIcard
    have hbad_sub : Finset.univ.filter (fun f : Ω => p ∉ Wgen f) ⊆
        Finset.univ.filter (fun f : Ω => (I.filter (fun L => pair L ⊆ B f)).card < 2) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      by_contra hge
      push Not at hge
      apply hf
      obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter (fun L => pair L ⊆ B f)).card)
      obtain ⟨hL₁I, hP1B⟩ := Finset.mem_filter.mp hL₁
      obtain ⟨hL₂I, hP2B⟩ := Finset.mem_filter.mp hL₂
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hpair_card L₁ hL₁I]; omega)
      obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by rw [hpair_card L₂ hL₂I]; omega)
      have hL1A : L₁ ∈ A := hA'A (Finset.mem_filter.mp hL₁I).1
      have hL2A : L₂ ∈ A := hA'A (Finset.mem_filter.mp hL₂I).1
      have haL1 : a ∈ L₁ := (Finset.mem_filter.mp (hPsub L₁ hL1A (Finset.mem_erase.mp ha).2)).2
      have hbL1 : b ∈ L₁ := (Finset.mem_filter.mp (hPsub L₁ hL1A (Finset.mem_erase.mp hb).2)).2
      have hcL2 : c ∈ L₂ := (Finset.mem_filter.mp (hPsub L₂ hL2A (Finset.mem_erase.mp hc).2)).2
      have hdL2 : d ∈ L₂ := (Finset.mem_filter.mp (hPsub L₂ hL2A (Finset.mem_erase.mp hd).2)).2
      have hline1 : line[ℝ, a, b] = L₁ := hline_eq L₁ hL1A haL1 hbL1 hab
      have hline2 : line[ℝ, c, d] = L₂ := hline_eq L₂ hL2A hcL2 hdL2 hcd
      have hpL1 : p ∈ L₁ := (Finset.mem_filter.mp (hPsub L₁ hL1A (Finset.mem_filter.mp hL₁I).2)).2
      have hpL2 : p ∈ L₂ := (Finset.mem_filter.mp (hPsub L₂ hL2A (Finset.mem_filter.mp hL₂I).2)).2
      refine Finset.mem_filter.mpr ⟨hS'U hpS', Or.inr ⟨a, hP1B ha, b, hP1B hb, c, hP2B hc, d, hP2B hd,
        hab, hcd, ?_, ?_, ?_⟩⟩
      · rw [hline1, hline2]; exact hne
      · rw [hline1]; exact hpL1
      · rw [hline2]; exact hpL2
    exact (Nat.mul_le_mul_left 32 (Finset.card_le_card hbad_sub)).trans hcheb
  -- Step 5: Each line L ∈ A' survives in Fgen f for at least 7/8 of colorings f
  have hline_good : ∀ L ∈ A',
      7 * Fintype.card Ω ≤ 8 * (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card := by
    intro L hLA'
    have hPsubS' : P L ⊆ S' := hA'sub L hLA'
    have hbad_sub : Finset.univ.filter (fun f : Ω => L ∉ Fgen f) ⊆
        (P L).biUnion (fun p => Finset.univ.filter (fun f : Ω => p ∉ Wgen f)) := by
      intro f hf
      have hnotF : L ∉ Fgen f := (Finset.mem_filter.mp hf).2
      have hnotSub : ¬ P L ⊆ Wgen f := fun h => hnotF (Finset.mem_filter.mpr ⟨hLA', h⟩)
      obtain ⟨p, hpP, hpNotW⟩ := Finset.not_subset.mp hnotSub
      exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpNotW⟩⟩
    have hbad_le : 8 * (Finset.univ.filter (fun f : Ω => L ∉ Fgen f)).card ≤ Fintype.card Ω := by
      have h1 : 32 * (Finset.univ.filter (fun f : Ω => L ∉ Fgen f)).card ≤
          ∑ p ∈ P L, 32 * (Finset.univ.filter (fun f : Ω => p ∉ Wgen f)).card := by
        calc 32 * (Finset.univ.filter (fun f : Ω => L ∉ Fgen f)).card
            ≤ 32 * ∑ p ∈ P L, (Finset.univ.filter (fun f : Ω => p ∉ Wgen f)).card :=
              Nat.mul_le_mul_left 32 ((Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le)
          _ = ∑ p ∈ P L, 32 * (Finset.univ.filter (fun f : Ω => p ∉ Wgen f)).card := Finset.mul_sum ..
      have h2 : ∑ p ∈ P L, 32 * (Finset.univ.filter (fun f : Ω => p ∉ Wgen f)).card ≤
          3 * Fintype.card Ω := by
        calc ∑ p ∈ P L, 32 * (Finset.univ.filter (fun f : Ω => p ∉ Wgen f)).card
            ≤ ∑ _p ∈ P L, Fintype.card Ω := Finset.sum_le_sum fun p hp => hpt_bad p (hPsubS' hp)
          _ = (P L).card * Fintype.card Ω := by simp
          _ = 3 * Fintype.card Ω := by rw [hPcard L (hA'A hLA')]
      omega
    have hsplit : (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card +
        (Finset.univ.filter (fun f : Ω => L ∉ Fgen f)).card = Fintype.card Ω := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) (fun f => L ∈ Fgen f)
    omega
  -- Step 6 & 7: Combine Markov bound on |B f| and line survival expectation
  have hBig_le : 4 * (Finset.univ.filter (fun f : Ω => ¬ ((B f).card * D ≤ 4 * n))).card ≤ Fintype.card Ω :=
    markov_sample_size hDpos hn_pos (le_refl n)
  obtain ⟨f, hfB, hfF⟩ := exists_good_sample hΩpos hA'pos Fgen
    (fun f => Finset.filter_subset _ A') (fun f => (B f).card * D ≤ 4 * n)
    (by convert hBig_le) hline_good
  let W := Wgen f
  let F := Fgen f
  have hWsub : W ⊆ U := Finset.filter_subset _ U
  have hBsubU : B f ⊆ U := Finset.filter_subset _ U
  have hBsubW : B f ⊆ W := fun p hp => Finset.mem_filter.mpr ⟨hBsubU hp, Or.inl hp⟩
  have hF_lb_n : (δ / 4) * (n : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    have hfFR : (A'.card : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast hfF
    linarith
  have hF_le_W2 : F.card ≤ W.card ^ 2 := by
    apply card_lines_le_sq
    intro L hLF
    obtain ⟨hLA', hPLW⟩ := Finset.mem_filter.mp hLF
    have hLA : L ∈ A := hA'A hLA'
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hPcard L hLA]; omega)
    have haL : a ∈ L := (Finset.mem_filter.mp (hPsub L hLA ha)).2
    have hbL : b ∈ L := (Finset.mem_filter.mp (hPsub L hLA hb)).2
    exact ⟨a, hPLW ha, b, hPLW hb, hab, hline_eq L hLA haL hbL hab⟩
  have hW_lb : ρ * (n : ℝ) ≤ (W.card : ℝ) := by
    have hWle : (W.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_card hWsub
    have hW2 : (δ / 4) * (n : ℝ) ^ 2 ≤ (W.card : ℝ) ^ 2 := by
      have hFW : (F.card : ℝ) ≤ (W.card : ℝ) ^ 2 := by exact_mod_cast hF_le_W2
      linarith
    have hWn : (δ / 4) * (n : ℝ) ^ 2 ≤ (W.card : ℝ) * (n : ℝ) := by nlinarith
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    dsimp only [ρ]
    nlinarith
  have hB2_n : (B f).card ^ 2 ≤ C0 * n := by
    have h1 : ((B f).card * D) ^ 2 ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left hfB 2
    have h2 : (B f).card ^ 2 * D ^ 2 ≤ (C0 * n) * D ^ 2 := by
      calc (B f).card ^ 2 * D ^ 2
          = ((B f).card * D) ^ 2 := by ring
        _ ≤ 16 * n * n := by linarith
        _ ≤ 16 * (16 * K ^ 2 * D ^ 2) * n := by
            have := Nat.mul_le_mul_left 16 hn_le_KD
            exact Nat.mul_le_mul_right n this
        _ = (C0 * n) * D ^ 2 := by dsimp only [C0]; ring
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  refine ⟨W, B f, hWsub, hBsubW, hW_lb, ?_, F, (Finset.filter_subset _ A').trans hA'A, ?_, ?_, ?_⟩
  · have hB2R : ((B f).card : ℝ) ^ 2 ≤ (C0 : ℝ) * (n : ℝ) := by exact_mod_cast hB2_n
    have hM_ge : 4 / δ ≤ (M_inv : ℝ) := by
      have := Nat.le_ceil (4 / δ)
      dsimp only [M_inv]; push_cast; linarith
    have hnn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
    have h1 : (n : ℝ) ≤ (4 / δ) * (W.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hW_lb (show 0 ≤ 4 / δ by positivity)
      have hsimp : (4 / δ) * (ρ * (n : ℝ)) = (n : ℝ) := by dsimp only [ρ]; field_simp [hδ.ne']
      linarith
    have hn_le_MW : (n : ℝ) ≤ (M_inv : ℝ) * (W.card : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right hM_ge hnn)
    have hC0nn : (0 : ℝ) ≤ (C0 : ℝ) := Nat.cast_nonneg _
    have hCeq : (C : ℝ) = (C0 : ℝ) * (M_inv : ℝ) := by dsimp only [C]; push_cast; ring
    rw [hCeq, mul_assoc]
    exact hB2R.trans (mul_le_mul_of_nonneg_left hn_le_MW hC0nn)
  · have hWle : (W.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_card hWsub
    have hW2_le : (W.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hWle 2
    exact (mul_le_mul_of_nonneg_left hW2_le (by dsimp only [η]; positivity)).trans hF_lb_n
  · intro L hLF
    obtain ⟨hLA', hPLW⟩ := Finset.mem_filter.mp hLF
    have hLA : L ∈ A := hA'A hLA'
    have hsub : P L ⊆ W.filter (fun p => p ∈ L) := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨hPLW hp, (Finset.mem_filter.mp (hPsub L hLA hp)).2⟩
    calc 3 = (P L).card := (hPcard L hLA).symm
      _ ≤ (W.filter (fun p => p ∈ L)).card := Finset.card_le_card hsub
  · intro p hpW
    exact (Finset.mem_filter.mp hpW).2

end Scratch41725H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3.H1 := Scratch41725H1.h1
