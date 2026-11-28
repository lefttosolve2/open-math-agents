import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
# Proofs of `H1` and `H2` for `Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2`
Four-coloring marked rainbow extraction (`U0, U1, U2 ⊆ V \ B`, `U3 ⊆ T \ B`, `≤ 256×`)
and iterative minimum-degree core peeling.
Credit: @DPS0340
-/

namespace ScratchR1H1R1H1R2H2R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma four_card {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem h1 :
    ∀ T V B : Finset ℝ², B ⊆ V → V ⊆ T →
      ∀ G : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          (∀ p ∈ T, p ∈ L → p ∉ B) ∧ 3 ≤ (V.filter (fun p => p ∈ L)).card) →
        ∃ U0 U1 U2 U3 : Finset ℝ²,
          U0 ⊆ V \ B ∧ U1 ⊆ V \ B ∧ U2 ⊆ V \ B ∧ U3 ⊆ T \ B ∧
          Disjoint U0 U1 ∧ Disjoint U0 U2 ∧ Disjoint U0 U3 ∧
          Disjoint U1 U2 ∧ Disjoint U1 U3 ∧ Disjoint U2 U3 ∧
          ∃ G1 ⊆ G, G.card ≤ 256 * G1.card ∧
            ∀ L ∈ G1,
              (U0.filter (fun p => p ∈ L)).card = 1 ∧
              (U1.filter (fun p => p ∈ L)).card = 1 ∧
              (U2.filter (fun p => p ∈ L)).card = 1 ∧
              (U3.filter (fun p => p ∈ L)).card = 1 := by
  intro T V B _ hVT G hG
  let TB := T \ B
  let VB := V \ B
  let Col := TB → Fin 4
  have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  let cls (c : Col) (k : Fin 4) : Finset ℝ² :=
    (TB.attach.filter (fun x => c x = k)).image Subtype.val
  have hcls_mem : ∀ c k x, x ∈ cls c k ↔ ∃ hx : x ∈ TB, c ⟨x, hx⟩ = k := by
    intro c k x
    simp only [cls, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨y, hy⟩, hcy, hyx⟩ => hyx ▸ ⟨hy, hcy⟩, fun ⟨hx, hcx⟩ => ⟨⟨x, hx⟩, hcx, rfl⟩⟩
  have hL_quad : ∀ L ∈ G, ∃ f : Fin 4 ↪ TB,
      (∀ i : Fin 4, ((f i : TB) : ℝ²) ∈ L) ∧
      ((f 0 : TB) : ℝ²) ∈ VB ∧ ((f 1 : TB) : ℝ²) ∈ VB ∧ ((f 2 : TB) : ℝ²) ∈ VB := by
    intro L hL
    obtain ⟨hL4, hnoB, hV3⟩ := hG L hL
    have hT4 : (T.filter (fun p => p ∈ L)).card = 4 := four_card hL4
    have hVsub : V.filter (fun p => p ∈ L) ⊆ T.filter (fun p => p ∈ L) := by
      intro p hp
      obtain ⟨hpV, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hVT hpV, hpL⟩
    obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq hV3
    have hdiff_card : ((T.filter (fun p => p ∈ L)) \ S3).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hS3sub.trans hVsub), hT4, hS3card]
    obtain ⟨p3, hp3eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hp3mem : p3 ∈ (T.filter (fun p => p ∈ L)) \ S3 := by rw [hp3eq]; exact Finset.mem_singleton_self _
    obtain ⟨hp3TL, hp3notS3⟩ := Finset.mem_sdiff.mp hp3mem
    obtain ⟨hp3T, hp3L⟩ := Finset.mem_filter.mp hp3TL
    let e3 := S3.equivFinOfCardEq hS3card
    have he3_mem : ∀ j : Fin 3, (e3.symm j : ℝ²) ∈ VB ∧ (e3.symm j : ℝ²) ∈ L := by
      intro j
      have hmem := hS3sub (e3.symm j).2
      obtain ⟨hV, hL'⟩ := Finset.mem_filter.mp hmem
      exact ⟨Finset.mem_sdiff.mpr ⟨hV, hnoB _ (hVT hV) hL'⟩, hL'⟩
    have hp3TB : p3 ∈ TB := Finset.mem_sdiff.mpr ⟨hp3T, hnoB p3 hp3T hp3L⟩
    have hVB_TB : VB ⊆ TB := Finset.sdiff_subset_sdiff hVT (Finset.Subset.refl _)
    let q0 : TB := ⟨(e3.symm 0 : ℝ²), hVB_TB (he3_mem 0).1⟩
    let q1 : TB := ⟨(e3.symm 1 : ℝ²), hVB_TB (he3_mem 1).1⟩
    let q2 : TB := ⟨(e3.symm 2 : ℝ²), hVB_TB (he3_mem 2).1⟩
    let q3 : TB := ⟨p3, hp3TB⟩
    have hne_03 : (q0 : ℝ²) ≠ (q3 : ℝ²) := fun h => by
      change (e3.symm 0 : ℝ²) = p3 at h; exact hp3notS3 (h ▸ (e3.symm 0).2)
    have hne_13 : (q1 : ℝ²) ≠ (q3 : ℝ²) := fun h => by
      change (e3.symm 1 : ℝ²) = p3 at h; exact hp3notS3 (h ▸ (e3.symm 1).2)
    have hne_23 : (q2 : ℝ²) ≠ (q3 : ℝ²) := fun h => by
      change (e3.symm 2 : ℝ²) = p3 at h; exact hp3notS3 (h ▸ (e3.symm 2).2)
    have hne_01 : (q0 : ℝ²) ≠ (q1 : ℝ²) := fun h => by
      have : (0 : Fin 3) = 1 := e3.symm.injective (Subtype.ext h)
      exact absurd this (by decide)
    have hne_02 : (q0 : ℝ²) ≠ (q2 : ℝ²) := fun h => by
      have : (0 : Fin 3) = 2 := e3.symm.injective (Subtype.ext h)
      exact absurd this (by decide)
    have hne_12 : (q1 : ℝ²) ≠ (q2 : ℝ²) := fun h => by
      have : (1 : Fin 3) = 2 := e3.symm.injective (Subtype.ext h)
      exact absurd this (by decide)
    refine ⟨⟨![q0, q1, q2, q3], ?_⟩, ?_, (he3_mem 0).1, (he3_mem 1).1, (he3_mem 2).1⟩
    · intro i j hij
      have hval := congrArg (fun x : TB => (x : ℝ²)) hij
      fin_cases i <;> fin_cases j <;> dsimp only at hval ⊢
      all_goals first
        | rfl
        | exact absurd hval hne_01 | exact absurd hval.symm hne_01
        | exact absurd hval hne_02 | exact absurd hval.symm hne_02
        | exact absurd hval hne_03 | exact absurd hval.symm hne_03
        | exact absurd hval hne_12 | exact absurd hval.symm hne_12
        | exact absurd hval hne_13 | exact absurd hval.symm hne_13
        | exact absurd hval hne_23 | exact absurd hval.symm hne_23
    · intro i
      fin_cases i
      · exact (he3_mem 0).2
      · exact (he3_mem 1).2
      · exact (he3_mem 2).2
      · exact hp3L
  let wit : ∀ L ∈ G, Fin 4 ↪ TB := fun L hL => Classical.choose (hL_quad L hL)
  have hwit_spec : ∀ L (hL : L ∈ G),
      (∀ i : Fin 4, ((wit L hL i : TB) : ℝ²) ∈ L) ∧
      ((wit L hL 0 : TB) : ℝ²) ∈ VB ∧ ((wit L hL 1 : TB) : ℝ²) ∈ VB ∧ ((wit L hL 2 : TB) : ℝ²) ∈ VB :=
    fun L hL => Classical.choose_spec (hL_quad L hL)
  let goodLine (c : Col) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ hL : L ∈ G, ∀ i : Fin 4, c (wit L hL i) = i
  have hper_L : ∀ L ∈ G,
      Fintype.card Col ≤ 256 * (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
    intro L hL
    let w := wit L hL
    let paint : Col → Col := fun c x =>
      if h : ∃ i : Fin 4, w i = x then Classical.choose h else c x
    have hpainted : ∀ c i, paint c (w i) = i := by
      intro c i
      have h : ∃ j : Fin 4, w j = w i := ⟨i, rfl⟩
      change (if h' : ∃ j : Fin 4, w j = w i then Classical.choose h' else c (w i)) = i
      rw [dif_pos h]
      exact w.injective (Classical.choose_spec h)
    let encode : Col → Col × (Fin 4 → Fin 4) := fun c => (paint c, fun i => c (w i))
    have hinj : Function.Injective encode := by
      intro c₁ c₂ heq
      have hp1 : paint c₁ = paint c₂ := congrArg Prod.fst heq
      have hp2 : (fun i => c₁ (w i)) = (fun i => c₂ (w i)) := congrArg Prod.snd heq
      funext x
      by_cases hx : ∃ i : Fin 4, w i = x
      · obtain ⟨i, rfl⟩ := hx; exact congrFun hp2 i
      · have hfx := congrFun hp1 x
        simp only [paint, dif_neg hx] at hfx
        exact hfx
    have himg : Finset.univ.image encode ⊆
        (Finset.univ.filter (fun c : Col => goodLine c L)) ×ˢ (Finset.univ : Finset (Fin 4 → Fin 4)) := by
      intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hpainted c⟩, Finset.mem_univ _⟩
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_product, Finset.card_univ] at hle
    have h44 : Fintype.card (Fin 4 → Fin 4) = 256 := by
      rw [Fintype.card_fun, Fintype.card_fin]; norm_num
    rw [h44] at hle
    linarith
  have hsum_le : Fintype.card Col * G.card ≤
      256 * ∑ c : Col, (G.filter (goodLine c)).card := by
    calc Fintype.card Col * G.card
        = ∑ _L ∈ G, Fintype.card Col := by simp [mul_comm]
      _ ≤ ∑ L ∈ G, 256 * (Finset.univ.filter (fun c : Col => goodLine c L)).card :=
          Finset.sum_le_sum fun L hL => hper_L L hL
      _ = 256 * ∑ L ∈ G, (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
          rw [Finset.mul_sum]
      _ = 256 * ∑ c : Col, (G.filter (goodLine c)).card := by
          congr 1; simp only [Finset.card_filter]; exact Finset.sum_comm
  have hex : ∃ c : Col, G.card ≤ 256 * (G.filter (goodLine c)).card := by
    by_contra hall
    push Not at hall
    have hlt : 256 * ∑ c : Col, (G.filter (goodLine c)).card < Fintype.card Col * G.card := by
      calc 256 * ∑ c : Col, (G.filter (goodLine c)).card
          = ∑ c : Col, 256 * (G.filter (goodLine c)).card := by rw [Finset.mul_sum]
        _ < ∑ _c ∈ (Finset.univ : Finset Col), G.card :=
            Finset.sum_lt_sum_of_nonempty hCol_ne (fun c _ => hall c)
        _ = Fintype.card Col * G.card := by simp
    omega
  obtain ⟨c, hc⟩ := hex
  let U0 := (cls c 0) ∩ VB
  let U1 := (cls c 1) ∩ VB
  let U2 := (cls c 2) ∩ VB
  let U3 := cls c 3
  have hcls_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (cls c i) (cls c j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨_, h1⟩ := (hcls_mem c i x).mp hxi
    obtain ⟨_, h2⟩ := (hcls_mem c j x).mp hxj
    exact hij (h1.symm.trans h2)
  have hcls_sub : ∀ k, cls c k ⊆ TB := fun k x hx => (hcls_mem c k x).mp hx |>.1
  refine ⟨U0, U1, U2, U3, Finset.inter_subset_right, Finset.inter_subset_right,
    Finset.inter_subset_right, hcls_sub 3,
    (hcls_disj 0 1 (by decide)).mono Finset.inter_subset_left Finset.inter_subset_left,
    (hcls_disj 0 2 (by decide)).mono Finset.inter_subset_left Finset.inter_subset_left,
    (hcls_disj 0 3 (by decide)).mono Finset.inter_subset_left (Finset.Subset.refl _),
    (hcls_disj 1 2 (by decide)).mono Finset.inter_subset_left Finset.inter_subset_left,
    (hcls_disj 1 3 (by decide)).mono Finset.inter_subset_left (Finset.Subset.refl _),
    (hcls_disj 2 3 (by decide)).mono Finset.inter_subset_left (Finset.Subset.refl _),
    G.filter (goodLine c), Finset.filter_subset _ _, hc, ?_⟩
  intro L hL
  obtain ⟨hLG, _, hgood⟩ := Finset.mem_filter.mp hL
  have hL4 := (hG L hLG).1
  have hcard4 : (T.filter (fun p => p ∈ L)).card = 4 := four_card hL4
  have hsp := hwit_spec L hLG
  have himg_eq : Finset.univ.image (fun i : Fin 4 => ((wit L hLG i : TB) : ℝ²)) =
      T.filter (fun p => p ∈ L) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (wit L hLG i).2).1, hsp.1 i⟩
    · have hinj : Function.Injective (fun i : Fin 4 => ((wit L hLG i : TB) : ℝ²)) :=
        Subtype.val_injective.comp (wit L hLG).injective
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard4]
  have hcls_one : ∀ k : Fin 4, ((cls c k).filter (fun p => p ∈ L)).card = 1 ∧
      ((wit L hLG k : TB) : ℝ²) ∈ (cls c k).filter (fun p => p ∈ L) := by
    intro k
    have heq : (cls c k).filter (fun p => p ∈ L) = {((wit L hLG k : TB) : ℝ²)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hpcls, hpL⟩
        obtain ⟨hpTB, hcp⟩ := (hcls_mem c k p).mp hpcls
        have hpimg : p ∈ Finset.univ.image (fun i : Fin 4 => ((wit L hLG i : TB) : ℝ²)) := by
          rw [himg_eq]; exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpTB).1, hpL⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpimg
        have hi : i = k := (hgood i).symm.trans hcp
        subst hi; rfl
      · rintro rfl
        exact ⟨(hcls_mem c k _).mpr ⟨(wit L hLG k).2, hgood k⟩, hsp.1 k⟩
    exact ⟨by rw [heq, Finset.card_singleton], by rw [heq]; exact Finset.mem_singleton_self _⟩
  have hinter_one : ∀ (k : Fin 4), ((wit L hLG k : TB) : ℝ²) ∈ VB →
      (((cls c k) ∩ VB).filter (fun p => p ∈ L)).card = 1 := by
    intro k hVBk
    have hsub : ((cls c k) ∩ VB).filter (fun p => p ∈ L) ⊆ (cls c k).filter (fun p => p ∈ L) := by
      intro p hp
      obtain ⟨hpI, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hpI).1, hpL⟩
    have hle : (((cls c k) ∩ VB).filter (fun p => p ∈ L)).card ≤ 1 := by
      rw [← (hcls_one k).1]; exact Finset.card_le_card hsub
    have hpos : 0 < (((cls c k) ∩ VB).filter (fun p => p ∈ L)).card := by
      refine Finset.card_pos.mpr ⟨((wit L hLG k : TB) : ℝ²), Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp (hcls_one k).2).1, hVBk⟩, hsp.1 k⟩⟩
    omega
  exact ⟨hinter_one 0 hsp.2.1, hinter_one 1 hsp.2.2.1, hinter_one 2 hsp.2.2.2, (hcls_one 3).1⟩

theorem h2 :
    ∀ s1 n : ℕ, 0 < s1 →
      ∀ T U0 U1 U2 U3 : Finset ℝ², T.card ≤ n →
        U0 ⊆ T → U1 ⊆ T → U2 ⊆ T → U3 ⊆ T →
        Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
        Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
        ∀ G1 : Finset (AffineSubspace ℝ ℝ²), n ^ 2 ≤ s1 * G1.card →
          (∀ L ∈ G1,
            (U0.filter (fun p => p ∈ L)).card = 1 ∧
            (U1.filter (fun p => p ∈ L)).card = 1 ∧
            (U2.filter (fun p => p ∈ L)).card = 1 ∧
            (U3.filter (fun p => p ∈ L)).card = 1) →
          ∃ W0 ⊆ U0, ∃ W1 ⊆ U1, ∃ W2 ⊆ U2, ∃ W3 ⊆ U3, ∃ G2 ⊆ G1,
            n ^ 2 ≤ 2 * s1 * G2.card ∧
            (∀ L ∈ G2,
              (W0.filter (fun p => p ∈ L)).card = 1 ∧
              (W1.filter (fun p => p ∈ L)).card = 1 ∧
              (W2.filter (fun p => p ∈ L)).card = 1 ∧
              (W3.filter (fun p => p ∈ L)).card = 1) ∧
            ∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3,
              (n : ℝ) / (8 * (s1 : ℝ)) ≤ ((G2.filter (fun L => p ∈ L)).card : ℝ) := by
  intro s1 n hs1 T U0 U1 U2 U3 hTn hU0 hU1 hU2 hU3 hd01 hd02 hd03 hd12 hd13 hd23 G1 hG1card hG1r
  let τ : ℝ := (n : ℝ) / (8 * (s1 : ℝ))
  have hτ : 0 ≤ τ := by positivity
  have hpeel : ∀ m : ℕ, ∀ X0 X1 X2 X3 : Finset ℝ²,
      X0.card + X1.card + X2.card + X3.card = m →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A,
          (X0.filter (fun p => p ∈ L)).card = 1 ∧
          (X1.filter (fun p => p ∈ L)).card = 1 ∧
          (X2.filter (fun p => p ∈ L)).card = 1 ∧
          (X3.filter (fun p => p ∈ L)).card = 1) →
        ∃ W0 ⊆ X0, ∃ W1 ⊆ X1, ∃ W2 ⊆ X2, ∃ W3 ⊆ X3, ∃ B ⊆ A,
          (A.card : ℝ) - (m : ℝ) * τ ≤ (B.card : ℝ) ∧
          (∀ L ∈ B,
            (W0.filter (fun p => p ∈ L)).card = 1 ∧
            (W1.filter (fun p => p ∈ L)).card = 1 ∧
            (W2.filter (fun p => p ∈ L)).card = 1 ∧
            (W3.filter (fun p => p ∈ L)).card = 1) ∧
          ∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, τ ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro X0 X1 X2 X3 hm A hAr
      by_cases hall : ∀ p ∈ X0 ∪ X1 ∪ X2 ∪ X3, τ ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
      · refine ⟨X0, Finset.Subset.refl _, X1, Finset.Subset.refl _, X2, Finset.Subset.refl _,
          X3, Finset.Subset.refl _, A, Finset.Subset.refl _, ?_, hAr, hall⟩
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * τ := by positivity
        linarith
      · push Not at hall
        obtain ⟨p, hpU, hpdeg⟩ := hall
        let A' := A.filter (fun L => p ∉ L)
        let X0' := X0.erase p
        let X1' := X1.erase p
        let X2' := X2.erase p
        let X3' := X3.erase p
        have hA'drop : (A.card : ℝ) - τ ≤ (A'.card : ℝ) := by
          have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun L => p ∈ L)
          have hreal : ((A.filter (fun L => p ∈ L)).card : ℝ) + (A'.card : ℝ) = (A.card : ℝ) := by
            exact_mod_cast hsplit
          linarith
        have hlt : X0'.card + X1'.card + X2'.card + X3'.card < m := by
          have h0 : X0'.card ≤ X0.card := Finset.card_erase_le
          have h1 : X1'.card ≤ X1.card := Finset.card_erase_le
          have h2 : X2'.card ≤ X2.card := Finset.card_erase_le
          have h3 : X3'.card ≤ X3.card := Finset.card_erase_le
          simp only [Finset.mem_union] at hpU
          rcases hpU with ((h | h) | h) | h
          · have : X0'.card < X0.card := Finset.card_erase_lt_of_mem h; omega
          · have : X1'.card < X1.card := Finset.card_erase_lt_of_mem h; omega
          · have : X2'.card < X2.card := Finset.card_erase_lt_of_mem h; omega
          · have : X3'.card < X3.card := Finset.card_erase_lt_of_mem h; omega
        have hAr' : ∀ L ∈ A',
            (X0'.filter (fun q => q ∈ L)).card = 1 ∧
            (X1'.filter (fun q => q ∈ L)).card = 1 ∧
            (X2'.filter (fun q => q ∈ L)).card = 1 ∧
            (X3'.filter (fun q => q ∈ L)).card = 1 := by
          intro L hL
          obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
          have hf : ∀ X : Finset ℝ², (X.erase p).filter (fun q => q ∈ L) =
              X.filter (fun q => q ∈ L) := by
            intro X; ext q; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hqX⟩, hqL⟩ => ⟨hqX, hqL⟩,
              fun ⟨hqX, hqL⟩ => ⟨⟨fun hqp => hpL (hqp ▸ hqL), hqX⟩, hqL⟩⟩
          rw [hf X0, hf X1, hf X2, hf X3]
          exact hAr L hLA
        obtain ⟨W0, hW0, W1, hW1, W2, hW2, W3, hW3, B, hBA', hBcard, hBr, hBdeg⟩ :=
          ih (X0'.card + X1'.card + X2'.card + X3'.card) hlt X0' X1' X2' X3' rfl A' hAr'
        refine ⟨W0, hW0.trans (Finset.erase_subset _ _),
          W1, hW1.trans (Finset.erase_subset _ _),
          W2, hW2.trans (Finset.erase_subset _ _),
          W3, hW3.trans (Finset.erase_subset _ _),
          B, hBA'.trans (Finset.filter_subset _ _), ?_, hBr, hBdeg⟩
        have hm' : ((X0'.card + X1'.card + X2'.card + X3'.card : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast hlt
        nlinarith
  obtain ⟨W0, hW0, W1, hW1, W2, hW2, W3, hW3, G2, hG2G1, hG2card, hG2r, hG2deg⟩ :=
    hpeel (U0.card + U1.card + U2.card + U3.card) U0 U1 U2 U3 rfl G1 hG1r
  have hsum_le : U0.card + U1.card + U2.card + U3.card ≤ 4 * n := by
    have h0 := le_trans (Finset.card_le_card hU0) hTn
    have h1 := le_trans (Finset.card_le_card hU1) hTn
    have h2 := le_trans (Finset.card_le_card hU2) hTn
    have h3 := le_trans (Finset.card_le_card hU3) hTn
    omega
  have hG2nat : n ^ 2 ≤ 2 * s1 * G2.card := by
    have hs1R : (0 : ℝ) < (s1 : ℝ) := Nat.cast_pos.mpr hs1
    have hG1R : (n : ℝ) ^ 2 ≤ (s1 : ℝ) * (G1.card : ℝ) := by exact_mod_cast hG1card
    have hUR : ((U0.card + U1.card + U2.card + U3.card : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      exact_mod_cast hsum_le
    have hsub : ((U0.card + U1.card + U2.card + U3.card : ℕ) : ℝ) * τ ≤ (4 * (n : ℝ)) * τ :=
      mul_le_mul_of_nonneg_right hUR hτ
    have h4tau : (4 * (n : ℝ)) * τ = (n : ℝ) ^ 2 / (2 * (s1 : ℝ)) := by
      dsimp only [τ]; field_simp; ring
    have hG2R : (n : ℝ) ^ 2 ≤ (2 * (s1 : ℝ)) * (G2.card : ℝ) := by
      have h1 : (n : ℝ) ^ 2 / (s1 : ℝ) ≤ (G1.card : ℝ) := (div_le_iff₀ hs1R).mpr (by linarith)
      have h2 : (n : ℝ) ^ 2 / (2 * (s1 : ℝ)) ≤ (G2.card : ℝ) := by
        have hhalf : (n : ℝ) ^ 2 / (s1 : ℝ) - (n : ℝ) ^ 2 / (2 * (s1 : ℝ)) =
            (n : ℝ) ^ 2 / (2 * (s1 : ℝ)) := by field_simp; ring
        linarith
      exact (div_le_iff₀ (by positivity)).mp h2 |> fun h => by linarith
    exact_mod_cast hG2R
  exact ⟨W0, hW0, W1, hW1, W2, hW2, W3, hW3, G2, hG2G1, hG2nat, hG2r, hG2deg⟩

end ScratchR1H1R1H1R2H2R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2.H2 := ScratchR1H1R1H1R2H2R2.h2
