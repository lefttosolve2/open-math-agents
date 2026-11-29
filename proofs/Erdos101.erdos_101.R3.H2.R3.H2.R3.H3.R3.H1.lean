import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
import Mathlib

namespace E101P53811H1
open EuclideanGeometry Finset

lemma isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

lemma line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

lemma collinear_of_isLine {L : AffineSubspace ℝ ℝ²} (h : IsLine L) :
    Collinear ℝ (L : Set ℝ²) := by
  rw [collinear_iff_finrank_le_one]
  have e : vectorSpan ℝ (L : Set ℝ²) = L.direction :=
    (AffineSubspace.direction_eq_vectorSpan L).symm
  rw [e]
  exact le_of_eq h

open scoped Classical in
lemma single_root_thin {T Y : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²))
    {v : ℝ²} (hvT : v ∈ T) (hYT : Y ⊆ T) (hvY : v ∉ Y)
    (D : Finset (Finset ℝ²))
    (hD : ∀ e ∈ D, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
      v ∉ affineSpan ℝ (e : Set ℝ²) ∧
      T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ Y) :
    ∃ X ⊆ Y, Set.InjOn (fun x : ℝ² => line[ℝ, v, x]) (X : Set ℝ²) ∧
      D.card ≤ 81 * (D.filter (fun (e : Finset ℝ²) =>
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X)).card := by
  let ray : ℝ² → AffineSubspace ℝ ℝ² := fun x => line[ℝ, v, x]
  let Lset : Finset (AffineSubspace ℝ ℝ²) := Y.image ray
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => Y.filter (fun x => ray x = L)
  have hfib_le : ∀ L ∈ Lset, (fib L).card ≤ 3 := by
    intro L hL
    obtain ⟨x₀, hx₀Y, rfl⟩ := mem_image.mp hL
    have hvx₀ : v ≠ x₀ := fun h => hvY (h ▸ hx₀Y)
    have hLine : IsLine (ray x₀) := isLine_pair hvx₀
    have hv_nfib : v ∉ fib (ray x₀) := fun h => hvY (mem_filter.mp h).1
    by_contra hgt
    have h4 : 4 ≤ (fib (ray x₀)).card := by omega
    let W := insert v (fib (ray x₀))
    have hW5 : 5 ≤ W.card := by
      rw [card_insert_of_notMem hv_nfib]
      omega
    obtain ⟨U, hUW, hU5⟩ := exists_subset_card_eq hW5
    have hUT : U ⊆ T := by
      intro p hp
      rcases mem_insert.mp (hUW hp) with hpv | hpf
      · rw [hpv]
        exact hvT
      · exact hYT (mem_filter.mp hpf).1
    have hUL : ∀ p ∈ U, p ∈ ray x₀ := by
      intro p hp
      rcases mem_insert.mp (hUW hp) with hpv | hpf
      · rw [hpv]
        exact left_mem_affineSpan_pair ℝ v x₀
      · have heq : line[ℝ, v, p] = ray x₀ := (mem_filter.mp hpf).2
        rw [← heq]
        exact right_mem_affineSpan_pair ℝ v p
    exact hT (U : Set ℝ²) (coe_subset.mpr hUT) U.finite_toSet (by simpa using hU5)
      ((collinear_of_isLine hLine).subset (fun p hp => hUL p hp))
  have hex_c : ∀ L : AffineSubspace ℝ ℝ², ∃ c : ℝ² → Fin 3,
      L ∈ Lset → Set.InjOn c (fib L : Set ℝ²) := by
    intro L
    by_cases hL : L ∈ Lset
    · have hcard : Fintype.card ↥(fib L) ≤ Fintype.card (Fin 3) := by
        rw [Fintype.card_coe, Fintype.card_fin]
        exact hfib_le L hL
      obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
      refine ⟨fun x => if hx : x ∈ fib L then emb ⟨x, hx⟩ else 0, fun _ x hx y hy heq => ?_⟩
      simp only [ mem_coe ] at hx hy
      simp only [dif_pos hx, dif_pos hy] at heq
      exact congrArg Subtype.val (emb.injective heq)
    · exact ⟨fun _ => 0, fun h => (hL h).elim⟩
  choose cfn hcfn using hex_c
  let col : ℝ² → Fin 3 := fun x => cfn (ray x) x
  have hcol_inj : ∀ x ∈ Y, ∀ y ∈ Y, ray x = ray y → col x = col y → x = y := by
    intro x hx y hy hray hcol
    have hL : ray x ∈ Lset := mem_image_of_mem ray hx
    have hxf : x ∈ fib (ray x) := mem_filter.mpr ⟨hx, rfl⟩
    have hyf : y ∈ fib (ray x) := mem_filter.mpr ⟨hy, hray.symm⟩
    have hcol' : cfn (ray x) x = cfn (ray x) y := by
      dsimp only [col] at hcol
      rw [← hray] at hcol
      exact hcol
    exact hcfn (ray x) hL hxf hyf hcol'
  let Xof (f : ↥Lset → Fin 3) : Finset ℝ² :=
    Y.filter (fun x => ∃ hx : x ∈ Y, col x = f ⟨ray x, mem_image_of_mem ray hx⟩)
  have hXof_inj : ∀ f : ↥Lset → Fin 3, Set.InjOn ray (Xof f : Set ℝ²) := by
    intro f x hx y hy hray
    obtain ⟨hxY, _, hcx⟩ := mem_filter.mp hx
    obtain ⟨hyY, _, hcy⟩ := mem_filter.mp hy
    have hfeq : f ⟨ray x, mem_image_of_mem ray hxY⟩ = f ⟨ray y, mem_image_of_mem ray hyY⟩ :=
      congrArg f (Subtype.ext hray)
    exact hcol_inj x hxY y hyY hray (hcx.trans (hfeq.trans hcy.symm))
  let Se (e : Finset ℝ²) : Finset ℝ² := T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))
  let good (f : ↥Lset → Fin 3) (e : Finset ℝ²) : Prop := Se e ⊆ Xof f
  have he_cnt : ∀ e ∈ D,
      Fintype.card (↥Lset → Fin 3) ≤
        81 * (Finset.univ.filter (fun f : ↥Lset → Fin 3 => good f e)).card := by
    intro e he
    obtain ⟨hSe4, hv_ne, hSeY⟩ := hD e he
    have hray_Se : Set.InjOn ray (Se e : Set ℝ²) := by
      intro z₁ hz₁ z₂ hz₂ hray_eq
      by_contra hne
      have hz₁Y : z₁ ∈ Y := hSeY hz₁
      have hvz₁ : v ≠ z₁ := fun h => hvY (h ▸ hz₁Y)
      have hLine : IsLine (line[ℝ, v, z₁]) := isLine_pair hvz₁
      have hz₁_mem : z₁ ∈ line[ℝ, v, z₁] := right_mem_affineSpan_pair ℝ v z₁
      have hz₂_mem : z₂ ∈ line[ℝ, v, z₁] := by
        dsimp only [ray] at hray_eq
        rw [hray_eq]
        exact right_mem_affineSpan_pair ℝ v z₂
      have hpair_eq : line[ℝ, z₁, z₂] = line[ℝ, v, z₁] :=
        line_pair_eq hLine hz₁_mem hz₂_mem hne
      have hv_in_pair : v ∈ line[ℝ, z₁, z₂] := by
        rw [hpair_eq]
        exact left_mem_affineSpan_pair ℝ v z₁
      have hpair_le : line[ℝ, z₁, z₂] ≤ affineSpan ℝ (e : Set ℝ²) :=
        affineSpan_pair_le_of_mem_of_mem (mem_filter.mp hz₁).2 (mem_filter.mp hz₂).2
      exact hv_ne (hpair_le hv_in_pair)
    let Pe : Finset (AffineSubspace ℝ ℝ²) := (Se e).image ray
    have hPe_sub : Pe ⊆ Lset := image_subset_iff.mpr fun z hz => mem_image_of_mem ray (hSeY hz)
    have hPe4 : Pe.card = 4 := (card_image_of_injOn hray_Se).trans hSe4
    let invL : ∀ L, L ∈ Pe → ℝ² := fun L hL => (mem_image.mp hL).choose
    have hinv_spec : ∀ L (hL : L ∈ Pe), invL L hL ∈ Se e ∧ ray (invL L hL) = L :=
      fun L hL => (mem_image.mp hL).choose_spec
    have hinv_eq : ∀ z ∈ Se e, ∀ hLz : ray z ∈ Pe, invL (ray z) hLz = z := by
      intro z hz hLz
      exact hray_Se (hinv_spec (ray z) hLz).1 hz (hinv_spec (ray z) hLz).2
    let ι : (↥(Lset \ Pe) → Fin 3) → (↥Lset → Fin 3) := fun g L =>
      if hL : L.1 ∈ Pe then col (invL L.1 hL)
      else g ⟨L.1, mem_sdiff.mpr ⟨L.2, hL⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(Lset \ Pe) → Fin 3, good (ι g) e := by
      intro g z hz
      have hzY : z ∈ Y := hSeY hz
      have hLz : ray z ∈ Pe := mem_image_of_mem ray hz
      refine mem_filter.mpr ⟨hzY, hzY, ?_⟩
      simp only [ι, dif_pos hLz, hinv_eq z hz hLz]
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥Lset → Fin 3 => good f e) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := mem_image.mp hf
      exact mem_filter.mpr ⟨mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(Lset \ Pe) → Fin 3) ≤
        (Finset.univ.filter (fun f : ↥Lset → Fin 3 => good f e)).card := by
      calc Fintype.card (↥(Lset \ Pe) → Fin 3)
          = (Finset.univ : Finset (↥(Lset \ Pe) → Fin 3)).card := (card_univ).symm
        _ = (Finset.univ.image ι).card := (card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥Lset → Fin 3 => good f e)).card := card_le_card hsub
    have hadd : (Lset \ Pe).card + 4 = Lset.card := by
      rw [← hPe4]
      exact card_sdiff_add_card_eq_card hPe_sub
    have hcards : Fintype.card (↥Lset → Fin 3) = 81 * Fintype.card (↥(Lset \ Pe) → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      D.card * Fintype.card (↥Lset → Fin 3) ≤
        ∑ f : ↥Lset → Fin 3, 81 * (D.filter (fun e => good f e)).card := by
    calc D.card * Fintype.card (↥Lset → Fin 3)
        = ∑ _e ∈ D, Fintype.card (↥Lset → Fin 3) := by simp
      _ ≤ ∑ e ∈ D, 81 * (Finset.univ.filter (fun f : ↥Lset → Fin 3 => good f e)).card :=
          sum_le_sum fun e he => he_cnt e he
      _ = 81 * ∑ e ∈ D, (Finset.univ.filter (fun f : ↥Lset → Fin 3 => good f e)).card := by
          rw [mul_sum]
      _ = 81 * ∑ f ∈ (Finset.univ : Finset (↥Lset → Fin 3)), (D.filter (fun e => good f e)).card := by
          congr 1
          exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun e f => good f e)
      _ = ∑ f : ↥Lset → Fin 3, 81 * (D.filter (fun e => good f e)).card := by
          rw [mul_sum]
  have hex : ∃ f : ↥Lset → Fin 3, D.card ≤ 81 * (D.filter (fun e => good f e)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥Lset → Fin 3, 81 * (D.filter (fun e => good f e)).card <
        ∑ _f : ↥Lset → Fin 3, D.card :=
      sum_lt_sum_of_nonempty univ_nonempty (fun f _ => h f)
    simp only [sum_const, card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  exact ⟨Xof f, filter_subset _ Y, hXof_inj f, hf⟩

lemma h1_sol : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H1 := by
  classical
  intro T R hT hRT D hD
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨T, by simp, by simp, ?_⟩
    have hfilt : D.filter (fun e : Finset ℝ² =>
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ T) = D := by
      apply filter_true_of_mem
      intro e _
      exact filter_subset _ T
    rw [hfilt]
    simp
  | @insert v R' hvR' ih =>
    have hR'T : R' ⊆ T := (subset_insert v R').trans hRT
    have hvT : v ∈ T := hRT (mem_insert_self v R')
    have hDR' : ∀ e ∈ D, e.card = 2 ∧
        (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
        ∀ w ∈ R', w ∉ affineSpan ℝ (e : Set ℝ²) := by
      intro e he
      obtain ⟨h2, h4, hall⟩ := hD e he
      exact ⟨h2, h4, fun w hw => hall w (mem_insert_of_mem hw)⟩
    obtain ⟨X', hX'sub, hX'inj, hX'card⟩ := ih hR'T hDR'
    let D' := D.filter (fun e : Finset ℝ² =>
      T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X')
    let Y := X' \ {v}
    have hYT : Y ⊆ T := sdiff_subset.trans (hX'sub.trans sdiff_subset)
    have hvY : v ∉ Y := fun h => (mem_sdiff.mp h).2 (mem_singleton_self v)
    have hD'prop : ∀ e ∈ D',
        (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
        v ∉ affineSpan ℝ (e : Set ℝ²) ∧
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ Y := by
      intro e he
      obtain ⟨heD, hSeX'⟩ := mem_filter.mp he
      obtain ⟨_, h4, hall⟩ := hD e heD
      have hv_not : v ∉ affineSpan ℝ (e : Set ℝ²) := hall v (mem_insert_self v R')
      refine ⟨h4, hv_not, ?_⟩
      intro z hz
      refine mem_sdiff.mpr ⟨hSeX' hz, ?_⟩
      rw [mem_singleton]
      rintro rfl
      exact hv_not (mem_filter.mp hz).2
    obtain ⟨X, hXY, hXinj_v, hXcard_v⟩ := single_root_thin hT hvT hYT hvY D' hD'prop
    have hXX' : X ⊆ X' := hXY.trans sdiff_subset
    have hXsub : X ⊆ T \ insert v R' := by
      intro x hx
      have hxY : x ∈ Y := hXY hx
      obtain ⟨hxX', hxv⟩ := mem_sdiff.mp hxY
      obtain ⟨hxT, hxR'⟩ := mem_sdiff.mp (hX'sub hxX')
      refine mem_sdiff.mpr ⟨hxT, ?_⟩
      intro hmem
      rcases mem_insert.mp hmem with rfl | hmemR'
      · exact hxv (mem_singleton_self x)
      · exact hxR' hmemR'
    have hXinj : ∀ w ∈ insert v R', Set.InjOn (fun x : ℝ² => line[ℝ, w, x]) (X : Set ℝ²) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hwR'
      · exact hXinj_v
      · exact (hX'inj w hwR').mono (coe_subset.mpr hXX')
    have hD'_eq : D'.filter (fun e : Finset ℝ² =>
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X) =
        D.filter (fun e : Finset ℝ² =>
          T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X) := by
      ext e
      simp only [D', mem_filter]
      exact ⟨fun ⟨⟨heD, _⟩, hX⟩ => ⟨heD, hX⟩, fun ⟨heD, hX⟩ => ⟨⟨heD, hX.trans hXX'⟩, hX⟩⟩
    rw [hD'_eq] at hXcard_v
    have hcard_tot : D.card ≤ 81 ^ (insert v R').card *
        (D.filter (fun e : Finset ℝ² =>
          T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X)).card := by
      rw [card_insert_of_notMem hvR', pow_succ]
      calc D.card ≤ 81 ^ R'.card * D'.card := hX'card
        _ ≤ 81 ^ R'.card * (81 * (D.filter (fun e : Finset ℝ² =>
              T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X)).card) :=
            Nat.mul_le_mul_left _ hXcard_v
        _ = 81 ^ R'.card * 81 * (D.filter (fun e : Finset ℝ² =>
              T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X)).card := by ring
    exact ⟨X, hXsub, hXinj, hcard_tot⟩

end E101P53811H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H1 :=
  E101P53811H1.h1_sol
