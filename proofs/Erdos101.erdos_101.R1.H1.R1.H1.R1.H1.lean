import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1
-- Credit: @SlipstreamAI

/-!
# Three-partite line-distinct collinear triple extraction

From a finite set `W` of planar points and a family `A` of at least `τ |W|^2` spanned lines
each containing at least three points of `W`, we extract pairwise disjoint subsets
`W1, W2, W3 ⊆ W` and a family `T` of at least `(τ / 27) |W|^2` line-distinct collinear
triples in `W1 × W2 × W3`.

Method: for each `L ∈ A`, pick three distinct points `(a_L, b_L, c_L)` of `W` on `L`.
Averaging over all `3^{|W|}` colorings `f : W → Fin 3`, each triple lands in
`W1 × W2 × W3` for exactly `3^{|W| - 3}` colorings, giving a coloring with at least
`|A| / 27 ≥ (τ / 27) |W|^2` surviving triples. Since `line[ℝ, a_L, b_L] = L`, the map
`L ↦ (a_L, b_L, c_L)` is injective and the resulting triple set is line-distinct.
-/

namespace OMA.P_Erdos101_R1_H1_R1_H1_R1_H1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1 (line_eq_of_span)

private noncomputable def colorPart (W : Finset ℝ²) (f : {p // p ∈ W} → Fin 3) (i : Fin 3) : Finset ℝ² :=
  (W.attach.filter (fun p => f p = i)).image Subtype.val

private lemma colorPart_subset (W : Finset ℝ²) (f : {p // p ∈ W} → Fin 3) (i : Fin 3) :
    colorPart W f i ⊆ W := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact q.2

private lemma colorPart_disjoint (W : Finset ℝ²) (f : {p // p ∈ W} → Fin 3) {i j : Fin 3}
    (hij : i ≠ j) : Disjoint (colorPart W f i) (colorPart W f j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  obtain ⟨qi, hqi, rfl⟩ := Finset.mem_image.mp hpi
  obtain ⟨qj, hqj, hqeq⟩ := Finset.mem_image.mp hpj
  have heq : qi = qj := Subtype.ext hqeq.symm
  rw [heq] at hqi
  exact hij ((Finset.mem_filter.mp hqi).2.symm.trans (Finset.mem_filter.mp hqj).2)

private lemma exists_three_points {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h3 : 3 ≤ (W.filter (fun p => p ∈ L)).card) :
    ∃ a b c : {p // p ∈ W}, a.1 ∈ L ∧ b.1 ∈ L ∧ c.1 ∈ L ∧
      a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
  set S := W.filter (fun p => p ∈ L)
  have h1 : 0 < S.card := by omega
  obtain ⟨x, hxS⟩ := Finset.card_pos.mp h1
  have h2 : 0 < (S.erase x).card := by rw [Finset.card_erase_of_mem hxS]; omega
  obtain ⟨y, hyS⟩ := Finset.card_pos.mp h2
  have h3' : 0 < ((S.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hyS, Finset.card_erase_of_mem hxS]; omega
  obtain ⟨z, hzS⟩ := Finset.card_pos.mp h3'
  obtain ⟨hyx, hyS'⟩ := Finset.mem_erase.mp hyS
  obtain ⟨hzy, hz1⟩ := Finset.mem_erase.mp hzS
  obtain ⟨hzx, hzS'⟩ := Finset.mem_erase.mp hz1
  obtain ⟨hxW, hxL⟩ := Finset.mem_filter.mp hxS
  obtain ⟨hyW, hyL⟩ := Finset.mem_filter.mp hyS'
  obtain ⟨hzW, hzL⟩ := Finset.mem_filter.mp hzS'
  exact ⟨⟨x, hxW⟩, ⟨y, hyW⟩, ⟨z, hzW⟩, hxL, hyL, hzL, hyx.symm, hzx.symm, hzy.symm⟩

private lemma card_triple_colorings {W : Finset ℝ²} {a b c : {p // p ∈ W}}
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    ((Finset.univ : Finset ({p // p ∈ W} → Fin 3)).filter
      (fun f => f a = 0 ∧ f b = 1 ∧ f c = 2)).card = 3 ^ (W.card - 3) := by
  have hab' : a ≠ b := fun h => hab (congrArg Subtype.val h)
  have hac' : a ≠ c := fun h => hac (congrArg Subtype.val h)
  have hbc' : b ≠ c := fun h => hbc (congrArg Subtype.val h)
  let S : Finset ℝ² := {a.1, b.1, c.1}
  have hSW : S ⊆ W := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact a.2
    · exact b.2
    · exact c.2
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  let toFun : {f : {p // p ∈ W} → Fin 3 // f a = 0 ∧ f b = 1 ∧ f c = 2} →
      ({p // p ∈ W \ S} → Fin 3) :=
    fun ⟨f, _⟩ p => f ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩
  let invFun : ({p // p ∈ W \ S} → Fin 3) →
      {f : {p // p ∈ W} → Fin 3 // f a = 0 ∧ f b = 1 ∧ f c = 2} := fun g =>
    let f : {p // p ∈ W} → Fin 3 := fun p =>
      if hp1 : p = a then 0
      else if hp2 : p = b then 1
      else if hp3 : p = c then 2
      else g ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hp1 (Subtype.ext h), fun h => hp2 (Subtype.ext h),
          fun h => hp3 (Subtype.ext h)⟩⟩⟩
    ⟨f, by
      refine ⟨?_, ?_, ?_⟩
      · simp [f]
      · simp [f, hab'.symm]
      · simp [f, hac'.symm, hbc'.symm]⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨f, hfa, hfb, hfc⟩
    apply Subtype.ext
    funext p
    by_cases hp1 : p = a
    · subst hp1; simp [invFun, hfa]
    · by_cases hp2 : p = b
      · subst hp2; simp [invFun, hp1, hfb]
      · by_cases hp3 : p = c
        · subst hp3; simp [invFun, hp1, hp2, hfc]
        · simp [invFun, toFun, hp1, hp2, hp3]
  have hright : Function.RightInverse invFun toFun := by
    intro g
    funext p
    have hpS : p.1 ∉ S := (Finset.mem_sdiff.mp p.2).2
    have hp1 : (⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩ : {x // x ∈ W}) ≠ a := fun h => by
      have hv : p.1 = a.1 := congrArg Subtype.val h
      exact hpS (by simp [S, hv])
    have hp2 : (⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩ : {x // x ∈ W}) ≠ b := fun h => by
      have hv : p.1 = b.1 := congrArg Subtype.val h
      exact hpS (by simp [S, hv])
    have hp3 : (⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩ : {x // x ∈ W}) ≠ c := fun h => by
      have hv : p.1 = c.1 := congrArg Subtype.val h
      exact hpS (by simp [S, hv])
    simp [toFun, invFun, hp1, hp2, hp3]
  have e : {f : {p // p ∈ W} → Fin 3 // f a = 0 ∧ f b = 1 ∧ f c = 2} ≃
      ({p // p ∈ W \ S} → Fin 3) :=
    ⟨toFun, invFun, hleft, hright⟩
  have hcard1 : ((Finset.univ : Finset ({p // p ∈ W} → Fin 3)).filter
      (fun f => f a = 0 ∧ f b = 1 ∧ f c = 2)).card =
      Fintype.card {f : {p // p ∈ W} → Fin 3 // f a = 0 ∧ f b = 1 ∧ f c = 2} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_sdiff_of_subset hSW, hScard]

private lemma exists_good_3coloring {W : Finset ℝ²} (hW3 : 3 ≤ W.card)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (aL bL cL : {L // L ∈ A} → {p // p ∈ W})
    (hdist : ∀ L : {L // L ∈ A}, (aL L).1 ≠ (bL L).1 ∧ (aL L).1 ≠ (cL L).1 ∧ (bL L).1 ≠ (cL L).1) :
    ∃ f : {p // p ∈ W} → Fin 3,
      A.card ≤ 27 * (A.attach.filter (fun L => f (aL L) = 0 ∧ f (bL L) = 1 ∧ f (cL L) = 2)).card := by
  let U : Finset ({p // p ∈ W} → Fin 3) := Finset.univ
  have hUcard : U.card = 3 ^ W.card := by
    change Fintype.card ({p // p ∈ W} → Fin 3) = 3 ^ W.card
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  let P (f : {p // p ∈ W} → Fin 3) (L : {L // L ∈ A}) : Prop :=
    f (aL L) = 0 ∧ f (bL L) = 1 ∧ f (cL L) = 2
  have hsum : ∑ f ∈ U, (A.attach.filter (fun L => P f L)).card = A.card * 3 ^ (W.card - 3) := by
    have hswap : ∑ f ∈ U, (A.attach.filter (fun L => P f L)).card =
        ∑ L ∈ A.attach, (U.filter (fun f => P f L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow P
    rw [hswap]
    have hterm : ∀ L ∈ A.attach, (U.filter (fun f => P f L)).card = 3 ^ (W.card - 3) := fun L _ =>
      card_triple_colorings (hdist L).1 (hdist L).2.1 (hdist L).2.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_attach]
  have hpow : 3 ^ 3 * 3 ^ (W.card - 3) = 3 ^ W.card := by
    rw [← pow_add, Nat.add_sub_of_le hW3]
  have h27 : ∑ f ∈ U, (27 * (A.attach.filter (fun L => P f L)).card) = U.card * A.card := by
    rw [← Finset.mul_sum, hsum, hUcard]
    calc 27 * (A.card * 3 ^ (W.card - 3))
        = A.card * (3 ^ 3 * 3 ^ (W.card - 3)) := by ring
      _ = A.card * 3 ^ W.card := by rw [hpow]
      _ = 3 ^ W.card * A.card := mul_comm _ _
  by_contra hcon
  push Not at hcon
  have hlt : ∑ f ∈ U, (27 * (A.attach.filter (fun L => P f L)).card) < ∑ _f ∈ U, A.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hcon f)
  rw [Finset.sum_const, smul_eq_mul, h27] at hlt
  exact lt_irrefl _ hlt

theorem step_proof : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1.H1 := by
  intro τ hτ
  refine ⟨τ / 27, by positivity, 3, ?_⟩
  intro W hW3 _ A hAcard hAlines _
  have hchoice : ∀ L : {L // L ∈ A},
      ∃ a b c : {p // p ∈ W}, a.1 ∈ L.1 ∧ b.1 ∈ L.1 ∧ c.1 ∈ L.1 ∧
        a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 :=
    fun L => exists_three_points (hAlines L.1 L.2).2
  let aL : {L // L ∈ A} → {p // p ∈ W} := fun L => (hchoice L).choose
  let bL : {L // L ∈ A} → {p // p ∈ W} := fun L => (hchoice L).choose_spec.choose
  let cL : {L // L ∈ A} → {p // p ∈ W} := fun L => (hchoice L).choose_spec.choose_spec.choose
  have hspec : ∀ L : {L // L ∈ A},
      (aL L).1 ∈ L.1 ∧ (bL L).1 ∈ L.1 ∧ (cL L).1 ∈ L.1 ∧
      (aL L).1 ≠ (bL L).1 ∧ (aL L).1 ≠ (cL L).1 ∧ (bL L).1 ≠ (cL L).1 :=
    fun L => (hchoice L).choose_spec.choose_spec.choose_spec
  have hline : ∀ L : {L // L ∈ A}, line[ℝ, (aL L).1, (bL L).1] = L.1 := fun L => by
    obtain ⟨p, _, q, _, _, heq⟩ := (hAlines L.1 L.2).1
    exact line_eq_of_span ⟨p, q, heq⟩ (hspec L).1 (hspec L).2.1 (hspec L).2.2.2.1
  obtain ⟨f, hf⟩ := exists_good_3coloring hW3 aL bL cL (fun L => (hspec L).2.2.2)
  let good : Finset {L // L ∈ A} :=
    A.attach.filter (fun L => f (aL L) = 0 ∧ f (bL L) = 1 ∧ f (cL L) = 2)
  let W1 := colorPart W f 0
  let W2 := colorPart W f 1
  let W3 := colorPart W f 2
  let trip : {L // L ∈ A} → ℝ² × ℝ² × ℝ² := fun L => ((aL L).1, (bL L).1, (cL L).1)
  let T : Finset (ℝ² × ℝ² × ℝ²) := good.image trip
  have htrip_inj : Function.Injective trip := by
    intro L1 L2 heq
    have ha : (aL L1).1 = (aL L2).1 := congrArg Prod.fst heq
    have hb : (bL L1).1 = (bL L2).1 := congrArg (fun x => x.2.1) heq
    have hL : L1.1 = L2.1 := by rw [← hline L1, ← hline L2, ha, hb]
    exact Subtype.ext hL
  refine ⟨W1, W2, W3,
    colorPart_subset W f 0, colorPart_subset W f 1, colorPart_subset W f 2,
    colorPart_disjoint W f (by decide : (0 : Fin 3) ≠ 1),
    colorPart_disjoint W f (by decide : (0 : Fin 3) ≠ 2),
    colorPart_disjoint W f (by decide : (1 : Fin 3) ≠ 2),
    T, ?_, ?_, ?_⟩
  · have hTcard : T.card = good.card :=
      Finset.card_image_of_injective _ htrip_inj
    have hfr : (A.card : ℝ) ≤ 27 * (T.card : ℝ) := by
      rw [hTcard]; exact_mod_cast hf
    linarith
  · intro e he
    obtain ⟨L, hLgood, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, hf0, hf1, hf2⟩ := Finset.mem_filter.mp hLgood
    refine ⟨Finset.mem_image.mpr ⟨aL L, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf0⟩, rfl⟩,
      Finset.mem_image.mpr ⟨bL L, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf1⟩, rfl⟩,
      Finset.mem_image.mpr ⟨cL L, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf2⟩, rfl⟩, ?_⟩
    rw [hline L]
    exact (hspec L).2.2.1
  · intro e1 he1 e2 he2 hlineq
    obtain ⟨L1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he1)
    obtain ⟨L2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he2)
    have hL : L1.1 = L2.1 := by simpa only [trip, hline] using hlineq
    exact congrArg trip (Subtype.ext hL)

end OMA.P_Erdos101_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Erdos101_R1_H1_R1_H1_R1_H1.step_proof
