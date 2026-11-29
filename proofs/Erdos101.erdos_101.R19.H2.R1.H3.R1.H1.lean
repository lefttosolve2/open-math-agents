import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R19.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R19.H2.R1.H3.R1
-- Credit: @tarnhold

/-! Separating supports of a linear four-uniform block family via uniform four-coloring of seeds. -/

open scoped Classical

private lemma card_fun_prescribed {α : Type} [Fintype α] (U : Finset α) (target : α → Fin 4) :
    ((Finset.univ : Finset (α → Fin 4)).filter (fun c => ∀ a ∈ U, c a = target a)).card =
      4 ^ (Fintype.card α - U.card) := by
  let e : {c : α → Fin 4 // ∀ a ∈ U, c a = target a} ≃ ({a : α // a ∉ U} → Fin 4) :=
    { toFun := fun c x => c.val x.val
      invFun := fun g =>
        ⟨fun a => if h : a ∈ U then target a else g ⟨a, h⟩, fun a ha => by simp [ha]⟩
      left_inv := fun c => by
        ext a
        by_cases h : a ∈ U
        · simp [h, c.property a h]
        · simp [h]
      right_inv := fun g => by
        ext x
        simp [x.property] }
  have h1 : ((Finset.univ : Finset (α → Fin 4)).filter (fun c => ∀ a ∈ U, c a = target a)).card =
      Fintype.card {c : α → Fin 4 // ∀ a ∈ U, c a = target a} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hsub : Fintype.card {a : α // a ∉ U} = Fintype.card α - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hsub]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1.H1 := by
  intro α β _ P W M G B S hG hlin hS hdeg
  let Conflict : Finset β := G.filter (fun f =>
    ∃ p ∈ B f, ∃ q ∈ B f, p ≠ q ∧ ¬ Disjoint (S p) (S q))
  let Good : Finset β := G \ Conflict
  -- Bound Conflict.card ≤ 16 * P.card * W.card
  let badPairs : Finset (α × α) :=
    (G.biUnion B).biUnion (fun p =>
      (S p).biUnion (fun a =>
        ((G.biUnion B).filter (fun q => a ∈ S q)).image (fun q => (p, q))))
  have hbadPairs_card : badPairs.card ≤ 16 * P.card * W.card := by
    have hGB_sub : G.biUnion B ⊆ P := by
      intro p hp
      obtain ⟨f, hf, hpf⟩ := Finset.mem_biUnion.mp hp
      exact (hG f hf).1 hpf
    have hGB_card : (G.biUnion B).card ≤ P.card := Finset.card_le_card hGB_sub
    calc
      badPairs.card ≤ ∑ p ∈ G.biUnion B,
          ((S p).biUnion (fun a => ((G.biUnion B).filter (fun q => a ∈ S q)).image (fun q => (p, q)))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ G.biUnion B, ∑ a ∈ S p,
          (((G.biUnion B).filter (fun q => a ∈ S q)).image (fun q => (p, q))).card :=
        Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
      _ ≤ ∑ p ∈ G.biUnion B, ∑ a ∈ S p, (4 * W.card) := by
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun a ha => ?_
        have haW : a ∈ W := (hS p hp).2.1 ha
        exact Finset.card_image_le.trans (hdeg a haW)
      _ ≤ ∑ _p ∈ G.biUnion B, 16 * W.card := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.sum_const, smul_eq_mul]
        have hSp4 : (S p).card ≤ 4 := (hS p hp).2.2
        have : (S p).card * (4 * W.card) ≤ 4 * (4 * W.card) := Nat.mul_le_mul_right _ hSp4
        omega
      _ = (G.biUnion B).card * (16 * W.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ P.card * (16 * W.card) := Nat.mul_le_mul_right _ hGB_card
      _ = 16 * P.card * W.card := by ring
  have hConflict_le : Conflict.card ≤ badPairs.card := by
    by_cases hCne : Conflict.Nonempty
    · have hpick : ∀ f ∈ Conflict, ∃ pq : α × α,
          pq.1 ∈ B f ∧ pq.2 ∈ B f ∧ pq.1 ≠ pq.2 ∧ pq ∈ badPairs := by
        intro f hf
        obtain ⟨hfG, p, hp, q, hq, hpq, hnd⟩ := Finset.mem_filter.mp hf
        obtain ⟨a, hap, haq⟩ := Finset.not_disjoint_iff.mp hnd
        refine ⟨(p, q), hp, hq, hpq, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_biUnion.mpr ⟨f, hfG, hp⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨a, hap, ?_⟩
        exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨f, hfG, hq⟩, haq⟩, rfl⟩
      obtain ⟨f0, hf0⟩ := hCne
      let dflt : α × α := (hpick f0 hf0).choose
      let pick : β → α × α := fun f =>
        if h : f ∈ Conflict then (hpick f h).choose else dflt
      have hpick_mem : ∀ f ∈ Conflict, pick f ∈ badPairs := by
        intro f hf
        dsimp [pick]
        rw [dif_pos hf]
        exact (hpick f hf).choose_spec.2.2.2
      have hpick_inj : Set.InjOn pick (Conflict : Set β) := by
        intro f1 hf1 f2 hf2 heq
        have hf1' : f1 ∈ Conflict := hf1
        have hf2' : f2 ∈ Conflict := hf2
        dsimp [pick] at heq
        rw [dif_pos hf1', dif_pos hf2'] at heq
        have h1 := (hpick f1 hf1').choose_spec
        have h2 := (hpick f2 hf2').choose_spec
        rw [← heq] at h2
        by_contra hne
        exact h1.2.2.1 (hlin f1 (Finset.mem_filter.mp hf1').1 f2 (Finset.mem_filter.mp hf2').1
          hne _ h1.1 _ h1.2.1 h2.1 h2.2.1)
      exact Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne, Finset.card_empty]
      exact Nat.zero_le _
  -- Wait: if Conflict = G, Good = ∅, trivial! Otherwise pick an ordering of each f ∈ Good
  have hGood_ord : ∀ f ∈ Good, ∃ p : Fin 4 → α,
      Function.Injective p ∧ (∀ i : Fin 4, p i ∈ B f) ∧
      (∀ i : Fin 4, i.val < 2 → p i ∈ M) ∧
      (∀ i j : Fin 4, i ≠ j → Disjoint (S (p i)) (S (p j))) := by
    intro f hf
    obtain ⟨hfG, hnotC⟩ := Finset.mem_sdiff.mp hf
    have hBf4 : (B f).card = 4 := (hG f hfG).2.1
    have hM2 : 2 ≤ (B f ∩ M).card := (hG f hfG).2.2
    obtain ⟨p0, hp0, p1, hp1, hp01⟩ := Finset.one_lt_card.mp (by omega : 1 < (B f ∩ M).card)
    let Rem : Finset α := B f \ {p0, p1}
    have hsub01 : ({p0, p1} : Finset α) ⊆ B f := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (Finset.mem_inter.mp hp0).1
      · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_inter.mp hp1).1
    have hRem2 : Rem.card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub01, Finset.card_pair hp01, hBf4]
    obtain ⟨p2, hp2, p3, hp3, hp23⟩ := Finset.one_lt_card.mp (by omega : 1 < Rem.card)
    let p : Fin 4 → α := ![p0, p1, p2, p3]
    have hp_mem : ∀ i : Fin 4, p i ∈ B f := by
      intro i
      fin_cases i
      · exact (Finset.mem_inter.mp hp0).1
      · exact (Finset.mem_inter.mp hp1).1
      · exact (Finset.mem_sdiff.mp hp2).1
      · exact (Finset.mem_sdiff.mp hp3).1
    have hp_inj : Function.Injective p := by
      have hp2_ne : p2 ≠ p0 ∧ p2 ≠ p1 := by
        have hnot := (Finset.mem_sdiff.mp hp2).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hnot
      have hp3_ne : p3 ≠ p0 ∧ p3 ≠ p1 := by
        have hnot := (Finset.mem_sdiff.mp hp3).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hnot
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [p] at hij
      all_goals first | rfl | exact (hp01 hij).elim | exact (hp01 hij.symm).elim | exact (hp2_ne.1 hij).elim | exact (hp2_ne.1 hij.symm).elim | exact (hp2_ne.2 hij).elim | exact (hp2_ne.2 hij.symm).elim | exact (hp3_ne.1 hij).elim | exact (hp3_ne.1 hij.symm).elim | exact (hp3_ne.2 hij).elim | exact (hp3_ne.2 hij.symm).elim | exact (hp23 hij).elim | exact (hp23 hij.symm).elim
    refine ⟨p, hp_inj, hp_mem, ?_, ?_⟩
    · intro i hi
      fin_cases i
      · exact (Finset.mem_inter.mp hp0).2
      · exact (Finset.mem_inter.mp hp1).2
      · simp at hi
      · simp at hi
    · intro i j hij
      by_contra hnd
      exact hnotC (Finset.mem_filter.mpr ⟨hfG, p i, hp_mem i, p j, hp_mem j, hp_inj.ne hij, hnd⟩)
  -- Average over all colorings cW : ↥W → Fin 4
  let Ω : Finset (↥W → Fin 4) := Finset.univ
  let extendC : (↥W → Fin 4) → (α → Fin 4) := fun cW a =>
    if h : a ∈ W then cW ⟨a, h⟩ else 0
  let goodFor : (↥W → Fin 4) → Finset β := fun cW =>
    Good.filter (fun f =>
      ∀ i : Fin 4, ∃ p ∈ B f, (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, extendC cW a = i)
  have hsum_ge : Good.card * 4 ^ W.card ≤ 4 ^ 16 * ∑ cW ∈ Ω, (goodFor cW).card := by
    have hswap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Ω) (t := Good) (r := fun cW f =>
        ∀ i : Fin 4, ∃ p ∈ B f, (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, extendC cW a = i)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hswap
    have hswap' : ∑ cW ∈ Ω, (goodFor cW).card =
        ∑ f ∈ Good, (Ω.filter (fun cW =>
          ∀ i : Fin 4, ∃ p ∈ B f, (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, extendC cW a = i)).card := hswap
    rw [hswap', Finset.mul_sum]
    have hterm : ∀ f ∈ Good, 4 ^ W.card ≤ 4 ^ 16 * (Ω.filter (fun cW =>
        ∀ i : Fin 4, ∃ p ∈ B f, (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, extendC cW a = i)).card := by
      intro f hf
      obtain ⟨p, hp_inj, hp_mem, hp_M, hp_disj⟩ := hGood_ord f hf
      have hfG : f ∈ G := (Finset.mem_sdiff.mp hf).1
      let Usub : Fin 4 → Finset ↥W := fun i =>
        Finset.univ.filter (fun a : ↥W => a.val ∈ S (p i))
      let Uall : Finset ↥W := Finset.univ.biUnion Usub
      have hUsub_card : ∀ i : Fin 4, (Usub i).card ≤ 4 := by
        intro i
        have hpGB : p i ∈ G.biUnion B := Finset.mem_biUnion.mpr ⟨f, hfG, hp_mem i⟩
        have hsub : (Usub i).image Subtype.val ⊆ S (p i) := by
          intro a ha
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp hw).2
        have heq : ((Usub i).image Subtype.val).card = (Usub i).card :=
          Finset.card_image_of_injOn (fun x _ y _ h => Subtype.ext h)
        rw [← heq]
        exact (Finset.card_le_card hsub).trans (hS (p i) hpGB).2.2
      have hUall_card : Uall.card ≤ 16 := by
        calc
          Uall.card ≤ ∑ i : Fin 4, (Usub i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin 4, 4 := Finset.sum_le_sum fun i _ => hUsub_card i
          _ = 16 := by decide
      let target : ↥W → Fin 4 := fun a =>
        if h : ∃ i : Fin 4, a.val ∈ S (p i) then h.choose else 0
      have htarget_eq : ∀ i : Fin 4, ∀ a : ↥W, a.val ∈ S (p i) → target a = i := by
        intro i a ha
        have hex : ∃ j : Fin 4, a.val ∈ S (p j) := ⟨i, ha⟩
        dsimp [target]
        rw [dif_pos hex]
        by_contra hne
        exact Finset.disjoint_left.mp (hp_disj hex.choose i hne) hex.choose_spec ha
      have hsub_Ω : Ω.filter (fun cW => ∀ a ∈ Uall, cW a = target a) ⊆
          Ω.filter (fun cW =>
            ∀ i : Fin 4, ∃ q ∈ B f, (i.val < 2 → q ∈ M) ∧ ∀ a ∈ S q, extendC cW a = i) := by
        intro cW hcW
        have hcW_eq := (Finset.mem_filter.mp hcW).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ⟨p i, hp_mem i, hp_M i, ?_⟩⟩
        intro a ha
        have hpGB : p i ∈ G.biUnion B := Finset.mem_biUnion.mpr ⟨f, hfG, hp_mem i⟩
        have haW : a ∈ W := (hS (p i) hpGB).2.1 ha
        have haU : (⟨a, haW⟩ : ↥W) ∈ Uall :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
        dsimp [extendC]
        rw [dif_pos haW, hcW_eq ⟨a, haW⟩ haU, htarget_eq i ⟨a, haW⟩ ha]
      have hcard_pres : (Ω.filter (fun cW => ∀ a ∈ Uall, cW a = target a)).card =
          4 ^ (W.card - Uall.card) := by
        have h := card_fun_prescribed Uall target
        rw [Fintype.card_coe] at h
        convert h
      have hle_cnt := Finset.card_le_card hsub_Ω
      rw [hcard_pres] at hle_cnt
      have hUall_le_W : Uall.card ≤ W.card := by
        have h1 : Uall.card ≤ (Finset.univ : Finset ↥W).card := Finset.card_le_univ Uall
        simpa using h1
      calc
        4 ^ W.card = 4 ^ Uall.card * 4 ^ (W.card - Uall.card) := by
          rw [← pow_add, Nat.add_sub_of_le hUall_le_W]
        _ ≤ 4 ^ 16 * 4 ^ (W.card - Uall.card) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hUall_card)
        _ ≤ 4 ^ 16 * (Ω.filter (fun cW =>
            ∀ i : Fin 4, ∃ q ∈ B f, (i.val < 2 → q ∈ M) ∧ ∀ a ∈ S q, extendC cW a = i)).card :=
          Nat.mul_le_mul_left _ hle_cnt
    calc
      Good.card * 4 ^ W.card = ∑ _f ∈ Good, 4 ^ W.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ Good, 4 ^ 16 * (Ω.filter (fun cW =>
          ∀ i : Fin 4, ∃ p ∈ B f, (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, extendC cW a = i)).card :=
        Finset.sum_le_sum hterm
  have hΩ_ne : Ω.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨cW0, _, hcW0max⟩ := Finset.exists_max_image Ω (fun cW => (goodFor cW).card) hΩ_ne
  have hGood_le : Good.card ≤ 4 ^ 16 * (goodFor cW0).card := by
    have hsum_le : ∑ cW ∈ Ω, (goodFor cW).card ≤ 4 ^ W.card * (goodFor cW0).card := by
      calc
        ∑ cW ∈ Ω, (goodFor cW).card ≤ ∑ _cW ∈ Ω, (goodFor cW0).card :=
          Finset.sum_le_sum fun cW hcW => hcW0max cW hcW
        _ = Ω.card * (goodFor cW0).card := by rw [Finset.sum_const, smul_eq_mul]
        _ = 4 ^ W.card * (goodFor cW0).card := by
          have hΩc : Ω.card = 4 ^ W.card := by
            change Fintype.card (↥W → Fin 4) = 4 ^ W.card
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          rw [hΩc]
    have h1 : Good.card * 4 ^ W.card ≤ (4 ^ 16 * (goodFor cW0).card) * 4 ^ W.card := by
      calc
        Good.card * 4 ^ W.card ≤ 4 ^ 16 * ∑ cW ∈ Ω, (goodFor cW).card := hsum_ge
        _ ≤ 4 ^ 16 * (4 ^ W.card * (goodFor cW0).card) := Nat.mul_le_mul_left _ hsum_le
        _ = (4 ^ 16 * (goodFor cW0).card) * 4 ^ W.card := by ring
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos (by decide) W.card)
  let c : α → Fin 4 := extendC cW0
  let d : α → Fin 4 := fun p =>
    if h : (S p).Nonempty then c h.choose else 0
  let F : Finset β := goodFor cW0
  refine ⟨c, d, F, (Finset.filter_subset _ Good).trans Finset.sdiff_subset, ?_, ?_⟩
  · have hsplit : Good.card + Conflict.card = G.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ G)
    have hCbd : Conflict.card ≤ 16 * P.card * W.card := hConflict_le.trans hbadPairs_card
    change G.card ≤ 16 * P.card * W.card + 4 ^ 16 * (goodFor cW0).card
    omega
  · intro f hf i
    obtain ⟨hfGood, hall⟩ := Finset.mem_filter.mp hf
    obtain ⟨p, hpBf, hpM, hSp⟩ := hall i
    have hfG : f ∈ G := (Finset.mem_sdiff.mp hfGood).1
    have hpGB : p ∈ G.biUnion B := Finset.mem_biUnion.mpr ⟨f, hfG, hpBf⟩
    have hpne : (S p).Nonempty := (hS p hpGB).1
    refine ⟨p, hpBf, ?_, hpM, hSp⟩
    dsimp [d]
    rw [dif_pos hpne]
    exact hSp hpne.choose hpne.choose_spec
