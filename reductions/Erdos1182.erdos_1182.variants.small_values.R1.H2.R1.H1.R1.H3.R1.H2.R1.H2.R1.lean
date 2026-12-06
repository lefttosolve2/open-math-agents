import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1 of step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2
-- Credit: @joshuaburkhart
-- Splits the order-ten regime (degree at most 7, no independent 9-set, independent label sets 0..7 and
-- 8..11) by whether an independent 8-set has a disjoint independent 5-set beside it. If so, the two
-- sets are relabelled as 0..7 and 8..12. If not, the parent's labels stay, and an independent 3-set among
-- the seven other vertices (R(3,3) = 6) is relabelled as 12..14; H2 keeps the missing pair as a
-- hypothesis. Each case is a finite covering computation (about 14,500 and 1,600 checked instructions,
-- measured with the covering method of the merged proof of
-- Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H2, widened to 19 vertices).
-- The Ramsey step and the relabelling lemmas follow the reduction
-- Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private lemma ramsey_step {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) {U : Finset V} {k m : ℕ}
    (hk : 1 ≤ k) (hcard : k + m ≤ U.card)
    (prev : ∀ W : Finset V, m ≤ W.card → ∃ I ⊆ W, I.card = k - 1 ∧ C.IsIndepSet (I : Set V)) :
    ∃ I ⊆ U, I.card = k ∧ C.IsIndepSet (I : Set V) := by
  by_cases hhigh : ∃ u ∈ U, k ≤ (U.filter (C.Adj u)).card
  · obtain ⟨u, _, hdeg⟩ := hhigh
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdeg
    refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hIcard, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht u
      (Finset.mem_filter.mp (hIsub hx)).2 (Finset.mem_filter.mp (hIsub hy)).2 hne hadj
  · push Not at hhigh
    obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    let W := (U.erase u).filter fun x => ¬ C.Adj u x
    have hpart : (U.erase u).filter (C.Adj u) ∪ W = U.erase u := by
      ext x
      simp only [W, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdis : Disjoint ((U.erase u).filter (C.Adj u)) W :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum : ((U.erase u).filter (C.Adj u)).card + W.card = (U.erase u).card := by
      rw [← Finset.card_union_of_disjoint hdis, hpart]
    have hsub_deg : (U.erase u).filter (C.Adj u) ⊆ U.filter (C.Adj u) :=
      Finset.filter_subset_filter _ (Finset.erase_subset u U)
    have hdeg_lt : ((U.erase u).filter (C.Adj u)).card < k :=
      (Finset.card_le_card hsub_deg).trans_lt (hhigh u hu)
    have herase : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
    have hWcard : m ≤ W.card := by omega
    obtain ⟨J, hJW, hJcard, hJind⟩ := prev W hWcard
    have huJ : u ∉ J := by
      intro huJ
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hJW huJ)).1).1 rfl
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hu
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hJW hxJ)).1
    · rw [Finset.card_insert_of_notMem huJ, hJcard, Nat.sub_add_cancel hk]
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact hne rfl
        · exact (Finset.mem_filter.mp (hJW hyJ)).2 hadj
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact (Finset.mem_filter.mp (hJW hxJ)).2 hadj.symm
        · exact hJind hxJ hyJ hne hadj

private lemma exists_indep_one {V : Type*} [DecidableEq V] (C : SimpleGraph V) :
    ∀ W : Finset V, 1 ≤ W.card → ∃ I ⊆ W, I.card = 1 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w, ?_⟩
  intro x hx y hy hne _
  rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 3 ≤ W.card → ∃ I ⊆ W, I.card = 2 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 2 + 1 ≤ W.card by omega) (exists_indep_one C)

private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 6 ≤ W.card → ∃ I ⊆ W, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 3 + 3 ≤ W.card by omega) (exists_indep_two C ht)

private lemma relabel_found {C : SimpleGraph (Fin 19)} (σ : Equiv.Perm (Fin 19))
    (h : ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ (C.comap σ).Adj (f i) (f j)) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans σ.toEmbedding, fun i j hij hbit hadj => hf i j hij hbit hadj⟩

private lemma perm_from_disjoint_sets {a b : ℕ} (hab : a + b ≤ 19)
    (A B : Finset (Fin 19)) (hA : A.card = a) (hB : B.card = b) (hdis : Disjoint A B) :
    ∃ σ : Equiv.Perm (Fin 19),
      (∀ i : Fin 19, i.val < a → σ i ∈ A) ∧
      (∀ i : Fin 19, a ≤ i.val → i.val < a + b → σ i ∈ B) := by
  let P1 : Finset (Fin 19) := Finset.univ.filter fun i : Fin 19 => i.val < a
  let P2 : Finset (Fin 19) := Finset.univ.filter fun i : Fin 19 => a ≤ i.val ∧ i.val < a + b
  have hP1 : P1.card = a := by
    let emb1 : Fin a ↪ Fin 19 :=
      ⟨fun k => ⟨k.val, by omega⟩, fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P1 = Finset.map emb1 Finset.univ := by
      ext x
      simp only [P1, emb1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hP2 : P2.card = b := by
    let emb2 : Fin b ↪ Fin 19 :=
      ⟨fun k => ⟨a + k.val, by omega⟩,
        fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P2 = Finset.map emb2 Finset.univ := by
      ext x
      simp only [P2, emb2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun ⟨hlo, hhi⟩ => ⟨⟨x.val - a, by omega⟩, ?_⟩, ?_⟩
      · apply Fin.ext
        change a + (x.val - a) = x.val
        omega
      · rintro ⟨k, rfl⟩
        exact ⟨by change a ≤ a + k.val; omega, by change a + k.val < a + b; omega⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hPdis : Disjoint P1 P2 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  let Rsrc : Finset (Fin 19) := (P1 ∪ P2)ᶜ
  let Rdst : Finset (Fin 19) := (A ∪ B)ᶜ
  have hRcard : Rsrc.card = Rdst.card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_union_of_disjoint hPdis,
      Finset.card_union_of_disjoint hdis, hP1, hP2, hA, hB]
  let e1 : P1 ≃ A := Fintype.equivOfCardEq (by simp [hP1, hA])
  let e2 : P2 ≃ B := Fintype.equivOfCardEq (by simp [hP2, hB])
  let e3 : Rsrc ≃ Rdst := Fintype.equivOfCardEq (by simp [hRcard])
  let toF : Fin 19 → Fin 19 := fun x =>
    if hx1 : x ∈ P1 then (e1 ⟨x, hx1⟩).1
    else if hx2 : x ∈ P2 then (e2 ⟨x, hx2⟩).1
    else (e3 ⟨x, Finset.mem_compl.mpr (by simp [Finset.mem_union, hx1, hx2])⟩).1
  have hinj : Function.Injective toF := by
    intro x y hxy
    by_cases hx1 : x ∈ P1 <;> by_cases hy1 : y ∈ P1
    · simp only [toF, dif_pos hx1, dif_pos hy1] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · by_cases hy2 : y ∈ P2
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        exact (Finset.disjoint_left.mp hdis (hxy ▸ (e1 _).2) (e2 _).2).elim
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        exact (Finset.disjoint_left.mp hdis (e1 _).2 (hxy ▸ (e2 _).2)).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy.symm ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2 <;> by_cases hy2 : y ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy.symm ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective toF ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    change toF i ∈ A
    simp only [toF, dif_pos hmem]
    exact (e1 _).2
  · intro i hlo hhi
    have hn1 : i ∉ P1 := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hmem2 : i ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩
    change toF i ∈ B
    simp only [toF, dif_neg hn1, dif_pos hmem2]
    exact (e2 _).2

private lemma comap_cliqueFree {C : SimpleGraph (Fin 19)} (ht : C.CliqueFree 3)
    (σ : Equiv.Perm (Fin 19)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

private lemma comap_degree {C : SimpleGraph (Fin 19)} (σ : Equiv.Perm (Fin 19)) (v : Fin 19) :
    (C.comap σ).degree v = C.degree (σ v) := by
  let iso : C.comap σ ≃g C := ⟨σ, fun {_ _} => Iff.rfl⟩
  exact (iso.degree_eq v).symm

private lemma comap_no_indep {C : SimpleGraph (Fin 19)} {k : ℕ}
    (hno : ∀ I : Finset (Fin 19), I.card = k → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (σ : Equiv.Perm (Fin 19)) :
    ∀ I : Finset (Fin 19), I.card = k → ¬ (C.comap σ).IsIndepSet (I : Set (Fin 19)) := by
  intro I hI hind
  apply hno (I.map σ.toEmbedding) (by rw [Finset.card_map, hI])
  intro x hx y hy hne hadj
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact hind hu hw (fun h => hne (congrArg σ h)) hadj

/-- A permutation that fixes the labels `0..11` and sends `12..14` into a 3-set of the other labels. -/
private lemma perm_fix_low (K : Finset (Fin 19)) (hK : K.card = 3) (hKlo : ∀ x ∈ K, 12 ≤ x.val) :
    ∃ σ : Equiv.Perm (Fin 19), (∀ i : Fin 19, i.val < 12 → σ i = i) ∧
      (∀ i : Fin 19, 12 ≤ i.val → i.val < 15 → σ i ∈ K) := by
  let o := K.orderEmbOfFin hK
  let g : Fin 19 → Fin 19 := fun x =>
    if x.val < 12 then x else o ⟨(x.val - 12) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hoK : ∀ t, o t ∈ K := fun t => K.orderEmbOfFin_mem hK t
  have hg_lo : ∀ x : Fin 19, x.val < 12 → g x = x := fun x hx => if_pos hx
  have hg_hi : ∀ x : Fin 19, ¬ x.val < 12 → g x ∈ K := fun x hx => by
    simp only [g, if_neg hx]
    exact hoK _
  let p : Fin 19 → Prop := fun x => x.val < 15
  let q : Fin 19 → Prop := fun y => y.val < 12 ∨ y ∈ K
  have hgq : ∀ x, p x → q (g x) := by
    intro x _
    by_cases hx : x.val < 12
    · exact Or.inl ((hg_lo x hx).symm ▸ hx)
    · exact Or.inr (hg_hi x hx)
  let e0 : {x // p x} → {y // q y} := fun x => ⟨g x, hgq x x.2⟩
  have e0inj : Function.Injective e0 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have h : g x = g y := congrArg Subtype.val hxy
    apply Subtype.ext
    change x = y
    by_cases hx12 : x.val < 12 <;> by_cases hy12 : y.val < 12
    · rwa [hg_lo x hx12, hg_lo y hy12] at h
    · have := hKlo _ (hg_hi y hy12)
      rw [← h, hg_lo x hx12] at this
      omega
    · have := hKlo _ (hg_hi x hx12)
      rw [h, hg_lo y hy12] at this
      omega
    · simp only [g, if_neg hx12, if_neg hy12] at h
      have h' := o.injective h
      simp only [Fin.mk.injEq] at h'
      have hx' : x.val < 15 := hx
      have hy' : y.val < 15 := hy
      apply Fin.ext
      omega
  have hcard : Fintype.card {x // p x} = Fintype.card {y // q y} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hlow : (univ.filter fun y : Fin 19 => y.val < 12).card = 12 := by decide
    have hsplit : (univ.filter q) = (univ.filter fun y : Fin 19 => y.val < 12) ∪ K := by
      ext y
      simp [q]
    have hdisj : Disjoint (univ.filter fun y : Fin 19 => y.val < 12) K :=
      Finset.disjoint_left.mpr fun y hy hyK => by
        have := hKlo y hyK
        have := (Finset.mem_filter.mp hy).2
        omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hlow, hK]
    decide
  let e : {x // p x} ≃ {y // q y} :=
    Equiv.ofBijective e0 ((Fintype.bijective_iff_injective_and_card e0).mpr ⟨e0inj, hcard⟩)
  refine ⟨e.extendSubtype, ?_, ?_⟩
  · intro i hi
    rw [Equiv.extendSubtype_apply_of_mem e i (show p i by change i.val < 15; omega)]
    exact hg_lo i hi
  · intro i hlo hhi
    rw [Equiv.extendSubtype_apply_of_mem e i (show p i from hhi)]
    exact hg_hi i (by omega)

private lemma comap_indep_map {C : SimpleGraph (Fin 19)} (σ : Equiv.Perm (Fin 19)) {I : Finset (Fin 19)}
    (h : (C.comap σ).IsIndepSet (I : Set (Fin 19))) :
    C.IsIndepSet ((I.map σ.toEmbedding : Finset (Fin 19)) : Set (Fin 19)) := by
  intro x hx y hy hne hadj
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact h hu hw (fun h => hne (congrArg σ h)) hadj

/-- Case 1: an independent 8-set and a disjoint independent 5-set, normalized as `0..7` and `8..12`;
degree at most 7 and no independent 9-set. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 8 ≤ i.val → i.val < 13 → 8 ≤ j.val → j.val < 13 → ¬ C.Adj i j) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Case 2: no independent 8-set has a disjoint independent 5-set beside it; the parent's independent
8-set `0..7` and 4-set `8..11`, and an independent 3-set `12..14`; degree at most 7, no independent 9-set. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 8 ≤ i.val → i.val < 12 → 8 ≤ j.val → j.val < 12 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 12 ≤ i.val → i.val < 15 → 12 ≤ j.val → j.val < 15 → ¬ C.Adj i j) →
    (∀ S T : Finset (Fin 19), S.card = 8 → T.card = 5 → Disjoint S T →
      C.IsIndepSet (S : Set (Fin 19)) → ¬ C.IsIndepSet (T : Set (Fin 19))) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 C ht hdeg hno9 h07 h811
  by_cases hp : ∃ S T : Finset (Fin 19), S.card = 8 ∧ T.card = 5 ∧ Disjoint S T ∧
      C.IsIndepSet (S : Set (Fin 19)) ∧ C.IsIndepSet (T : Set (Fin 19))
  · obtain ⟨S, T, hS, hT, hdis, hSind, hTind⟩ := hp
    obtain ⟨σ, hσS, hσT⟩ := perm_from_disjoint_sets (by decide : 8 + 5 ≤ 19) S T hS hT hdis
    apply relabel_found σ
    apply h1 (C.comap σ) (comap_cliqueFree ht σ)
      (fun v => (comap_degree σ v).le.trans (hdeg (σ v)))
      (comap_no_indep hno9 σ)
    · intro i j hi hj hadj
      exact hSind (hσS i hi) (hσS j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
    · intro i j hi1 hi2 hj1 hj2 hadj
      exact hTind (hσT i hi1 hi2) (hσT j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
  push Not at hp
  let W : Finset (Fin 19) := univ.filter fun x : Fin 19 => 12 ≤ x.val
  have hW : 6 ≤ W.card := by decide
  obtain ⟨K, hKW, hK3, hKind⟩ := exists_indep_three C ht W hW
  obtain ⟨σ, hσlo, hσK⟩ := perm_fix_low K hK3 (fun x hx => (Finset.mem_filter.mp (hKW hx)).2)
  apply relabel_found σ
  apply h2 (C.comap σ) (comap_cliqueFree ht σ)
    (fun v => (comap_degree σ v).le.trans (hdeg (σ v)))
    (comap_no_indep hno9 σ)
  · intro i j hi hj
    change ¬ C.Adj (σ i) (σ j)
    rw [hσlo i (by omega), hσlo j (by omega)]
    exact h07 i j hi hj
  · intro i j hi1 hi2 hj1 hj2
    change ¬ C.Adj (σ i) (σ j)
    rw [hσlo i hi2, hσlo j hj2]
    exact h811 i j hi1 hi2 hj1 hj2
  · intro i j hi1 hi2 hj1 hj2 hadj
    exact hKind (hσK i hi1 hi2) (hσK j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
  · intro S T hS hT hdis hSind hTind
    exact hp (S.map σ.toEmbedding) (T.map σ.toEmbedding) (by rw [Finset.card_map, hS])
      (by rw [Finset.card_map, hT]) ((Finset.disjoint_map _).mpr hdis)
      (comap_indep_map σ hSind) (comap_indep_map σ hTind)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
