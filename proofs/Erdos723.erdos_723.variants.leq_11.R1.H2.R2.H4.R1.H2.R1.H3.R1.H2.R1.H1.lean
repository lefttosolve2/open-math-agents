import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! Normalize nineteen-column weight-19 support patterns containing a four-element support and no triples. -/

namespace Erdos723Weight19FourSupport

open Finset

private def mapFinset {α : Type*} (e : α ≃ α) : Finset α ≃ Finset α where
  toFun s := s.map e.toEmbedding
  invFun s := s.map e.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv s := by ext x; simp

private lemma exists_perm_map_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (hcard : A.card = B.card) :
    ∃ e : Equiv.Perm α, A.map e.toEmbedding = B := by
  classical
  have e1 : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simp [hcard])
  have e2 : ↥Aᶜ ≃ ↥Bᶜ := Fintype.equivOfCardEq (by simp [hcard])
  let toFun (x : α) : α :=
    if h : x ∈ A then (e1 ⟨x, h⟩).val else (e2 ⟨x, Finset.mem_compl.mpr h⟩).val
  let invFun (y : α) : α :=
    if h : y ∈ B then (e1.symm ⟨y, h⟩).val else (e2.symm ⟨y, Finset.mem_compl.mpr h⟩).val
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : x ∈ A
    · have hmem : (e1 ⟨x, hx⟩).val ∈ B := (e1 ⟨x, hx⟩).property
      simp [toFun, invFun, hx, hmem]
    · have hnot : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val ∉ B :=
        Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).property
      simp [toFun, invFun, hx, hnot]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    by_cases hy : y ∈ B
    · have hmem : (e1.symm ⟨y, hy⟩).val ∈ A := (e1.symm ⟨y, hy⟩).property
      simp [toFun, invFun, hy, hmem]
    · have hnot : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val ∉ A :=
        Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).property
      simp [toFun, invFun, hy, hnot]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
  ext y
  simp only [Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [toFun, dif_pos hx]
    exact (e1 ⟨x, hx⟩).property
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
    simp [toFun, (e1.symm ⟨y, hy⟩).property]

private lemma exists_perm_of_count_eq {α : Type*} [DecidableEq α] {n : ℕ}
    (f g : Fin n → α)
    (hcount : ∀ x : α,
      (Finset.univ.filter fun p => f p = x).card = (Finset.univ.filter fun p => g p = x).card) :
    ∃ π : Equiv.Perm (Fin n), ∀ p, f (π p) = g p := by
  classical
  let ef (x : α) : {p : Fin n // g p = x} ≃ {p : Fin n // f p = x} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]
      exact (hcount x).symm)
  let toFun (p : Fin n) : Fin n := (ef (g p) ⟨p, rfl⟩).val
  let invFun (q : Fin n) : Fin n := ((ef (f q)).symm ⟨q, rfl⟩).val
  have hfg (p : Fin n) : f (toFun p) = g p := (ef (g p) ⟨p, rfl⟩).property
  have hgf (q : Fin n) : g (invFun q) = f q := ((ef (f q)).symm ⟨q, rfl⟩).property
  have hsymm_cast : ∀ {x y : α} (h : x = y) (a : {q : Fin n // f q = x}),
      ((ef x).symm a).val = ((ef y).symm ⟨a.val, h ▸ a.property⟩).val := by
    rintro x _ rfl a
    rfl
  have hto_cast : ∀ {x y : α} (h : x = y) (a : {p : Fin n // g p = x}),
      (ef x a).val = (ef y ⟨a.val, h ▸ a.property⟩).val := by
    rintro x _ rfl a
    rfl
  have hleft : Function.LeftInverse invFun toFun := by
    intro p
    change ((ef (f (toFun p))).symm ⟨toFun p, rfl⟩).val = p
    rw [hsymm_cast (hfg p)]
    have heq : (⟨toFun p, hfg p⟩ : {q : Fin n // f q = g p}) = ef (g p) ⟨p, rfl⟩ :=
      Subtype.ext rfl
    rw [heq, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro q
    change (ef (g (invFun q)) ⟨invFun q, rfl⟩).val = q
    rw [hto_cast (hgf q)]
    have heq : (⟨invFun q, hgf q⟩ : {p : Fin n // g p = f q}) = (ef (f q)).symm ⟨q, rfl⟩ :=
      Subtype.ext rfl
    rw [heq, Equiv.apply_symm_apply]
  exact ⟨⟨toFun, invFun, hleft, hright⟩, hfg⟩

private def U0 : Finset (Fin 6) := {0, 1, 2, 3}

private def E0 : Finset (Finset (Fin 6)) :=
  (Finset.univ : Finset (Fin 6)).powersetCard 2 \ U0.powersetCard 2

private def F0 : Finset (Finset (Fin 6)) := insert U0 E0

private def F1 : Finset (Finset (Fin 6)) := insert U0 (E0.erase (Finset.univ \ U0))

private def D (i : Fin 2) (p : Fin 19) : Finset (Fin 6) :=
  ((([[[0, 1, 2, 3], [0, 4], [0, 5], [1, 4], [1, 5], [2, 4], [2, 5], [3, 4], [3, 5], [4, 5],
       [0], [0], [1], [1], [2], [2], [3], [3], []],
      [[0, 1, 2, 3], [0, 4], [0, 5], [1, 4], [1, 5], [2, 4], [2, 5], [3, 4], [3, 5],
       [0], [0], [1], [1], [2], [2], [3], [3], [4], [5]]] : List (List (List (Fin 6))))[i.val]!)[p.val]!).toFinset

private lemma card_U0 : U0.card = 4 := by decide

private lemma card_E0 : E0.card = 9 := by decide

private lemma compl_U0_mem_E0 : (Finset.univ \ U0) ∈ E0 := by decide

private lemma count_D0 (S : Finset (Fin 6)) :
    (Finset.univ.filter fun p : Fin 19 => D 0 p = S).card =
      if 2 ≤ S.card then (if S ∈ F0 then 1 else 0)
      else if S.card = 1 then 5 - (F0.filter fun T => S ⊆ T).card
      else 19 - F0.card - ∑ a : Fin 6, (5 - (F0.filter fun T => a ∈ T).card) := by
  revert S
  decide +kernel

private lemma count_D1 (S : Finset (Fin 6)) :
    (Finset.univ.filter fun p : Fin 19 => D 1 p = S).card =
      if 2 ≤ S.card then (if S ∈ F1 then 1 else 0)
      else if S.card = 1 then 5 - (F1.filter fun T => S ⊆ T).card
      else 19 - F1.card - ∑ a : Fin 6, (5 - (F1.filter fun T => a ∈ T).card) := by
  revert S
  decide +kernel

private lemma count_formula (C' : Fin 19 → Finset (Fin 6))
    (hinter : ∀ p q, p ≠ q → (C' p ∩ C' q).card ≤ 1)
    (hdeg : ∀ a : Fin 6, (Finset.univ.filter fun p => a ∈ C' p).card = 5)
    (F' : Finset (Finset (Fin 6)))
    (hF' : F' = (Finset.univ.filter fun p => 2 ≤ (C' p).card).image C')
    (S : Finset (Fin 6)) :
    (Finset.univ.filter fun p : Fin 19 => C' p = S).card =
      if 2 ≤ S.card then (if S ∈ F' then 1 else 0)
      else if S.card = 1 then 5 - (F'.filter fun T => S ⊆ T).card
      else 19 - F'.card - ∑ a : Fin 6, (5 - (F'.filter fun T => a ∈ T).card) := by
  have hge2_inj : ∀ p q : Fin 19, 2 ≤ (C' p).card → C' p = C' q → p = q := by
    intro p q hp heq
    by_contra hne
    have hle := hinter p q hne
    rw [heq, Finset.inter_self] at hle
    rw [heq] at hp
    omega
  have hge2_count : ∀ T : Finset (Fin 6), 2 ≤ T.card →
      (Finset.univ.filter fun p : Fin 19 => C' p = T).card = if T ∈ F' then 1 else 0 := by
    intro T hT
    by_cases hmem : T ∈ F'
    · rw [if_pos hmem, hF'] at *
      obtain ⟨p0, hp0, hCp0⟩ := Finset.mem_image.mp hmem
      have hset : (Finset.univ.filter fun p : Fin 19 => C' p = T) = {p0} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hCp
          exact hge2_inj p p0 (by rw [hCp]; exact hT) (hCp.trans hCp0.symm)
        · rintro rfl
          exact hCp0
      rw [hset, Finset.card_singleton]
    · rw [if_neg hmem]
      apply Finset.card_eq_zero.mpr
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hCp
      apply hmem
      rw [hF']
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by rw [hCp]; exact hT⟩, hCp⟩
  have hsing_count : ∀ a : Fin 6,
      (Finset.univ.filter fun p : Fin 19 => C' p = {a}).card =
        5 - (F'.filter fun T => a ∈ T).card := by
    intro a
    let A := Finset.univ.filter fun p : Fin 19 => a ∈ C' p
    let A1 := A.filter fun p => (C' p).card = 1
    let A2 := A.filter fun p => 2 ≤ (C' p).card
    have hdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have hunion : A1 ∪ A2 = A := by
      ext p
      simp only [A1, A2, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha
        have hpos : 0 < (C' p).card := Finset.card_pos.mpr ⟨a, ha⟩
        by_cases h1 : (C' p).card = 1
        · exact Or.inl ⟨ha, h1⟩
        · exact Or.inr ⟨ha, by omega⟩
    have hA1 : A1 = Finset.univ.filter fun p : Fin 19 => C' p = {a} := by
      ext p
      simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha, h1⟩
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
        rw [hb] at ha ⊢
        simp only [Finset.mem_singleton] at ha
        rw [ha]
      · intro h
        rw [h]
        simp
    have hA2_img : A2.image C' = F'.filter fun T => a ∈ T := by
      ext T
      simp only [A2, A, hF', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, ⟨ha, h2⟩, rfl⟩
        exact ⟨⟨p, h2, rfl⟩, ha⟩
      · rintro ⟨⟨p, h2, rfl⟩, ha⟩
        exact ⟨p, ⟨ha, h2⟩, rfl⟩
    have hA2_card : A2.card = (F'.filter fun T => a ∈ T).card := by
      rw [← hA2_img]
      refine (Finset.card_image_of_injOn ?_).symm
      intro p hp q hq heq
      exact hge2_inj p q (Finset.mem_filter.mp hp).2 heq
    have hsum : A1.card + A2.card = 5 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact hdeg a
    rw [← hA1, ← hA2_card]
    omega
  by_cases h2 : 2 ≤ S.card
  · rw [if_pos h2]
    exact hge2_count S h2
  · rw [if_neg h2]
    by_cases h1 : S.card = 1
    · rw [if_pos h1]
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      simpa only [Finset.singleton_subset_iff] using hsing_count a
    · rw [if_neg h1]
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      let B0 := Finset.univ.filter fun p : Fin 19 => (C' p).card = 0
      let B1 := Finset.univ.filter fun p : Fin 19 => (C' p).card = 1
      let B2 := Finset.univ.filter fun p : Fin 19 => 2 ≤ (C' p).card
      have hB0 : B0 = Finset.univ.filter fun p : Fin 19 => C' p = ∅ := by
        ext p
        simp [B0, Finset.card_eq_zero]
      have hB2_card : B2.card = F'.card := by
        rw [hF']
        refine (Finset.card_image_of_injOn ?_).symm
        intro p hp q hq heq
        exact hge2_inj p q (Finset.mem_filter.mp hp).2 heq
      have hB1_card : B1.card = ∑ a : Fin 6, (Finset.univ.filter fun p : Fin 19 => C' p = {a}).card := by
        have hbiU : B1 = Finset.univ.biUnion (fun a : Fin 6 => Finset.univ.filter fun p : Fin 19 => C' p = {a}) := by
          ext p
          simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro hc
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
            exact ⟨a, ha⟩
          · rintro ⟨a, ha⟩
            rw [ha, Finset.card_singleton]
        rw [hbiU, Finset.card_biUnion]
        intro a _ b _ hab
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpa hpb
        have ha : C' p = {a} := (Finset.mem_filter.mp hpa).2
        have hb : C' p = {b} := (Finset.mem_filter.mp hpb).2
        exact hab (Finset.singleton_injective (ha.symm.trans hb))
      have hd01 : Disjoint B0 B1 := by
        rw [Finset.disjoint_left]; intro p h0 h1
        have := (Finset.mem_filter.mp h0).2
        have := (Finset.mem_filter.mp h1).2
        omega
      have hd01_2 : Disjoint (B0 ∪ B1) B2 := by
        rw [Finset.disjoint_left]; intro p h01 h2'
        have h2v := (Finset.mem_filter.mp h2').2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp h1).2; omega
      have hall : (B0 ∪ B1) ∪ B2 = (Finset.univ : Finset (Fin 19)) := by
        ext p
        simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      have htot : B0.card + B1.card + B2.card = 19 := by
        calc B0.card + B1.card + B2.card
            = ((B0 ∪ B1) ∪ B2).card := by
              rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01]
          _ = (Finset.univ : Finset (Fin 19)).card := congrArg Finset.card hall
          _ = 19 := by decide
      rw [← hB0]
      have hsum_eq : ∑ a : Fin 6, (5 - (F'.filter fun T => a ∈ T).card) = B1.card := by
        rw [hB1_card]
        refine Finset.sum_congr rfl fun a _ => (hsing_count a).symm
      rw [hsum_eq, ← hB2_card]
      omega

end Erdos723Weight19FourSupport

theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro C hinter hdeg hle4 F P U hUF hUcard E hno3 hdiff hnot8
  obtain ⟨e, heU⟩ := Erdos723Weight19FourSupport.exists_perm_map_eq
    U Erdos723Weight19FourSupport.U0 (hUcard.trans Erdos723Weight19FourSupport.card_U0.symm)
  let C' (p : Fin 19) : Finset (Fin 6) := (C p).map e.toEmbedding
  let f1 := Erdos723Weight19FourSupport.mapFinset e
  have hinter' : ∀ p q, p ≠ q → (C' p ∩ C' q).card ≤ 1 := by
    intro p q hne
    have hmap : C' p ∩ C' q = (C p ∩ C q).map e.toEmbedding := by
      ext y
      simp only [C', Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, hx2eq⟩⟩
        have hx : x2 = x1 := e.injective hx2eq
        exact ⟨x1, ⟨hx1, hx ▸ hx2⟩, rfl⟩
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rw [hmap, Finset.card_map]
    exact hinter p q hne
  have hdeg' : ∀ a : Fin 6, (Finset.univ.filter fun p => a ∈ C' p).card = 5 := by
    intro a
    have hfilt : (Finset.univ.filter fun p => a ∈ C' p) =
        (Finset.univ.filter fun p => e.symm a ∈ C p) := by
      ext p
      simp only [C', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [hfilt]
    exact hdeg (e.symm a)
  have hle4' : ∀ p, (C' p).card ≤ 4 := by
    intro p
    simpa [C'] using hle4 p
  let F' := (Finset.univ.filter fun p => 2 ≤ (C' p).card).image C'
  let P' := F'.filter fun T => T.card = 2
  have hF'_eq : F' = F.map f1.toEmbedding := by
    ext T
    simp only [F', F, C', f1, Erdos723Weight19FourSupport.mapFinset, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.toEmbedding_apply,
      Equiv.coe_fn_mk, Finset.card_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨C p, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨S, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hP'_eq : P' = P.map f1.toEmbedding := by
    ext T
    simp only [P', P, hF'_eq, f1, Erdos723Weight19FourSupport.mapFinset, Finset.mem_filter,
      Finset.mem_map, Equiv.toEmbedding_apply, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨S, hSF, rfl⟩, hcard⟩
      exact ⟨S, ⟨hSF, by simpa using hcard⟩, rfl⟩
    · rintro ⟨S, ⟨hSF, hcard⟩, rfl⟩
      exact ⟨⟨S, hSF, rfl⟩, by simpa using hcard⟩
  have hE0_eq : Erdos723Weight19FourSupport.E0 = E.map f1.toEmbedding := by
    ext T
    simp only [Erdos723Weight19FourSupport.E0, E, f1, Erdos723Weight19FourSupport.mapFinset,
      Finset.mem_sdiff, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_map, Equiv.toEmbedding_apply, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hT2, hnotU0⟩
      refine ⟨T.map e.symm.toEmbedding, ⟨by simp [hT2], ?_⟩, by ext x; simp⟩
      rintro ⟨hsub, _⟩
      apply hnotU0
      refine ⟨?_, hT2⟩
      intro y hy
      rw [← heU]
      exact Finset.mem_map.mpr ⟨e.symm y, hsub (Finset.mem_map_equiv.mpr (by simpa using hy)), by simp⟩
    · rintro ⟨S, ⟨hS2, hnotU⟩, rfl⟩
      refine ⟨by simp [hS2], ?_⟩
      rintro ⟨hsub, _⟩
      apply hnotU
      refine ⟨?_, hS2⟩
      intro x hx
      have h1 : e x ∈ U.map e.toEmbedding := heU ▸ hsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      obtain ⟨x', hx', hx'eq⟩ := Finset.mem_map.mp h1
      exact (e.injective hx'eq) ▸ hx'
  have hU0_mem : Erdos723Weight19FourSupport.U0 ∈ F' := by
    rw [hF'_eq]
    exact Finset.mem_map.mpr ⟨U, hUF, heU⟩
  have hno3' : ∀ T ∈ F', T.card ≠ 3 := by
    intro T hT
    rw [hF'_eq] at hT
    obtain ⟨S, hSF, rfl⟩ := Finset.mem_map.mp hT
    simpa [f1, Erdos723Weight19FourSupport.mapFinset] using hno3 S hSF
  have hdiff' : (Erdos723Weight19FourSupport.E0 \ P').card ≤ 1 := by
    have hsdiff : Erdos723Weight19FourSupport.E0 \ P' = (E \ P).map f1.toEmbedding := by
      ext T
      rw [hE0_eq, hP'_eq]
      simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨⟨S, hSE, rfl⟩, hnotP⟩
        exact ⟨S, ⟨hSE, fun hSP => hnotP ⟨S, hSP, rfl⟩⟩, rfl⟩
      · rintro ⟨S, ⟨hSE, hnotP⟩, rfl⟩
        exact ⟨⟨S, hSE, rfl⟩, fun ⟨S', hS'P, hEq⟩ => hnotP ((f1.injective hEq) ▸ hS'P)⟩
    rw [hsdiff, Finset.card_map]
    exact hdiff
  have hnot8' : P'.card ≠ 8 ∨ (Finset.univ \ Erdos723Weight19FourSupport.U0) ∉ P' := by
    rcases hnot8 with h | h
    · left
      rw [hP'_eq, Finset.card_map]
      exact h
    · right
      rw [hP'_eq]
      intro hmem
      obtain ⟨S, hSP, hSe⟩ := Finset.mem_map.mp hmem
      apply h
      have hSeq : S = Finset.univ \ U := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        have h1 : e x ∈ S.map e.toEmbedding ↔ e x ∈ Finset.univ \ Erdos723Weight19FourSupport.U0 := by
          rw [show S.map e.toEmbedding = Finset.univ \ Erdos723Weight19FourSupport.U0 from hSe]
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1
        constructor
        · intro hx hxU
          exact (h1.mp ⟨x, hx, rfl⟩) (heU ▸ Finset.mem_map.mpr ⟨x, hxU, rfl⟩)
        · intro hnotU
          have henot : e x ∉ Erdos723Weight19FourSupport.U0 := by
            rw [← heU]
            intro hmemU
            obtain ⟨x', hx', hx'eq⟩ := Finset.mem_map.mp hmemU
            exact hnotU ((e.injective hx'eq) ▸ hx')
          obtain ⟨x', hx', hx'eq⟩ := h1.mpr henot
          exact (e.injective hx'eq) ▸ hx'
      exact hSeq ▸ hSP
  have hP'_sub_E0 : P' ⊆ Erdos723Weight19FourSupport.E0 := by
    intro T hT
    have hTF : T ∈ F' := (Finset.mem_filter.mp hT).1
    have hT2 : T.card = 2 := (Finset.mem_filter.mp hT).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT2⟩, ?_⟩
    intro hTU0
    have hsub : T ⊆ Erdos723Weight19FourSupport.U0 := (Finset.mem_powersetCard.mp hTU0).1
    obtain ⟨p, _, hCp⟩ := Finset.mem_image.mp hTF
    obtain ⟨q, _, hCq⟩ := Finset.mem_image.mp hU0_mem
    have hpq : p ≠ q := by
      intro heq
      have hcardEq : T.card = Erdos723Weight19FourSupport.U0.card := by rw [← hCp, heq, hCq]
      rw [hT2, Erdos723Weight19FourSupport.card_U0] at hcardEq
      omega
    have hinter_le := hinter' p q hpq
    rw [hCp, hCq, Finset.inter_eq_left.mpr hsub, hT2] at hinter_le
    omega
  have hF'_split : F' = insert Erdos723Weight19FourSupport.U0 P' := by
    ext T
    simp only [Finset.mem_insert]
    constructor
    · intro hTF
      by_cases hTU : T = Erdos723Weight19FourSupport.U0
      · exact Or.inl hTU
      · right
        obtain ⟨p, hp, hCp⟩ := Finset.mem_image.mp hTF
        have hge2 : 2 ≤ T.card := hCp ▸ (Finset.mem_filter.mp hp).2
        have hle4T : T.card ≤ 4 := hCp ▸ hle4' p
        have hne3 : T.card ≠ 3 := hno3' T hTF
        have hne4 : T.card ≠ 4 := by
          intro hT4
          obtain ⟨q, _, hCq⟩ := Finset.mem_image.mp hU0_mem
          have hpq : p ≠ q := fun heq => hTU (hCp.symm.trans (heq ▸ hCq))
          have hle1 := hinter' p q hpq
          rw [hCp, hCq] at hle1
          have hun : (T ∪ Erdos723Weight19FourSupport.U0).card ≤ 6 := by
            simpa using Finset.card_le_univ (T ∪ Erdos723Weight19FourSupport.U0)
          have hiu := Finset.card_union_add_card_inter T Erdos723Weight19FourSupport.U0
          rw [hT4, Erdos723Weight19FourSupport.card_U0] at hiu
          omega
        exact Finset.mem_filter.mpr ⟨hTF, by omega⟩
    · rintro (rfl | hTP)
      · exact hU0_mem
      · exact (Finset.mem_filter.mp hTP).1
  have hsum_E0 : (Erdos723Weight19FourSupport.E0 \ P').card + P'.card = 9 := by
    have h := Finset.card_sdiff_add_card_eq_card hP'_sub_E0
    rw [Erdos723Weight19FourSupport.card_E0] at h
    exact h
  by_cases h0 : (Erdos723Weight19FourSupport.E0 \ P').card = 0
  · have hPE0 : P' = Erdos723Weight19FourSupport.E0 := by
      have hemp : Erdos723Weight19FourSupport.E0 \ P' = ∅ := Finset.card_eq_zero.mp h0
      exact Finset.Subset.antisymm hP'_sub_E0 (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hF'0 : F' = Erdos723Weight19FourSupport.F0 := by
      rw [hF'_split, hPE0, Erdos723Weight19FourSupport.F0]
    have hcounts : ∀ S : Finset (Fin 6),
        (Finset.univ.filter fun p : Fin 19 => C' p = S).card =
          (Finset.univ.filter fun p : Fin 19 => Erdos723Weight19FourSupport.D 0 p = S).card := by
      intro S
      rw [Erdos723Weight19FourSupport.count_formula C' hinter' hdeg' F' rfl S,
        hF'0, Erdos723Weight19FourSupport.count_D0 S]
    obtain ⟨π, hπ⟩ := Erdos723Weight19FourSupport.exists_perm_of_count_eq C'
      (Erdos723Weight19FourSupport.D 0) hcounts
    exact ⟨0, e, π, hπ⟩
  · have hP8 : P'.card = 8 := by omega
    have hnotC : (Finset.univ \ Erdos723Weight19FourSupport.U0) ∉ P' := by
      rcases hnot8' with h | h
      · exact False.elim (h hP8)
      · exact h
    have hP'_sub_er : P' ⊆ Erdos723Weight19FourSupport.E0.erase (Finset.univ \ Erdos723Weight19FourSupport.U0) :=
      Finset.subset_erase.mpr ⟨hP'_sub_E0, hnotC⟩
    have her_card : (Erdos723Weight19FourSupport.E0.erase (Finset.univ \ Erdos723Weight19FourSupport.U0)).card = 8 := by
      rw [Finset.card_erase_of_mem Erdos723Weight19FourSupport.compl_U0_mem_E0,
        Erdos723Weight19FourSupport.card_E0]
    have hPE1 : P' = Erdos723Weight19FourSupport.E0.erase (Finset.univ \ Erdos723Weight19FourSupport.U0) :=
      Finset.eq_of_subset_of_card_le hP'_sub_er (by omega)
    have hF'1 : F' = Erdos723Weight19FourSupport.F1 := by
      rw [hF'_split, hPE1, Erdos723Weight19FourSupport.F1]
    have hcounts : ∀ S : Finset (Fin 6),
        (Finset.univ.filter fun p : Fin 19 => C' p = S).card =
          (Finset.univ.filter fun p : Fin 19 => Erdos723Weight19FourSupport.D 1 p = S).card := by
      intro S
      rw [Erdos723Weight19FourSupport.count_formula C' hinter' hdeg' F' rfl S,
        hF'1, Erdos723Weight19FourSupport.count_D1 S]
    obtain ⟨π, hπ⟩ := Erdos723Weight19FourSupport.exists_perm_of_count_eq C'
      (Erdos723Weight19FourSupport.D 1) hcounts
    exact ⟨1, e, π, hπ⟩
