import OMAReductions.R_opg_linial_berge_path_partition_duality_R1
import Mathlib

/-!
Take a longest directed path and use singleton paths for the remaining
vertices. Every outside vertex has a nonneighbor on the path, since otherwise
it can be inserted. When the outside is independent, a set of at most `k`
path vertices witnessing these nonadjacencies suffices to color the outside
and `min k` of the path vertices with `k` colors. Such a set is automatic when
there are at most `k` outside vertices.
-/

namespace OMA.R_opg_linial_berge_path_partition_duality_R1_H2_R1

open OMA.S_opg_linial_berge_path_partition_duality Finset

private def Longest {V : Type} (D : Digraph V) {m : ℕ} (q : Fin (m + 1) → V) : Prop :=
  IsDirectedPath D q ∧ ∀ (l : ℕ) (p : Fin (l + 1) → V), IsDirectedPath D p → l ≤ m

private noncomputable def outside {V : Type} [Fintype V] {m : ℕ} (q : Fin (m + 1) → V) : Finset V :=
  open scoped Classical in univ \ univ.image q

private lemma mem_outside {V : Type} [Fintype V] {m : ℕ} {q : Fin (m + 1) → V} {v : V} :
    v ∈ outside q ↔ ∀ i, q i ≠ v := by
  classical
  simp [outside]

private def GoodPartition {V : Type} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
    (∀ j, IsDirectedPath D (p j)) ∧
    (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
    ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
      ∑ j, min (len j + 1) k ≤ S.card

private lemma singleton_path {V : Type} (D : Digraph V) (v : V) :
    IsDirectedPath (ℓ := 0) D (fun _ => v) := by
  refine ⟨?_, Fin.elim0⟩
  intro a b _
  exact Fin.ext ((Nat.lt_one_iff.mp a.isLt).trans (Nat.lt_one_iff.mp b.isLt).symm)

private lemma longest_exists {V : Type} [Fintype V] (D : Digraph V) (v : V) :
    ∃ (m : ℕ) (q : Fin (m + 1) → V), Longest D q := by
  classical
  let P (l : ℕ) := ∃ p : Fin (l + 1) → V, IsDirectedPath D p
  have hzero : P 0 := ⟨fun _ => v, singleton_path D v⟩
  let m := Nat.findGreatest P (Fintype.card V)
  obtain ⟨q, hq⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) hzero
  refine ⟨m, q, hq, ?_⟩
  intro l p hp
  have hcard := Fintype.card_le_of_injective p hp.1
  rw [Fintype.card_fin] at hcard
  exact Nat.le_findGreatest (show l ≤ Fintype.card V by omega) (show P l from ⟨p, hp⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/744d4e54bbc05420a120019997e6cf9f01b04add/reductions/opg-linial-berge-path-partition-duality.R1.lean#L126-L235 (via LTS Wiki)
private lemma insert_of_adjacent {V : Type} (D : Digraph V) {m : ℕ}
    (q : Fin (m + 1) → V) (hq : IsDirectedPath D q) (v : V)
    (hv : ∀ i, q i ≠ v) (hnear : ∀ i, D.Adj (q i) v ∨ D.Adj v (q i)) :
    ∃ p : Fin (m + 2) → V, IsDirectedPath D p := by
  classical
  let P (j : ℕ) := ∀ hj : j < m + 1, D.Adj v (q ⟨j, hj⟩)
  have hex : ∃ j, P j := ⟨m + 1, fun hj => (lt_irrefl _ hj).elim⟩
  let t := Nat.find hex
  have ht : t ≤ m + 1 := Nat.find_min' hex (show P (m + 1) from fun hj => (lt_irrefl _ hj).elim)
  let cut : Fin (m + 2) := ⟨t, by omega⟩
  let p : Fin (m + 2) → V := cut.insertNth v q
  have atCut : p cut = v := Fin.insertNth_apply_same _ _ _
  have atOther (j : Fin (m + 1)) : p (cut.succAbove j) = q j :=
    Fin.insertNth_apply_succAbove _ _ _ _
  have before (j : Fin (m + 2)) (hj : j.val < t) : p j = q ⟨j.val, by omega⟩ := by
    let a : Fin (m + 1) := ⟨j.val, by omega⟩
    have h : cut.succAbove a = j := by
      rw [Fin.succAbove_of_castSucc_lt cut a hj]
      exact Fin.ext rfl
    exact (congrArg p h.symm).trans (atOther a)
  have after (j : Fin (m + 2)) (hj : t < j.val) : p j = q ⟨j.val - 1, by omega⟩ := by
    let a : Fin (m + 1) := ⟨j.val - 1, by omega⟩
    have hle : cut ≤ a.castSucc := by
      change t ≤ j.val - 1
      omega
    have h : cut.succAbove a = j := by
      rw [Fin.succAbove_of_le_castSucc cut a hle]
      apply Fin.ext
      change j.val - 1 + 1 = j.val
      omega
    exact (congrArg p h.symm).trans (atOther a)
  refine ⟨p, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = cut
    · subst i
      by_contra hne
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      exact hv b ((atOther b).symm.trans (hij.symm.trans atCut))
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
      by_cases hj : j = cut
      · subst j
        exact (hv a ((atOther a).symm.trans (hij.trans atCut))).elim
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrArg cut.succAbove (hq.1 ((atOther a).symm.trans (hij.trans (atOther b))))
  · intro i
    have hvcs : i.castSucc.val = i.val := rfl
    have hvs : i.succ.val = i.val + 1 := rfl
    rcases lt_trichotomy i.val t with hi | hi | hi
    · rw [before _ (by omega)]
      by_cases hnext : i.val + 1 < t
      · rw [before _ (by omega)]
        exact hq.2 ⟨i.val, by omega⟩
      · have heq : i.succ = cut := Fin.ext (by change i.val + 1 = t; omega)
        rw [heq, atCut]
        have hn : ¬ D.Adj v (q ⟨i.val, by omega⟩) := by
          intro ha
          exact Nat.find_min hex hi (fun _ => ha)
        exact (hnear ⟨i.val, by omega⟩).resolve_right hn
    · have heq : i.castSucc = cut := Fin.ext hi
      rw [heq, atCut, after _ (by omega)]
      have heq' : (⟨i.succ.val - 1, by omega⟩ : Fin (m + 1)) = ⟨t, by omega⟩ :=
        Fin.ext (by change i.succ.val - 1 = t; omega)
      rw [heq']
      exact Nat.find_spec hex (by omega)
    · rw [after _ (by omega), after _ (by omega)]
      let a : Fin m := ⟨i.val - 1, by omega⟩
      have h1 : (⟨i.castSucc.val - 1, by omega⟩ : Fin (m + 1)) = a.castSucc := rfl
      have h2 : (⟨i.succ.val - 1, by omega⟩ : Fin (m + 1)) = a.succ := by
        apply Fin.ext
        change i.val + 1 - 1 = i.val - 1 + 1
        omega
      rw [h1, h2]
      exact hq.2 a

private def IndependentOutside {V : Type} [Fintype V] (D : Digraph V) {m : ℕ}
    (q : Fin (m + 1) → V) : Prop :=
  ∀ u ∈ outside q, ∀ v ∈ outside q, ¬ D.Adj u v

private def WitnessSet {V : Type} [Fintype V] (D : Digraph V) {m : ℕ}
    (q : Fin (m + 1) → V) (k : ℕ) : Prop :=
  ∃ A : Finset (Fin (m + 1)), A.card ≤ k ∧
    ∀ v ∈ outside q, ∃ i ∈ A, ¬ D.Adj (q i) v ∧ ¬ D.Adj v (q i)

private lemma small_outside_witness {V : Type} [Fintype V] (D : Digraph V) {m k : ℕ}
    (q : Fin (m + 1) → V) (hq : Longest D q) (hsmall : (outside q).card ≤ k) :
    WitnessSet D q k := by
  classical
  have ht (v : outside q) : ∃ i, ¬ D.Adj (q i) v.val ∧ ¬ D.Adj v.val (q i) := by
    by_contra! hc
    have hnear (i : Fin (m + 1)) : D.Adj (q i) v.val ∨ D.Adj v.val (q i) := by
      by_cases ha : D.Adj (q i) v.val
      · exact Or.inl ha
      · exact Or.inr (hc i ha)
    obtain ⟨p, hp⟩ := insert_of_adjacent D q hq.1 v.val (mem_outside.mp v.property) hnear
    have := hq.2 (m + 1) p hp
    omega
  choose f hf using ht
  refine ⟨univ.image f, card_image_le.trans ?_, ?_⟩
  · simpa using hsmall
  · intro v hv
    exact ⟨f ⟨v, hv⟩, mem_image_of_mem f (mem_univ _), hf ⟨v, hv⟩⟩

private lemma path_and_singletons {V : Type} [Fintype V] (D : Digraph V) {m k : ℕ}
    (q : Fin (m + 1) → V) (hq : IsDirectedPath D q) (hk : 0 < k)
    (S : Finset V) (c : V → Fin k) (hc : IsProperOn D S c)
    (hsize : min (m + 1) k + (outside q).card ≤ S.card) : GoodPartition D k := by
  classical
  let C := outside q
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let len : Fin (C.card + 1) → ℕ := Fin.cases m (fun _ => 0)
  let p : ∀ j, Fin (len j + 1) → V := Fin.cases q (fun j _ => (e j).val)
  have hpath : ∀ j, IsDirectedPath D (p j) := by
    refine Fin.cases ?_ (fun j => ?_)
    · exact hq
    · exact singleton_path D (e j).val
  have hcover (v : V) : ∃ x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v := by
    by_cases hv : v ∈ C
    · exact ⟨⟨(e.symm ⟨v, hv⟩).succ, 0⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
    · have hex : ∃ i, q i = v := by simpa [C, mem_outside] using hv
      obtain ⟨i, rfl⟩ := hex
      exact ⟨⟨0, i⟩, rfl⟩
  have hinj : Function.Injective (fun x : (Σ j, Fin (len j + 1)) => p x.1 x.2) := by
    intro ⟨i, a⟩ ⟨j, b⟩ h
    revert a h
    refine Fin.cases ?_ (fun i => ?_) i
    · intro a
      revert b
      refine Fin.cases ?_ (fun j => ?_) j
      · intro b h
        exact congrArg (Sigma.mk 0) (hq.1 h)
      · intro b h
        exact ((mem_outside.mp (e j).property) a h).elim
    · intro a
      revert b
      refine Fin.cases ?_ (fun j => ?_) j
      · intro b h
        exact ((mem_outside.mp (e i).property) b h.symm).elim
      · intro b h
        have he : i = j := e.injective (Subtype.ext h)
        subst j
        have ha : a.val < 1 := a.isLt
        have hb : b.val < 1 := b.isLt
        have hab : a = b := Fin.ext (by omega)
        exact congrArg (Sigma.mk i.succ) hab
  refine ⟨C.card + 1, len, p, hpath, ?_, ⟨S, c, hc, ?_⟩⟩
  · intro v
    obtain ⟨x, hx⟩ := hcover v
    exact ⟨x, hx, fun y hy => hinj (hy.trans hx.symm)⟩
  · simpa [Fin.sum_univ_succ, len, Nat.min_eq_left (show 1 ≤ k by omega), C] using hsize

private lemma independent_witness_partition {V : Type} [Fintype V] (D : Digraph V) {m k : ℕ}
    (q : Fin (m + 1) → V) (hq : IsDirectedPath D q) (hloop : ∀ v, ¬ D.Adj v v)
    (hk : 0 < k) (hI : IndependentOutside D q) (hW : WitnessSet D q k) : GoodPartition D k := by
  classical
  obtain ⟨A, hA, hW⟩ := hW
  let t := min (m + 1) k
  have hAt : A.card ≤ t := le_min (by simpa using card_le_univ A) hA
  have ht : t ≤ (univ : Finset (Fin (m + 1))).card := by simp [t]
  obtain ⟨B, hAB, _, hB⟩ := exists_subsuperset_card_eq (subset_univ A) hAt ht
  let C := outside q
  let T := B.image q
  let S := T ∪ C
  let color : B ↪ Fin k :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)).toEmbedding.trans
      ⟨Fin.castLE (min_le_right _ _), Fin.castLE_injective _⟩
  have hw (v : C) : ∃ i : B, ¬ D.Adj (q i.val) v.val ∧ ¬ D.Adj v.val (q i.val) := by
    obtain ⟨i, hi, h1, h2⟩ := hW v.val v.property
    exact ⟨⟨i, hAB hi⟩, h1, h2⟩
  choose f hf using hw
  let r (v : V) (hv : v ∈ T) : B := ⟨Classical.choose (mem_image.mp hv),
    (Classical.choose_spec (mem_image.mp hv)).1⟩
  have hr (v : V) (hv : v ∈ T) : q (r v hv).val = v := (Classical.choose_spec (mem_image.mp hv)).2
  have hdisj : Disjoint T C := by
    apply disjoint_left.mpr
    intro v hv hC
    exact (mem_outside.mp hC) _ (hr v hv)
  let c (v : V) : Fin k :=
    if hv : v ∈ T then color (r v hv)
    else if hC : v ∈ C then color (f ⟨v, hC⟩)
    else ⟨0, hk⟩
  have cT (v : V) (hv : v ∈ T) : c v = color (r v hv) := dif_pos hv
  have cC (v : V) (hv : v ∈ C) : c v = color (f ⟨v, hv⟩) := by
    simp only [c, dif_neg (fun ht => disjoint_left.mp hdisj ht hv), dif_pos hv]
  apply path_and_singletons D q hq hk S c
  · intro u hu v hv hadj heq
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · have heq' := congrArg Subtype.val (color.injective ((cT u hu).symm.trans (heq.trans (cT v hv))))
      exact hloop u ((hr u hu).symm.trans ((congrArg q heq').trans (hr v hv)) ▸ hadj)
    · have heq' := congrArg Subtype.val (color.injective ((cT u hu).symm.trans (heq.trans (cC v hv))))
      exact (hf ⟨v, hv⟩).1 (((congrArg q heq').symm.trans (hr u hu)).symm ▸ hadj)
    · have heq' := congrArg Subtype.val (color.injective ((cC u hu).symm.trans (heq.trans (cT v hv))))
      exact (hf ⟨u, hu⟩).2 (((congrArg q heq').trans (hr v hv)).symm ▸ hadj)
    · exact hI u hu v hv hadj
  · change t + C.card ≤ (T ∪ C).card
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hq.1, hB]

/-- The complement of a longest path has an arc. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V) (k : ℕ), (∀ v, ¬ D.Adj v v) →
    2 ≤ k → k < Fintype.card V →
    (∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) →
    (∀ (m : ℕ) (q : Fin (m + 1) → V), m + 1 = Fintype.card V → ¬ IsDirectedPath D q) →
    ∀ (m : ℕ) (q : Fin (m + 1) → V), Longest D q →
      ¬ IndependentOutside D q → GoodPartition D k

/-- An independent complement needs more than `k` path vertices to witness its nonadjacencies. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V) (k : ℕ), (∀ v, ¬ D.Adj v v) →
    2 ≤ k → k < Fintype.card V →
    (∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) →
    (∀ (m : ℕ) (q : Fin (m + 1) → V), m + 1 = Fintype.card V → ¬ IsDirectedPath D q) →
    ∀ (m : ℕ) (q : Fin (m + 1) → V), Longest D q → IndependentOutside D q →
      k < (outside q).card → ¬ WitnessSet D q k → GoodPartition D k

theorem main : H1 → H2 → OMA.R_opg_linial_berge_path_partition_duality_R1.H2 := by
  intro h1 h2 V _ D hloop k hk hkV hn hnHam
  let v := Classical.choose hn
  obtain ⟨m, q, hq⟩ := longest_exists D v
  by_cases hi : IndependentOutside D q
  · by_cases hw : WitnessSet D q k
    · exact independent_witness_partition D q hq.1 hloop (by omega) hi hw
    · have hlt : k < (outside q).card := by
        by_contra! hle
        exact hw (small_outside_witness D q hq hle)
      exact h2 V D k hloop hk hkV hn hnHam m q hq hi hlt hw
  · exact h1 V D k hloop hk hkV hn hnHam m q hq hi

end OMA.R_opg_linial_berge_path_partition_duality_R1_H2_R1
