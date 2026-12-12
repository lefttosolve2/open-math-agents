import OMAReductions.R_oeis_a022558_R1_H2_R1_H3_R1
import Mathlib

namespace OMA_a022558_R1_H2_R1_H3_R1_H1_Aux

open Finset Equiv
open scoped BigOperators
open OMA.S_oeis_a022558 (AvoidsPattern)

/-! ### Part 1: Lexicographic block-flattening equivalence -/

private def prefSum {N : ℕ} (sz : Fin N → ℕ) (i : Fin N) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), sz j

private lemma prefSum_add_le_of_lt {N : ℕ} (sz : Fin N → ℕ) {i j : Fin N} (hij : i < j) :
    prefSum sz i + sz i ≤ prefSum sz j := by
  unfold prefSum
  have hnot : i ∉ Finset.univ.filter (fun k : Fin N => k < i) := by simp
  have hsub : insert i (Finset.univ.filter (fun k : Fin N => k < i)) ⊆
      Finset.univ.filter (fun k : Fin N => k < j) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hki
    · exact hij
    · exact lt_trans hki hij
  have hle := Finset.sum_le_sum_of_subset (f := sz) hsub
  rw [Finset.sum_insert hnot, add_comm] at hle
  exact hle

private lemma prefSum_add_le_sum {N : ℕ} (sz : Fin N → ℕ) (i : Fin N) :
    prefSum sz i + sz i ≤ ∑ j : Fin N, sz j := by
  unfold prefSum
  have hnot : i ∉ Finset.univ.filter (fun k : Fin N => k < i) := by simp
  have hsub : insert i (Finset.univ.filter (fun k : Fin N => k < i)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := sz) hsub
  rw [Finset.sum_insert hnot, add_comm] at hle
  exact hle

private lemma prefSum_succ {N : ℕ} (sz : Fin N → ℕ) (i : Fin N) (hi : i.val + 1 < N) :
    prefSum sz ⟨i.val + 1, hi⟩ = prefSum sz i + sz i := by
  unfold prefSum
  have hnot : i ∉ Finset.univ.filter (fun k : Fin N => k < i) := by simp
  have heq : Finset.univ.filter (fun k : Fin N => k < (⟨i.val + 1, hi⟩ : Fin N)) =
      insert i (Finset.univ.filter (fun k : Fin N => k < i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  rw [heq, Finset.sum_insert hnot, add_comm]

private lemma prefSum_zero {N : ℕ} (hN : 0 < N) (sz : Fin N → ℕ) :
    prefSum sz ⟨0, hN⟩ = 0 := by
  unfold prefSum
  have hempty : Finset.univ.filter (fun k : Fin N => k < (⟨0, hN⟩ : Fin N)) = ∅ := by
    ext k
    simp [Fin.lt_def]
  rw [hempty, Finset.sum_empty]

private def lexLt {N : ℕ} {sz : Fin N → ℕ} (x y : Σ i : Fin N, Fin (sz i)) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)

private def sigmaToFin {N : ℕ} (sz : Fin N → ℕ) (x : Σ i : Fin N, Fin (sz i)) :
    Fin (∑ i : Fin N, sz i) :=
  ⟨prefSum sz x.1 + x.2.val, by
    have h1 := prefSum_add_le_sum sz x.1
    have h2 := x.2.isLt
    omega⟩

private lemma sigmaToFin_lt_of_lexLt {N : ℕ} (sz : Fin N → ℕ)
    {x y : Σ i : Fin N, Fin (sz i)} (h : lexLt x y) :
    sigmaToFin sz x < sigmaToFin sz y := by
  show prefSum sz x.1 + x.2.val < prefSum sz y.1 + y.2.val
  rcases h with h1 | ⟨h1, h2⟩
  · have hle := prefSum_add_le_of_lt sz h1
    have hlt := x.2.isLt
    omega
  · have hps : prefSum sz x.1 = prefSum sz y.1 := congrArg (prefSum sz) h1
    omega

private lemma sigmaToFin_injective {N : ℕ} (sz : Fin N → ℕ) :
    Function.Injective (sigmaToFin sz) := by
  intro x y hxy
  by_contra hne
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · exact ne_of_lt (sigmaToFin_lt_of_lexLt sz (Or.inl hlt)) hxy
  · rcases x with ⟨i, r₁⟩
    rcases y with ⟨j, r₂⟩
    dsimp only at heq
    subst heq
    have hrne : r₁.val ≠ r₂.val := fun hv => hne (by congr 1; exact Fin.ext hv)
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · exact ne_of_lt (sigmaToFin_lt_of_lexLt sz (x := ⟨i, r₁⟩) (y := ⟨i, r₂⟩) (Or.inr ⟨rfl, hlt⟩)) hxy
    · exact ne_of_gt (sigmaToFin_lt_of_lexLt sz (x := ⟨i, r₂⟩) (y := ⟨i, r₁⟩) (Or.inr ⟨rfl, hgt⟩)) hxy
  · exact ne_of_gt (sigmaToFin_lt_of_lexLt sz (Or.inl hgt)) hxy

private noncomputable def sigmaFinEquiv {N : ℕ} (sz : Fin N → ℕ) :
    (Σ i : Fin N, Fin (sz i)) ≃ Fin (∑ i : Fin N, sz i) :=
  Equiv.ofBijective (sigmaToFin sz)
    ((Fintype.bijective_iff_injective_and_card (sigmaToFin sz)).mpr
      ⟨sigmaToFin_injective sz, by simp⟩)

private lemma sigmaFinEquiv_lt_iff {N : ℕ} (sz : Fin N → ℕ)
    (x y : Σ i : Fin N, Fin (sz i)) :
    sigmaFinEquiv sz x < sigmaFinEquiv sz y ↔ lexLt x y := by
  constructor
  · intro hlt
    rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
    · exact Or.inl h1
    · rcases x with ⟨i, r₁⟩
      rcases y with ⟨j, r₂⟩
      dsimp only at h1
      subst h1
      rcases lt_trichotomy r₁.val r₂.val with hr | hr | hr
      · exact Or.inr ⟨rfl, hr⟩
      · have heq : (⟨i, r₁⟩ : Σ i : Fin N, Fin (sz i)) = ⟨i, r₂⟩ := by congr 1; exact Fin.ext hr
        rw [heq] at hlt
        exact (lt_irrefl _ hlt).elim
      · exfalso
        have hgt := sigmaToFin_lt_of_lexLt sz (x := ⟨i, r₂⟩) (y := ⟨i, r₁⟩) (Or.inr ⟨rfl, hr⟩)
        exact not_lt_of_gt hgt hlt
    · exfalso
      have hgt := sigmaToFin_lt_of_lexLt sz (Or.inl h1)
      exact not_lt_of_gt hgt hlt
  · exact sigmaToFin_lt_of_lexLt sz

/-! ### Part 2: Kept-value set, block sizes, and value-block properties -/

private def keepVal (l m : ℕ) (S : Finset (Fin l)) : Finset (Fin (l + 1 + m)) :=
  Finset.univ.filter (fun v : Fin (l + 1 + m) =>
    (∃ hv : v.val < l, (⟨v.val, hv⟩ : Fin l) ∈ S) ∨ l ≤ v.val)

private lemma card_keepVal (l m : ℕ) (S : Finset (Fin l)) :
    (keepVal l m S).card = S.card + 1 + m := by
  let fA : Fin l ↪ Fin (l + 1 + m) :=
    ⟨fun v => ⟨v.val, by have := v.isLt; omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  let fB : Fin (1 + m) ↪ Fin (l + 1 + m) :=
    ⟨fun v => ⟨l + v.val, by have := v.isLt; omega⟩, fun a b h => Fin.ext (by
      have h1 : l + a.val = l + b.val := Fin.mk.inj h
      omega)⟩
  let A : Finset (Fin (l + 1 + m)) := S.map fA
  let B : Finset (Fin (l + 1 + m)) := (Finset.univ : Finset (Fin (1 + m))).map fB
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_map] at hxA hxB
    rcases hxA with ⟨a, _, rfl⟩
    rcases hxB with ⟨b, _, hb⟩
    have h1 : l + b.val = a.val := congrArg Fin.val hb
    have h2 := a.isLt
    omega
  have heq : keepVal l m S = A ∪ B := by
    ext v
    simp only [keepVal, A, B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨hv, hS⟩ | hge)
      · exact Or.inl ⟨⟨v.val, hv⟩, hS, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨v.val - l, by have := v.isLt; omega⟩,
          Fin.ext (by change l + (v.val - l) = v.val; omega)⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, rfl⟩)
      · exact Or.inl ⟨a.isLt, ha⟩
      · exact Or.inr (by change l ≤ l + b.val; omega)
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]
  omega

private noncomputable def eVal (l m : ℕ) (S : Finset (Fin l)) :
    Fin (S.card + 1 + m) ↪o Fin (l + 1 + m) :=
  (keepVal l m S).orderEmbOfFin (card_keepVal l m S)

private lemma eVal_mem (l m : ℕ) (S : Finset (Fin l)) (j : Fin (S.card + 1 + m)) :
    eVal l m S j ∈ keepVal l m S :=
  Finset.orderEmbOfFin_mem (keepVal l m S) (card_keepVal l m S) j

private lemma eVal_range (l m : ℕ) (S : Finset (Fin l)) :
    Set.range (eVal l m S) = (keepVal l m S : Set (Fin (l + 1 + m))) :=
  Finset.range_orderEmbOfFin (keepVal l m S) (card_keepVal l m S)

private lemma eVal_high_eq (l m : ℕ) (S : Finset (Fin l)) (j : Fin (S.card + 1 + m))
    (hj : S.card ≤ j.val) : (eVal l m S j).val = j.val + (l - S.card) := by
  have hS_le : S.card ≤ l := by
    have := Finset.card_le_univ S
    simpa using this
  -- Count elements of keepVal l m S strictly less than eVal l m S j equals j.val,
  -- and count of elements < l is S.card, while all elements ≥ l are in keepVal.
  have hcard_lt : ((keepVal l m S).filter (fun v => v < eVal l m S j)).card = j.val := by
    have hbij : ((keepVal l m S).filter (fun v => v < eVal l m S j)).card =
        ((Finset.univ : Finset (Fin (S.card + 1 + m))).filter (fun i => i < j)).card := by
      refine Finset.card_bij (fun v hv => ?_) ?_ ?_ ?_
      · have hv_mem : v ∈ Set.range (eVal l m S) := by
          rw [eVal_range]
          exact (Finset.mem_filter.mp hv).1
        exact Classical.choose hv_mem
      · intro v hv
        have hv_mem : v ∈ Set.range (eVal l m S) := by
          rw [eVal_range]
          exact (Finset.mem_filter.mp hv).1
        have hspec := Classical.choose_spec hv_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [← (eVal l m S).lt_iff_lt, hspec]
        exact hv.2
      · intro v₁ hv₁ v₂ hv₂ heq
        have hm₁ : v₁ ∈ Set.range (eVal l m S) := by rw [eVal_range]; exact (Finset.mem_filter.mp hv₁).1
        have hm₂ : v₂ ∈ Set.range (eVal l m S) := by rw [eVal_range]; exact (Finset.mem_filter.mp hv₂).1
        rw [← Classical.choose_spec hm₁, ← Classical.choose_spec hm₂, heq]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨eVal l m S i, Finset.mem_filter.mpr ⟨eVal_mem l m S i, (eVal l m S).strictMono hi⟩, ?_⟩
        have hm : eVal l m S i ∈ Set.range (eVal l m S) := ⟨i, rfl⟩
        exact (eVal l m S).injective (Classical.choose_spec hm)
    rw [hbij]
    have hfin : (Finset.univ.filter (fun i : Fin (S.card + 1 + m) => i < j)).card = j.val := by
      have hsub : (Finset.univ.filter (fun i : Fin (S.card + 1 + m) => i < j)).image Fin.val =
          Finset.range j.val := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hsub, Finset.card_range]
    exact hfin
  have hcard_low : ((keepVal l m S).filter (fun v => v.val < l)).card = S.card := by
    refine Finset.card_bij (fun v hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      have h1 := (Finset.mem_filter.mp hv).1
      have h2 := (Finset.mem_filter.mp hv).2
      simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      rcases h1 with ⟨hv', hS⟩ | hge
      · exact hS
      · omega
    · intro v₁ _ v₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro a ha
      refine ⟨⟨a.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Or.inl ⟨a.isLt, ha⟩, a.isLt⟩
  have hge_l : l ≤ (eVal l m S j).val := by
    by_contra hlt
    push Not at hlt
    have hsub : insert (eVal l m S j) ((keepVal l m S).filter (fun v => v < eVal l m S j)) ⊆
        (keepVal l m S).filter (fun v => v.val < l) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_filter] at hv ⊢
      rcases hv with rfl | ⟨hm, hvl⟩
      · exact ⟨eVal_mem l m S j, hlt⟩
      · exact ⟨hm, lt_trans hvl hlt⟩
    have hnot : eVal l m S j ∉ (keepVal l m S).filter (fun v => v < eVal l m S j) := by simp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hcard_lt, hcard_low] at hc
    omega
  have hsplit : (keepVal l m S).filter (fun v => v < eVal l m S j) =
      (keepVal l m S).filter (fun v => v.val < l) ∪
      Finset.univ.filter (fun v : Fin (l + 1 + m) => l ≤ v.val ∧ v.val < (eVal l m S j).val) := by
    ext v
    simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.lt_def]
    constructor
    · rintro ⟨hm, hlt⟩
      by_cases hvl : v.val < l
      · exact Or.inl ⟨hm, hvl⟩
      · exact Or.inr ⟨by omega, hlt⟩
    · rintro (⟨hm, hvl⟩ | ⟨hge, hlt⟩)
      · exact ⟨hm, by omega⟩
      · exact ⟨Or.inr hge, hlt⟩
  have hdisj : Disjoint ((keepVal l m S).filter (fun v => v.val < l))
      (Finset.univ.filter (fun v : Fin (l + 1 + m) => l ≤ v.val ∧ v.val < (eVal l m S j).val)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hmid : (Finset.univ.filter (fun v : Fin (l + 1 + m) =>
      l ≤ v.val ∧ v.val < (eVal l m S j).val)).card = (eVal l m S j).val - l := by
    have himg : (Finset.univ.filter (fun v : Fin (l + 1 + m) =>
        l ≤ v.val ∧ v.val < (eVal l m S j).val)).image Fin.val =
        Finset.Ico l (eVal l m S j).val := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hx; exact ⟨⟨x, by have := (eVal l m S j).isLt; omega⟩, hx, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_low, hmid] at hcard_lt
  omega

private lemma eVal_lt_iff_lt (l m : ℕ) (S : Finset (Fin l)) (j : Fin (S.card + 1 + m)) :
    (eVal l m S j).val < l ↔ j.val < S.card := by
  have hS_le : S.card ≤ l := by simpa using Finset.card_le_univ S
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have heq := eVal_high_eq l m S j hge
    omega
  · intro hlt
    have hk_eq : (eVal l m S ⟨S.card, by omega⟩).val = l := by
      have := eVal_high_eq l m S ⟨S.card, by omega⟩ le_rfl
      dsimp at this
      omega
    have hst : eVal l m S j < eVal l m S ⟨S.card, by omega⟩ :=
      (eVal l m S).strictMono (show j < ⟨S.card, by omega⟩ by exact hlt)
    have hval : (eVal l m S j).val < (eVal l m S ⟨S.card, by omega⟩).val := hst
    omega

private lemma eVal_eq_iff_eq (l m : ℕ) (S : Finset (Fin l)) (j : Fin (S.card + 1 + m)) :
    (eVal l m S j).val = l ↔ j.val = S.card := by
  have hS_le : S.card ≤ l := by simpa using Finset.card_le_univ S
  constructor
  · intro heq
    by_cases hlt : j.val < S.card
    · have := (eVal_lt_iff_lt l m S j).mpr hlt; omega
    · have := eVal_high_eq l m S j (by omega); omega
  · intro heq
    have := eVal_high_eq l m S j (by omega); omega

private lemma eVal_gt_iff_gt (l m : ℕ) (S : Finset (Fin l)) (j : Fin (S.card + 1 + m)) :
    l < (eVal l m S j).val ↔ S.card < j.val := by
  have hlt := eVal_lt_iff_lt l m S j
  have heq := eVal_eq_iff_eq l m S j
  omega

private noncomputable def blockSize (l m : ℕ) (S : Finset (Fin l))
    (j : Fin (S.card + 1 + m)) : ℕ :=
  if h : j.val = 0 then (eVal l m S j).val + 1
  else (eVal l m S j).val - (eVal l m S ⟨j.val - 1, by omega⟩).val

private lemma blockSize_pos (l m : ℕ) (S : Finset (Fin l)) (j : Fin (S.card + 1 + m)) :
    0 < blockSize l m S j := by
  unfold blockSize
  split_ifs with h
  · omega
  · have hlt : (⟨j.val - 1, by omega⟩ : Fin (S.card + 1 + m)) < j := by
      show j.val - 1 < j.val; omega
    have hst : (eVal l m S ⟨j.val - 1, by omega⟩).val < (eVal l m S j).val :=
      (eVal l m S).strictMono hlt
    omega

private lemma blockSize_high (l m : ℕ) (S : Finset (Fin l)) (j : Fin (S.card + 1 + m))
    (hj : S.card < j.val) : blockSize l m S j = 1 := by
  have hS_le : S.card ≤ l := by simpa using Finset.card_le_univ S
  unfold blockSize
  have hne : j.val ≠ 0 := by omega
  rw [dif_neg hne]
  have h1 := eVal_high_eq l m S j (by omega)
  have h2 := eVal_high_eq l m S ⟨j.val - 1, by omega⟩ (by dsimp; omega)
  dsimp at h2
  omega

private lemma prefSum_blockSize (l m : ℕ) (S : Finset (Fin l)) (j : Fin (S.card + 1 + m)) :
    prefSum (blockSize l m S) j + blockSize l m S j = (eVal l m S j).val + 1 := by
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero =>
    rw [prefSum_zero (by omega) (blockSize l m S), zero_add]
    simp [blockSize]
  | succ t ih =>
    have hprev := ih (by omega)
    rw [prefSum_succ (blockSize l m S) ⟨t, by omega⟩ hjv, hprev]
    have hne : t + 1 ≠ 0 := by omega
    unfold blockSize
    rw [dif_neg hne]
    have hlt : (⟨t, by omega⟩ : Fin (S.card + 1 + m)) < ⟨t + 1, hjv⟩ := by
      show t < t + 1; omega
    have hst : (eVal l m S ⟨t, by omega⟩).val < (eVal l m S ⟨t + 1, hjv⟩).val :=
      (eVal l m S).strictMono hlt
    have hsub : t + 1 - 1 = t := by omega
    simp only [hsub]
    omega

private lemma sum_blockSize (l m : ℕ) (S : Finset (Fin l)) :
    ∑ j : Fin (S.card + 1 + m), blockSize l m S j = l + 1 + m := by
  have hS_le : S.card ≤ l := by simpa using Finset.card_le_univ S
  let last : Fin (S.card + 1 + m) := ⟨S.card + m, by omega⟩
  have hpref := prefSum_blockSize l m S last
  have hlast_val : (eVal l m S last).val = l + m := by
    have := eVal_high_eq l m S last (by dsimp [last]; omega)
    dsimp only [last] at this ⊢
    omega
  have hall : insert last (Finset.univ.filter (fun j : Fin (S.card + 1 + m) => j < last)) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      Fin.lt_def, last, Fin.val_mk, iff_true]
    have := j.isLt
    omega
  have hnot : last ∉ Finset.univ.filter (fun j : Fin (S.card + 1 + m) => j < last) := by simp
  have hsum : ∑ j : Fin (S.card + 1 + m), blockSize l m S j =
      prefSum (blockSize l m S) last + blockSize l m S last := by
    rw [← hall, Finset.sum_insert hnot, add_comm]
    rfl
  rw [hsum, hpref, hlast_val]
  omega

private lemma eValBlock_last (l m : ℕ) (S : Finset (Fin l)) (j : Fin (S.card + 1 + m)) :
    (sigmaFinEquiv (blockSize l m S) ⟨j, ⟨blockSize l m S j - 1, by
      have := blockSize_pos l m S j; omega⟩⟩).val = (eVal l m S j).val := by
  change prefSum (blockSize l m S) j + (blockSize l m S j - 1) = (eVal l m S j).val
  have h1 := prefSum_blockSize l m S j
  have h2 := blockSize_pos l m S j
  omega

/-! ### Part 3: Pattern avoidance preservation under block inflation -/

private lemma pat2143_no_adj_inc :
    ∀ a : Fin 4, (ha : a.val + 1 < 4) →
      (![2, 1, 4, 3] : Fin 4 → ℕ) a < (![2, 1, 4, 3] : Fin 4 → ℕ) ⟨a.val + 1, ha⟩ →
      ∃ c : Fin 4, (![2, 1, 4, 3] : Fin 4 → ℕ) a < (![2, 1, 4, 3] : Fin 4 → ℕ) c ∧
        (![2, 1, 4, 3] : Fin 4 → ℕ) c < (![2, 1, 4, 3] : Fin 4 → ℕ) ⟨a.val + 1, ha⟩ := by
  decide

private lemma pat415263_no_adj_inc :
    ∀ a : Fin 6, (ha : a.val + 1 < 6) →
      (![4, 1, 5, 2, 6, 3] : Fin 6 → ℕ) a < (![4, 1, 5, 2, 6, 3] : Fin 6 → ℕ) ⟨a.val + 1, ha⟩ →
      ∃ c : Fin 6, (![4, 1, 5, 2, 6, 3] : Fin 6 → ℕ) a < (![4, 1, 5, 2, 6, 3] : Fin 6 → ℕ) c ∧
        (![4, 1, 5, 2, 6, 3] : Fin 6 → ℕ) c < (![4, 1, 5, 2, 6, 3] : Fin 6 → ℕ) ⟨a.val + 1, ha⟩ := by
  decide

private lemma avoids_inflate {N r : ℕ} (sz : Fin N → ℕ) (q : Equiv.Perm (Fin N))
    (pat : Fin r → ℕ)
    (hpat : ∀ a : Fin r, (ha : a.val + 1 < r) → pat a < pat ⟨a.val + 1, ha⟩ →
      ∃ c : Fin r, pat a < pat c ∧ pat c < pat ⟨a.val + 1, ha⟩)
    (hq : AvoidsPattern q pat) :
    let ePos := sigmaFinEquiv (fun i => sz (q i))
    let eVal := sigmaFinEquiv sz
    let hsum : (∑ i : Fin N, sz (q i)) = ∑ j : Fin N, sz j :=
      Equiv.sum_comp q sz
    let p : Equiv.Perm (Fin (∑ j : Fin N, sz j)) :=
      (finCongr hsum.symm).trans
        (ePos.symm.trans ((Equiv.sigmaCongr q (fun _ => Equiv.refl _)).trans eVal))
    AvoidsPattern p pat := by
  intro ePos eVal hsum p
  rintro ⟨pos, hpos⟩
  let blk : Fin r → Σ i : Fin N, Fin (sz (q i)) := fun a =>
    ePos.symm (finCongr hsum.symm (pos a))
  have hbe : ∀ t : Fin r, ePos (blk t) = finCongr hsum.symm (pos t) := fun t =>
    ePos.apply_symm_apply _
  have hp_eq : ∀ a : Fin r, p (pos a) = eVal ⟨q (blk a).1, (blk a).2⟩ := fun a => rfl
  have hblk_lt : ∀ a b : Fin r, a < b → lexLt (blk a) (blk b) := by
    intro a b hab
    rw [← sigmaFinEquiv_lt_iff]
    change ePos (blk a) < ePos (blk b)
    rw [hbe a, hbe b]
    exact pos.strictMono hab
  have hfst_strict : StrictMono (fun a : Fin r => (blk a).1) := by
    intro a b hab
    have hle : (blk a).1 ≤ (blk b).1 := by
      rcases hblk_lt a b hab with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have ha_next : a.val + 1 < r := by have := b.isLt; have : a.val < b.val := hab; omega
      let a' : Fin r := ⟨a.val + 1, ha_next⟩
      have haa' : a < a' := by show a.val < a.val + 1; omega
      have ha'b : a' ≤ b := by show a.val + 1 ≤ b.val; have : a.val < b.val := hab; omega
      have hfst_a' : (blk a').1 = (blk a).1 := by
        have h1 : (blk a).1 ≤ (blk a').1 := by
          rcases hblk_lt a a' haa' with h | ⟨h, _⟩ <;> [exact le_of_lt h; exact le_of_eq h]
        have h2 : (blk a').1 ≤ (blk b).1 := by
          rcases lt_or_eq_of_le ha'b with hlt' | rfl
          · rcases hblk_lt a' b hlt' with h | ⟨h, _⟩ <;> [exact le_of_lt h; exact le_of_eq h]
          · exact le_rfl
        exact le_antisymm (h2.trans (le_of_eq heq.symm)) h1
      have hr_lt : (blk a).2.val < (blk a').2.val := by
        rcases hblk_lt a a' haa' with h1 | ⟨_, h2⟩
        · rw [hfst_a'] at h1; exact (lt_irrefl _ h1).elim
        · exact h2
      have hp_lt : p (pos a) < p (pos a') := by
        rw [hp_eq, hp_eq, sigmaFinEquiv_lt_iff]
        exact Or.inr ⟨congrArg q hfst_a'.symm, hr_lt⟩
      have hpat_lt : pat a < pat a' := (hpos a a').mp hp_lt
      obtain ⟨c, hca, hca'⟩ := hpat a ha_next hpat_lt
      have hpc1 : p (pos a) < p (pos c) := (hpos a c).mpr hca
      have hpc2 : p (pos c) < p (pos a') := (hpos c a').mpr hca'
      rw [hp_eq, hp_eq, sigmaFinEquiv_lt_iff] at hpc1 hpc2
      have hqc_eq : q (blk c).1 = q (blk a).1 := by
        have h1 : q (blk a).1 ≤ q (blk c).1 := by
          rcases hpc1 with h | ⟨h, _⟩ <;> [exact le_of_lt h; exact le_of_eq h]
        have h2 : q (blk c).1 ≤ q (blk a').1 := by
          rcases hpc2 with h | ⟨h, _⟩ <;> [exact le_of_lt h; exact le_of_eq h]
        rw [hfst_a'] at h2
        exact le_antisymm h2 h1
      have hbc_eq : (blk c).1 = (blk a).1 := q.injective hqc_eq
      have hrc1 : (blk a).2.val < (blk c).2.val := by
        rcases hpc1 with h | ⟨_, h⟩
        · dsimp only at h; rw [hqc_eq] at h; exact (lt_irrefl _ h).elim
        · exact h
      have hrc2 : (blk c).2.val < (blk a').2.val := by
        rcases hpc2 with h | ⟨_, h⟩
        · dsimp only at h; rw [hqc_eq, hfst_a'] at h; exact (lt_irrefl _ h).elim
        · exact h
      have hpos1 : pos a < pos c := by
        have h1 : finCongr hsum.symm (pos a) < finCongr hsum.symm (pos c) := by
          rw [← hbe a, ← hbe c]
          exact (sigmaFinEquiv_lt_iff _ _ _).mpr (Or.inr ⟨hbc_eq.symm, hrc1⟩)
        exact h1
      have hpos2 : pos c < pos a' := by
        have h2 : finCongr hsum.symm (pos c) < finCongr hsum.symm (pos a') := by
          rw [← hbe c, ← hbe a']
          exact (sigmaFinEquiv_lt_iff _ _ _).mpr (Or.inr ⟨hbc_eq.trans hfst_a'.symm, hrc2⟩)
        exact h2
      have hac : a < c := pos.lt_iff_lt.mp hpos1
      have hca'' : c < a' := pos.lt_iff_lt.mp hpos2
      have : a.val < c.val := hac
      have : c.val < a.val + 1 := hca''
      omega
  apply hq
  refine ⟨OrderEmbedding.ofStrictMono (fun a => (blk a).1) hfst_strict, fun a b => ?_⟩
  change q (blk a).1 < q (blk b).1 ↔ pat a < pat b
  rw [← hpos a b, hp_eq a, hp_eq b, sigmaFinEquiv_lt_iff]
  constructor
  · intro hlt; exact Or.inl hlt
  · rintro (hlt | ⟨heq, hr⟩)
    · exact hlt
    · exfalso
      have hab : a = b := hfst_strict.injective (q.injective heq)
      subst hab
      exact lt_irrefl _ hr

/-! ### Part 4: The deflation/inflation bijection U(l, m, w) ≃ Σ S : Finset (Fin l), E(S.card, m, w) -/

private def GoodU (l m w : ℕ) (p : Equiv.Perm (Fin (l + 1 + m))) : Prop :=
  AvoidsPattern p ![2, 1, 4, 3] ∧
  AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
  (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
  (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
  (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
  w ≤ l + 1 + m ∧
  (∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j)

private def GoodE (k m w : ℕ) (q : Equiv.Perm (Fin (k + 1 + m))) : Prop :=
  AvoidsPattern q ![2, 1, 4, 3] ∧
  AvoidsPattern q ![4, 1, 5, 2, 6, 3] ∧
  (∀ i : Fin (k + 1 + m), i.val = k + m → (q i).val = k) ∧
  (∀ i j : Fin (k + 1 + m), i < j → (q i).val < k → (q j).val < k → q i < q j) ∧
  (∀ i j : Fin (k + 1 + m), j.val = i.val + 1 → (q i).val < k → k ≤ (q j).val) ∧
  (∀ i : Fin (k + 1 + m), i.val = 0 → k ≤ (q i).val) ∧
  (∀ i : Fin (k + 1 + m), i.val + 2 = k + 1 + m → k ≤ (q i).val) ∧
  w ≤ k + 1 + m ∧
  (∀ i j : Fin (k + 1 + m), i < j → j.val < w → q i < q j)

private lemma goodU_first_gt {l m w : ℕ} (hm : 1 ≤ m) {p : Equiv.Perm (Fin (l + 1 + m))}
    (hp : GoodU l m w p) : l < (p ⟨0, by omega⟩).val := by
  obtain ⟨_, _, hlast, hlows, hzero, _, _⟩ := hp
  have hne_l : (p ⟨0, by omega⟩).val ≠ l := by
    intro heq
    have h1 : p ⟨0, by omega⟩ = p ⟨l + m, by omega⟩ := by
      apply Fin.ext
      rw [heq, hlast ⟨l + m, by omega⟩ rfl]
    have h2 := congrArg Fin.val (p.injective h1)
    dsimp at h2
    omega
  by_contra hle
  push Not at hle
  have hlt : (p ⟨0, by omega⟩).val < l := by omega
  have hl0 : 0 < l := by omega
  have hne0 : (p ⟨0, by omega⟩).val ≠ 0 := hzero hl0 ⟨0, by omega⟩ rfl
  let j := p.symm ⟨0, by omega⟩
  have hpj : p j = ⟨0, by omega⟩ := p.apply_symm_apply _
  have hj_pos : (⟨0, by omega⟩ : Fin (l + 1 + m)) < j := by
    show 0 < j.val
    by_contra hj0
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hj_eq] at hpj
    exact hne0 (congrArg Fin.val hpj)
  have hcmp := hlows ⟨0, by omega⟩ j hj_pos hlt (by rw [hpj]; exact hl0)
  rw [hpj] at hcmp
  have : (p ⟨0, by omega⟩).val < 0 := hcmp
  omega

private lemma goodU_prefix_gt {l m w : ℕ} (hm : 1 ≤ m) {p : Equiv.Perm (Fin (l + 1 + m))}
    (hp : GoodU l m w p) (j : Fin (l + 1 + m)) (hjw : j.val < w) : l < (p j).val := by
  have h0 := goodU_first_gt hm hp
  by_cases hj0 : j.val = 0
  · have : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [this]; exact h0
  · have hlt : (⟨0, by omega⟩ : Fin (l + 1 + m)) < j := by show 0 < j.val; omega
    have hcmp := hp.2.2.2.2.2.2 ⟨0, by omega⟩ j hlt hjw
    have : (p ⟨0, by omega⟩).val < (p j).val := hcmp
    omega

private lemma goodU_w_le_m_or_one {l m w : ℕ} (hm : 1 ≤ m) {p : Equiv.Perm (Fin (l + 1 + m))}
    (hp : GoodU l m w p) : w ≤ m := by
  have hsub : (Finset.univ.filter (fun j : Fin (l + 1 + m) => j.val < w)).image p ⊆
      Finset.univ.filter (fun v : Fin (l + 1 + m) => l < v.val) := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with ⟨j, hjw, rfl⟩
    exact goodU_prefix_gt hm hp j hjw
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ p.injective] at hcard
  have h1 : (Finset.univ.filter (fun j : Fin (l + 1 + m) => j.val < w)).card = w := by
    have himg : (Finset.univ.filter (fun j : Fin (l + 1 + m) => j.val < w)).image Fin.val =
        Finset.range w := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx; exact ⟨⟨x, by have := hp.2.2.2.2.2.1; omega⟩, hx, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have h2 : (Finset.univ.filter (fun v : Fin (l + 1 + m) => l < v.val)).card = m := by
    have himg : (Finset.univ.filter (fun v : Fin (l + 1 + m) => l < v.val)).image Fin.val =
        Finset.Ico (l + 1) (l + 1 + m) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨by omega, v.isLt⟩
      · intro hx; exact ⟨⟨x, hx.2⟩, by dsimp; omega, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    omega
  omega

private lemma goodU_nonhigh_mono {l m w : ℕ} {p : Equiv.Perm (Fin (l + 1 + m))}
    (hp : GoodU l m w p) {i j : Fin (l + 1 + m)} (hij : i < j)
    (hi : (p i).val ≤ l) (hj : (p j).val ≤ l) : p i < p j := by
  by_cases hjl : (p j).val < l
  · by_cases hil : (p i).val < l
    · exact hp.2.2.2.1 i j hij hil hjl
    · exfalso
      have hpeq : (p i).val = l := by omega
      have hlast : p ⟨l + m, by omega⟩ = ⟨l, by omega⟩ := Fin.ext (hp.2.2.1 ⟨l + m, by omega⟩ rfl)
      have hieq : i = ⟨l + m, by omega⟩ := p.injective (Fin.ext (by rw [hpeq, hlast]))
      have : i.val < j.val := hij
      rw [hieq] at this
      dsimp only at this
      have := j.isLt
      omega
  · have hjeq : (p j).val = l := by omega
    have hne : p i ≠ p j := fun h => ne_of_lt hij (p.injective h)
    have hvne : (p i).val ≠ (p j).val := fun h => hne (Fin.ext h)
    show (p i).val < (p j).val
    omega

private lemma goodU_nonhigh_pos_mono {l m w : ℕ} {p : Equiv.Perm (Fin (l + 1 + m))}
    (hp : GoodU l m w p) {u v : Fin (l + 1 + m)} (huv : u < v)
    (hv : v.val ≤ l) : p.symm u < p.symm v := by
  by_contra hge
  push Not at hge
  rcases lt_or_eq_of_le hge with hlt | heq
  · have hcmp := goodU_nonhigh_mono hp hlt (by simp; exact hv) (by simp; have : u.val < v.val := huv; omega)
    simp at hcmp
    exact not_lt_of_gt huv hcmp
  · exact ne_of_lt huv (p.symm.injective heq.symm)

private def lowRuns {l m : ℕ} (p : Equiv.Perm (Fin (l + 1 + m))) : Finset (Fin l) :=
  Finset.univ.filter (fun v : Fin l =>
    ∃ h : (p.symm ⟨v.val, by have := v.isLt; omega⟩).val + 1 < l + 1 + m,
      l < (p ⟨(p.symm ⟨v.val, by have := v.isLt; omega⟩).val + 1, h⟩).val)

private noncomputable def deflatePerm {l m : ℕ} (p : Equiv.Perm (Fin (l + 1 + m))) :
    Equiv.Perm (Fin ((lowRuns p).card + 1 + m)) := by
  let S := lowRuns p
  let kv := keepVal l m S
  let kp : Finset (Fin (l + 1 + m)) := kv.map p.symm.toEmbedding
  have hkp_card : kp.card = S.card + 1 + m := by
    rw [Finset.card_map, card_keepVal]
  let ep : Fin (S.card + 1 + m) ↪o Fin (l + 1 + m) := kp.orderEmbOfFin hkp_card
  let ev : Fin (S.card + 1 + m) ↪o Fin (l + 1 + m) := eVal l m S
  have hmem : ∀ i : Fin (S.card + 1 + m), p (ep i) ∈ Set.range ev := by
    intro i
    rw [eVal_range]
    have h1 : ep i ∈ kp := Finset.orderEmbOfFin_mem kp hkp_card i
    simp only [kp, Finset.mem_map, Equiv.toEmbedding_apply] at h1
    rcases h1 with ⟨v, hv, heq⟩
    rw [← heq, Equiv.apply_symm_apply]
    exact hv
  let f : Fin (S.card + 1 + m) → Fin (S.card + 1 + m) := fun i => Classical.choose (hmem i)
  have hf_spec : ∀ i, ev (f i) = p (ep i) := fun i => Classical.choose_spec (hmem i)
  have hf_inj : Function.Injective f := fun i j hij => by
    apply ep.injective
    apply p.injective
    rw [← hf_spec i, ← hf_spec j, hij]
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private lemma deflatePerm_spec {l m : ℕ} (p : Equiv.Perm (Fin (l + 1 + m))) :
    let S := lowRuns p
    let kp : Finset (Fin (l + 1 + m)) := (keepVal l m S).map p.symm.toEmbedding
    let hkp : kp.card = S.card + 1 + m := by rw [Finset.card_map, card_keepVal]
    let ep : Fin (S.card + 1 + m) ↪o Fin (l + 1 + m) := kp.orderEmbOfFin hkp
    ∀ i : Fin (S.card + 1 + m), eVal l m S (deflatePerm p i) = p (ep i) := by
  intro S kp hkp ep i
  unfold deflatePerm
  dsimp only [Equiv.ofBijective_apply]
  have hmem : p (ep i) ∈ Set.range (eVal l m S) := by
    rw [eVal_range]
    have h1 : ep i ∈ kp := Finset.orderEmbOfFin_mem kp hkp i
    simp only [kp, Finset.mem_map, Equiv.toEmbedding_apply] at h1
    rcases h1 with ⟨v, hv, heq⟩
    rw [← heq, Equiv.apply_symm_apply]
    exact hv
  exact Classical.choose_spec hmem

private lemma deflatePerm_goodE {l m w : ℕ} (hm : 1 ≤ m) {p : Equiv.Perm (Fin (l + 1 + m))}
    (hp : GoodU l m w p) : GoodE (lowRuns p).card m w (deflatePerm p) := by
  let S := lowRuns p
  let k := S.card
  let kp : Finset (Fin (l + 1 + m)) := (keepVal l m S).map p.symm.toEmbedding
  have hkp : kp.card = k + 1 + m := by rw [Finset.card_map, card_keepVal]
  let ep : Fin (k + 1 + m) ↪o Fin (l + 1 + m) := kp.orderEmbOfFin hkp
  let ev : Fin (k + 1 + m) ↪o Fin (l + 1 + m) := eVal l m S
  let q : Equiv.Perm (Fin (k + 1 + m)) := deflatePerm p
  change GoodE k m w q
  have hspec : ∀ i, ev (q i) = p (ep i) := deflatePerm_spec p
  have hep_mem : ∀ i, p (ep i) ∈ keepVal l m S := fun i => by
    rw [← hspec i]; exact eVal_mem l m S (q i)
  have hep_range : Set.range ep = (kp : Set (Fin (l + 1 + m))) :=
    Finset.range_orderEmbOfFin kp hkp
  have hlast_p : ep ⟨k + m, by omega⟩ = ⟨l + m, by omega⟩ := by
    have hmem_last : (⟨l + m, by omega⟩ : Fin (l + 1 + m)) ∈ kp := by
      simp only [kp, Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨⟨l, by omega⟩, ?_, ?_⟩
      · simp [keepVal]
      · apply p.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (hp.2.2.1 ⟨l + m, by omega⟩ rfl).symm
    have hle1 : (ep ⟨k + m, by omega⟩).val ≤ l + m := by have := (ep ⟨k + m, by omega⟩).isLt; omega
    have hr : (⟨l + m, by omega⟩ : Fin (l + 1 + m)) ∈ Set.range ep := by rw [hep_range]; exact hmem_last
    obtain ⟨j, hj⟩ := hr
    have hle2 : j ≤ ⟨k + m, by omega⟩ := by show j.val ≤ k + m; have := j.isLt; omega
    have hle3 : (⟨l + m, by omega⟩ : Fin (l + 1 + m)) ≤ ep ⟨k + m, by omega⟩ := hj ▸ ep.monotone hle2
    exact Fin.ext (le_antisymm hle1 hle3)
  have hzero_p : ep ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have h0gt := goodU_first_gt hm hp
    have hmem0 : (⟨0, by omega⟩ : Fin (l + 1 + m)) ∈ kp := by
      simp only [kp, Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨p ⟨0, by omega⟩, ?_, Equiv.symm_apply_apply p _⟩
      simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (le_of_lt h0gt)
    have hr : (⟨0, by omega⟩ : Fin (l + 1 + m)) ∈ Set.range ep := by rw [hep_range]; exact hmem0
    obtain ⟨j, hj⟩ := hr
    have hle : (⟨0, by omega⟩ : Fin (k + 1 + m)) ≤ j := Fin.zero_le j
    have hle' : ep ⟨0, by omega⟩ ≤ ⟨0, by omega⟩ := hj ▸ ep.monotone hle
    exact Fin.ext (Nat.eq_zero_of_le_zero hle')
  have havoid : ∀ {r : ℕ} (pat : Fin r → ℕ), AvoidsPattern p pat → AvoidsPattern q pat := by
    intro r pat hpav
    rintro ⟨pos, hpos⟩
    apply hpav
    refine ⟨pos.trans ep, fun a b => ?_⟩
    have hpt : ∀ x, (pos.trans ep) x = ep (pos x) := fun _ => rfl
    rw [hpt a, hpt b, ← hspec, ← hspec, ev.lt_iff_lt]
    exact hpos a b
  refine ⟨havoid _ hp.1, havoid _ hp.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- last entry = k
    intro i hi
    have hieq : i = ⟨k + m, by omega⟩ := Fin.ext hi
    rw [hieq]
    rw [← eVal_eq_iff_eq l m S (q ⟨k + m, by omega⟩)]
    change (ev (q ⟨k + m, by omega⟩)).val = l
    rw [hspec, hlast_p]
    exact hp.2.2.1 ⟨l + m, by omega⟩ rfl
  · -- lows increasing
    intro i j hij hqi hqj
    rw [← ev.lt_iff_lt, hspec, hspec]
    have hpi : (p (ep i)).val < l := by
      rw [← hspec]; exact (eVal_lt_iff_lt l m S (q i)).mpr hqi
    have hpj : (p (ep j)).val < l := by
      rw [← hspec]; exact (eVal_lt_iff_lt l m S (q j)).mpr hqj
    exact hp.2.2.2.1 (ep i) (ep j) (ep.strictMono hij) hpi hpj
  · -- no two lows adjacent
    intro i j hj hqi
    have hpi_lt : (p (ep i)).val < l := by
      rw [← hspec]; exact (eVal_lt_iff_lt l m S (q i)).mpr hqi
    have hpi_S : (⟨(p (ep i)).val, hpi_lt⟩ : Fin l) ∈ S := by
      have hm1 := hep_mem i
      simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and] at hm1
      rcases hm1 with ⟨_, hS⟩ | hge
      · exact hS
      · omega
    simp only [S, lowRuns, Finset.mem_filter, Finset.mem_univ, true_and] at hpi_S
    obtain ⟨hnext_lt, hnext_gt⟩ := hpi_S
    have hsym : p.symm ⟨(p (ep i)).val, by omega⟩ = ep i := by
      have : (⟨(p (ep i)).val, by omega⟩ : Fin (l + 1 + m)) = p (ep i) := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    have hnext_lt' : (ep i).val + 1 < l + 1 + m := by rw [← hsym]; exact hnext_lt
    have hnext_gt' : l < (p ⟨(ep i).val + 1, hnext_lt'⟩).val := by
      convert hnext_gt using 2
      exact Fin.ext (by simp [hsym])
    have hnext_mem : (⟨(ep i).val + 1, hnext_lt'⟩ : Fin (l + 1 + m)) ∈ kp := by
      simp only [kp, Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨p ⟨(ep i).val + 1, hnext_lt'⟩, ?_, Equiv.symm_apply_apply p _⟩
      simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (le_of_lt hnext_gt')
    have hr : (⟨(ep i).val + 1, hnext_lt'⟩ : Fin (l + 1 + m)) ∈ Set.range ep := by
      rw [hep_range]; exact hnext_mem
    obtain ⟨j', hj'⟩ := hr
    have hij' : i < j' := by
      rw [← ep.lt_iff_lt, hj']
      show (ep i).val < (ep i).val + 1
      omega
    have hj_le : j ≤ j' := by
      show j.val ≤ j'.val
      have : i.val < j'.val := hij'
      omega
    have hj'_le : j' ≤ j := by
      by_contra hlt
      push Not at hlt
      have he1 : ep i < ep j := ep.strictMono (by show i.val < j.val; omega)
      have he2 : ep j < ep j' := ep.strictMono hlt
      rw [hj'] at he2
      have : (ep i).val < (ep j).val := he1
      have : (ep j).val < (ep i).val + 1 := he2
      omega
    have hjeq : j = j' := le_antisymm hj_le hj'_le
    have hgt : k < (q j).val := by
      rw [← eVal_gt_iff_gt l m S (q j)]
      change l < (ev (q j)).val
      rw [hspec, hjeq, hj']
      exact hnext_gt'
    omega
  · -- first entry ≥ k
    intro i hi
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0]
    have hgt : k < (q ⟨0, by omega⟩).val := by
      rw [← eVal_gt_iff_gt l m S (q ⟨0, by omega⟩)]
      change l < (ev (q ⟨0, by omega⟩)).val
      rw [hspec, hzero_p]
      exact goodU_first_gt hm hp
    omega
  · -- second-to-last entry ≥ k
    intro i hi
    by_contra hlt
    push Not at hlt
    have hpi_lt : (p (ep i)).val < l := by
      rw [← hspec]; exact (eVal_lt_iff_lt l m S (q i)).mpr hlt
    have hpi_S : (⟨(p (ep i)).val, hpi_lt⟩ : Fin l) ∈ S := by
      have hm1 := hep_mem i
      simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and] at hm1
      rcases hm1 with ⟨_, hS⟩ | hge
      · exact hS
      · omega
    simp only [S, lowRuns, Finset.mem_filter, Finset.mem_univ, true_and] at hpi_S
    obtain ⟨hnext_lt, hnext_gt⟩ := hpi_S
    have hsym : p.symm ⟨(p (ep i)).val, by omega⟩ = ep i := by
      have : (⟨(p (ep i)).val, by omega⟩ : Fin (l + 1 + m)) = p (ep i) := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    have hnext_lt' : (ep i).val + 1 < l + 1 + m := by rw [← hsym]; exact hnext_lt
    have hnext_gt' : l < (p ⟨(ep i).val + 1, hnext_lt'⟩).val := by
      convert hnext_gt using 2
      exact Fin.ext (by simp [hsym])
    have hnext_mem : (⟨(ep i).val + 1, hnext_lt'⟩ : Fin (l + 1 + m)) ∈ kp := by
      simp only [kp, Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨p ⟨(ep i).val + 1, hnext_lt'⟩, ?_, Equiv.symm_apply_apply p _⟩
      simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (le_of_lt hnext_gt')
    have hr : (⟨(ep i).val + 1, hnext_lt'⟩ : Fin (l + 1 + m)) ∈ Set.range ep := by
      rw [hep_range]; exact hnext_mem
    obtain ⟨j', hj'⟩ := hr
    have hij' : i < j' := by
      rw [← ep.lt_iff_lt, hj']
      show (ep i).val < (ep i).val + 1; omega
    have hj'_last : j' = ⟨k + m, by omega⟩ := by
      apply Fin.ext; dsimp; have : i.val < j'.val := hij'; have := j'.isLt; omega
    rw [hj'_last, hlast_p] at hj'
    have h1 := congrArg p hj'
    have h2 : (p ⟨l + m, by omega⟩).val = l := hp.2.2.1 ⟨l + m, by omega⟩ rfl
    rw [h1] at h2
    omega
  · -- w ≤ k + 1 + m
    have hwm := goodU_w_le_m_or_one hm hp
    omega
  · -- first w entries increasing
    intro i j hij hjw
    have hwm := goodU_w_le_m_or_one hm hp
    have hep_prefix : ∀ t : Fin (k + 1 + m), t.val < w → (ep t).val = t.val := by
      intro t htw
      have hcard_lt : (kp.filter (fun x => x.val < t.val)).card = t.val := by
        have hsub : kp.filter (fun x => x.val < t.val) =
            Finset.univ.filter (fun x : Fin (l + 1 + m) => x.val < t.val) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hxt
          have hxw : x.val < w := lt_trans hxt htw
          have hpgt := goodU_prefix_gt hm hp x hxw
          simp only [kp, Finset.mem_map, Equiv.toEmbedding_apply]
          refine ⟨p x, ?_, Equiv.symm_apply_apply p x⟩
          simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr (le_of_lt hpgt)
        rw [hsub]
        have himg : (Finset.univ.filter (fun x : Fin (l + 1 + m) => x.val < t.val)).image Fin.val =
            Finset.range t.val := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
      have ht_mem : (⟨t.val, by omega⟩ : Fin (l + 1 + m)) ∈ kp := by
        have hpgt := goodU_prefix_gt hm hp ⟨t.val, by omega⟩ htw
        simp only [kp, Finset.mem_map, Equiv.toEmbedding_apply]
        refine ⟨p ⟨t.val, by omega⟩, ?_, Equiv.symm_apply_apply p _⟩
        simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (le_of_lt hpgt)
      have hr : (⟨t.val, by omega⟩ : Fin (l + 1 + m)) ∈ Set.range ep := by rw [hep_range]; exact ht_mem
      obtain ⟨s, hs⟩ := hr
      have hs_eq : s = t := by
        apply Fin.ext
        have h1 : (kp.filter (fun x => x < ep s)).card = s.val := by
          have hbij : (kp.filter (fun x => x < ep s)).card =
              ((Finset.univ : Finset (Fin (k + 1 + m))).filter (fun u => u < s)).card := by
            refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
            · have hm : x ∈ Set.range ep := by rw [hep_range]; exact (Finset.mem_filter.mp hx).1
              exact Classical.choose hm
            · intro x hx
              have hm : x ∈ Set.range ep := by rw [hep_range]; exact (Finset.mem_filter.mp hx).1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rw [← ep.lt_iff_lt, Classical.choose_spec hm]
              exact hx.2
            · intro x₁ hx₁ x₂ hx₂ heq
              have hm₁ : x₁ ∈ Set.range ep := by rw [hep_range]; exact (Finset.mem_filter.mp hx₁).1
              have hm₂ : x₂ ∈ Set.range ep := by rw [hep_range]; exact (Finset.mem_filter.mp hx₂).1
              rw [← Classical.choose_spec hm₁, ← Classical.choose_spec hm₂, heq]
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              refine ⟨ep u, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem kp hkp u, ep.strictMono hu⟩, ?_⟩
              have hm : ep u ∈ Set.range ep := ⟨u, rfl⟩
              exact ep.injective (Classical.choose_spec hm)
          rw [hbij]
          have himg : ((Finset.univ : Finset (Fin (k + 1 + m))).filter (fun u => u < s)).image Fin.val =
              Finset.range s.val := by
            ext y
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              Finset.mem_range]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
        rw [hs] at h1
        have h2 : kp.filter (fun x => x < (⟨t.val, by omega⟩ : Fin (l + 1 + m))) =
            kp.filter (fun x => x.val < t.val) := by ext x; simp [Fin.lt_def]
        rw [h2, hcard_lt] at h1
        exact h1.symm
      rw [hs_eq] at hs
      exact congrArg Fin.val hs
    rw [← ev.lt_iff_lt, hspec, hspec]
    have hj_eq := hep_prefix j hjw
    exact hp.2.2.2.2.2.2 (ep i) (ep j) (ep.strictMono hij) (by omega)

private noncomputable def inflatePerm {l m : ℕ} (S : Finset (Fin l))
    (q : Equiv.Perm (Fin (S.card + 1 + m))) : Equiv.Perm (Fin (l + 1 + m)) :=
  let sz := blockSize l m S
  let hsum1 : (∑ i : Fin (S.card + 1 + m), sz (q i)) = l + 1 + m :=
    (Equiv.sum_comp q sz).trans (sum_blockSize l m S)
  let hsum2 : (∑ j : Fin (S.card + 1 + m), sz j) = l + 1 + m :=
    sum_blockSize l m S
  let ePos : (Σ i : Fin (S.card + 1 + m), Fin (sz (q i))) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv (fun i => sz (q i))).trans (finCongr hsum1)
  let eValB : (Σ j : Fin (S.card + 1 + m), Fin (sz j)) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv sz).trans (finCongr hsum2)
  ePos.symm.trans ((Equiv.sigmaCongr q (fun _ => Equiv.refl _)).trans eValB)

private lemma inflatePerm_apply {l m : ℕ} (S : Finset (Fin l))
    (q : Equiv.Perm (Fin (S.card + 1 + m)))
    (i : Fin (S.card + 1 + m)) (r : Fin (blockSize l m S (q i))) :
    inflatePerm S q
      (((sigmaFinEquiv (fun t => blockSize l m S (q t))).trans
        (finCongr ((Equiv.sum_comp q (blockSize l m S)).trans (sum_blockSize l m S)))) ⟨i, r⟩) =
      ((sigmaFinEquiv (blockSize l m S)).trans (finCongr (sum_blockSize l m S))) ⟨q i, r⟩ := by
  dsimp only [inflatePerm]
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  rfl

private lemma inflatePerm_goodU {l m w : ℕ} (hm : 1 ≤ m) (S : Finset (Fin l))
    {q : Equiv.Perm (Fin (S.card + 1 + m))} (hq : GoodE S.card m w q) :
    GoodU l m w (inflatePerm S q) := by
  let k := S.card
  let sz := blockSize l m S
  have hsum_eq : (∑ i : Fin (k + 1 + m), sz (q i)) = ∑ j : Fin (k + 1 + m), sz j :=
    Equiv.sum_comp q sz
  have hsum2 : (∑ j : Fin (k + 1 + m), sz j) = l + 1 + m := sum_blockSize l m S
  let ePos : (Σ i : Fin (k + 1 + m), Fin (sz (q i))) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv (fun i => sz (q i))).trans (finCongr (hsum_eq.trans hsum2))
  let eValB : (Σ j : Fin (k + 1 + m), Fin (sz j)) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv sz).trans (finCongr hsum2)
  let p := inflatePerm S q
  have hp_apply : ∀ (i : Fin (k + 1 + m)) (r : Fin (sz (q i))),
      p (ePos ⟨i, r⟩) = eValB ⟨q i, r⟩ := fun i r => inflatePerm_apply S q i r
  have heValB_val : ∀ (j : Fin (k + 1 + m)) (r : Fin (sz j)),
      (eValB ⟨j, r⟩).val = prefSum sz j + r.val := fun _ _ => rfl
  have hePos_val : ∀ (i : Fin (k + 1 + m)) (r : Fin (sz (q i))),
      (ePos ⟨i, r⟩).val = prefSum (fun t => sz (q t)) i + r.val := fun _ _ => rfl
  have heValB_lt_iff : ∀ x y, eValB x < eValB y ↔ lexLt x y := fun x y => by
    show sigmaFinEquiv sz x < sigmaFinEquiv sz y ↔ lexLt x y
    exact sigmaFinEquiv_lt_iff sz x y
  have hePos_lt_iff : ∀ x y, ePos x < ePos y ↔ lexLt x y := fun x y => by
    show sigmaFinEquiv (fun t => sz (q t)) x < sigmaFinEquiv (fun t => sz (q t)) y ↔ lexLt x y
    exact sigmaFinEquiv_lt_iff (fun t => sz (q t)) x y
  have hval_lt_l : ∀ (j : Fin (k + 1 + m)) (r : Fin (sz j)),
      (eValB ⟨j, r⟩).val < l → j.val ≤ k := by
    intro j r hlt
    by_contra hgt
    push Not at hgt
    have hk_gt : (eVal l m S j).val > l := (eVal_gt_iff_gt l m S j).mpr hgt
    have hsz1 : sz j = 1 := blockSize_high l m S j hgt
    have hr0 : r.val = 0 := by have := r.isLt; omega
    have hpref : prefSum sz j + sz j = (eVal l m S j).val + 1 := prefSum_blockSize l m S j
    rw [heValB_val] at hlt
    omega
  have hval_ge_l_of_gt : ∀ (j : Fin (k + 1 + m)) (r : Fin (sz j)),
      k < j.val → l < (eValB ⟨j, r⟩).val := by
    intro j r hj
    have hk_gt : l < (eVal l m S j).val := (eVal_gt_iff_gt l m S j).mpr hj
    have hsz1 : sz j = 1 := blockSize_high l m S j hj
    have hr0 : r.val = 0 := by have := r.isLt; omega
    have hpref : prefSum sz j + sz j = (eVal l m S j).val + 1 := prefSum_blockSize l m S j
    rw [heValB_val]
    omega
  have havoid_pat : ∀ {r : ℕ} (pat : Fin r → ℕ),
      (∀ a : Fin r, (ha : a.val + 1 < r) → pat a < pat ⟨a.val + 1, ha⟩ →
        ∃ c : Fin r, pat a < pat c ∧ pat c < pat ⟨a.val + 1, ha⟩) →
      AvoidsPattern q pat → AvoidsPattern p pat := by
    intro r pat hpat hqav
    have hraw := avoids_inflate sz q pat hpat hqav
    rintro ⟨pos, hpos⟩
    apply hraw
    let fc : Fin (l + 1 + m) ≃o Fin (∑ j : Fin (k + 1 + m), sz j) :=
      { toEquiv := finCongr hsum2.symm
        map_rel_iff' := Iff.rfl }
    refine ⟨pos.trans fc.toOrderEmbedding, fun a b => ?_⟩
    have hfc : ∀ x : Fin (l + 1 + m),
        ((finCongr hsum_eq.symm).trans
          ((sigmaFinEquiv (fun i => sz (q i))).symm.trans
            ((Equiv.sigmaCongr q (fun _ => Equiv.refl _)).trans (sigmaFinEquiv sz))))
          (fc x) = fc (p x) := by
      intro x
      obtain ⟨⟨i, r⟩, rfl⟩ := ePos.surjective x
      rw [hp_apply]
      have harg : finCongr hsum_eq.symm (fc (ePos ⟨i, r⟩)) =
          sigmaFinEquiv (fun t => sz (q t)) ⟨i, r⟩ := Fin.ext rfl
      simp only [Equiv.trans_apply]
      rw [harg, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    have hpt : ∀ x, (pos.trans fc.toOrderEmbedding) x = fc (pos x) := fun _ => rfl
    rw [hpt a, hpt b, hfc (pos a), hfc (pos b), fc.lt_iff_lt]
    exact hpos a b
  have hq0_gt : k < (q ⟨0, by omega⟩).val := by
    have hge := hq.2.2.2.2.2.1 ⟨0, by omega⟩ rfl
    have hne : (q ⟨0, by omega⟩).val ≠ k := by
      intro heq
      have h1 : q ⟨0, by omega⟩ = q ⟨k + m, by omega⟩ :=
        Fin.ext (by rw [heq, hq.2.2.1 ⟨k + m, by omega⟩ rfl])
      have h2 := congrArg Fin.val (q.injective h1)
      dsimp at h2; omega
    omega
  refine ⟨havoid_pat _ pat2143_no_adj_inc hq.1, havoid_pat _ pat415263_no_adj_inc hq.2.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- p (l + m) = l
    intro i hi
    let ilast : Fin (k + 1 + m) := ⟨k + m, by omega⟩
    let rlast : Fin (sz (q ilast)) := ⟨sz (q ilast) - 1, by have : 0 < sz (q ilast) := blockSize_pos l m S (q ilast); omega⟩
    have hieq : i = ePos ⟨ilast, rlast⟩ := by
      apply Fin.ext
      rw [hi, hePos_val]
      have h1 : prefSum (fun t => sz (q t)) ilast + sz (q ilast) = l + 1 + m := by
        have hall : insert ilast (Finset.univ.filter (fun t : Fin (k + 1 + m) => t < ilast)) =
            Finset.univ := by
          ext t
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
            Fin.lt_def, iff_true]
          change t.val = k + m ∨ t.val < k + m
          have := t.isLt
          omega
        have hnot : ilast ∉ Finset.univ.filter (fun t : Fin (k + 1 + m) => t < ilast) := by simp
        have hsum : ∑ t : Fin (k + 1 + m), sz (q t) =
            prefSum (fun t => sz (q t)) ilast + sz (q ilast) := by
          rw [← hall, Finset.sum_insert hnot, add_comm]; rfl
        rw [← hsum, hsum_eq, hsum2]
      have h2 : 0 < sz (q ilast) := blockSize_pos l m S (q ilast)
      have hrl : rlast.val = sz (q ilast) - 1 := rfl
      rw [hrl]
      omega
    rw [hieq]
    change (p (ePos ⟨ilast, rlast⟩)).val = l
    rw [hp_apply]
    have hql : q ilast = ⟨k, by omega⟩ := Fin.ext (hq.2.2.1 ilast rfl)
    have hval_last : (eValB ⟨q ilast, rlast⟩).val = (eVal l m S (q ilast)).val := by
      rw [heValB_val]
      have h1 : prefSum sz (q ilast) + sz (q ilast) = (eVal l m S (q ilast)).val + 1 :=
        prefSum_blockSize l m S (q ilast)
      have h2 : 0 < sz (q ilast) := blockSize_pos l m S (q ilast)
      have hrl : rlast.val = sz (q ilast) - 1 := rfl
      rw [hrl]
      omega
    rw [hval_last, hql]
    exact (eVal_eq_iff_eq l m S ⟨k, by omega⟩).mpr rfl
  · -- lows increasing
    intro i j hij hpi hpj
    obtain ⟨⟨i₁, r₁⟩, rfl⟩ := ePos.surjective i
    obtain ⟨⟨i₂, r₂⟩, rfl⟩ := ePos.surjective j
    change (p (ePos ⟨i₁, r₁⟩)).val < l at hpi
    change (p (ePos ⟨i₂, r₂⟩)).val < l at hpj
    change p (ePos ⟨i₁, r₁⟩) < p (ePos ⟨i₂, r₂⟩)
    rw [hp_apply] at hpi
    rw [hp_apply] at hpj
    rw [hp_apply, hp_apply]
    rw [hePos_lt_iff] at hij
    rw [heValB_lt_iff]
    have hqi1 : (q i₁).val ≤ k := hval_lt_l (q i₁) r₁ hpi
    have hqi2 : (q i₂).val ≤ k := hval_lt_l (q i₂) r₂ hpj
    rcases hij with h1 | ⟨rfl, h2⟩
    · refine Or.inl ?_
      by_cases hq2k : (q i₂).val < k
      · by_cases hq1k : (q i₁).val < k
        · exact hq.2.2.2.1 i₁ i₂ h1 hq1k hq2k
        · exfalso
          have hq1_eq : q i₁ = ⟨k, by omega⟩ := Fin.ext (by change (q i₁).val = k; omega)
          have hi1_last : i₁ = ⟨k + m, by omega⟩ := q.injective (by rw [hq1_eq]; exact Fin.ext (hq.2.2.1 ⟨k + m, by omega⟩ rfl).symm)
          have : i₁.val < i₂.val := h1
          rw [hi1_last] at this; change k + m < i₂.val at this; have := i₂.isLt; omega
      · have hne : q i₁ ≠ q i₂ := fun h => ne_of_lt h1 (q.injective h)
        have : (q i₁).val ≠ (q i₂).val := fun h => hne (Fin.ext h)
        show (q i₁).val < (q i₂).val
        omega
    · exact Or.inr ⟨rfl, h2⟩
  · -- p 0 ≠ 0 when l > 0
    intro hl0 i hi
    have hieq : i = ePos ⟨⟨0, by omega⟩, ⟨0, blockSize_pos l m S _⟩⟩ := by
      apply Fin.ext
      rw [hi, hePos_val, prefSum_zero (by omega)]
      rfl
    rw [hieq]
    change (p (ePos ⟨⟨0, by omega⟩, ⟨0, blockSize_pos l m S _⟩⟩)).val ≠ 0
    rw [hp_apply]
    have hgt := hval_ge_l_of_gt (q ⟨0, by omega⟩) ⟨0, blockSize_pos l m S _⟩ hq0_gt
    omega
  · -- w ≤ l + 1 + m
    have hS_le : S.card ≤ l := by simpa using Finset.card_le_univ S
    have := hq.2.2.2.2.2.2.2.1
    omega
  · -- first w entries increasing
    intro i j hij hjw
    -- Every position t < w in q has q t > k, hence blockSize = 1 and ePos ⟨t, 0⟩ = t
    have hq_pref_gt : ∀ t : Fin (k + 1 + m), t.val < w → k < (q t).val := by
      intro t htw
      by_cases ht0 : t.val = 0
      · have : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [this]; exact hq0_gt
      · have hlt : (⟨0, by omega⟩ : Fin (k + 1 + m)) < t := by show 0 < t.val; omega
        have hcmp := hq.2.2.2.2.2.2.2.2 ⟨0, by omega⟩ t hlt htw
        have : (q ⟨0, by omega⟩).val < (q t).val := hcmp
        omega
    have hpref_eq : ∀ t : Fin (k + 1 + m), t.val < w →
        prefSum (fun u => sz (q u)) t = t.val := by
      intro t htw
      unfold prefSum
      have h1 : ∀ u ∈ Finset.univ.filter (fun u : Fin (k + 1 + m) => u < t), sz (q u) = 1 := by
        intro u hu
        have hut : u < t := (Finset.mem_filter.mp hu).2
        have huw : u.val < w := lt_trans hut htw
        exact blockSize_high l m S (q u) (hq_pref_gt u huw)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      have himg : (Finset.univ.filter (fun u : Fin (k + 1 + m) => u < t)).image Fin.val =
          Finset.range t.val := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Finset.mem_range]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
      rw [← Finset.card_range t.val, ← himg, Finset.card_image_of_injective _ Fin.val_injective]
    have hw_le : w ≤ k + 1 + m := hq.2.2.2.2.2.2.2.1
    have hiw : i.val < w := lt_trans hij hjw
    let i' : Fin (k + 1 + m) := ⟨i.val, by omega⟩
    let j' : Fin (k + 1 + m) := ⟨j.val, by omega⟩
    have hieq : i = ePos ⟨i', ⟨0, blockSize_pos l m S (q i')⟩⟩ := by
      apply Fin.ext; rw [hePos_val, hpref_eq i' hiw]; rfl
    have hjeq : j = ePos ⟨j', ⟨0, blockSize_pos l m S (q j')⟩⟩ := by
      apply Fin.ext; rw [hePos_val, hpref_eq j' hjw]; rfl
    rw [hieq, hjeq]
    change p (ePos ⟨i', ⟨0, blockSize_pos l m S (q i')⟩⟩) < p (ePos ⟨j', ⟨0, blockSize_pos l m S (q j')⟩⟩)
    rw [hp_apply, hp_apply, heValB_lt_iff]
    exact Or.inl (hq.2.2.2.2.2.2.2.2 i' j' hij hjw)

private lemma sigma_fin_ext {N : ℕ} {sz : Fin N → ℕ} {i₁ i₂ : Fin N}
    {r₁ : Fin (sz i₁)} {r₂ : Fin (sz i₂)} (hi : i₁ = i₂) (hr : r₁.val = r₂.val) :
    (⟨i₁, r₁⟩ : Σ i : Fin N, Fin (sz i)) = ⟨i₂, r₂⟩ := by
  subst hi
  congr 1
  exact Fin.ext hr

private lemma eVal_cast {l m : ℕ} {S₁ S₂ : Finset (Fin l)} (hS : S₁ = S₂)
    (x : Fin (S₁.card + 1 + m)) :
    eVal l m S₂ (finCongr (by rw [hS]) x) = eVal l m S₁ x := by
  subst hS
  rfl

private lemma orderEmbOfFin_cast {α : Type*} [LinearOrder α] {A B : Finset α}
    (hAB : A = B) {m n : ℕ} (hA : A.card = m) (hB : B.card = n) (hmn : m = n)
    (i : Fin n) :
    A.orderEmbOfFin hA ((finCongr hmn).symm i) = B.orderEmbOfFin hB i := by
  subst hAB
  subst hmn
  rfl

private lemma subtype_goodE_heq {l m w : ℕ} {S₁ S₂ : Finset (Fin l)} (hS : S₁ = S₂)
    {q₁ : {q : Equiv.Perm (Fin (S₁.card + 1 + m)) // GoodE S₁.card m w q}}
    {q₂ : {q : Equiv.Perm (Fin (S₂.card + 1 + m)) // GoodE S₂.card m w q}}
    (h : (finCongr (by rw [hS])).symm.trans (q₁.val.trans (finCongr (by rw [hS]))) = q₂.val) :
    HEq q₁ q₂ := by
  subst hS
  apply heq_of_eq
  apply Subtype.ext
  simpa using h

private lemma lowRuns_inflate {l m w : ℕ} (hm : 1 ≤ m) (S : Finset (Fin l))
    {q : Equiv.Perm (Fin (S.card + 1 + m))} (hq : GoodE S.card m w q) :
    lowRuns (inflatePerm S q) = S := by
  let k := S.card
  let sz := blockSize l m S
  have hsum_eq : (∑ i : Fin (k + 1 + m), sz (q i)) = ∑ j : Fin (k + 1 + m), sz j :=
    Equiv.sum_comp q sz
  have hsum2 : (∑ j : Fin (k + 1 + m), sz j) = l + 1 + m := sum_blockSize l m S
  let ePos : (Σ i : Fin (k + 1 + m), Fin (sz (q i))) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv (fun i => sz (q i))).trans (finCongr (hsum_eq.trans hsum2))
  let eValB : (Σ j : Fin (k + 1 + m), Fin (sz j)) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv sz).trans (finCongr hsum2)
  let p := inflatePerm S q
  have hp_apply : ∀ (i : Fin (k + 1 + m)) (r : Fin (sz (q i))),
      p (ePos ⟨i, r⟩) = eValB ⟨q i, r⟩ := fun i r => inflatePerm_apply S q i r
  ext v
  simp only [lowRuns, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨⟨j, r⟩, hv_eq⟩ := eValB.surjective ⟨v.val, by omega⟩
  let i := q.symm j
  have hqi : q i = j := q.apply_symm_apply j
  let r' : Fin (sz (q i)) := ⟨r.val, by rw [hqi]; exact r.isLt⟩
  have hpsym : p.symm ⟨v.val, by omega⟩ = ePos ⟨i, r'⟩ := by
    apply p.injective
    rw [Equiv.apply_symm_apply, hp_apply, ← hv_eq]
    congr 1
    exact sigma_fin_ext hqi.symm rfl
  have hv_lt : (eValB ⟨j, r⟩).val < l := by rw [hv_eq]; exact v.isLt
  have hj_le_k : j.val ≤ k := by
    by_contra hgt
    push Not at hgt
    have hk_gt : l < (eVal l m S j).val := (eVal_gt_iff_gt l m S j).mpr hgt
    have hsz1 : sz j = 1 := blockSize_high l m S j hgt
    have hr0 : r.val = 0 := by have := r.isLt; omega
    have hpref : prefSum sz j + sz j = (eVal l m S j).val + 1 := prefSum_blockSize l m S j
    have hv1 : (eValB ⟨j, r⟩).val = prefSum sz j + r.val := rfl
    omega
  constructor
  · rintro ⟨hnext_lt, hnext_gt⟩
    by_cases hrend : r.val + 1 < sz j
    · exfalso
      have hr'_val : r'.val = r.val := rfl
      have hr'end : r'.val + 1 < sz (q i) := by rw [hr'_val, hqi]; exact hrend
      have hnext_eq : (⟨(p.symm ⟨v.val, by omega⟩).val + 1, hnext_lt⟩ : Fin (l + 1 + m)) =
          ePos ⟨i, ⟨r'.val + 1, hr'end⟩⟩ := by
        apply Fin.ext
        change (p.symm ⟨v.val, by omega⟩).val + 1 = (ePos ⟨i, ⟨r'.val + 1, hr'end⟩⟩).val
        rw [hpsym]
        change (prefSum (fun t => sz (q t)) i + r'.val) + 1 =
          prefSum (fun t => sz (q t)) i + (r'.val + 1)
        omega
      rw [hnext_eq, hp_apply] at hnext_gt
      have hle_last : (eValB ⟨q i, ⟨r'.val + 1, hr'end⟩⟩).val ≤ (eVal l m S j).val := by
        have h1 : (eValB ⟨q i, ⟨r'.val + 1, hr'end⟩⟩).val = prefSum sz (q i) + (r'.val + 1) := rfl
        rw [h1, hr'_val, hqi]
        have h2 : prefSum sz j + sz j = (eVal l m S j).val + 1 := prefSum_blockSize l m S j
        omega
      have hj_val_le : (eVal l m S j).val ≤ l := by
        rcases lt_or_eq_of_le hj_le_k with hlt | heq
        · exact le_of_lt ((eVal_lt_iff_lt l m S j).mpr hlt)
        · exact le_of_eq ((eVal_eq_iff_eq l m S j).mpr heq)
      omega
    · have hrend_eq : r.val = sz j - 1 := by have := r.isLt; omega
      have hv_eVal : (⟨v.val, by omega⟩ : Fin (l + 1 + m)) = eVal l m S j := by
        rw [← hv_eq]
        apply Fin.ext
        have h1 : (eValB ⟨j, r⟩).val = prefSum sz j + r.val := rfl
        have h2 : prefSum sz j + sz j = (eVal l m S j).val + 1 := prefSum_blockSize l m S j
        have h3 : 0 < sz j := blockSize_pos l m S j
        omega
      have hmem := eVal_mem l m S j
      rw [← hv_eVal] at hmem
      simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨_, hS⟩ | hge
      · exact hS
      · have := v.isLt; omega
  · intro hvS
    have hmem : (⟨v.val, by omega⟩ : Fin (l + 1 + m)) ∈ keepVal l m S := by
      simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl ⟨v.isLt, hvS⟩
    have hr_eVal : (⟨v.val, by omega⟩ : Fin (l + 1 + m)) ∈ Set.range (eVal l m S) := by
      rw [eVal_range]; exact hmem
    obtain ⟨j₀, hj₀⟩ := hr_eVal
    have hj₀_eq : (⟨j, r⟩ : Σ j : Fin (k + 1 + m), Fin (sz j)) =
        ⟨j₀, ⟨sz j₀ - 1, by have : 0 < sz j₀ := blockSize_pos l m S j₀; omega⟩⟩ := by
      apply eValB.injective
      rw [hv_eq, ← hj₀]
      apply Fin.ext
      exact (eValBlock_last l m S j₀).symm
    have hjj₀ : j = j₀ := congrArg Sigma.fst hj₀_eq
    have hrend : r.val = sz j - 1 := by
      have h1 : (eValB ⟨j, r⟩).val = prefSum sz j + r.val := rfl
      have h2 : prefSum sz j + sz j = (eVal l m S j).val + 1 := prefSum_blockSize l m S j
      have h3 : 0 < sz j := blockSize_pos l m S j
      have h4 : (eValB ⟨j, r⟩).val = (eVal l m S j).val := by rw [hv_eq, hjj₀, ← hj₀]
      omega
    have hjk : j.val < k := (eVal_lt_iff_lt l m S j).mp (by rw [hjj₀, hj₀]; exact v.isLt)
    have hqi_lt : (q i).val < k := by rw [hqi]; exact hjk
    have hi_ne_last : i.val ≠ k + m := by
      intro hlast
      have := hq.2.2.1 i hlast
      omega
    have hi_ne_pen : i.val + 2 ≠ k + 1 + m := by
      intro hpen
      have := hq.2.2.2.2.2.2.1 i hpen
      omega
    have hi_next_lt : i.val + 1 < k + 1 + m := by have := i.isLt; omega
    let i_next : Fin (k + 1 + m) := ⟨i.val + 1, hi_next_lt⟩
    have hqin_ge : k ≤ (q i_next).val := hq.2.2.2.2.1 i i_next rfl hqi_lt
    have hqin_ne : (q i_next).val ≠ k := by
      intro heq
      have h1 : q i_next = q ⟨k + m, by omega⟩ :=
        Fin.ext (by rw [heq, hq.2.2.1 ⟨k + m, by omega⟩ rfl])
      have h2 := congrArg Fin.val (q.injective h1)
      dsimp [i_next] at h2
      omega
    have hqin_gt : k < (q i_next).val := by omega
    have hpos_next : (p.symm ⟨v.val, by omega⟩).val + 1 =
        (ePos ⟨i_next, ⟨0, blockSize_pos l m S (q i_next)⟩⟩).val := by
      rw [hpsym]
      change (prefSum (fun t => sz (q t)) i + r'.val) + 1 =
        prefSum (fun t => sz (q t)) i_next + 0
      rw [prefSum_succ (fun t => sz (q t)) i hi_next_lt]
      have hpos_sz : 0 < sz (q i) := blockSize_pos l m S (q i)
      have hr'_eq : r'.val = sz (q i) - 1 := by dsimp [r']; rw [hqi, hrend]
      omega
    have hpos_next_lt : (p.symm ⟨v.val, by omega⟩).val + 1 < l + 1 + m := by
      rw [hpos_next]
      exact (ePos ⟨i_next, ⟨0, blockSize_pos l m S (q i_next)⟩⟩).isLt
    refine ⟨hpos_next_lt, ?_⟩
    have heq_pos : (⟨(p.symm ⟨v.val, by omega⟩).val + 1, hpos_next_lt⟩ :
        Fin (l + 1 + m)) = ePos ⟨i_next, ⟨0, blockSize_pos l m S (q i_next)⟩⟩ := Fin.ext hpos_next
    rw [heq_pos, hp_apply]
    have hk_gt : l < (eVal l m S (q i_next)).val := (eVal_gt_iff_gt l m S (q i_next)).mpr hqin_gt
    have hsz1 : sz (q i_next) = 1 := blockSize_high l m S (q i_next) hqin_gt
    have hpref : prefSum sz (q i_next) + sz (q i_next) = (eVal l m S (q i_next)).val + 1 :=
      prefSum_blockSize l m S (q i_next)
    change l < prefSum sz (q i_next) + 0
    omega

private lemma deflate_inflate {l m w : ℕ} (hm : 1 ≤ m) (S : Finset (Fin l))
    {q : Equiv.Perm (Fin (S.card + 1 + m))} (hq : GoodE S.card m w q) :
    ∀ hS : lowRuns (inflatePerm S q) = S,
      (finCongr (by rw [hS] : (lowRuns (inflatePerm S q)).card + 1 + m = S.card + 1 + m)).symm.trans
        ((deflatePerm (inflatePerm S q)).trans
          (finCongr (by rw [hS] : (lowRuns (inflatePerm S q)).card + 1 + m = S.card + 1 + m))) = q := by
  intro hS
  let p := inflatePerm S q
  let k := S.card
  let sz := blockSize l m S
  have hsum_eq : (∑ i : Fin (k + 1 + m), sz (q i)) = ∑ j : Fin (k + 1 + m), sz j :=
    Equiv.sum_comp q sz
  have hsum2 : (∑ j : Fin (k + 1 + m), sz j) = l + 1 + m := sum_blockSize l m S
  let ePos : (Σ i : Fin (k + 1 + m), Fin (sz (q i))) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv (fun i => sz (q i))).trans (finCongr (hsum_eq.trans hsum2))
  let eValB : (Σ j : Fin (k + 1 + m), Fin (sz j)) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv sz).trans (finCongr hsum2)
  have hp_apply : ∀ (i : Fin (k + 1 + m)) (r : Fin (sz (q i))),
      p (ePos ⟨i, r⟩) = eValB ⟨q i, r⟩ := fun i r => inflatePerm_apply S q i r
  let kpS : Finset (Fin (l + 1 + m)) := (keepVal l m S).map p.symm.toEmbedding
  have hkpS : kpS.card = k + 1 + m := by rw [Finset.card_map, card_keepVal]
  let epS : Fin (k + 1 + m) ↪o Fin (l + 1 + m) := kpS.orderEmbOfFin hkpS
  -- Show epS i = ePos ⟨i, last⟩ by uniqueness of OrderEmbedding into kpS
  let emb : Fin (k + 1 + m) ↪o Fin (l + 1 + m) :=
    OrderEmbedding.ofStrictMono
      (fun i => ePos ⟨i, ⟨sz (q i) - 1, by have : 0 < sz (q i) := blockSize_pos l m S (q i); omega⟩⟩)
      (fun a b hab => by
        show sigmaFinEquiv (fun t => sz (q t)) _ < sigmaFinEquiv (fun t => sz (q t)) _
        rw [sigmaFinEquiv_lt_iff]
        exact Or.inl hab)
  have hemb_range : Set.range emb = (kpS : Set (Fin (l + 1 + m))) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, kpS, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨eVal l m S (q i), eVal_mem l m S (q i), ?_⟩
      apply p.injective
      rw [Equiv.apply_symm_apply]
      symm
      change p (ePos ⟨i, ⟨sz (q i) - 1, _⟩⟩) = eVal l m S (q i)
      rw [hp_apply]
      exact Fin.ext (eValBlock_last l m S (q i))
    · rintro ⟨v, hv, rfl⟩
      have hvr : v ∈ Set.range (eVal l m S) := by rw [eVal_range]; exact hv
      obtain ⟨j, rfl⟩ := hvr
      refine ⟨q.symm j, ?_⟩
      apply p.injective
      rw [Equiv.apply_symm_apply]
      change p (ePos ⟨q.symm j, ⟨sz (q (q.symm j)) - 1, _⟩⟩) = eVal l m S j
      rw [hp_apply]
      have hqj : q (q.symm j) = j := q.apply_symm_apply j
      apply Fin.ext
      change (sigmaFinEquiv (blockSize l m S)
        ⟨q (q.symm j), ⟨blockSize l m S (q (q.symm j)) - 1, _⟩⟩).val = (eVal l m S j).val
      rw [eValBlock_last l m S (q (q.symm j)), hqj]
  have hemb_eq : ∀ i : Fin (k + 1 + m), epS i = emb i := by
    intro i
    have hr1 : Set.range epS = (kpS : Set (Fin (l + 1 + m))) := Finset.range_orderEmbOfFin kpS hkpS
    have hcard : ∀ (f : Fin (k + 1 + m) ↪o Fin (l + 1 + m)),
        Set.range f = (kpS : Set (Fin (l + 1 + m))) →
        ∀ t : Fin (k + 1 + m), f t = epS t := by
      intro f hf t
      have hft : f t ∈ Set.range epS := by rw [hr1, ← hf]; exact ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hft
      have hst : s = t := by
        apply Fin.ext
        have h1 : (kpS.filter (fun y => y < f t)).card = t.val := by
          have hbij2 : (kpS.filter (fun y => y < f t)).card =
              ((Finset.univ : Finset (Fin (k + 1 + m))).filter (fun u => u < t)).card := by
            refine Finset.card_bij (fun y hy => ?_) ?_ ?_ ?_
            · have hm : y ∈ Set.range f := by rw [hf]; exact (Finset.mem_filter.mp hy).1
              exact Classical.choose hm
            · intro y hy
              have hm : y ∈ Set.range f := by rw [hf]; exact (Finset.mem_filter.mp hy).1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              rw [← f.lt_iff_lt, Classical.choose_spec hm]
              exact hy.2
            · intro y₁ hy₁ y₂ hy₂ heq
              have hm₁ : y₁ ∈ Set.range f := by rw [hf]; exact (Finset.mem_filter.mp hy₁).1
              have hm₂ : y₂ ∈ Set.range f := by rw [hf]; exact (Finset.mem_filter.mp hy₂).1
              rw [← Classical.choose_spec hm₁, ← Classical.choose_spec hm₂, heq]
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              have hfu : f u ∈ kpS := by
                have : f u ∈ Set.range f := ⟨u, rfl⟩
                rw [hf] at this; exact this
              refine ⟨f u, Finset.mem_filter.mpr ⟨hfu, f.strictMono hu⟩, ?_⟩
              have hm : f u ∈ Set.range f := ⟨u, rfl⟩
              exact f.injective (Classical.choose_spec hm)
          rw [hbij2]
          have himg : ((Finset.univ : Finset (Fin (k + 1 + m))).filter (fun u => u < t)).image Fin.val =
              Finset.range t.val := by
            ext y
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              Finset.mem_range]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
        have h2 : (kpS.filter (fun y => y < epS s)).card = s.val := by
          have hbij2 : (kpS.filter (fun y => y < epS s)).card =
              ((Finset.univ : Finset (Fin (k + 1 + m))).filter (fun u => u < s)).card := by
            refine Finset.card_bij (fun y hy => ?_) ?_ ?_ ?_
            · have hm : y ∈ Set.range epS := by rw [hr1]; exact (Finset.mem_filter.mp hy).1
              exact Classical.choose hm
            · intro y hy
              have hm : y ∈ Set.range epS := by rw [hr1]; exact (Finset.mem_filter.mp hy).1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              rw [← epS.lt_iff_lt, Classical.choose_spec hm]
              exact hy.2
            · intro y₁ hy₁ y₂ hy₂ heq
              have hm₁ : y₁ ∈ Set.range epS := by rw [hr1]; exact (Finset.mem_filter.mp hy₁).1
              have hm₂ : y₂ ∈ Set.range epS := by rw [hr1]; exact (Finset.mem_filter.mp hy₂).1
              rw [← Classical.choose_spec hm₁, ← Classical.choose_spec hm₂, heq]
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              refine ⟨epS u, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem kpS hkpS u, epS.strictMono hu⟩, ?_⟩
              have hm : epS u ∈ Set.range epS := ⟨u, rfl⟩
              exact epS.injective (Classical.choose_spec hm)
          rw [hbij2]
          have himg : ((Finset.univ : Finset (Fin (k + 1 + m))).filter (fun u => u < s)).image Fin.val =
              Finset.range s.val := by
            ext y
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              Finset.mem_range]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
        rw [hs] at h2
        omega
      rw [← hs, hst]
    exact (hcard emb hemb_range i).symm
  apply Equiv.ext
  intro i
  have hspec := deflatePerm_spec p ((finCongr (by rw [hS])).symm i)
  have hspecS : eVal l m S
      ((finCongr (by rw [hS] : (lowRuns p).card + 1 + m = k + 1 + m))
        (deflatePerm p ((finCongr (by rw [hS])).symm i))) = p (epS i) := by
    rw [eVal_cast hS, hspec]
    congr 1
    exact orderEmbOfFin_cast (by rw [hS]) _ hkpS (by rw [hS]) i
  have heq_val : eVal l m S
      ((finCongr (by rw [hS] : (lowRuns p).card + 1 + m = k + 1 + m))
        (deflatePerm p ((finCongr (by rw [hS])).symm i))) = eVal l m S (q i) := by
    rw [hspecS, hemb_eq i]
    change p (ePos ⟨i, ⟨sz (q i) - 1, _⟩⟩) = eVal l m S (q i)
    rw [hp_apply]
    exact Fin.ext (eValBlock_last l m S (q i))
  exact (eVal l m S).injective heq_val

private lemma inflate_deflate {l m w : ℕ} (hm : 1 ≤ m) {p : Equiv.Perm (Fin (l + 1 + m))}
    (hp : GoodU l m w p) :
    inflatePerm (lowRuns p) (deflatePerm p) = p := by
  let S := lowRuns p
  let k := S.card
  let q : Equiv.Perm (Fin (k + 1 + m)) := deflatePerm p
  let sz := blockSize l m S
  let kp : Finset (Fin (l + 1 + m)) := (keepVal l m S).map p.symm.toEmbedding
  have hkp : kp.card = k + 1 + m := by rw [Finset.card_map, card_keepVal]
  let ep : Fin (k + 1 + m) ↪o Fin (l + 1 + m) := kp.orderEmbOfFin hkp
  have hspec : ∀ i, eVal l m S (q i) = p (ep i) := deflatePerm_spec p
  have hsum_eq : (∑ i : Fin (k + 1 + m), sz (q i)) = ∑ j : Fin (k + 1 + m), sz j :=
    Equiv.sum_comp q sz
  have hsum2 : (∑ j : Fin (k + 1 + m), sz j) = l + 1 + m := sum_blockSize l m S
  let ePos : (Σ i : Fin (k + 1 + m), Fin (sz (q i))) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv (fun i => sz (q i))).trans (finCongr (hsum_eq.trans hsum2))
  let eValB : (Σ j : Fin (k + 1 + m), Fin (sz j)) ≃ Fin (l + 1 + m) :=
    (sigmaFinEquiv sz).trans (finCongr hsum2)
  have hinf_apply : ∀ (i : Fin (k + 1 + m)) (r : Fin (sz (q i))),
      inflatePerm S q (ePos ⟨i, r⟩) = eValB ⟨q i, r⟩ := fun i r => inflatePerm_apply S q i r
  -- Key step: for every non-kept low v, pos(v + 1) = pos(v) + 1
  have hstep_run : ∀ (v : Fin (l + 1 + m)) (hvl : v.val < l),
      (⟨v.val, hvl⟩ : Fin l) ∉ S →
      (p.symm ⟨v.val + 1, by omega⟩).val = (p.symm v).val + 1 := by
    intro v hvl hnotS
    have hlast_ne : p.symm v ≠ ⟨l + m, by omega⟩ := by
      intro heq
      have h1 := congrArg p heq
      rw [Equiv.apply_symm_apply] at h1
      have h2 := hp.2.2.1 ⟨l + m, by omega⟩ rfl
      rw [← h1] at h2
      omega
    have hnext_lt : (p.symm v).val + 1 < l + 1 + m := by
      have := (p.symm v).isLt
      have : (p.symm v).val ≠ l + m := fun h => hlast_ne (Fin.ext h)
      omega
    have hnext_le : (p ⟨(p.symm v).val + 1, hnext_lt⟩).val ≤ l := by
      by_contra hgt
      push Not at hgt
      apply hnotS
      simp only [S, lowRuns, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnext_lt, hgt⟩
    have hlt_v : v < p ⟨(p.symm v).val + 1, hnext_lt⟩ := by
      have h := goodU_nonhigh_mono hp (show p.symm v < ⟨(p.symm v).val + 1, hnext_lt⟩ by
        show (p.symm v).val < (p.symm v).val + 1; omega)
        (by rw [Equiv.apply_symm_apply]; omega) hnext_le
      rwa [Equiv.apply_symm_apply] at h
    have hge_v1 : v.val + 1 ≤ (p ⟨(p.symm v).val + 1, hnext_lt⟩).val := hlt_v
    have hle_v1 : (p ⟨(p.symm v).val + 1, hnext_lt⟩).val ≤ v.val + 1 := by
      by_contra hgt
      push Not at hgt
      have h1 := goodU_nonhigh_pos_mono hp (show v < ⟨v.val + 1, by omega⟩ by
        show v.val < v.val + 1; omega) (by dsimp; omega)
      have h2 := goodU_nonhigh_pos_mono hp
        (show (⟨v.val + 1, by omega⟩ : Fin (l + 1 + m)) < p ⟨(p.symm v).val + 1, hnext_lt⟩ from hgt)
        hnext_le
      rw [Equiv.symm_apply_apply] at h2
      have : (p.symm v).val < (p.symm ⟨v.val + 1, by omega⟩).val := h1
      have : (p.symm ⟨v.val + 1, by omega⟩).val < (p.symm v).val + 1 := h2
      omega
    have heq_p : p ⟨(p.symm v).val + 1, hnext_lt⟩ = ⟨v.val + 1, by omega⟩ :=
      Fin.ext (le_antisymm hle_v1 hge_v1)
    have heq_sym : p.symm ⟨v.val + 1, by omega⟩ = ⟨(p.symm v).val + 1, hnext_lt⟩ := by
      rw [← heq_p, Equiv.symm_apply_apply]
    exact congrArg Fin.val heq_sym
  -- By backward induction inside each block j, pos(eValB ⟨j, r⟩) = ep (q.symm j) - (sz j - 1 - r)
  have hpos_in_block : ∀ (j : Fin (k + 1 + m)) (r : Fin (sz j)),
      (p.symm (eValB ⟨j, r⟩)).val + (sz j - 1 - r.val) = (ep (q.symm j)).val := by
    intro j r
    have htop : (p.symm (eValB ⟨j, ⟨sz j - 1, by have : 0 < sz j := blockSize_pos l m S j; omega⟩⟩)).val =
        (ep (q.symm j)).val := by
      have hv_eq : eValB ⟨j, ⟨sz j - 1, by have : 0 < sz j := blockSize_pos l m S j; omega⟩⟩ = eVal l m S j :=
        Fin.ext (eValBlock_last l m S j)
      rw [hv_eq]
      have h1 := hspec (q.symm j)
      rw [Equiv.apply_symm_apply] at h1
      rw [h1, Equiv.symm_apply_apply]
    -- Induct on d = sz j - 1 - r.val
    generalize hd : sz j - 1 - r.val = d
    induction d generalizing r with
    | zero =>
      have hr_eq : r = ⟨sz j - 1, by have : 0 < sz j := blockSize_pos l m S j; omega⟩ := by
        apply Fin.ext; change r.val = sz j - 1; have := r.isLt; omega
      rw [hr_eq, htop, add_zero]
    | succ d ih =>
      have hr1_lt : r.val + 1 < sz j := by have := r.isLt; omega
      let r1 : Fin (sz j) := ⟨r.val + 1, hr1_lt⟩
      have hih := ih r1 (by change sz j - 1 - (r.val + 1) = d; omega)
      have hv_lt_eVal : (eValB ⟨j, r⟩).val < (eVal l m S j).val := by
        have h1 : (eValB ⟨j, r⟩).val = prefSum sz j + r.val := rfl
        have h2 : prefSum sz j + sz j = (eVal l m S j).val + 1 := prefSum_blockSize l m S j
        omega
      have hj_le_k : j.val ≤ k := by
        by_contra hgt
        push Not at hgt
        have : sz j = 1 := blockSize_high l m S j hgt
        omega
      have hv_lt_l : (eValB ⟨j, r⟩).val < l := by
        have hle_l : (eVal l m S j).val ≤ l := by
          rcases lt_or_eq_of_le hj_le_k with hlt | heq
          · exact le_of_lt ((eVal_lt_iff_lt l m S j).mpr hlt)
          · exact le_of_eq ((eVal_eq_iff_eq l m S j).mpr heq)
        omega
      have hnotS : (⟨(eValB ⟨j, r⟩).val, hv_lt_l⟩ : Fin l) ∉ S := by
        intro hmemS
        have hkv : eValB ⟨j, r⟩ ∈ keepVal l m S := by
          simp only [keepVal, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl ⟨hv_lt_l, hmemS⟩
        have hr_ev : eValB ⟨j, r⟩ ∈ Set.range (eVal l m S) := by rw [eVal_range]; exact hkv
        obtain ⟨j', hj'⟩ := hr_ev
        have hj'_lt : j' < j := by
          rw [← (eVal l m S).lt_iff_lt, hj']
          exact hv_lt_eVal
        have hj'_le_pred : (eVal l m S j').val < prefSum sz j := by
          have hj_lt := j.isLt
          have h1 : j'.val + 1 ≤ j.val := hj'_lt
          have hjne : j.val ≠ 0 := by omega
          have h2 : j' ≤ ⟨j.val - 1, by omega⟩ := by show j'.val ≤ j.val - 1; omega
          have h3 : (eVal l m S j').val ≤ (eVal l m S ⟨j.val - 1, by omega⟩).val :=
            (eVal l m S).monotone h2
          have h4 : prefSum sz j + sz j = (eVal l m S j).val + 1 := prefSum_blockSize l m S j
          have h5 : sz j = (eVal l m S j).val - (eVal l m S ⟨j.val - 1, by omega⟩).val := by
            unfold sz blockSize; rw [dif_neg hjne]
          omega
        have hval_r : (eValB ⟨j, r⟩).val = prefSum sz j + r.val := rfl
        rw [hj'] at hj'_le_pred
        omega
      have hstep := hstep_run (eValB ⟨j, r⟩) hv_lt_l hnotS
      have hr1_val : eValB ⟨j, r1⟩ = ⟨(eValB ⟨j, r⟩).val + 1, by omega⟩ := by
        apply Fin.ext
        change prefSum sz j + (r.val + 1) = (prefSum sz j + r.val) + 1
        omega
      have hstep' : (p.symm (eValB ⟨j, r1⟩)).val = (p.symm (eValB ⟨j, r⟩)).val + 1 := by
        rw [hr1_val]; exact hstep
      omega
  -- Deduce that ep i = prefSum (sz ∘ q) i + sz (q i) - 1 for all i
  have hep_exact : ∀ i : Fin (k + 1 + m),
      (ep i).val + 1 = prefSum (fun t => sz (q t)) i + sz (q i) := by
    -- By induction on i.val!
    have hlow_pos : ∀ i : Fin (k + 1 + m),
        (ep i).val + 1 ≥ sz (q i) ∧
        ∀ (i' : Fin (k + 1 + m)), i' < i → (ep i').val + sz (q i) ≤ (ep i).val := by
      intro i
      have hsz_pos : 0 < sz (q i) := blockSize_pos l m S (q i)
      have h0 := hpos_in_block (q i) ⟨0, hsz_pos⟩
      rw [Equiv.symm_apply_apply] at h0
      have h0_nat : (⟨0, hsz_pos⟩ : Fin (sz (q i))).val = 0 := rfl
      rw [h0_nat] at h0
      refine ⟨by omega, fun i' hi' => ?_⟩
      -- Every position in block i' is strictly less than ep i - (sz (q i) - 1)
      have hpos0 : (p.symm (eValB ⟨q i, ⟨0, hsz_pos⟩⟩)).val =
          (ep i).val - (sz (q i) - 1) := by omega
      -- Show ep i' < p.symm (eValB ⟨q i, 0⟩) because no position in [ep i - (sz(q i)-1), ep i) is in kp
      by_contra hgt
      push Not at hgt
      have hi'_lt : (ep i').val < (ep i).val := ep.strictMono hi'
      let r_hit : Fin (sz (q i)) :=
        ⟨(ep i').val - ((ep i).val - (sz (q i) - 1)), by omega⟩
      have hr_hit_val : r_hit.val = (ep i').val - ((ep i).val - (sz (q i) - 1)) := rfl
      have hr_hit_lt : r_hit.val < sz (q i) - 1 := by rw [hr_hit_val]; omega
      have hpos_hit := hpos_in_block (q i) r_hit
      rw [Equiv.symm_apply_apply] at hpos_hit
      have heq_pos : p.symm (eValB ⟨q i, r_hit⟩) = ep i' := by
        apply Fin.ext; rw [hr_hit_val] at hpos_hit; omega
      have hp_hit : p (ep i') = eValB ⟨q i, r_hit⟩ := by
        rw [← heq_pos, Equiv.apply_symm_apply]
      rw [← hspec i'] at hp_hit
      have hv_lt : (eValB ⟨q i, r_hit⟩).val < (eVal l m S (q i)).val := by
        have h1 : (eValB ⟨q i, r_hit⟩).val = prefSum sz (q i) + r_hit.val := rfl
        have h2 : prefSum sz (q i) + sz (q i) = (eVal l m S (q i)).val + 1 :=
          prefSum_blockSize l m S (q i)
        omega
      have hqi'_lt : q i' < q i := by
        rw [← (eVal l m S).lt_iff_lt, hp_hit]
        exact hv_lt
      have hle_pred : (eVal l m S (q i')).val < prefSum sz (q i) := by
        have hqi_lt := (q i).isLt
        have hne : (q i).val ≠ 0 := by have : (q i').val < (q i).val := hqi'_lt; omega
        have h2 : q i' ≤ ⟨(q i).val - 1, by omega⟩ := by
          show (q i').val ≤ (q i).val - 1; have : (q i').val < (q i).val := hqi'_lt; omega
        have h3 : (eVal l m S (q i')).val ≤ (eVal l m S ⟨(q i).val - 1, by omega⟩).val :=
          (eVal l m S).monotone h2
        have h4 : prefSum sz (q i) + sz (q i) = (eVal l m S (q i)).val + 1 :=
          prefSum_blockSize l m S (q i)
        have h5 : sz (q i) = (eVal l m S (q i)).val - (eVal l m S ⟨(q i).val - 1, by omega⟩).val := by
          unfold sz blockSize; rw [dif_neg hne]
        omega
      have hval_hit : (eValB ⟨q i, r_hit⟩).val = prefSum sz (q i) + r_hit.val := rfl
      rw [hp_hit] at hle_pred
      omega
    -- Lower bound: prefSum (sz ∘ q) i + sz (q i) ≤ (ep i).val + 1 by induction on i.val
    have hlb : ∀ i : Fin (k + 1 + m),
        prefSum (fun t => sz (q t)) i + sz (q i) ≤ (ep i).val + 1 := by
      rintro ⟨iv, hiv⟩
      induction iv with
      | zero =>
        rw [prefSum_zero (by omega), zero_add]
        exact (hlow_pos ⟨0, hiv⟩).1
      | succ t ih =>
        have hsucc := prefSum_succ (fun u => sz (q u)) ⟨t, by omega⟩ hiv
        dsimp only at hsucc
        rw [hsucc]
        have h1 := ih (by omega)
        have h2 := (hlow_pos ⟨t + 1, hiv⟩).2 ⟨t, by omega⟩ (by show t < t + 1; omega)
        omega
    -- Upper bound at the last index equals l + 1 + m, forcing equality at every i!
    have hlast_eq : (ep ⟨k + m, by omega⟩).val + 1 = l + 1 + m := by
      have hmem_last : (⟨l + m, by omega⟩ : Fin (l + 1 + m)) ∈ kp := by
        simp only [kp, Finset.mem_map, Equiv.toEmbedding_apply]
        refine ⟨⟨l, by omega⟩, by simp [keepVal], ?_⟩
        apply p.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (hp.2.2.1 ⟨l + m, by omega⟩ rfl).symm
      have hr : (⟨l + m, by omega⟩ : Fin (l + 1 + m)) ∈ Set.range ep := by
        rw [Finset.range_orderEmbOfFin kp hkp]; exact hmem_last
      obtain ⟨j, hj⟩ := hr
      have hle : (⟨l + m, by omega⟩ : Fin (l + 1 + m)) ≤ ep ⟨k + m, by omega⟩ :=
        hj ▸ ep.monotone (by show j.val ≤ k + m; have := j.isLt; omega)
      have hle_val : l + m ≤ (ep ⟨k + m, by omega⟩).val := hle
      have hlt : (ep ⟨k + m, by omega⟩).val < l + 1 + m := (ep ⟨k + m, by omega⟩).isLt
      omega
    have hub : ∀ i : Fin (k + 1 + m),
        (ep i).val + 1 ≤ prefSum (fun t => sz (q t)) i + sz (q i) := by
      intro i
      -- Induction downward from k + m
      generalize hd : k + m - i.val = d
      induction d generalizing i with
      | zero =>
        have hieq : i = ⟨k + m, by omega⟩ := Fin.ext (by change i.val = k + m; have := i.isLt; omega)
        rw [hieq, hlast_eq]
        have hall : insert (⟨k + m, by omega⟩ : Fin (k + 1 + m))
            (Finset.univ.filter (fun t : Fin (k + 1 + m) => t < ⟨k + m, by omega⟩)) = Finset.univ := by
          ext t
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff, Fin.lt_def, iff_true]
          change t.val = k + m ∨ t.val < k + m
          have := t.isLt
          omega
        have hnot : (⟨k + m, by omega⟩ : Fin (k + 1 + m)) ∉
            Finset.univ.filter (fun t : Fin (k + 1 + m) => t < ⟨k + m, by omega⟩) := by simp
        have hsum : ∑ t : Fin (k + 1 + m), sz (q t) =
            prefSum (fun t => sz (q t)) ⟨k + m, by omega⟩ + sz (q ⟨k + m, by omega⟩) := by
          rw [← hall, Finset.sum_insert hnot, add_comm]; rfl
        rw [← hsum, hsum_eq, hsum2]
      | succ d ih =>
        have hi1 : i.val + 1 < k + 1 + m := by omega
        let i_next : Fin (k + 1 + m) := ⟨i.val + 1, hi1⟩
        have hnext_ub := ih i_next (by dsimp [i_next]; omega)
        have hsucc := prefSum_succ (fun t => sz (q t)) i hi1
        dsimp only [i_next] at hnext_ub
        rw [hsucc] at hnext_ub
        have hgap := (hlow_pos i_next).2 i (by show i.val < i.val + 1; omega)
        dsimp only [i_next] at hgap
        omega
    intro i
    exact le_antisymm (hub i) (hlb i)
  -- Finally conclude inflatePerm S q = p on every position ePos ⟨i, r⟩!
  apply Equiv.ext
  intro x
  obtain ⟨⟨i, r⟩, rfl⟩ := ePos.surjective x
  rw [hinf_apply]
  have hpos := hpos_in_block (q i) r
  rw [Equiv.symm_apply_apply] at hpos
  have hep := hep_exact i
  have heq : p.symm (eValB ⟨q i, r⟩) = ePos ⟨i, r⟩ := by
    apply Fin.ext
    change (p.symm (eValB ⟨q i, r⟩)).val = prefSum (fun t => sz (q t)) i + r.val
    have hsz : 0 < sz (q i) := blockSize_pos l m S (q i)
    have hr := r.isLt
    omega
  have hp_eq := congrArg p heq
  rw [Equiv.apply_symm_apply] at hp_eq
  exact hp_eq

private theorem deflation_bijection (l m w : ℕ) (hm : 1 ≤ m) :
    Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) // GoodU l m w p} =
      ∑ k ∈ Finset.range (l + 1), l.choose k *
        Nat.card {q : Equiv.Perm (Fin (k + 1 + m)) // GoodE k m w q} := by
  classical
  let e : {p : Equiv.Perm (Fin (l + 1 + m)) // GoodU l m w p} ≃
      Σ S : Finset (Fin l), {q : Equiv.Perm (Fin (S.card + 1 + m)) // GoodE S.card m w q} :=
    { toFun := fun ⟨p, hp⟩ => ⟨lowRuns p, ⟨deflatePerm p, deflatePerm_goodE hm hp⟩⟩
      invFun := fun ⟨S, ⟨q, hq⟩⟩ => ⟨inflatePerm S q, inflatePerm_goodU hm S hq⟩
      left_inv := fun ⟨p, hp⟩ => Subtype.ext (inflate_deflate hm hp)
      right_inv := fun ⟨S, ⟨q, hq⟩⟩ => by
        have hS : lowRuns (inflatePerm S q) = S := lowRuns_inflate hm S hq
        exact Sigma.ext hS (subtype_goodE_heq hS (deflate_inflate hm S hq hS)) }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (l + 1))
    (g := fun S : Finset (Fin l) => S.card)
    (fun S _ => Finset.mem_range.mpr (by
      have := Finset.card_le_univ S
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega))]
  apply Finset.sum_congr rfl
  intro k _
  have hconst : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin l) => S.card = k),
      Fintype.card {q : Equiv.Perm (Fin (S.card + 1 + m)) // GoodE S.card m w q} =
      ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin l) => S.card = k),
      Nat.card {q : Equiv.Perm (Fin (k + 1 + m)) // GoodE k m w q} := by
    apply Finset.sum_congr rfl
    intro S hS
    have hSk : S.card = k := (Finset.mem_filter.mp hS).2
    rw [← Nat.card_eq_fintype_card]
    subst hSk
    rfl
  rw [hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  have hpow : Finset.univ.filter (fun S : Finset (Fin l) => S.card = k) =
      (Finset.univ : Finset (Fin l)).powersetCard k := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end OMA_a022558_R1_H2_R1_H3_R1_H1_Aux

theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1_H3_R1.H1 := by
  intro u E hu hE l m w hm
  rw [hu l m w]
  have hEq : (∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * E k m w) =
      ((∑ k ∈ Finset.range (l + 1), l.choose k *
        Nat.card {q : Equiv.Perm (Fin (k + 1 + m)) //
          OMA_a022558_R1_H2_R1_H3_R1_H1_Aux.GoodE k m w q} : ℕ) : ℤ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [hE k m w]
    rfl
  rw [hEq]
  change ((Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
    OMA_a022558_R1_H2_R1_H3_R1_H1_Aux.GoodU l m w p} : ℕ) : ℤ) = _
  exact congrArg Nat.cast (OMA_a022558_R1_H2_R1_H3_R1_H1_Aux.deflation_bijection l m w hm)
