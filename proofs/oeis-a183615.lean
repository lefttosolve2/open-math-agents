import OMAStatements.S_oeis_a183615
import Mathlib

/-!
# Proof of OEIS A183615

We prove both conjectures in `OMA.S_oeis_a183615.main`:
1. The recurrence `a n = 12 * a (n - 1) - 24 * a (n - 2)` for `n >= 3`, by partitioning
   valid rows `Fin 3 -> Fin 5` into two `S_5`-orbits (Type A with `r 0 = r 2` of size 20,
   and Type B with pairwise distinct entries of size 60) with exact 2x2 transfer matrix
   `[[6, 6], [2, 6]]`.
2. Existence and uniqueness of the continued fraction tail family `G : Nat -> PowerSeries Rat`,
   by showing that the defining continued fraction equation is equivalent to the linear
   shift relation `G k = 1 + C (2^k) + 2 * X * G (k + 1)`, whose unique solution is
   `G k = mk (fun m => 2^m * (1 + 2^(k + m)))`, and verifying the generating function
   identity `F * (X * (3 - G 0)) = G 0 - 2`.
-/

namespace OMA.A183615Proof

open OMA.S_oeis_a183615 PowerSeries

private abbrev Row := Fin 3 → Fin 5

private def isTypeA (r : Row) : Prop :=
  r 0 ≠ r 1 ∧ r 0 = r 2

private def isTypeB (r : Row) : Prop :=
  r 0 ≠ r 1 ∧ r 1 ≠ r 2 ∧ r 0 ≠ r 2

private instance : DecidablePred isTypeA := fun _ => inferInstanceAs (Decidable (_ ∧ _))
private instance : DecidablePred isTypeB := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private instance (r s : Row) : Decidable (Compatible r s) := by
  unfold Compatible
  infer_instance

private lemma compatible_row_left {r s : Row} (h : Compatible r s) :
    isTypeA r ∨ isTypeB r := by
  have h01 : r 0 ≠ r 1 := by
    have hinj := h 0
    intro heq
    have h01' : (0 : Fin 4) = 1 := hinj (by simpa using heq)
    exact absurd h01' (by decide)
  have h12 : r 1 ≠ r 2 := by
    have hinj := h 1
    intro heq
    have h01' : (0 : Fin 4) = 1 := hinj (by simpa using heq)
    exact absurd h01' (by decide)
  by_cases h02 : r 0 = r 2
  · exact Or.inl ⟨h01, h02⟩
  · exact Or.inr ⟨h01, h12, h02⟩

private lemma compatible_row_right {r s : Row} (h : Compatible r s) :
    isTypeA s ∨ isTypeB s := by
  have h01 : s 0 ≠ s 1 := by
    have hinj := h 0
    intro heq
    have h23 : (2 : Fin 4) = 3 := hinj (by simpa using heq)
    exact absurd h23 (by decide)
  have h12 : s 1 ≠ s 2 := by
    have hinj := h 1
    intro heq
    have h23 : (2 : Fin 4) = 3 := hinj (by simpa using heq)
    exact absurd h23 (by decide)
  by_cases h02 : s 0 = s 2
  · exact Or.inl ⟨h01, h02⟩
  · exact Or.inr ⟨h01, h12, h02⟩

private lemma not_typeA_and_typeB {r : Row} (hA : isTypeA r) (hB : isTypeB r) : False :=
  hB.2.2 hA.2

private lemma compatible_comp_perm (σ : Equiv.Perm (Fin 5)) {r s : Row} :
    Compatible (σ ∘ r) (σ ∘ s) ↔ Compatible r s := by
  constructor
  · intro h j x y hxy
    apply h j
    have : ∀ k : Fin 4,
        ![(σ ∘ r) j.castSucc, (σ ∘ r) j.succ, (σ ∘ s) j.castSucc, (σ ∘ s) j.succ] k =
        σ (![r j.castSucc, r j.succ, s j.castSucc, s j.succ] k) := by
      intro k; fin_cases k <;> rfl
    rw [this x, this y, hxy]
  · intro h j x y hxy
    apply h j
    have : ∀ k : Fin 4,
        ![(σ ∘ r) j.castSucc, (σ ∘ r) j.succ, (σ ∘ s) j.castSucc, (σ ∘ s) j.succ] k =
        σ (![r j.castSucc, r j.succ, s j.castSucc, s j.succ] k) := by
      intro k; fin_cases k <;> rfl
    rw [this x, this y] at hxy
    exact σ.injective hxy

private lemma isTypeA_comp_perm (σ : Equiv.Perm (Fin 5)) (r : Row) :
    isTypeA (σ ∘ r) ↔ isTypeA r := by
  simp [isTypeA, Function.comp, σ.injective.eq_iff]

private lemma isTypeB_comp_perm (σ : Equiv.Perm (Fin 5)) (r : Row) :
    isTypeB (σ ∘ r) ↔ isTypeB r := by
  simp [isTypeB, Function.comp, σ.injective.eq_iff]

private lemma exists_perm_typeA {r : Row} (hr : isTypeA r) :
    ∃ σ : Equiv.Perm (Fin 5), σ ∘ r = ![0, 1, 0] := by
  let σ1 : Equiv.Perm (Fin 5) := Equiv.swap (r 0) 0
  let b' := σ1 (r 1)
  have hb' : b' ≠ 0 := by
    intro h
    have : σ1 (r 1) = σ1 (r 0) := by simp [b', h, σ1]
    exact hr.1 (σ1.injective this).symm
  let σ2 : Equiv.Perm (Fin 5) := Equiv.swap b' 1
  refine ⟨σ2 * σ1, ?_⟩
  funext i
  fin_cases i
  · change σ2 (σ1 (r 0)) = 0
    simp only [σ1, Equiv.swap_apply_left, σ2]
    exact Equiv.swap_apply_of_ne_of_ne hb'.symm (by decide)
  · change σ2 (σ1 (r 1)) = 1
    simp [σ2, b']
  · change σ2 (σ1 (r 2)) = 0
    rw [← hr.2]
    simp only [σ1, Equiv.swap_apply_left, σ2]
    exact Equiv.swap_apply_of_ne_of_ne hb'.symm (by decide)

private lemma exists_perm_typeB {r : Row} (hr : isTypeB r) :
    ∃ σ : Equiv.Perm (Fin 5), σ ∘ r = ![0, 1, 2] := by
  let σ1 : Equiv.Perm (Fin 5) := Equiv.swap (r 0) 0
  let b' := σ1 (r 1)
  have hb' : b' ≠ 0 := by
    intro h
    have : σ1 (r 1) = σ1 (r 0) := by simp [b', h, σ1]
    exact hr.1 (σ1.injective this).symm
  let σ2 : Equiv.Perm (Fin 5) := Equiv.swap b' 1
  let τ := σ2 * σ1
  have hτ0 : τ (r 0) = 0 := by
    change σ2 (σ1 (r 0)) = 0
    simp only [σ1, Equiv.swap_apply_left, σ2]
    exact Equiv.swap_apply_of_ne_of_ne hb'.symm (by decide)
  have hτ1 : τ (r 1) = 1 := by
    change σ2 (σ1 (r 1)) = 1
    simp [σ2, b']
  let c' := τ (r 2)
  have hc'0 : c' ≠ 0 := by
    intro h
    have : τ (r 2) = τ (r 0) := by rw [hτ0]; exact h
    exact hr.2.2 (τ.injective this).symm
  have hc'1 : c' ≠ 1 := by
    intro h
    have : τ (r 2) = τ (r 1) := by rw [hτ1]; exact h
    exact hr.2.1 (τ.injective this).symm
  let σ3 : Equiv.Perm (Fin 5) := Equiv.swap c' 2
  refine ⟨σ3 * τ, ?_⟩
  funext i
  fin_cases i
  · change σ3 (τ (r 0)) = 0
    rw [hτ0]
    exact Equiv.swap_apply_of_ne_of_ne hc'0.symm (by decide)
  · change σ3 (τ (r 1)) = 1
    rw [hτ1]
    exact Equiv.swap_apply_of_ne_of_ne hc'1.symm (by decide)
  · change σ3 (τ (r 2)) = 2
    simp [σ3, c']

private def rowEquiv : Fin 5 × Fin 5 × Fin 5 ≃ Row where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun r := (r 0, r 1, r 2)
  left_inv t := by simp
  right_inv r := by ext i; fin_cases i <;> rfl

private lemma card_filter_row (P : Row → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun t : Fin 5 × Fin 5 × Fin 5 => P (rowEquiv t))).card := by
  symm
  apply Finset.card_bij (fun t _ => rowEquiv t)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht
  · intro t1 _ t2 _ h
    exact rowEquiv.injective h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨rowEquiv.symm r, ?_, rowEquiv.apply_symm_apply r⟩
    simp [hr]

private lemma card_typeA : (Finset.univ.filter isTypeA).card = 20 := by
  rw [card_filter_row]
  decide

private lemma card_typeB : (Finset.univ.filter isTypeB).card = 60 := by
  rw [card_filter_row]
  decide

private lemma card_compat_typeA_base :
    (Finset.univ.filter (fun s : Row => Compatible ![0, 1, 0] s ∧ isTypeA s)).card = 6 := by
  rw [card_filter_row]
  decide

private lemma card_compat_typeA_to_B_base :
    (Finset.univ.filter (fun s : Row => Compatible ![0, 1, 0] s ∧ isTypeB s)).card = 6 := by
  rw [card_filter_row]
  decide

private lemma card_compat_typeB_to_A_base :
    (Finset.univ.filter (fun s : Row => Compatible ![0, 1, 2] s ∧ isTypeA s)).card = 2 := by
  rw [card_filter_row]
  decide

private lemma card_compat_typeB_to_B_base :
    (Finset.univ.filter (fun s : Row => Compatible ![0, 1, 2] s ∧ isTypeB s)).card = 6 := by
  rw [card_filter_row]
  decide

private lemma card_compat_perm (σ : Equiv.Perm (Fin 5)) (r : Row)
    (P : Row → Prop) [DecidablePred P] (hP : ∀ s, P (σ ∘ s) ↔ P s) :
    (Finset.univ.filter (fun s : Row => Compatible r s ∧ P s)).card =
      (Finset.univ.filter (fun s : Row => Compatible (σ ∘ r) s ∧ P s)).card := by
  apply Finset.card_bij (fun s _ => σ ∘ s)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨(compatible_comp_perm σ).mpr hs.1, (hP s).mpr hs.2⟩
  · intro s1 _ s2 _ h
    funext i
    exact σ.injective (congrFun h i)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨σ.symm ∘ s, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hss : σ ∘ (σ.symm ∘ s) = s := by funext i; simp
      exact ⟨(compatible_comp_perm σ).mp (by rw [hss]; exact hs.1),
        (hP _).mp (by rw [hss]; exact hs.2)⟩
    · funext i; simp

private lemma card_compat_typeA_A {r : Row} (hr : isTypeA r) :
    (Finset.univ.filter (fun s : Row => Compatible r s ∧ isTypeA s)).card = 6 := by
  obtain ⟨σ, hσ⟩ := exists_perm_typeA hr
  rw [card_compat_perm σ r isTypeA (isTypeA_comp_perm σ), hσ]
  exact card_compat_typeA_base

private lemma card_compat_typeA_B {r : Row} (hr : isTypeA r) :
    (Finset.univ.filter (fun s : Row => Compatible r s ∧ isTypeB s)).card = 6 := by
  obtain ⟨σ, hσ⟩ := exists_perm_typeA hr
  rw [card_compat_perm σ r isTypeB (isTypeB_comp_perm σ), hσ]
  exact card_compat_typeA_to_B_base

private lemma card_compat_typeB_A {r : Row} (hr : isTypeB r) :
    (Finset.univ.filter (fun s : Row => Compatible r s ∧ isTypeA s)).card = 2 := by
  obtain ⟨σ, hσ⟩ := exists_perm_typeB hr
  rw [card_compat_perm σ r isTypeA (isTypeA_comp_perm σ), hσ]
  exact card_compat_typeB_to_A_base

private lemma card_compat_typeB_B {r : Row} (hr : isTypeB r) :
    (Finset.univ.filter (fun s : Row => Compatible r s ∧ isTypeB s)).card = 6 := by
  obtain ⟨σ, hσ⟩ := exists_perm_typeB hr
  rw [card_compat_perm σ r isTypeB (isTypeB_comp_perm σ), hσ]
  exact card_compat_typeB_to_B_base

private lemma finite_list_length_sub (n : ℕ) (P : List Row → Prop) :
    Finite {l : List Row // l.length = n ∧ P l} := by
  refine Finite.of_injective
    (f := fun x : {l : List Row // l.length = n ∧ P l} =>
      fun i : Fin n => x.1[i.1]'(by omega)) ?_
  intro x y hxy
  apply Subtype.ext
  apply List.ext_getElem (x.2.1.trans y.2.1.symm)
  intro i hi1 hi2
  have := congrFun hxy ⟨i, by omega⟩
  simpa using this

private noncomputable def cnt (n : ℕ) (r : Row) : ℕ :=
  Nat.card {l : List Row // l.length = n ∧ (r :: l).IsChain Compatible}

private lemma card_sols_eq_sum_cnt (n : ℕ) :
    Nat.card {l : List Row // l.length = n + 1 ∧ IsSolution l} = ∑ r : Row, cnt n r := by
  have : ∀ r : Row, Finite {l : List Row // l.length = n ∧ (r :: l).IsChain Compatible} :=
    fun r => finite_list_length_sub n (fun l => (r :: l).IsChain Compatible)
  have e : {l : List Row // l.length = n + 1 ∧ IsSolution l} ≃
      Σ r : Row, {l : List Row // l.length = n ∧ (r :: l).IsChain Compatible} :=
    { toFun := fun ⟨l, hlen, hsol⟩ => match l, hlen, hsol with
        | r :: rest, hlen, hsol => ⟨r, ⟨rest, by simpa using hlen, hsol⟩⟩
      invFun := fun ⟨r, ⟨rest, hlen, hsol⟩⟩ => ⟨r :: rest, by simp [hlen], hsol⟩
      left_inv := fun ⟨l, hlen, hsol⟩ => by
        cases l with
        | nil => simp at hlen
        | cons r rest => rfl
      right_inv := fun ⟨r, ⟨rest, hlen, hsol⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  rfl

private lemma cnt_zero (r : Row) : cnt 0 r = 1 := by
  unfold cnt
  have e : {l : List Row // l.length = 0 ∧ (r :: l).IsChain Compatible} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨[], rfl, List.isChain_singleton r⟩
      left_inv := fun ⟨l, hlen, _⟩ => by
        cases l with
        | nil => rfl
        | cons _ _ => simp at hlen
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp

private lemma cnt_succ (n : ℕ) (r : Row) :
    cnt (n + 1) r = ∑ s : Row, if Compatible r s then cnt n s else 0 := by
  have : ∀ s : {s : Row // Compatible r s},
      Finite {l : List Row // l.length = n ∧ (s.1 :: l).IsChain Compatible} :=
    fun s => finite_list_length_sub n (fun l => (s.1 :: l).IsChain Compatible)
  have e : {l : List Row // l.length = n + 1 ∧ (r :: l).IsChain Compatible} ≃
      Σ s : {s : Row // Compatible r s},
        {l : List Row // l.length = n ∧ (s.1 :: l).IsChain Compatible} :=
    { toFun := fun ⟨l, hlen, hsol⟩ => match l, hlen, hsol with
        | s :: rest, hlen, hsol =>
          ⟨⟨s, (List.isChain_cons_cons.mp hsol).1⟩,
            ⟨rest, by simpa using hlen, (List.isChain_cons_cons.mp hsol).2⟩⟩
      invFun := fun ⟨⟨s, hcomp⟩, ⟨rest, hlen, hsol⟩⟩ =>
        ⟨s :: rest, by simp [hlen], List.isChain_cons_cons.mpr ⟨hcomp, hsol⟩⟩
      left_inv := fun ⟨l, hlen, hsol⟩ => by
        cases l with
        | nil => simp at hlen
        | cons s rest => rfl
      right_inv := fun ⟨⟨s, hcomp⟩, ⟨rest, hlen, hsol⟩⟩ => rfl }
  unfold cnt
  rw [Nat.card_congr e, Nat.card_sigma]
  change ∑ s : {s : Row // Compatible r s}, cnt n s.1 =
    ∑ s : Row, if Compatible r s then cnt n s else 0
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun s hs => ⟨s, (Finset.mem_filter.mp hs).2⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro ⟨s, hs⟩ _
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
  · intro _ _; rfl

private def u : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => (6 * (u n).1 + 6 * (u n).2, 2 * (u n).1 + 6 * (u n).2)

private lemma sum_compat_split (r : Row) (f : Row → ℕ) :
    (∑ s : Row, if Compatible r s then f s else 0) =
      (∑ s ∈ Finset.univ.filter (fun s => Compatible r s ∧ isTypeA s), f s) +
      (∑ s ∈ Finset.univ.filter (fun s => Compatible r s ∧ isTypeB s), f s) := by
  rw [← Finset.sum_union]
  · rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases compatible_row_right h with hA | hB
      · exact Or.inl ⟨h, hA⟩
      · exact Or.inr ⟨h, hB⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · rw [Finset.disjoint_left]
    intro s hsA hsB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsA hsB
    exact not_typeA_and_typeB hsA.2 hsB.2

private lemma cnt_eq_u (n : ℕ) :
    (∀ r : Row, isTypeA r → cnt n r = (u n).1) ∧
    (∀ r : Row, isTypeB r → cnt n r = (u n).2) := by
  induction n with
  | zero =>
    constructor <;> intro r _ <;> simp [cnt_zero, u]
  | succ n ih =>
    constructor
    · intro r hr
      rw [cnt_succ, sum_compat_split]
      have h1 : ∑ s ∈ Finset.univ.filter (fun s => Compatible r s ∧ isTypeA s), cnt n s =
          6 * (u n).1 := by
        rw [Finset.sum_congr rfl (fun s hs => ih.1 s (Finset.mem_filter.mp hs).2.2)]
        rw [Finset.sum_const, smul_eq_mul, card_compat_typeA_A hr]
      have h2 : ∑ s ∈ Finset.univ.filter (fun s => Compatible r s ∧ isTypeB s), cnt n s =
          6 * (u n).2 := by
        rw [Finset.sum_congr rfl (fun s hs => ih.2 s (Finset.mem_filter.mp hs).2.2)]
        rw [Finset.sum_const, smul_eq_mul, card_compat_typeA_B hr]
      rw [h1, h2]
      rfl
    · intro r hr
      rw [cnt_succ, sum_compat_split]
      have h1 : ∑ s ∈ Finset.univ.filter (fun s => Compatible r s ∧ isTypeA s), cnt n s =
          2 * (u n).1 := by
        rw [Finset.sum_congr rfl (fun s hs => ih.1 s (Finset.mem_filter.mp hs).2.2)]
        rw [Finset.sum_const, smul_eq_mul, card_compat_typeB_A hr]
      have h2 : ∑ s ∈ Finset.univ.filter (fun s => Compatible r s ∧ isTypeB s), cnt n s =
          6 * (u n).2 := by
        rw [Finset.sum_congr rfl (fun s hs => ih.2 s (Finset.mem_filter.mp hs).2.2)]
        rw [Finset.sum_const, smul_eq_mul, card_compat_typeB_B hr]
      rw [h1, h2]
      rfl

private lemma cnt_succ_eq_zero_of_invalid (n : ℕ) {r : Row}
    (hA : ¬ isTypeA r) (hB : ¬ isTypeB r) : cnt (n + 1) r = 0 := by
  rw [cnt_succ]
  apply Finset.sum_eq_zero
  intro s _
  rw [if_neg]
  intro hcomp
  rcases compatible_row_left hcomp with h | h
  · exact hA h
  · exact hB h

private lemma a_succ_formula (n : ℕ) : a (n + 1) = 2 * (u n).1 + 4 * (u n).2 := by
  unfold a
  rw [card_sols_eq_sum_cnt]
  have hsplit : ∑ r : Row, cnt (n + 1) r =
      (∑ r ∈ Finset.univ.filter isTypeA, cnt (n + 1) r) +
      (∑ r ∈ Finset.univ.filter isTypeB, cnt (n + 1) r) := by
    rw [← Finset.sum_union]
    · symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hr
      exact cnt_succ_eq_zero_of_invalid n hr.1 hr.2
    · rw [Finset.disjoint_left]
      intro r hrA hrB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrA hrB
      exact not_typeA_and_typeB hrA hrB
  rw [hsplit]
  have h1 : ∑ r ∈ Finset.univ.filter isTypeA, cnt (n + 1) r = 20 * (u (n + 1)).1 := by
    rw [Finset.sum_congr rfl (fun r hr => (cnt_eq_u (n + 1)).1 r (Finset.mem_filter.mp hr).2)]
    rw [Finset.sum_const, smul_eq_mul, card_typeA]
  have h2 : ∑ r ∈ Finset.univ.filter isTypeB, cnt (n + 1) r = 60 * (u (n + 1)).2 := by
    rw [Finset.sum_congr rfl (fun r hr => (cnt_eq_u (n + 1)).2 r (Finset.mem_filter.mp hr).2)]
    rw [Finset.sum_const, smul_eq_mul, card_typeB]
  rw [h1, h2]
  have hmul : 20 * (u (n + 1)).1 + 60 * (u (n + 1)).2 =
      120 * (2 * (u n).1 + 4 * (u n).2) := by
    simp only [u]
    ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

private lemma a_one : a 1 = 6 := by
  rw [a_succ_formula 0]
  rfl

private lemma a_two : a 2 = 56 := by
  rw [a_succ_formula 1]
  rfl

private lemma a_recurrence_nat (n : ℕ) :
    a (n + 3) + 24 * a (n + 1) = 12 * a (n + 2) := by
  rw [a_succ_formula (n + 2), a_succ_formula (n + 1), a_succ_formula n]
  simp only [u]
  ring

private lemma part1 : ∀ n ≥ 3, (a n : ℤ) = 12 * a (n - 1) - 24 * a (n - 2) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h := a_recurrence_nat k
  have h1 : k + 3 - 1 = k + 2 := by omega
  have h2 : k + 3 - 2 = k + 1 := by omega
  rw [h1, h2]
  omega

-- Part 2: Continued fraction and generating function

private lemma ps_mul_inv_cancel {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f hf

private lemma ps_inv_mul_cancel {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) :
    f⁻¹ * f = 1 := by
  rw [mul_comm]
  exact ps_mul_inv_cancel hf

private lemma ps_constantCoeff_inv {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) :
    constantCoeff (f⁻¹) ≠ 0 := by
  intro h0
  have h1 := congrArg constantCoeff (ps_mul_inv_cancel hf)
  rw [map_mul, map_one, h0, mul_zero] at h1
  exact zero_ne_one h1

private lemma tailFamily_iff_linear (G : ℕ → ℚ⟦X⟧) :
    TailFamily G ↔ ∀ k : ℕ, G k = 1 + C ((2 : ℚ) ^ k) + 2 * X * G (k + 1) := by
  constructor
  · intro hG k
    have hGk1 : constantCoeff (G (k + 1)) ≠ 0 := (hG (k + 1)).1
    have heq := (hG k).2
    set c : ℚ⟦X⟧ := C ((2 : ℚ) ^ k)
    set D : ℚ⟦X⟧ := 2 * X + c * (G (k + 1))⁻¹
    set E : ℚ⟦X⟧ := 1 - 2 * X * D⁻¹
    have hD0 : constantCoeff D ≠ 0 := by
      simp only [D, c, map_add, map_mul, constantCoeff_X, constantCoeff_C, mul_zero, zero_add]
      exact mul_ne_zero (pow_ne_zero k (by norm_num)) (ps_constantCoeff_inv hGk1)
    have hE0 : constantCoeff E ≠ 0 := by
      simp only [E, map_sub, map_one, map_mul, constantCoeff_X, mul_zero, zero_mul, sub_zero]
      exact one_ne_zero
    have hED : E * D = c * (G (k + 1))⁻¹ := by
      calc E * D = D - 2 * X * (D⁻¹ * D) := by simp only [E]; ring
        _ = D - 2 * X * 1 := by rw [ps_inv_mul_cancel hD0]
        _ = c * (G (k + 1))⁻¹ := by simp only [D]; ring
    have hDG : D * G (k + 1) = 2 * X * G (k + 1) + c := by
      calc D * G (k + 1) = 2 * X * G (k + 1) + c * ((G (k + 1))⁻¹ * G (k + 1)) := by
            simp only [D]; ring
        _ = 2 * X * G (k + 1) + c * 1 := by rw [ps_inv_mul_cancel hGk1]
        _ = 2 * X * G (k + 1) + c := by ring
    have hkey : E * (2 * X * G (k + 1) + c) = c := by
      calc E * (2 * X * G (k + 1) + c) = E * (D * G (k + 1)) := by rw [← hDG]
        _ = (E * D) * G (k + 1) := by ring
        _ = c * ((G (k + 1))⁻¹ * G (k + 1)) := by rw [hED]; ring
        _ = c * 1 := by rw [ps_inv_mul_cancel hGk1]
        _ = c := by ring
    have hinv : c * E⁻¹ = 2 * X * G (k + 1) + c := by
      calc c * E⁻¹ = (E * (2 * X * G (k + 1) + c)) * E⁻¹ := by rw [hkey]
        _ = (E * E⁻¹) * (2 * X * G (k + 1) + c) := by ring
        _ = 1 * (2 * X * G (k + 1) + c) := by rw [ps_mul_inv_cancel hE0]
        _ = 2 * X * G (k + 1) + c := by ring
    rw [heq]
    change 1 + c * E⁻¹ = 1 + c + 2 * X * G (k + 1)
    rw [hinv]
    ring
  · intro hlin k
    have h0 : ∀ j, constantCoeff (G j) ≠ 0 := by
      intro j
      rw [hlin j]
      simp only [map_add, map_one, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, zero_mul,
        add_zero]
      positivity
    refine ⟨h0 k, ?_⟩
    have hGk1 : constantCoeff (G (k + 1)) ≠ 0 := h0 (k + 1)
    set c : ℚ⟦X⟧ := C ((2 : ℚ) ^ k)
    set D : ℚ⟦X⟧ := 2 * X + c * (G (k + 1))⁻¹
    set E : ℚ⟦X⟧ := 1 - 2 * X * D⁻¹
    have hD0 : constantCoeff D ≠ 0 := by
      simp only [D, c, map_add, map_mul, constantCoeff_X, constantCoeff_C, mul_zero, zero_add]
      exact mul_ne_zero (pow_ne_zero k (by norm_num)) (ps_constantCoeff_inv hGk1)
    have hE0 : constantCoeff E ≠ 0 := by
      simp only [E, map_sub, map_one, map_mul, constantCoeff_X, mul_zero, zero_mul, sub_zero]
      exact one_ne_zero
    have hED : E * D = c * (G (k + 1))⁻¹ := by
      calc E * D = D - 2 * X * (D⁻¹ * D) := by simp only [E]; ring
        _ = D - 2 * X * 1 := by rw [ps_inv_mul_cancel hD0]
        _ = c * (G (k + 1))⁻¹ := by simp only [D]; ring
    have hDG : D * G (k + 1) = 2 * X * G (k + 1) + c := by
      calc D * G (k + 1) = 2 * X * G (k + 1) + c * ((G (k + 1))⁻¹ * G (k + 1)) := by
            simp only [D]; ring
        _ = 2 * X * G (k + 1) + c * 1 := by rw [ps_inv_mul_cancel hGk1]
        _ = 2 * X * G (k + 1) + c := by ring
    have hkey : E * (2 * X * G (k + 1) + c) = c := by
      calc E * (2 * X * G (k + 1) + c) = E * (D * G (k + 1)) := by rw [← hDG]
        _ = (E * D) * G (k + 1) := by ring
        _ = c * ((G (k + 1))⁻¹ * G (k + 1)) := by rw [hED]; ring
        _ = c * 1 := by rw [ps_inv_mul_cancel hGk1]
        _ = c := by ring
    have hinv : c * E⁻¹ = 2 * X * G (k + 1) + c := by
      calc c * E⁻¹ = (E * (2 * X * G (k + 1) + c)) * E⁻¹ := by rw [hkey]
        _ = (E * E⁻¹) * (2 * X * G (k + 1) + c) := by ring
        _ = 1 * (2 * X * G (k + 1) + c) := by rw [ps_mul_inv_cancel hE0]
        _ = 2 * X * G (k + 1) + c := by ring
    rw [hlin k]
    change 1 + c + 2 * X * G (k + 1) = 1 + c * E⁻¹
    rw [hinv]
    ring

private def G_sol (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk (fun m => (2 : ℚ) ^ m * (1 + (2 : ℚ) ^ (k + m)))

private lemma G_sol_linear (k : ℕ) :
    G_sol k = 1 + C ((2 : ℚ) ^ k) + 2 * X * G_sol (k + 1) := by
  ext m
  cases m with
  | zero =>
    simp [G_sol, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    have h2 : (2 : ℚ⟦X⟧) * X * G_sol (k + 1) = C (2 : ℚ) * (X * G_sol (k + 1)) := by
      simp [map_ofNat, mul_assoc]
    rw [map_add, map_add, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp only [G_sol, PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_C,
      Nat.succ_ne_zero, ↓reduceIte, zero_add]
    have hexp : k + 1 + m = k + (m + 1) := by omega
    rw [hexp, pow_succ']
    ring

private lemma G_sol_tailFamily : TailFamily G_sol :=
  (tailFamily_iff_linear G_sol).mpr G_sol_linear

private lemma G_sol_unique (R : ℕ → ℚ⟦X⟧) (hR : TailFamily R) : R = G_sol := by
  have hRlin := (tailFamily_iff_linear R).mp hR
  have hcoeff : ∀ m k, coeff m (R k) = coeff m (G_sol k) := by
    intro m
    induction m with
    | zero =>
      intro k
      rw [hRlin k, G_sol_linear k]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ m ih =>
      intro k
      rw [hRlin k, G_sol_linear k]
      have h2 : ∀ f : ℚ⟦X⟧, (2 : ℚ⟦X⟧) * X * f = C (2 : ℚ) * (X * f) := by
        intro f; simp [map_ofNat, mul_assoc]
      rw [map_add, map_add, map_add, map_add, h2, h2,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, ih (k + 1)]
  funext k
  ext m
  exact hcoeff m k

private lemma coeff_X_sq_mul (f : ℚ⟦X⟧) (m : ℕ) :
    coeff (m + 2) (X ^ 2 * f) = coeff m f := by
  rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]

private lemma gf_identity :
    PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (X * (3 - G_sol 0)) = G_sol 0 - 2 := by
  set F : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a (n + 1) : ℚ))
  set Q : ℚ⟦X⟧ := 1 - 6 * X + 8 * X ^ 2
  have hF : F * (1 - 12 * X + 24 * X ^ 2) = 6 - 16 * X := by
    ext m
    have hmul : F * (1 - 12 * X + 24 * X ^ 2) =
        F - C (12 : ℚ) * (X * F) + C (24 : ℚ) * (X ^ 2 * F) := by
      simp only [map_ofNat]; ring
    rw [hmul]
    match m with
    | 0 =>
      simp [F, PowerSeries.coeff_zero_eq_constantCoeff, a_one, map_ofNat]
    | 1 =>
      rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]
      have hx2 : coeff 1 (X ^ 2 * F) = 0 := by
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
          map_mul, constantCoeff_X, zero_mul]
      rw [hx2, mul_zero, add_zero]
      have h16 : coeff 1 ((6 : ℚ⟦X⟧) - 16 * X) = -16 := by
        have : (6 : ℚ⟦X⟧) - 16 * X = C (6 : ℚ) - C (16 : ℚ) * X := by simp [map_ofNat]
        rw [this, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        norm_num
      rw [h16]
      simp [F, a_one, a_two]
      norm_num
    | m + 2 =>
      rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, coeff_X_sq_mul]
      have h16 : coeff (m + 2) ((6 : ℚ⟦X⟧) - 16 * X) = 0 := by
        have : (6 : ℚ⟦X⟧) - 16 * X = C (6 : ℚ) - C (16 : ℚ) * X := by simp [map_ofNat]
        rw [this, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        simp
      rw [h16]
      simp only [F, PowerSeries.coeff_mk]
      have hrec : (a (m + 3) : ℚ) + 24 * (a (m + 1) : ℚ) = 12 * (a (m + 2) : ℚ) := by
        exact_mod_cast a_recurrence_nat m
      linarith
  have hG0 : Q * G_sol 0 = 2 - 6 * X := by
    ext m
    have hmul : Q * G_sol 0 =
        G_sol 0 - C (6 : ℚ) * (X * G_sol 0) + C (8 : ℚ) * (X ^ 2 * G_sol 0) := by
      simp only [Q, map_ofNat]; ring
    rw [hmul]
    match m with
    | 0 =>
      simp [G_sol, PowerSeries.coeff_zero_eq_constantCoeff, map_ofNat]
      norm_num
    | 1 =>
      rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]
      have hx2 : coeff 1 (X ^ 2 * G_sol 0) = 0 := by
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
          map_mul, constantCoeff_X, zero_mul]
      rw [hx2, mul_zero, add_zero]
      have h6 : coeff 1 ((2 : ℚ⟦X⟧) - 6 * X) = -6 := by
        have : (2 : ℚ⟦X⟧) - 6 * X = C (2 : ℚ) - C (6 : ℚ) * X := by simp [map_ofNat]
        rw [this, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        norm_num
      rw [h6]
      simp [G_sol]
      norm_num
    | m + 2 =>
      rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, coeff_X_sq_mul]
      have h6 : coeff (m + 2) ((2 : ℚ⟦X⟧) - 6 * X) = 0 := by
        have : (2 : ℚ⟦X⟧) - 6 * X = C (2 : ℚ) - C (6 : ℚ) * X := by simp [map_ofNat]
        rw [this, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        simp
      rw [h6]
      simp only [G_sol, PowerSeries.coeff_mk, zero_add]
      rw [pow_succ, pow_succ]
      ring
  have hQ0 : constantCoeff Q ≠ 0 := by
    simp [Q]
  have hQ3 : Q * (3 - G_sol 0) = 1 - 12 * X + 24 * X ^ 2 := by
    calc Q * (3 - G_sol 0) = 3 * Q - Q * G_sol 0 := by ring
      _ = 3 * (1 - 6 * X + 8 * X ^ 2) - (2 - 6 * X) := by rw [hG0]
      _ = 1 - 12 * X + 24 * X ^ 2 := by ring
  have hQ2 : Q * (G_sol 0 - 2) = X * (6 - 16 * X) := by
    calc Q * (G_sol 0 - 2) = Q * G_sol 0 - 2 * Q := by ring
      _ = (2 - 6 * X) - 2 * (1 - 6 * X + 8 * X ^ 2) := by rw [hG0]
      _ = X * (6 - 16 * X) := by ring
  have hprod : Q * (F * (X * (3 - G_sol 0))) = Q * (G_sol 0 - 2) := by
    calc Q * (F * (X * (3 - G_sol 0))) = X * (F * (Q * (3 - G_sol 0))) := by ring
      _ = X * (F * (1 - 12 * X + 24 * X ^ 2)) := by rw [hQ3]
      _ = X * (6 - 16 * X) := by rw [hF]
      _ = Q * (G_sol 0 - 2) := by rw [← hQ2]
  have hQinv := ps_inv_mul_cancel hQ0
  calc F * (X * (3 - G_sol 0)) = (Q⁻¹ * Q) * (F * (X * (3 - G_sol 0))) := by rw [hQinv, one_mul]
    _ = Q⁻¹ * (Q * (F * (X * (3 - G_sol 0)))) := by ring
    _ = Q⁻¹ * (Q * (G_sol 0 - 2)) := by rw [hprod]
    _ = (Q⁻¹ * Q) * (G_sol 0 - 2) := by ring
    _ = G_sol 0 - 2 := by rw [hQinv, one_mul]

end OMA.A183615Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a183615.main :=
  ⟨OMA.A183615Proof.part1,
    ⟨OMA.A183615Proof.G_sol,
      OMA.A183615Proof.G_sol_tailFamily,
      OMA.A183615Proof.G_sol_unique,
      OMA.A183615Proof.gf_identity⟩⟩
