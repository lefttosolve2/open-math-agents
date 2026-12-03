import OMAStatements.S_mo_446097
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

open OMA.S_mo_446097
open scoped BigOperators

namespace OMA.S_mo_446097

private theorem matchable_reindex {α ι κ : Type} (A : ι → Finset α) (e : ι ≃ κ)
    (X : Set α) : Matchable (A ∘ e.symm) X ↔ Matchable A X := by
  constructor
  · rintro ⟨f, hf, hfA⟩
    exact ⟨e.symm ∘ f, e.symm.injective.comp hf, hfA⟩
  · rintro ⟨f, hf, hfA⟩
    exact ⟨e ∘ f, e.injective.comp hf, by simpa [Function.comp_def] using hfA⟩

private theorem matchable_pad {α ι κ : Type} (A : ι → Finset α) (e : ι ↪ κ) :
    ∃ B : κ → Finset α, ∀ X, Matchable B X ↔ Matchable A X := by
  classical
  let B (j : κ) : Finset α := if h : j ∈ Set.range e then A (Classical.choose h) else ∅
  have hB (i : ι) : B (e i) = A i := by
    have hi : e i ∈ Set.range e := ⟨i, rfl⟩
    change (if h : e i ∈ Set.range e then A (Classical.choose h) else ∅) = A i
    rw [dif_pos hi, e.injective (Classical.choose_spec hi)]
  refine ⟨B, fun X ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf, hfB⟩
    have hr (x : X) : f x ∈ Set.range e := by
      by_contra h
      have hw := hfB x
      change x.val ∈ (if h : f x ∈ Set.range e then A (Classical.choose h) else ∅) at hw
      rw [dif_neg h] at hw
      simp at hw
    let g (x : X) : ι := Classical.choose (hr x)
    have hg (x : X) : e (g x) = f x := Classical.choose_spec (hr x)
    refine ⟨g, fun x y h ↦ hf ((hg x).symm.trans ((congrArg e h).trans (hg y))), ?_⟩
    intro x
    rw [← hB, hg]
    exact hfB x
  · rintro ⟨f, hf, hfA⟩
    exact ⟨e ∘ f, e.injective.comp hf, fun x ↦ by simpa [Function.comp_def, hB] using hfA x⟩

/-- A smallest subfamily violating Hall's condition has a label that can be deleted.
Every point in its union can be matched into the remaining labels of that subfamily. -/
private theorem erase_presentation_label {n m : ℕ} (A : Fin m → Finset (Fin n))
    (hm : n < m) :
    ∃ j : Fin m, ∀ X,
      Matchable (fun i : ↥(Finset.univ.erase j) ↦ A i.val) X ↔ Matchable A X := by
  classical
  let P (s : ℕ) := ∃ J : Finset (Fin m), J.card = s ∧ (J.biUnion A).card < J.card
  have hP : ∃ s, P s := by
    refine ⟨m, Finset.univ, by simp, ?_⟩
    simpa using lt_of_le_of_lt (Finset.card_le_univ (Finset.univ.biUnion A)) (by simpa using hm)
  obtain ⟨J, hJcard, hJ⟩ := Nat.find_spec hP
  have hminimal (S : Finset (Fin m)) (hS : S.card < J.card) :
      S.card ≤ (S.biUnion A).card := by
    by_contra hn
    have hbad := Nat.lt_of_not_ge hn
    exact (Nat.not_lt_of_ge (Nat.find_min' hP ⟨S, rfl, hbad⟩)) (hJcard ▸ hS)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hJ)
  let T := J.erase j
  let U := J.biUnion A
  have hTcard : T.card + 1 = J.card := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hj]
    omega
  have hTA (t : T) : A t.val ⊆ U :=
    fun _ hx ↦ Finset.mem_biUnion.mpr ⟨t.val, Finset.mem_of_mem_erase t.property, hx⟩
  have hHall (s : Finset ↥T) : s.card ≤ (s.biUnion fun t ↦ A t.val).card := by
    let S := s.map (Function.Embedding.subtype fun i ↦ i ∈ T)
    have hST : S ⊆ T := by
      intro i hi
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hi
      exact t.property
    have hS : S.card < J.card := by
      have := Finset.card_le_card hST
      omega
    have hU : S.biUnion A = s.biUnion (fun t ↦ A t.val) := by
      ext x
      simp only [S, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
        exact ⟨t, ht, hx⟩
      · rintro ⟨t, ht, hx⟩
        exact ⟨t.val, ⟨t, ht, rfl⟩, hx⟩
    simpa [S, hU] using hminimal S hS
  obtain ⟨g, hg, hgA⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun t : ↥T ↦ A t.val)).mp hHall
  let gU (t : T) : U := ⟨g t, hTA t (hgA t)⟩
  have hgU : Function.Injective gU := fun _ _ h ↦ hg (congrArg Subtype.val h)
  have hcard : Fintype.card ↥T = Fintype.card ↥U := by
    simp only [Fintype.card_coe]
    have := Fintype.card_le_of_injective gU hgU
    simp only [Fintype.card_coe] at this
    change U.card < J.card at hJ
    omega
  let e := Equiv.ofBijective gU
    ((Fintype.bijective_iff_injective_and_card gU).mpr ⟨hgU, hcard⟩)
  have hback (x : U) : x.val ∈ A (e.symm x).val := by
    have hx := congrArg Subtype.val (e.apply_symm_apply x)
    change g (e.symm x) = x.val at hx
    rw [← hx]
    exact hgA _
  refine ⟨j, fun X ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf, hfA⟩
    exact ⟨fun x ↦ (f x).val, Subtype.val_injective.comp hf, hfA⟩
  · rintro ⟨f, hf, hfA⟩
    have hfout {x : X} (hx : x.val ∉ U) : f x ∉ J :=
      fun h ↦ hx (Finset.mem_biUnion.mpr ⟨f x, h, hfA x⟩)
    let f' (x : X) : ↥(Finset.univ.erase j) :=
      if hx : x.val ∈ U then
        ⟨(e.symm ⟨x.val, hx⟩).val, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (e.symm ⟨x.val, hx⟩).property).1, Finset.mem_univ _⟩⟩
      else
        ⟨f x, Finset.mem_erase.mpr ⟨fun h ↦ hfout hx (h.symm ▸ hj), Finset.mem_univ _⟩⟩
    refine ⟨f', ?_, ?_⟩
    · intro x y hxy
      have hval := congrArg Subtype.val hxy
      by_cases hx : x.val ∈ U <;> by_cases hy : y.val ∈ U
      · simp only [f', dif_pos hx, dif_pos hy] at hval
        have hsub : (⟨x.val, hx⟩ : U) = ⟨y.val, hy⟩ :=
          e.symm.injective (Subtype.val_injective hval)
        exact Subtype.val_injective (congrArg (fun u : U ↦ u.val) hsub)
      · simp only [f', dif_pos hx, dif_neg hy] at hval
        exact (hfout hy (hval ▸ Finset.mem_of_mem_erase (e.symm ⟨x.val, hx⟩).property)).elim
      · simp only [f', dif_neg hx, dif_pos hy] at hval
        exact (hfout hx (hval.symm ▸ Finset.mem_of_mem_erase (e.symm ⟨y.val, hy⟩).property)).elim
      · exact hf (by simpa [f', hx, hy] using hval)
    · intro x
      by_cases hx : x.val ∈ U
      · simpa [f', hx] using hback ⟨x.val, hx⟩
      · simpa [f', hx] using hfA x

private theorem bounded_presentation {n : ℕ} (m : ℕ) (A : Fin m → Finset (Fin n)) :
    ∃ B : Fin n → Finset (Fin n), ∀ X, Matchable B X ↔ Matchable A X := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ n
    · exact matchable_pad A ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
    have hnm : n < m := by omega
    obtain ⟨j, hj⟩ := erase_presentation_label A hnm
    let T := Finset.univ.erase j
    have hcard : Fintype.card ↥T = m - 1 := by
      simp [T]
    let e : ↥T ≃ Fin (m - 1) := Fintype.equivOfCardEq (by simpa using hcard)
    let A' : Fin (m - 1) → Finset (Fin n) := (fun i : ↥T ↦ A i.val) ∘ e.symm
    obtain ⟨B, hB⟩ := ih (m - 1) (by omega) A'
    exact ⟨B, fun X ↦ (hB X).trans ((matchable_reindex _ e X).trans (hj X))⟩

private theorem transversal_upper (n : ℕ) : transversalCount n ≤ 2 ^ (n * n) := by
  classical
  let Transversals := {I : Set (Set (Fin n)) // IsTransversal I}
  have h (I : Transversals) :
      ∃ B : Fin n → Finset (Fin n), ∀ X, X ∈ I.val ↔ Matchable B X := by
    obtain ⟨m, A, hA⟩ := I.property
    obtain ⟨B, hB⟩ := bounded_presentation m A
    exact ⟨B, fun X ↦ (hA X).trans (hB X).symm⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro I J hIJ
    apply Subtype.val_injective
    ext X
    calc
      X ∈ I.val ↔ Matchable (f I) X := hf I X
      _ ↔ Matchable (f J) X := by rw [hIJ]
      _ ↔ X ∈ J.val := (hf J X).symm
  change Nat.card Transversals ≤ _
  calc
    Nat.card Transversals ≤ Nat.card (Fin n → Finset (Fin n)) :=
      Nat.card_le_card_of_injective f hinj
    _ = 2 ^ (n * n) := by simp [Nat.card_eq_fintype_card, Fintype.card_finset, pow_mul]


private abbrev Labels (k : ℕ) := Option (Fin k) ⊕ (Fin k ⊕ Fin k)

private def columns {K : Type} [Field K] {k : ℕ} (a : Fin k → K)
    (code : Fin k → Fin k → Fin k) : Labels k → Option (Fin k) → K
  | .inl r, s => if r = s then 1 else 0
  | .inr (.inl _), none => 1
  | .inr (.inl l), some _ => a l
  | .inr (.inr _), none => 1
  | .inr (.inr c), some r => a (code r c)

private def testColumns {k : ℕ} (i l c : Fin k) : Option (Fin k) → Labels k
  | none => .inr (.inl l)
  | some j => if j = i then .inr (.inr c) else .inl (.some j)

private theorem testColumns_injective {k : ℕ} (i l c : Fin k) :
    Function.Injective (testColumns i l c) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      by_cases hy : y = i <;> simp [testColumns, hy] at h
  | some x =>
    cases y with
    | none =>
      by_cases hx : x = i <;> simp [testColumns, hx] at h
    | some y =>
      by_cases hx : x = i <;> by_cases hy : y = i <;> simp_all [testColumns]

private theorem test_sum {K : Type} [Field K] {k : ℕ} (a : Fin k → K)
    (code : Fin k → Fin k → Fin k) (i l c : Fin k)
    (b : Option (Fin k) → K) (s : Option (Fin k)) :
    (∑ j, b j • columns a code (testColumns i l c j)) s =
      b none * columns a code (.inr (.inl l)) s +
        b (some i) * columns a code (.inr (.inr c)) s +
        (if s = none ∨ s = some i then 0 else b s) := by
  classical
  simp only [Fintype.sum_option, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change b none * columns a code (.inr (.inl l)) s + _ = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [testColumns]
  rw [add_assoc]
  congr 2
  cases s with
  | none =>
    simp only [true_or, if_true]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by simpa using hj
    simp [hji, columns]
  | some r =>
    by_cases hri : r = i
    · subst r
      simp only [or_true, if_true]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := by simpa using hj
      simp [hji, columns]
    · simp only [Option.some_ne_none, Option.some.injEq, hri, or_self, if_false]
      rw [Finset.sum_eq_single r]
      · simp [hri, columns]
      · intro j hj hjr
        have hji : j ≠ i := by simpa using hj
        simp [hji, hjr, columns]
      · intro hn
        exact (hn (by simpa using hri)).elim

/-- Comparing a reference column and a coded column in two coordinates recovers one entry. -/
private theorem test_independent_iff {K : Type} [Field K] {k : ℕ}
    (a : Fin k → K) (code : Fin k → Fin k → Fin k) (i l c : Fin k) :
    LinearIndependent K (fun j ↦ columns a code (testColumns i l c j)) ↔
      a l ≠ a (code i c) := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h he
    let b (s : Option (Fin k)) : K :=
      match s with
      | none => 1
      | some j => if j = i then -1 else a (code j c) - a l
    have hb : ∑ j, b j • columns a code (testColumns i l c j) = 0 := by
      funext s
      rw [test_sum]
      cases s with
      | none => simp [b, columns]
      | some j =>
        by_cases hj : j = i
        · subst j
          simp [b, columns, he]
        · simp [b, columns, hj]
          ring
    have h0 : (1 : K) = 0 := h b hb none
    exact one_ne_zero h0
  · intro h b hb
    have coord (s : Option (Fin k)) :
        b none * columns a code (.inr (.inl l)) s +
          b (some i) * columns a code (.inr (.inr c)) s +
          (if s = none ∨ s = some i then 0 else b s) = 0 := by
      rw [← test_sum a code i l c b s]
      exact congrFun hb s
    have hnone : b none + b (some i) = 0 := by simpa [columns] using coord none
    have hi : b none * a l + b (some i) * a (code i c) = 0 := by
      simpa [columns] using coord (some i)
    have hi_neg : b (some i) = - b none := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hnone)
    rw [hi_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hi
    have h0 : b none = 0 := (mul_eq_zero.mp hi).resolve_right (sub_ne_zero.mpr h)
    have h1 : b (some i) = 0 := by simp [hi_neg, h0]
    intro s
    cases s with
    | none => exact h0
    | some j =>
      by_cases hj : j = i
      · simpa [hj] using h1
      · simpa [h0, h1, hj] using coord (some j)

private theorem representable_lower (K : Type) [Field K] [Infinite K] (k n : ℕ)
    (hkn : 3 * k + 1 ≤ n) : k ^ (k * k) ≤ representableCount K n := by
  classical
  let a : Fin k ↪ K := (⟨Fin.val, Fin.val_injective⟩ : Fin k ↪ ℕ).trans (Infinite.natEmbedding K)
  have hcard : Fintype.card (Labels k) ≤ Fintype.card (Fin n) := by
    simp only [Labels, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  let e : Labels k ↪ Fin n :=
    (Fintype.equivFin (Labels k)).toEmbedding.trans
      ⟨Fin.castLE (by simpa using hcard), Fin.castLE_injective _⟩
  let v (code : Fin k → Fin k → Fin k) : Fin n → Option (Fin k) → K :=
    Function.extend e (columns a code) 0
  have hv (code : Fin k → Fin k → Fin k) (p : Labels k) :
      v code (e p) = columns a code p := Function.Injective.extend_apply e.injective _ _ _
  let Encodings := Fin k → Fin k → Fin k
  let Representable := {I : Set (Set (Fin n)) // IsRepresentable K I}
  let f (code : Encodings) : Representable :=
    ⟨{X | LinearIndependent K (fun x : X ↦ v code x.val)},
      ⟨Option (Fin k), inferInstance, v code, fun _ ↦ Iff.rfl⟩⟩
  have htest (code : Encodings) (i l c : Fin k) :
      Set.range (e ∘ testColumns i l c) ∈ (f code).val ↔ a l ≠ a (code i c) := by
    change LinearIndepOn K (v code) (Set.range (e ∘ testColumns i l c)) ↔ _
    have hcomp : v code ∘ (e ∘ testColumns i l c) =
        (fun j ↦ columns a code (testColumns i l c j)) :=
      funext fun j ↦ hv code (testColumns i l c j)
    rw [linearIndepOn_range_iff (e.injective.comp (testColumns_injective i l c)), hcomp]
    exact test_independent_iff a code i l c
  have hinj : Function.Injective f := by
    intro u w huw
    funext i c
    have h : (a (u i c) ≠ a (u i c)) ↔ (a (u i c) ≠ a (w i c)) := by
      rw [← htest u i (u i c) c, ← htest w i (u i c) c, huw]
    exact a.injective (not_ne_iff.mp fun hw ↦ (h.mpr hw) rfl)
  have hcount : Nat.card Encodings ≤ Nat.card Representable :=
    Nat.card_le_card_of_injective f hinj
  simpa [Encodings, Representable, representableCount, Nat.card_eq_fintype_card, pow_mul]
    using hcount


private theorem real_le_linear (n : ℕ) : representableCount ℝ n ≤ linearCount n := by
  let embed (I : {I : Set (Set (Fin n)) // IsRepresentable ℝ I}) :
      {I : Set (Set (Fin n)) // ∃ K : Type, ∃ inst : Field K, @IsRepresentable K inst (Fin n) I} :=
    ⟨I.val, ⟨ℝ, inferInstance, I.property⟩⟩
  refine Nat.card_le_card_of_injective embed ?_
  intro I J h
  apply Subtype.val_injective
  change (embed I).val = (embed J).val
  rw [h]

private theorem proportion_zero (R : ℕ → ℕ) (hR : ∀ n, representableCount ℝ n ≤ R n) :
    HasVanishingProportion transversalCount R := by
  let _ : Infinite ℝ := Infinite.of_injective (fun m : ℕ ↦ (m : ℝ)) Nat.cast_injective
  intro c
  refine ⟨4 * max c (2 ^ 26), fun n hn ↦ ?_⟩
  let k := n / 4
  have hck : c ≤ k := by
    have := le_max_left c (2 ^ 26)
    dsimp [k]
    omega
  have hbig : 2 ^ 26 ≤ k := by
    have := le_max_right c (2 ^ 26)
    dsimp [k]
    omega
  have hk : 1 ≤ k := le_trans (by decide) hbig
  have hkn : 3 * k + 1 ≤ n := by
    dsimp [k] at hk ⊢
    omega
  have hn5 : n ≤ 5 * k := by
    have hk3 : 3 ≤ k := le_trans (by decide) hbig
    dsimp [k] at hk3 ⊢
    omega
  have hnexp : n * n ≤ 25 * (k * k) :=
    calc
      n * n ≤ (5 * k) * (5 * k) := Nat.mul_le_mul hn5 hn5
      _ = _ := by ring
  have hkexp : k ≤ k * k := by simpa using Nat.mul_le_mul_left k hk
  have hkpow : k + 1 ≤ 2 ^ (k * k) :=
    (Nat.succ_le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))).trans
      (Nat.pow_le_pow_right (by decide) hkexp)
  have hrep : k ^ (k * k) ≤ R n := (representable_lower ℝ k n hkn).trans (hR n)
  refine ⟨(Nat.pow_pos (by omega : 0 < k)).trans_le hrep, ?_⟩
  calc
    (c + 1) * transversalCount n ≤ (k + 1) * transversalCount n :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hck 1)
    _ ≤ 2 ^ (k * k) * 2 ^ (25 * (k * k)) :=
      Nat.mul_le_mul hkpow ((transversal_upper n).trans (Nat.pow_le_pow_right (by decide) hnexp))
    _ = (2 ^ 26) ^ (k * k) := by rw [← pow_add, ← pow_mul]; congr 1; omega
    _ ≤ k ^ (k * k) := Nat.pow_le_pow_left hbig _
    _ ≤ R n := hrep

end OMA.S_mo_446097

theorem OMA.solution : type_of% @OMA.S_mo_446097.main :=
  ⟨transversal_upper, representable_lower, proportion_zero _ (fun _ ↦ le_rfl),
    proportion_zero _ real_le_linear⟩
