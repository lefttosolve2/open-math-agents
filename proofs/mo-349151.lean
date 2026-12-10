/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @jeremyfo (upstream commit 233a211e34c86787f9fb7d5f8c338b8c3787fd3d).
Proof from @julianibarz (PR #162856, commit 91c4d5062d8e14123bfb9513b3d2b1dee95b9b7d).
Source: https://github.com/lefttosolve2/open-math-agents/blob/91c4d5062d8e14123bfb9513b3d2b1dee95b9b7d/proofs/mo-349151.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_349151

/- References:
Santi Spadaro, On the cellularity of the Gδ-topology, 2019, https://mathoverflow.net/questions/349151
Angelo Bella, Lucas Chiozini, and Santi Spadaro, Cardinal inequalities involving the weak Rothberger and cellularity games, Question 5.11, 2025, https://doi.org/10.1007/s13398-024-01667-z
-/

-- Problem: mo-349151 (statement written in this run, statements/mo-349151.lean)
-- Credit: @julianibarz

namespace OMA.Mo349151

open Set Function

universe u v

variable {J : Type u}

private def cylinder (s : Finset J) (x : J → Bool) : Set (J → Bool) :=
  {y | ∀ a ∈ s, y a = x a}

private theorem exists_cylinder {U : Set (J → Bool)} (hU : IsOpen U) {x : J → Bool}
    (hx : x ∈ U) : ∃ s : Finset J, cylinder s x ⊆ U := by
  obtain ⟨s, V, hV, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨s, fun y hy => hsub (Set.mem_pi.mpr ?_)⟩
  intro a ha
  rw [show y a = x a from hy a ha]
  exact (hV a ha).2

private theorem countable_incompatible_bounded {ι : Type v} (f : ι → J → Bool) :
    ∀ (n : ℕ) (F : ι → Finset J) (A : Set ι),
      (∀ i ∈ A, (F i).card ≤ n) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        ∃ a ∈ F i, a ∈ F j ∧ f i a ≠ f j a) →
      A.Countable := by
  classical
  intro n
  induction n with
  | zero =>
    intro F A hF hpair
    apply Set.Subsingleton.countable
    intro i hi j hj
    by_contra hij
    obtain ⟨a, ha, _, _⟩ := hpair i hi j hj hij
    have hpos := Finset.card_pos.mpr ⟨a, ha⟩
    have hzero := hF i hi
    omega
  | succ n ih =>
    intro F A hF hpair
    by_cases hA : A.Nonempty
    · obtain ⟨i, hi⟩ := hA
      let B (p : ↥(F i : Set J) × Bool) : Set ι :=
        {j ∈ A | p.1.val ∈ F j ∧ f j p.1.val = p.2}
      have hB (p : ↥(F i : Set J) × Bool) : (B p).Countable := by
        apply ih (fun j => (F j).erase p.1.val) (B p)
        · intro j hj
          have herase := Finset.card_erase_add_one hj.2.1
          have hcard := hF j hj.1
          omega
        · intro j hj k hk hjk
          obtain ⟨b, hbj, hbk, hne⟩ := hpair j hj.1 k hk.1 hjk
          have hb : b ≠ p.1.val := by
            rintro rfl
            exact hne (hj.2.2.trans hk.2.2.symm)
          exact ⟨b, Finset.mem_erase.mpr ⟨hb, hbj⟩, Finset.mem_erase.mpr ⟨hb, hbk⟩, hne⟩
      refine ((Set.countable_singleton i).union (Set.countable_iUnion hB)).mono ?_
      intro j hj
      by_cases hji : j = i
      · exact Or.inl (Set.mem_singleton_iff.mpr hji)
      · obtain ⟨a, haj, hai, _⟩ := hpair j hj i hi hji
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨a, hai⟩, f j a⟩, hj, haj, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hA]
      exact Set.countable_empty

private theorem countable_incompatible {ι : Type v} (f : ι → J → Bool)
    (F : ι → Finset J)
    (hpair : ∀ i j, i ≠ j → ∃ a ∈ F i, a ∈ F j ∧ f i a ≠ f j a) : Countable ι := by
  let A (n : ℕ) : Set ι := {i | (F i).card = n}
  have hA (n : ℕ) : (A n).Countable :=
    countable_incompatible_bounded f n F (A n) (fun _ hi => le_of_eq hi)
      (fun i _ j _ => hpair i j)
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion hA).mono ?_
  intro i _
  exact Set.mem_iUnion.mpr ⟨(F i).card, rfl⟩

private def supportStage (J : Type u) (n : ℕ) : Set (J → Bool) :=
  {x | ∀ s : Finset J, (∀ a ∈ s, x a = true) → s.card ≤ n}

private theorem mem_supportStage {J : Type u} {s : Finset J} {x : J → Bool}
    (hx : ∀ a ∉ s, x a = false) : x ∈ supportStage J s.card := by
  intro t ht
  apply Finset.card_le_card
  intro a ha
  by_contra h
  simpa [hx a h] using ht a ha

private theorem isCompact_supportStage (J : Type u) (n : ℕ) :
    IsCompact (supportStage J n) := by
  have he : supportStage J n = ⋂ (s : Finset J) (_ : n < s.card),
      (⋂ a ∈ s, {x : J → Bool | x a = true})ᶜ := by
    ext x
    simp only [supportStage, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact ⟨fun hx s hs h => (not_lt_of_ge (hx s h)) hs,
      fun hx s hs => le_of_not_gt (fun h => hx s h hs)⟩
  rw [he]
  apply IsClosed.isCompact
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    (isOpen_biInter_finset fun a _ =>
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply a)).isClosed_compl

private def repeatRows {I : Type u} (z : I → Bool) : I × ℕ → Bool :=
  fun a => z a.1

private theorem continuous_repeatRows (I : Type u) :
    Continuous (repeatRows (I := I)) :=
  continuous_pi fun a => continuous_apply a.1

private def spaceSet (I : Type u) : Set (I × ℕ → Bool) :=
  (⋃ n, supportStage (I × ℕ) n) ∪ repeatRows '' supportStage I 1

private abbrev ExampleSpace (I : Type u) := ↥(spaceSet I)

private theorem example_lindelof (I : Type u) : LindelofSpace (ExampleSpace I) := by
  have h : IsLindelof (spaceSet I) :=
    (isLindelof_iUnion fun n => (isCompact_supportStage (I × ℕ) n).isLindelof).union
      (((isCompact_supportStage I 1).image (continuous_repeatRows I)).isLindelof)
  exact isLindelof_iff_lindelofSpace.mp h

private noncomputable def rowIndicator {I : Type u} (i : I) : I → Bool := by
  classical
  exact fun j => if j = i then true else false

private noncomputable def rowPoint {I : Type u} (i : I) : ExampleSpace I := by
  classical
  refine ⟨repeatRows (rowIndicator i), Or.inr ⟨rowIndicator i, ?_, rfl⟩⟩
  simpa only [Finset.card_singleton] using
    (mem_supportStage (s := {i}) (x := rowIndicator i) fun j hj => by
      have hji : j ≠ i := fun he => hj (Finset.mem_singleton.mpr he)
      simp [rowIndicator, hji])

private theorem rowPoint_injective (I : Type u) : Injective (rowPoint (I := I)) := by
  classical
  intro i j h
  by_contra hne
  have hvalue := congrArg (fun x : ExampleSpace I => x.val (i, 0)) h
  simp [rowPoint, repeatRows, rowIndicator, hne] at hvalue

private theorem row_true_implies_eq {I : Type u} (i : I) (x : ExampleSpace I)
    (hx : ∀ n : ℕ, x.val (i, n) = true) : x = rowPoint i := by
  classical
  rcases x.property with hFinite | ⟨z, hz, hzx⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hFinite
    let e : ℕ ↪ I × ℕ := ⟨fun k => (i, k), fun _ _ he => congrArg Prod.snd he⟩
    have hsmall := hn ((Finset.range (n + 1)).map e) (by
      intro a ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp ha
      exact hx k)
    simp only [Finset.card_map, Finset.card_range] at hsmall
    omega
  · have hzi : z i = true := by simpa only [← hzx, repeatRows] using hx 0
    apply Subtype.ext
    change x.val = repeatRows (rowIndicator i)
    rw [← hzx]
    congr 1
    funext j
    by_cases hji : j = i
    · subst j
      simpa [rowIndicator] using hzi
    · have hzj : z j ≠ true := by
        intro hj
        have hsmall := hz {j, i} (by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hj
          · simpa only [Finset.mem_singleton.mp ha] using hzi)
        simp [hji] at hsmall
      have hjf : z j = false := by cases h : z j <;> simp_all
      simpa [rowIndicator, hji] using hjf

private theorem isGδ_rowPoint {I : Type u} (i : I) :
    IsGδ ({rowPoint i} : Set (ExampleSpace I)) := by
  classical
  have he : ({rowPoint i} : Set (ExampleSpace I)) =
      ⋂ n : ℕ, {x : ExampleSpace I | x.val (i, n) = true} := by
    ext x
    simp only [mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h n => by simp [h, rowPoint, repeatRows, rowIndicator],
      row_true_implies_eq i x⟩
  rw [he]
  apply IsGδ.iInter
  intro n
  let eval : ExampleSpace I → Bool := fun x => x.val (i, n)
  have heval : Continuous eval := (continuous_apply (i, n)).comp continuous_subtype_val
  change IsGδ (eval ⁻¹' ({true} : Set Bool))
  exact ((isOpen_discrete ({true} : Set Bool)).preimage heval).isGδ

private theorem example_ccc (I : Type u) : OMA.S_mo_349151.CCC (ExampleSpace I) := by
  classical
  intro U hU hdisjoint
  have hdata (V : U) :
      ∃ (x : ExampleSpace I) (s : Finset (I × ℕ)),
        ∀ y : ExampleSpace I, y.val ∈ cylinder s x.val → y ∈ V.val := by
    obtain ⟨hopen, x, hx⟩ := hU V.val V.property
    obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hopen
    have hxW : x.val ∈ W := by
      change x ∈ Subtype.val ⁻¹' W
      rw [hWV]
      exact hx
    obtain ⟨s, hs⟩ := exists_cylinder hW hxW
    refine ⟨x, s, fun y hy => ?_⟩
    rw [← hWV]
    exact hs hy
  choose x F hF using hdata
  change Countable U
  refine countable_incompatible (fun i => (x i).val) F ?_
  intro i j hij
  by_contra hconflict
  have hagree (a : I × ℕ) (hi : a ∈ F i) (hj : a ∈ F j) :
      (x i).val a = (x j).val a := by
    by_contra hne
    exact hconflict ⟨a, hi, hj, hne⟩
  let z : I × ℕ → Bool :=
    fun a => if a ∈ F i then (x i).val a else if a ∈ F j then (x j).val a else false
  have hz : z ∈ supportStage (I × ℕ) (F i ∪ F j).card := by
    apply mem_supportStage
    intro a ha
    have hni : a ∉ F i := fun hi => ha (Finset.mem_union_left _ hi)
    have hnj : a ∉ F j := fun hj => ha (Finset.mem_union_right _ hj)
    simp [z, hni, hnj]
  let y : ExampleSpace I := ⟨z, Or.inl (mem_iUnion.mpr ⟨_, hz⟩)⟩
  have hyi : y.val ∈ cylinder (F i) (x i).val := by
    intro a ha
    simp [y, z, ha]
  have hyj : y.val ∈ cylinder (F j) (x j).val := by
    intro a ha
    by_cases hi : a ∈ F i
    · simpa [y, z, hi] using hagree a hi ha
    · simp [y, z, hi, ha]
  have hd : Disjoint i.val j.val := hdisjoint i.property j.property
    (fun he => hij (Subtype.ext he))
  exact Set.disjoint_left.mp hd (hF i y hyi) (hF j y hyj)

end OMA.Mo349151

open Set Function OMA.Mo349151

theorem OMA.solution : type_of% @OMA.S_mo_349151.main := by
  classical
  intro κ
  let I := ((2 : Cardinal) ^ κ).out
  let X := ExampleSpace I
  let A (i : I) : Set X := {rowPoint i}
  have hA : Injective A := fun _ _ he =>
    rowPoint_injective I (Set.singleton_injective he)
  refine ⟨X, inferInstance, example_lindelof I, inferInstance, example_ccc I,
    range A, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨TopologicalSpace.isOpen_generateFrom_of_mem (isGδ_rowPoint i),
      Set.singleton_nonempty _⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact Set.disjoint_singleton.mpr (fun he => hij (congrArg A (rowPoint_injective I he)))
  · have hI : κ < Cardinal.mk I := by
      change κ < Cardinal.mk (((2 : Cardinal) ^ κ).out)
      rw [Cardinal.mk_out]
      exact Cardinal.cantor κ
    let embed (i : I) : range A := ⟨A i, mem_range_self i⟩
    exact hI.trans_le (Cardinal.mk_le_of_injective (f := embed)
      (fun _ _ he => hA (congrArg Subtype.val he)))
