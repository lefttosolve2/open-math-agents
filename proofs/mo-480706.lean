import OMAStatements.S_mo_480706
import Mathlib

open OMA.S_mo_480706 Finset

private def Paths {V : Type} (adj : V → V → Prop) (dest : V)
    (k : ℕ) (u : V) (S : Finset V) :=
  {l : List V // l.length = k ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ S) ∧
    (u :: l).IsChain adj ∧ (u :: l).getLastD u = dest}

private def firstStep {V : Type} [DecidableEq V] {adj : V → V → Prop}
    [DecidableRel adj] {dest u : V} {S : Finset V} {k : ℕ} :
    Paths adj dest (k + 1) u S ≃
      Σ v : S.filter (adj u), Paths adj dest k v.1 (S.erase v.1) where
  toFun := by
    rintro ⟨l, h⟩
    cases l with
    | nil => exact (Nat.succ_ne_zero k h.1.symm).elim
    | cons v l =>
      have hd := List.nodup_cons.mp h.2.1
      have hc := List.isChain_cons_cons.mp h.2.2.2.1
      have hv : v ∈ S.filter (adj u) :=
        mem_filter.mpr ⟨h.2.2.1 v (List.mem_cons_self ..), hc.1⟩
      refine ⟨⟨v, hv⟩, ⟨l, by simpa using h.1, hd.2, ?_, hc.2, ?_⟩⟩
      · intro a ha
        refine mem_erase.mpr ⟨?_, h.2.2.1 a (List.mem_cons_of_mem _ ha)⟩
        rintro rfl
        exact hd.1 ha
      · simpa only [List.getLastD_cons] using h.2.2.2.2
  invFun := by
    rintro ⟨⟨v, hv⟩, ⟨l, h⟩⟩
    refine ⟨v :: l, by simpa using h.1, List.nodup_cons.mpr ⟨?_, h.2.1⟩, ?_,
      List.isChain_cons_cons.mpr ⟨(mem_filter.mp hv).2, h.2.2.2.1⟩, ?_⟩
    · intro ha
      exact (mem_erase.mp (h.2.2.1 v ha)).1 rfl
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (mem_filter.mp hv).1
      · exact (mem_erase.mp (h.2.2.1 w hw)).2
    · simpa only [List.getLastD_cons] using h.2.2.2.2
  left_inv := by
    rintro ⟨l, h⟩
    cases l with
    | nil => exact (Nat.succ_ne_zero k h.1.symm).elim
    | cons v l => rfl
  right_inv := by
    rintro ⟨⟨v, hv⟩, ⟨l, _⟩⟩
    rfl

private theorem finite_paths {V : Type} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (dest : V) (k : ℕ) (u : V) (S : Finset V) :
    Finite (Paths adj dest k u S) := by
  induction k generalizing u S with
  | zero =>
    apply Finite.of_injective (fun _ => ())
    rintro ⟨l, h, _⟩ ⟨l', h', _⟩ _
    apply Subtype.ext
    have hl := List.length_eq_zero_iff.mp h
    have hl' := List.length_eq_zero_iff.mp h'
    exact hl.trans hl'.symm
  | succ k ih =>
    have (v : ↥(S.filter (adj u))) : Finite (Paths adj dest k v.1 (S.erase v.1)) :=
      ih _ _
    exact Finite.of_injective firstStep firstStep.injective

private theorem count_paths {V : Type} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (dest : V) (k : ℕ) (u : V) (S : Finset V) :
    Nat.card (Paths adj dest k u S) = continuations adj dest k u S := by
  induction k generalizing u S with
  | zero =>
    have hs : Subsingleton (Paths adj dest 0 u S) := by
      constructor
      rintro ⟨l, h, _⟩ ⟨l', h', _⟩
      exact Subtype.ext ((List.length_eq_zero_iff.mp h).trans (List.length_eq_zero_iff.mp h').symm)
    by_cases hu : u = dest
    · have : Nonempty (Paths adj dest 0 u S) := ⟨⟨[], by simp [hu]⟩⟩
      rw [continuations, if_pos hu]
      exact Nat.card_unique
    · have : IsEmpty (Paths adj dest 0 u S) := ⟨by
        rintro ⟨l, h, _, _, _, he⟩
        rw [List.length_eq_zero_iff.mp h] at he
        exact hu (by simpa using he)⟩
      simp [continuations, hu]
  | succ k ih =>
    have (v : ↥(S.filter (adj u))) : Finite (Paths adj dest k v.1 (S.erase v.1)) :=
      finite_paths adj dest k v.1 (S.erase v.1)
    rw [Nat.card_congr (firstStep (adj := adj) (dest := dest) (u := u) (S := S) (k := k)),
      Nat.card_sigma, continuations]
    simp only [ih]
    exact sum_coe_sort (S.filter (adj u)) (fun v => continuations adj dest k v (S.erase v))

theorem OMA.solution : type_of% @OMA.S_mo_480706.main := by
  intro n _
  rw [← count_paths]
  congr 1
  unfold CornerPaths Paths
  congr 1
  funext l
  apply propext
  simp only [List.nodup_cons, mem_erase, mem_univ, and_true]
  aesop
