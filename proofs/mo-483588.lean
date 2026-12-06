import OMAStatements.S_mo_483588

namespace MO483588Proof

open SimpleGraph MeasureTheory

/-- Reduced words over three involutive generators. -/
def IsReduced : List (Fin 3) → Prop
  | [] => True
  | [_] => True
  | a :: b :: r => a ≠ b ∧ IsReduced (b :: r)

abbrev W := { l : List (Fin 3) // IsReduced l }

def emptyW : W := ⟨[], trivial⟩

def stepHList (i : Fin 3) : List (Fin 3) → List (Fin 3)
  | [] => [i]
  | a :: r => if a = i then r else i :: a :: r

def stepTList (i : Fin 3) : List (Fin 3) → List (Fin 3)
  | [] => [i]
  | [a] => if a = i then [] else [a, i]
  | a :: b :: r => a :: stepTList i (b :: r)

private lemma isReduced_tail {a : Fin 3} {r : List (Fin 3)} (h : IsReduced (a :: r)) :
    IsReduced r := by
  cases r with
  | nil => trivial
  | cons b s => exact h.2

private lemma isReduced_stepHList (i : Fin 3) :
    ∀ {l : List (Fin 3)}, IsReduced l → IsReduced (stepHList i l)
  | [], _ => trivial
  | a :: r, h => by
    dsimp [stepHList]
    split_ifs with hai
    · exact isReduced_tail h
    · exact ⟨Ne.symm hai, h⟩

private lemma isReduced_stepTList (i : Fin 3) :
    ∀ {l : List (Fin 3)}, IsReduced l → IsReduced (stepTList i l)
  | [], _ => trivial
  | [a], _ => by
    dsimp [stepTList]
    split_ifs with hai
    · trivial
    · exact ⟨hai, trivial⟩
  | a :: b :: r, h => by
    cases r with
    | nil =>
      dsimp [stepTList]
      split_ifs with hbi
      · trivial
      · exact ⟨h.1, ⟨hbi, trivial⟩⟩
    | cons c s =>
      dsimp [stepTList]
      exact ⟨h.1, isReduced_stepTList i h.2⟩

def stepH (i : Fin 3) (w : W) : W :=
  ⟨stepHList i w.val, isReduced_stepHList i w.property⟩

def stepT (i : Fin 3) (w : W) : W :=
  ⟨stepTList i w.val, isReduced_stepTList i w.property⟩

private lemma stepHList_invol (i : Fin 3) :
    ∀ {l : List (Fin 3)}, IsReduced l → stepHList i (stepHList i l) = l
  | [], _ => by simp [stepHList]
  | [a], _ => by
    dsimp [stepHList]
    split_ifs <;> simp [stepHList, *]
  | a :: b :: r, h => by
    dsimp [stepHList]
    split_ifs with hai
    · subst hai
      dsimp [stepHList]
      have hba : b ≠ a := Ne.symm h.1
      simp [hba]
    · simp [stepHList]

private lemma stepH_invol (i : Fin 3) (w : W) : stepH i (stepH i w) = w :=
  Subtype.ext (stepHList_invol i w.property)

private lemma stepTList_invol (i : Fin 3) :
    ∀ {l : List (Fin 3)}, IsReduced l → stepTList i (stepTList i l) = l
  | [], _ => by simp [stepTList]
  | [a], _ => by
    dsimp [stepTList]
    split_ifs with hai
    · subst hai; simp [stepTList]
    · simp [stepTList]
  | a :: b :: r, h => by
    cases r with
    | nil =>
      dsimp [stepTList]
      split_ifs with hbi
      · subst hbi
        have hab : a ≠ b := h.1
        simp [stepTList, hab]
      · simp [stepTList, hbi]
    | cons c s =>
      dsimp [stepTList]
      have ih := stepTList_invol i h.2
      cases hst : stepTList i (c :: s) with
      | nil =>
        have hcs : c = i ∧ s = [] := by
          cases s with
          | nil =>
            dsimp [stepTList] at hst
            split_ifs at hst with hci
            · exact ⟨hci, rfl⟩
          | cons d t =>
            simp [stepTList] at hst
        rcases hcs with ⟨rfl, rfl⟩
        simp [stepTList, h.2.1]
      | cons x xs =>
        have h1 : stepTList i (b :: c :: s) = b :: x :: xs := by
          simp [stepTList, hst]
        rw [h1] at ih
        rw [ih]

private lemma stepT_invol (i : Fin 3) (w : W) : stepT i (stepT i w) = w :=
  Subtype.ext (stepTList_invol i w.property)

private lemma stepHList_ne (i : Fin 3) (l : List (Fin 3)) : stepHList i l ≠ l := by
  cases l with
  | nil => simp [stepHList]
  | cons a r =>
    dsimp [stepHList]
    split_ifs
    · intro h
      have := congrArg List.length h
      simp at this
    · intro h
      have := congrArg List.length h
      simp at this

private lemma stepH_ne (i : Fin 3) (w : W) : stepH i w ≠ w :=
  fun h => stepHList_ne i w.val (congrArg Subtype.val h)

private lemma stepTList_stepHList (a b : Fin 3) :
    ∀ {l : List (Fin 3)}, IsReduced l →
      stepTList a (stepHList b l) = stepHList b (stepTList a l)
  | [], _ => by
    dsimp [stepHList, stepTList]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  | [c], _ => by
    dsimp [stepHList, stepTList]
    by_cases hcb : c = b <;> by_cases hca : c = a
    · subst hcb; subst hca; simp [stepHList, stepTList]
    · subst hcb; simp [stepHList, stepTList, hca]
    · subst hca; simp [stepHList, stepTList, hcb]
    · simp [stepHList, stepTList, hcb, hca]
  | c :: d :: r, h => by
    cases r with
    | nil =>
      dsimp [stepHList, stepTList]
      by_cases hcb : c = b <;> by_cases hda : d = a
      · subst hcb; subst hda; simp [stepHList, stepTList]
      · subst hcb; simp [stepHList, stepTList, hda]
      · subst hda; simp [stepHList, stepTList, hcb]
      · simp [stepHList, stepTList, hcb, hda]
    | cons e s =>
      dsimp [stepHList, stepTList]
      by_cases hcb : c = b
      · subst hcb; simp [stepHList, stepTList]
      · simp [stepHList, stepTList, hcb]

private lemma stepT_stepH (a b : Fin 3) (w : W) :
    stepT a (stepH b w) = stepH b (stepT a w) :=
  Subtype.ext (stepTList_stepHList a b w.property)

private lemma stepT_empty (i : Fin 3) : stepT i emptyW = stepH i emptyW :=
  Subtype.ext rfl

/-- Vertices of the cocompact counterexample graph on the 3-regular tree. -/
inductive V : Type
  | z : W → V
  | x : W → Fin 3 → V
  | u : W → Fin 3 → V
  | v : W → Fin 3 → V
  | p : W → Fin 3 → V
  deriving DecidableEq

/-- Directed generating adjacency relation before symmetrization. -/
def rawAdj : V → V → Prop
  | V.x w i, V.x w' j => (w = w' ∧ i ≠ j) ∨ (w' = stepH i w ∧ i = j)
  | V.u w i, V.v w' j => w = w' ∧ i = j
  | V.u w i, V.z w' => w' = w ∨ w' = stepH i w
  | V.v w i, V.z w' => w' = w ∨ w' = stepH i w
  | V.p w i, V.z w' => w' = w
  | V.p w i, V.x w' j => (w' = w ∨ w' = stepH i w) ∧ j = i
  | _, _ => False

def adj (a b : V) : Prop := rawAdj a b ∨ rawAdj b a

private lemma adj_symm : Std.Symm adj :=
  ⟨fun _ _ h => h.symm⟩

private lemma rawAdj_irrefl (a : V) : ¬ rawAdj a a := by
  cases a with
  | z w => simp [rawAdj]
  | x w i =>
    simp [rawAdj]
    exact Ne.symm (stepH_ne i w)
  | u w i => simp [rawAdj]
  | v w i => simp [rawAdj]
  | p w i => simp [rawAdj]

private lemma adj_loopless : Std.Irrefl adj :=
  ⟨fun a h => h.elim (rawAdj_irrefl a) (rawAdj_irrefl a)⟩

def Γ : SimpleGraph V where
  Adj := adj
  symm := adj_symm
  loopless := adj_loopless

def mapV (f : W → W) : V → V
  | V.z w => V.z (f w)
  | V.x w i => V.x (f w) i
  | V.u w i => V.u (f w) i
  | V.v w i => V.v (f w) i
  | V.p w i => V.p (f w) i

private lemma mapV_comp (f g : W → W) (q : V) : mapV f (mapV g q) = mapV (f ∘ g) q := by
  cases q <;> rfl

private lemma rawAdj_mapV_stepT (k : Fin 3) (a b : V) :
    rawAdj (mapV (stepT k) a) (mapV (stepT k) b) ↔ rawAdj a b := by
  have hinj : Function.Injective (stepT k) :=
    Function.LeftInverse.injective (stepT_invol k)
  cases a <;> cases b <;> simp [mapV, rawAdj, ← stepT_stepH, hinj.eq_iff]

def autStep (k : Fin 3) : Γ ≃g Γ where
  toFun := mapV (stepT k)
  invFun := mapV (stepT k)
  left_inv q := by cases q <;> simp [mapV, stepT_invol]
  right_inv q := by cases q <;> simp [mapV, stepT_invol]
  map_rel_iff' := by
    intro a b
    exact or_congr (rawAdj_mapV_stepT k a b) (rawAdj_mapV_stepT k b a)

def autWord : List (Fin 3) → (Γ ≃g Γ)
  | [] => RelIso.refl _
  | k :: r => (autStep k).trans (autWord r)

private lemma autWord_apply (l : List (Fin 3)) (q : V) :
    autWord l q = mapV (fun w => l.foldl (fun acc k => stepT k acc) w) q := by
  induction l generalizing q with
  | nil =>
    cases q <;> rfl
  | cons k r ih =>
    change autWord r (mapV (stepT k) q) = _
    rw [ih, mapV_comp]
    rfl

private lemma isReduced_prefix (i : Fin 3) :
    ∀ {l : List (Fin 3)}, IsReduced (l ++ [i]) → IsReduced l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: r, h => ⟨h.1, isReduced_prefix i h.2⟩

private lemma stepTList_append_last (i : Fin 3) :
    ∀ {l : List (Fin 3)}, IsReduced (l ++ [i]) → stepTList i l = l ++ [i]
  | [], _ => rfl
  | [a], h => by
    have hai : a ≠ i := h.1
    simp [stepTList, hai]
  | a :: b :: r, h => by
    dsimp [stepTList]
    have h' : IsReduced ((b :: r) ++ [i]) := h.2
    have ih := stepTList_append_last i h'
    simp [ih]

private lemma foldl_stepT_empty (l : List (Fin 3)) (h : IsReduced l) :
    l.foldl (fun acc k => stepT k acc) emptyW = ⟨l, h⟩ := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton r i ih =>
    have hr : IsReduced r := isReduced_prefix i h
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hr]
    apply Subtype.ext
    exact stepTList_append_last i h

def orbitReps : Finset V :=
  { V.z emptyW,
    V.x emptyW 0, V.x emptyW 1, V.x emptyW 2,
    V.u emptyW 0, V.u emptyW 1, V.u emptyW 2,
    V.v emptyW 0, V.v emptyW 1, V.v emptyW 2,
    V.p emptyW 0, V.p emptyW 1, V.p emptyW 2 }

private lemma Γ_cocompact : ∃ S : Finset V, ∀ q : V, ∃ φ : Γ ≃g Γ, ∃ s ∈ S, φ s = q := by
  refine ⟨orbitReps, fun q => ?_⟩
  cases q with
  | z w =>
    refine ⟨autWord w.val, V.z emptyW, by simp [orbitReps], ?_⟩
    rw [autWord_apply]
    simp [mapV, foldl_stepT_empty w.val w.property]
  | x w i =>
    refine ⟨autWord w.val, V.x emptyW i, ?_, ?_⟩
    · fin_cases i <;> simp [orbitReps]
    · rw [autWord_apply]
      simp [mapV, foldl_stepT_empty w.val w.property]
  | u w i =>
    refine ⟨autWord w.val, V.u emptyW i, ?_, ?_⟩
    · fin_cases i <;> simp [orbitReps]
    · rw [autWord_apply]
      simp [mapV, foldl_stepT_empty w.val w.property]
  | v w i =>
    refine ⟨autWord w.val, V.v emptyW i, ?_, ?_⟩
    · fin_cases i <;> simp [orbitReps]
    · rw [autWord_apply]
      simp [mapV, foldl_stepT_empty w.val w.property]
  | p w i =>
    refine ⟨autWord w.val, V.p emptyW i, ?_, ?_⟩
    · fin_cases i <;> simp [orbitReps]
    · rw [autWord_apply]
      simp [mapV, foldl_stepT_empty w.val w.property]

private lemma reach_z : ∀ (l : List (Fin 3)) (h : IsReduced l),
    Γ.Reachable (V.z emptyW) (V.z ⟨l, h⟩)
  | [], _ => Reachable.refl _
  | a :: r, h => by
    have hr : IsReduced r := isReduced_tail h
    let w' : W := ⟨r, hr⟩
    have hstep : stepH a w' = ⟨a :: r, h⟩ := by
      apply Subtype.ext
      cases r with
      | nil => rfl
      | cons b s =>
        have hba : b ≠ a := Ne.symm h.1
        simp [stepH, stepHList, w', hba]
    have h1 : Γ.Adj (V.z w') (V.u w' a) := Or.inr (Or.inl rfl)
    have h2 : Γ.Adj (V.u w' a) (V.z (stepH a w')) := Or.inl (Or.inr rfl)
    rw [hstep] at h2
    exact (reach_z r hr).trans (h1.reachable.trans h2.reachable)

private lemma reach_any (q : V) : Γ.Reachable (V.z emptyW) q := by
  cases q with
  | z w => exact reach_z w.val w.property
  | u w i =>
    exact (reach_z w.val w.property).trans (Adj.reachable (Or.inr (Or.inl rfl)))
  | v w i =>
    exact (reach_z w.val w.property).trans (Adj.reachable (Or.inr (Or.inl rfl)))
  | p w i =>
    exact (reach_z w.val w.property).trans (Adj.reachable (Or.inr rfl))
  | x w i =>
    have h1 : Γ.Adj (V.z w) (V.p w i) := Or.inr rfl
    have h2 : Γ.Adj (V.p w i) (V.x w i) := Or.inl ⟨Or.inl rfl, rfl⟩
    exact (reach_z w.val w.property).trans (h1.reachable.trans h2.reachable)

private lemma Γ_connected : Γ.Connected := by
  haveI : Nonempty V := ⟨V.z emptyW⟩
  exact ⟨fun a b => (reach_any a).symm.trans (reach_any b)⟩

def nbrFinset : V → Finset V
  | V.z w =>
    (Finset.univ : Finset (Fin 3)).biUnion fun i =>
      {V.u w i, V.u (stepH i w) i, V.v w i, V.v (stepH i w) i, V.p w i}
  | V.x w i =>
    {V.x w 0, V.x w 1, V.x w 2, V.x (stepH i w) i, V.p w i, V.p (stepH i w) i}
  | V.u w i => {V.v w i, V.z w, V.z (stepH i w)}
  | V.v w i => {V.u w i, V.z w, V.z (stepH i w)}
  | V.p w i => {V.z w, V.x w i, V.x (stepH i w) i}

private lemma mem_nbrFinset_of_adj {q r : V} (h : Γ.Adj q r) : r ∈ nbrFinset q := by
  have hstep_iff : ∀ (i : Fin 3) (w w' : W), w = stepH i w' → w' = stepH i w := by
    intro i w w' heq
    rw [heq, stepH_invol]
  cases q with
  | z w =>
    cases r with
    | u w' i =>
      rcases h with h | h
      · exact False.elim h
      · rcases h with rfl | hw
        · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
        · have hw' := hstep_iff i w w' hw
          subst hw'
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
    | v w' i =>
      rcases h with h | h
      · exact False.elim h
      · rcases h with rfl | hw
        · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
        · have hw' := hstep_iff i w w' hw
          subst hw'
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
    | p w' i =>
      rcases h with h | h
      · exact False.elim h
      · subst h
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
    | z _ => rcases h with h | h <;> exact False.elim h
    | x _ _ => rcases h with h | h <;> exact False.elim h
  | x w i =>
    cases r with
    | x w' j =>
      rcases h with h | h
      · rcases h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · fin_cases j <;> simp [nbrFinset]
        · simp [nbrFinset]
      · rcases h with ⟨rfl, _⟩ | ⟨hw, rfl⟩
        · fin_cases j <;> simp [nbrFinset]
        · have hw' := hstep_iff j w w' hw
          subst hw'
          simp [nbrFinset]
    | p w' j =>
      rcases h with h | h
      · exact False.elim h
      · rcases h with ⟨rfl | hw, rfl⟩
        · simp [nbrFinset]
        · have hw' := hstep_iff i w w' hw
          subst hw'
          simp [nbrFinset]
    | z _ => rcases h with h | h <;> exact False.elim h
    | u _ _ => rcases h with h | h <;> exact False.elim h
    | v _ _ => rcases h with h | h <;> exact False.elim h
  | u w i =>
    cases r with
    | v w' j =>
      rcases h with ⟨rfl, rfl⟩ | h
      · simp [nbrFinset]
      · exact False.elim h
    | z w' =>
      rcases h with (rfl | rfl) | h
      · simp [nbrFinset]
      · simp [nbrFinset]
      · exact False.elim h
    | x _ _ => rcases h with h | h <;> exact False.elim h
    | u _ _ => rcases h with h | h <;> exact False.elim h
    | p _ _ => rcases h with h | h <;> exact False.elim h
  | v w i =>
    cases r with
    | u w' j =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact False.elim h
      · simp [nbrFinset]
    | z w' =>
      rcases h with (rfl | rfl) | h
      · simp [nbrFinset]
      · simp [nbrFinset]
      · exact False.elim h
    | x _ _ => rcases h with h | h <;> exact False.elim h
    | v _ _ => rcases h with h | h <;> exact False.elim h
    | p _ _ => rcases h with h | h <;> exact False.elim h
  | p w i =>
    cases r with
    | z w' =>
      rcases h with rfl | h
      · simp [nbrFinset]
      · exact False.elim h
    | x w' j =>
      rcases h with ⟨rfl | rfl, rfl⟩ | h
      · simp [nbrFinset]
      · simp [nbrFinset]
      · exact False.elim h
    | u _ _ => rcases h with h | h <;> exact False.elim h
    | v _ _ => rcases h with h | h <;> exact False.elim h
    | p _ _ => rcases h with h | h <;> exact False.elim h

private lemma card_nbrFinset_le (q : V) : (nbrFinset q).card ≤ 15 := by
  cases q with
  | z w =>
    calc
      (nbrFinset (V.z w)).card
          ≤ ∑ i : Fin 3, ({V.u w i, V.u (stepH i w) i, V.v w i, V.v (stepH i w) i, V.p w i} : Finset V).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 5 := by
        apply Finset.sum_le_sum
        intro i _
        exact le_trans (Finset.card_insert_le _ _) (by
          refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1) ?_
          simp)
      _ = 15 := by decide
  | x w i =>
    dsimp [nbrFinset]
    exact le_trans (Finset.card_insert_le _ _) (by
      refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1) 1) ?_
      simp)
  | u w i =>
    dsimp [nbrFinset]
    exact le_trans (Finset.card_insert_le _ _) (by
      refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
      simp)
  | v w i =>
    dsimp [nbrFinset]
    exact le_trans (Finset.card_insert_le _ _) (by
      refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
      simp)
  | p w i =>
    dsimp [nbrFinset]
    exact le_trans (Finset.card_insert_le _ _) (by
      refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
      simp)

private lemma Γ_bounded_degree : ∃ D : ℕ, ∀ q : V, (Γ.neighborSet q).encard ≤ D := by
  refine ⟨15, fun q => ?_⟩
  have hsub : Γ.neighborSet q ⊆ (nbrFinset q : Set V) := fun r hr => mem_nbrFinset_of_adj hr
  calc
    (Γ.neighborSet q).encard ≤ (nbrFinset q : Set V).encard := Set.encard_le_encard hsub
    _ = ((nbrFinset q).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (15 : ℕ) := by exact_mod_cast card_nbrFinset_le q

/-- End orientation of the 3-regular tree toward the alternating ray 0, 1, 0, 1, ... -/
def ray (k : ℕ) : Fin 3 := if k % 2 = 0 then 0 else 1

private lemma ray_succ_ne (k : ℕ) : ray (k + 1) ≠ ray k := by
  dsimp [ray]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

def isRay : List (Fin 3) → Bool
  | [] => true
  | a :: r => decide (a = ray r.length) && isRay r

def outList (l : List (Fin 3)) : Fin 3 :=
  if isRay l then ray l.length
  else match l with
    | a :: _ => a
    | [] => 0

def out (w : W) : Fin 3 := outList w.val

private lemma outList_stepHList (i : Fin 3) :
    ∀ {l : List (Fin 3)}, IsReduced l →
      (outList (stepHList i l) = i ↔ outList l ≠ i)
  | [], _ => by
    dsimp [stepHList, outList, isRay, ray]
    fin_cases i <;> decide
  | a :: r, h => by
    by_cases hray : isRay (a :: r) = true
    · have ha : a = ray r.length ∧ isRay r = true := by
        simpa [isRay] using hray
      have hout : outList (a :: r) = ray (r.length + 1) := by
        simp [outList, hray]
      by_cases hai : a = i
      · subst hai
        have hstep : stepHList a (a :: r) = r := by simp [stepHList]
        have hlhs : outList r = a := by simp [outList, ha.2, ha.1]
        have hne : ray (r.length + 1) ≠ a := by rw [ha.1]; exact ray_succ_ne r.length
        rw [hstep, hlhs, hout]
        exact iff_of_true rfl hne
      · have hstep : stepHList i (a :: r) = i :: a :: r := by simp [stepHList, hai]
        by_cases hi2 : i = ray (r.length + 1)
        · subst hi2
          have hray2 : isRay (ray (r.length + 1) :: a :: r) = true := by
            simp [isRay, ha.1, ha.2]
          have hlhs : outList (ray (r.length + 1) :: a :: r) = ray (r.length + 2) := by
            simp [outList, hray2]
          have hne2 : ray (r.length + 2) ≠ ray (r.length + 1) := ray_succ_ne (r.length + 1)
          rw [hstep, hlhs, hout]
          exact iff_of_false hne2 (not_not.mpr rfl)
        · have hray2 : isRay (i :: a :: r) = false := by
            simp [isRay, hi2]
          have hlhs : outList (i :: a :: r) = i := by simp [outList, hray2]
          rw [hstep, hlhs, hout]
          exact iff_of_true rfl (Ne.symm hi2)
    · have hrayf : isRay (a :: r) = false := Bool.eq_false_iff.mpr hray
      have hout : outList (a :: r) = a := by simp [outList, hrayf]
      by_cases hai : a = i
      · subst hai
        simp only [stepHList, ↓reduceIte, hout, ne_eq, not_true_eq_false, iff_false]
        by_cases hrr : isRay r = true
        · have hne : a ≠ ray r.length := by
            intro heq
            have : isRay (a :: r) = true := by simp [isRay, heq, hrr]
            rw [this] at hrayf
            exact Bool.noConfusion hrayf
          simp [outList, hrr, Ne.symm hne]
        · have hrrf : isRay r = false := Bool.eq_false_iff.mpr hrr
          cases r with
          | nil => simp [isRay] at hrrf
          | cons b s =>
            simp [outList, hrrf, Ne.symm h.1]
      · have hstep : stepHList i (a :: r) = i :: a :: r := by simp [stepHList, hai]
        have hray2 : isRay (i :: a :: r) = false := by
          change (decide (i = ray (a :: r).length) && isRay (a :: r)) = false
          rw [hrayf, Bool.and_false]
        have hlhs : outList (i :: a :: r) = i := by simp [outList, hray2]
        rw [hstep, hlhs, hout]
        exact iff_of_true rfl hai

private lemma out_edge (w : W) (i : Fin 3) : out (stepH i w) = i ↔ out w ≠ i :=
  outList_stepHList i w.property

def colFun : V → Fin 3
  | V.z _ => 0
  | V.u _ _ => 1
  | V.v _ _ => 2
  | V.x w i => i - out w
  | V.p w i => -((i - out w) + (i - out (stepH i w)))

private lemma colFun_valid_raw {a b : V} (h : rawAdj a b) : colFun a ≠ colFun b := by
  cases a with
  | x w i =>
    cases b with
    | x w' j =>
      rcases h with ⟨rfl, hij⟩ | ⟨rfl, rfl⟩
      · simp only [colFun]
        intro heq
        exact hij (sub_left_inj.mp heq)
      · simp only [colFun]
        have hedge := out_edge w i
        by_cases ho : out w = i
        · have ho' : out (stepH i w) ≠ i := fun h1 => hedge.mp h1 ho
          rw [ho, sub_self]
          exact Ne.symm (sub_ne_zero.mpr (Ne.symm ho'))
        · have ho' : out (stepH i w) = i := hedge.mpr ho
          rw [ho', sub_self]
          exact sub_ne_zero.mpr (Ne.symm ho)
    | _ => exact False.elim h
  | u w i =>
    cases b with
    | v w' j => simp [colFun]
    | z w' => simp [colFun]
    | _ => exact False.elim h
  | v w i =>
    cases b with
    | z w' => simp [colFun]
    | _ => exact False.elim h
  | p w i =>
    cases b with
    | z w' =>
      dsimp [colFun]
      have hedge := out_edge w i
      by_cases ho : out w = i
      · have ho' : out (stepH i w) ≠ i := fun h1 => hedge.mp h1 ho
        have hne : i - out (stepH i w) ≠ 0 := sub_ne_zero.mpr (Ne.symm ho')
        rw [ho, sub_self, zero_add]
        exact neg_ne_zero.mpr hne
      · have ho' : out (stepH i w) = i := hedge.mpr ho
        have hne : i - out w ≠ 0 := sub_ne_zero.mpr (Ne.symm ho)
        rw [ho', sub_self, add_zero]
        exact neg_ne_zero.mpr hne
    | x w' j =>
      have hfin1 : ∀ a b : Fin 3, ((a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) → -(a + b) ≠ a := by decide
      have hfin2 : ∀ a b : Fin 3, ((a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) → -(a + b) ≠ b := by decide
      rcases h with ⟨rfl | rfl, rfl⟩
      · dsimp [colFun]
        apply hfin1
        have hedge := out_edge w' j
        by_cases ho : out w' = j
        · left
          refine ⟨by rw [ho, sub_self], ?_⟩
          exact sub_ne_zero.mpr (Ne.symm fun h1 => hedge.mp h1 ho)
        · right
          refine ⟨sub_ne_zero.mpr (Ne.symm ho), ?_⟩
          rw [hedge.mpr ho, sub_self]
      · dsimp [colFun]
        apply hfin2
        have hedge := out_edge w j
        by_cases ho : out w = j
        · left
          refine ⟨by rw [ho, sub_self], ?_⟩
          exact sub_ne_zero.mpr (Ne.symm fun h1 => hedge.mp h1 ho)
        · right
          refine ⟨sub_ne_zero.mpr (Ne.symm ho), ?_⟩
          rw [hedge.mpr ho, sub_self]
    | _ => exact False.elim h
  | z _ => exact False.elim h

def col3 : Γ.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk colFun fun h =>
    h.elim colFun_valid_raw (fun h' => Ne.symm (colFun_valid_raw h'))

private lemma not_colorable_two : ¬ Γ.Colorable 2 := by
  intro ⟨c⟩
  have h01 : c (V.x emptyW 0) ≠ c (V.x emptyW 1) :=
    c.valid (Or.inl (Or.inl ⟨rfl, by decide⟩))
  have h02 : c (V.x emptyW 0) ≠ c (V.x emptyW 2) :=
    c.valid (Or.inl (Or.inl ⟨rfl, by decide⟩))
  have h12 : c (V.x emptyW 1) ≠ c (V.x emptyW 2) :=
    c.valid (Or.inl (Or.inl ⟨rfl, by decide⟩))
  omega

private lemma Γ_chromaticNumber : Γ.chromaticNumber = (3 : ℕ) := by
  change Γ.chromaticNumber = ((2 : ℕ) : ℕ∞) + 1
  rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨⟨col3⟩, not_colorable_two⟩

private lemma fin3_forced_eq {a b c d : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) : c = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin3_no_fourth {a b c d : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma no_invariant_measure :
    ¬ ∃ μ : @MeasureTheory.Measure (V → Fin 3) (borel (V → Fin 3)),
        μ Set.univ = 1 ∧ μ {c | ∃ a b, Γ.Adj a b ∧ c a = c b} = 0 ∧
        ∀ φ : Γ ≃g Γ,
          @MeasureTheory.Measure.map _ _ (borel _) (borel _) (fun c => c ∘ φ) μ = μ := by
  rintro ⟨μ, huniv, himp, hinv⟩
  let _ : MeasurableSpace (V → Fin 3) := borel (V → Fin 3)
  have _ : BorelSpace (V → Fin 3) := ⟨rfl⟩
  let bad : Set (V → Fin 3) := {c | ∃ a b, Γ.Adj a b ∧ c a = c b}
  let A : Fin 3 → Set (V → Fin 3) := fun i => {c | c (V.x emptyW i) = c (V.z emptyW)}
  let B : Fin 3 → Set (V → Fin 3) := fun i =>
    {c | c (V.x (stepH i emptyW) i) = c (V.z (stepH i emptyW))}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i =>
    (isClosed_eq (continuous_apply (V.x emptyW i)) (continuous_apply (V.z emptyW))).measurableSet
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i =>
    (isClosed_eq (continuous_apply (V.x (stepH i emptyW) i))
      (continuous_apply (V.z (stepH i emptyW)))).measurableSet
  have hBA : ∀ i, μ (B i) = μ (A i) := by
    intro i
    have hcont : Continuous (fun c : V → Fin 3 => c ∘ autStep i) :=
      continuous_pi fun q => continuous_apply (autStep i q)
    have hmeas : Measurable (fun c : V → Fin 3 => c ∘ autStep i) := hcont.measurable
    have hpre : (fun c : V → Fin 3 => c ∘ autStep i) ⁻¹' A i = B i := by
      ext c
      change c (mapV (stepT i) (V.x emptyW i)) = c (mapV (stepT i) (V.z emptyW)) ↔
        c (V.x (stepH i emptyW) i) = c (V.z (stepH i emptyW))
      simp [mapV, stepT_empty]
    have hmap := hinv (autStep i)
    calc
      μ (B i) = μ ((fun c : V → Fin 3 => c ∘ autStep i) ⁻¹' A i) := by rw [hpre]
      _ = (Measure.map (fun c : V → Fin 3 => c ∘ autStep i) μ) (A i) :=
        (Measure.map_apply hmeas (hA_meas i)).symm
      _ = μ (A i) := by rw [hmap]
  have hcover : ∀ i, (A i ∪ B i)ᶜ ⊆ bad := by
    intro i c hc
    by_contra hnb
    have hgood : ∀ a b, Γ.Adj a b → c a ≠ c b := fun a b hab heq => hnb ⟨a, b, hab, heq⟩
    have hna : c (V.x emptyW i) ≠ c (V.z emptyW) := fun h => hc (Or.inl h)
    have hnb' : c (V.x (stepH i emptyW) i) ≠ c (V.z (stepH i emptyW)) := fun h => hc (Or.inr h)
    have hz_eq : c (V.z emptyW) = c (V.z (stepH i emptyW)) :=
      fin3_forced_eq
        (hgood (V.u emptyW i) (V.v emptyW i) (Or.inl ⟨rfl, rfl⟩))
        (hgood (V.u emptyW i) (V.z emptyW) (Or.inl (Or.inl rfl)))
        (hgood (V.v emptyW i) (V.z emptyW) (Or.inl (Or.inl rfl)))
        (hgood (V.u emptyW i) (V.z (stepH i emptyW)) (Or.inl (Or.inr rfl)))
        (hgood (V.v emptyW i) (V.z (stepH i emptyW)) (Or.inl (Or.inr rfl)))
    rw [← hz_eq] at hnb'
    have hxx : c (V.x emptyW i) ≠ c (V.x (stepH i emptyW) i) :=
      hgood (V.x emptyW i) (V.x (stepH i emptyW) i) (Or.inl (Or.inr ⟨rfl, rfl⟩))
    have hpz : c (V.z emptyW) ≠ c (V.p emptyW i) :=
      Ne.symm (hgood (V.p emptyW i) (V.z emptyW) (Or.inl rfl))
    have hpx1 : c (V.x emptyW i) ≠ c (V.p emptyW i) :=
      Ne.symm (hgood (V.p emptyW i) (V.x emptyW i) (Or.inl ⟨Or.inl rfl, rfl⟩))
    have hpx2 : c (V.x (stepH i emptyW) i) ≠ c (V.p emptyW i) :=
      Ne.symm (hgood (V.p emptyW i) (V.x (stepH i emptyW) i) (Or.inl ⟨Or.inr rfl, rfl⟩))
    exact fin3_no_fourth (Ne.symm hna) (Ne.symm hnb') hxx hpz hpx1 hpx2
  have hge_one : ∀ i, (1 : ENNReal) ≤ 2 * μ (A i) := by
    intro i
    have hcompl0 : μ (A i ∪ B i)ᶜ = 0 :=
      le_antisymm ((measure_mono (hcover i)).trans himp.le) zero_le
    have h1 : (1 : ENNReal) ≤ μ (A i ∪ B i) + μ (A i ∪ B i)ᶜ := by
      rw [← huniv]
      calc
        μ Set.univ = μ ((A i ∪ B i) ∪ (A i ∪ B i)ᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ (A i ∪ B i) + μ (A i ∪ B i)ᶜ := measure_union_le _ _
    rw [hcompl0, add_zero] at h1
    calc
      (1 : ENNReal) ≤ μ (A i ∪ B i) := h1
      _ ≤ μ (A i) + μ (B i) := measure_union_le _ _
      _ = μ (A i) + μ (A i) := by rw [hBA i]
      _ = 2 * μ (A i) := by rw [two_mul]
  have hinter0 : ∀ i j : Fin 3, i ≠ j → μ (A i ∩ A j) = 0 := by
    intro i j hij
    have hsub : A i ∩ A j ⊆ bad := by
      intro c ⟨hci, hcj⟩
      refine ⟨V.x emptyW i, V.x emptyW j, Or.inl (Or.inl ⟨rfl, hij⟩), ?_⟩
      exact hci.trans hcj.symm
    exact le_antisymm ((measure_mono hsub).trans himp.le) zero_le
  have h01 : μ (A 0 ∪ A 1) = μ (A 0) + μ (A 1) := by
    have h := measure_union_add_inter (μ := μ) (A 0) (hA_meas 1)
    rw [hinter0 0 1 (by decide), add_zero] at h
    exact h
  have h012_inter : μ ((A 0 ∪ A 1) ∩ A 2) = 0 := by
    have hsub : (A 0 ∪ A 1) ∩ A 2 ⊆ (A 0 ∩ A 2) ∪ (A 1 ∩ A 2) := by
      intro c ⟨h01c, h2c⟩
      exact h01c.elim (fun h0 => Or.inl ⟨h0, h2c⟩) (fun h1 => Or.inr ⟨h1, h2c⟩)
    have hle : μ ((A 0 ∪ A 1) ∩ A 2) ≤ μ (A 0 ∩ A 2) + μ (A 1 ∩ A 2) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hinter0 0 2 (by decide), hinter0 1 2 (by decide), add_zero] at hle
    exact le_antisymm hle zero_le
  have hsum_le : μ (A 0) + μ (A 1) + μ (A 2) ≤ 1 := by
    have h := measure_union_add_inter (μ := μ) (A 0 ∪ A 1) (hA_meas 2)
    rw [h012_inter, add_zero, h01] at h
    rw [← h, ← huniv]
    exact measure_mono (Set.subset_univ _)
  have h3_le_2 : (3 : ENNReal) ≤ 2 := by
    calc
      (3 : ENNReal) = 1 + 1 + 1 := by norm_num
      _ ≤ 2 * μ (A 0) + 2 * μ (A 1) + 2 * μ (A 2) :=
        add_le_add (add_le_add (hge_one 0) (hge_one 1)) (hge_one 2)
      _ = 2 * (μ (A 0) + μ (A 1) + μ (A 2)) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hsum_le zero_le
      _ = 2 := mul_one 2
  norm_num at h3_le_2

end MO483588Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483588.main) := by
  intro hmain
  exact MO483588Proof.no_invariant_measure
    (hmain MO483588Proof.V MO483588Proof.Γ 3
      MO483588Proof.Γ_connected
      MO483588Proof.Γ_chromaticNumber
      MO483588Proof.Γ_bounded_degree
      MO483588Proof.Γ_cocompact)
