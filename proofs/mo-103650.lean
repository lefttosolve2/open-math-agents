import OMAStatements.S_mo_103650

open OMA.S_mo_103650
open scoped Classical

namespace Aux103650

variable {V : Type}

lemma valid_mono {G H : SimpleGraph V} (h : H ≤ G) {m : ℕ} {c : V → Option (Fin m)}
    (hc : IsValid G m c) : IsValid H m c :=
  fun x y hxy hcxy => hc x y (h hxy) hcxy

lemma del_adj {G : SimpleGraph V} {u v x y : V} :
    (G.deleteEdges {s(u, v)}).Adj x y ↔ G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  rw [SimpleGraph.deleteEdges_adj]
  simp only [Set.mem_singleton_iff, Sym2.eq_iff]

/-- the key counting identity inside the set of all colourings -/
lemma key [Finite V] (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) (m : ℕ) :
    bchi G m + Nat.card {c : V → Option (Fin m) // IsValid (G.deleteEdges {s(u, v)}) m c ∧ c u = c v} =
      bchi (G.deleteEdges {s(u, v)}) m +
        Nat.card {c : V → Option (Fin m) // IsValid (G.deleteEdges {s(u, v)}) m c ∧ c u = none ∧ c v = none} := by
  unfold bchi
  set D := G.deleteEdges {s(u, v)} with hD
  set A : Set (V → Option (Fin m)) := {c | IsValid G m c} with hA
  set B : Set (V → Option (Fin m)) := {c | IsValid D m c} with hB
  set Z : Set (V → Option (Fin m)) := {c | IsValid D m c ∧ c u = c v} with hZ
  set Zn : Set (V → Option (Fin m)) := {c | IsValid D m c ∧ c u = none ∧ c v = none} with hZn
  have eA : Nat.card {c : V → Option (Fin m) // IsValid G m c} = A.ncard := Nat.card_coe_set_eq A
  have eB : Nat.card {c : V → Option (Fin m) // IsValid D m c} = B.ncard := Nat.card_coe_set_eq B
  have eZ : Nat.card {c : V → Option (Fin m) // IsValid D m c ∧ c u = c v} = Z.ncard :=
    Nat.card_coe_set_eq Z
  have eZn : Nat.card {c : V → Option (Fin m) // IsValid D m c ∧ c u = none ∧ c v = none} = Zn.ncard :=
    Nat.card_coe_set_eq Zn
  rw [eA, eB, eZ, eZn]
  have hZnZ : Zn ⊆ Z := by
    intro c hc
    exact ⟨hc.1, by rw [hc.2.1, hc.2.2]⟩
  have hBeq : B = A ∪ (Z \ Zn) := by
    ext c
    simp only [hA, hB, hZ, hZn, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · intro hc
      by_cases hG : IsValid G m c
      · exact Or.inl hG
      · right
        unfold IsValid at hG
        push Not at hG
        obtain ⟨x, y, hxy, hcc, hne⟩ := hG
        have hdel : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
          by_contra hcon
          exact hne (hc x y (del_adj.2 ⟨hxy, hcon⟩) hcc)
        have hcuv : c u = c v := by
          rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcc
          · exact hcc.symm
        refine ⟨⟨hc, hcuv⟩, ?_⟩
        rintro ⟨-, hu, hv⟩
        apply hne
        rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu
        · exact hv
    · rintro (hc | ⟨⟨hc, _⟩, _⟩)
      · exact valid_mono (SimpleGraph.deleteEdges_le _) hc
      · exact hc
  have hdisj : Disjoint A (Z \ Zn) := by
    rw [Set.disjoint_left]
    intro c hcA hcZ
    obtain ⟨⟨hcD, hcuv⟩, hnot⟩ := hcZ
    apply hnot
    have h1 : c u = none := hcA u v huv hcuv
    exact ⟨hcD, h1, by rw [← hcuv, h1]⟩
  have h1 : B.ncard = A.ncard + (Z \ Zn).ncard := by
    rw [hBeq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have h2 : (Z \ Zn).ncard = Z.ncard - Zn.ncard := Set.ncard_sdiff hZnZ (Set.toFinite _)
  have h3 : Zn.ncard ≤ Z.ncard := Set.ncard_le_ncard hZnZ (Set.toFinite _)
  omega

/-- the projection identifying `v` with `u` -/
noncomputable def pr (u v : V) (huv : u ≠ v) (x : V) : {w : V // w ≠ v} :=
  if h : x = v then ⟨u, huv⟩ else ⟨x, h⟩

lemma pr_val (u v : V) (huv : u ≠ v) (x : V) : (pr u v huv x).1 = if x = v then u else x := by
  unfold pr
  split_ifs <;> rfl

lemma pr_of_ne (u v : V) (huv : u ≠ v) (a : {w : V // w ≠ v}) : pr u v huv a.1 = a := by
  unfold pr
  rw [dif_neg a.2]

lemma ext_valid (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) {m : ℕ} {c' : {w : V // w ≠ v} → Option (Fin m)}
    (hc : IsValid (contract G u v) m c') :
    IsValid (G.deleteEdges {s(u, v)}) m (fun x => c' (pr u v huv.ne x)) := by
  intro x y hD hxy
  obtain ⟨hG, hnot⟩ := del_adj.1 hD
  have hab : pr u v huv.ne x ≠ pr u v huv.ne y := by
    intro hab
    have h1 := congrArg Subtype.val hab
    rw [pr_val, pr_val] at h1
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hG.ne (hx.trans hy.symm)
    · rw [if_pos hx, if_neg hy] at h1
      exact hnot (Or.inr ⟨hx, h1.symm⟩)
    · rw [if_neg hx, if_pos hy] at h1
      exact hnot (Or.inl ⟨h1, hy⟩)
    · rw [if_neg hx, if_neg hy] at h1
      exact hG.ne h1
  have hadj : (contract G u v).Adj (pr u v huv.ne x) (pr u v huv.ne y) := by
    refine ⟨hab, x, y, hG, ?_, ?_⟩
    · by_cases hx : x = v
      · right
        exact ⟨hx, by rw [pr_val, if_pos hx]⟩
      · left
        rw [pr_val, if_neg hx]
    · by_cases hy : y = v
      · right
        exact ⟨hy, by rw [pr_val, if_pos hy]⟩
      · left
        rw [pr_val, if_neg hy]
  exact hc _ _ hadj hxy

lemma restr_valid (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) {m : ℕ} {c : V → Option (Fin m)}
    (hc : IsValid (G.deleteEdges {s(u, v)}) m c) (hcuv : c u = c v) :
    IsValid (contract G u v) m (fun a => c a.1) := by
  intro a b hab hcc
  obtain ⟨hne, x, y, hG, hx, hy⟩ := hab
  have cx : c x = c a.1 := by
    rcases hx with hx | ⟨hx, hxu⟩
    · rw [hx]
    · rw [hx, hxu]
      exact hcuv.symm
  have cy : c y = c b.1 := by
    rcases hy with hy | ⟨hy, hyu⟩
    · rw [hy]
    · rw [hy, hyu]
      exact hcuv.symm
  have hD : (G.deleteEdges {s(u, v)}).Adj x y := by
    refine del_adj.2 ⟨hG, ?_⟩
    have hav := a.2
    have hbv := b.2
    have huv' := huv.ne
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases hx with hx | ⟨hx, _⟩
      · rcases hy with hy | ⟨hy, hyu⟩
        · exact hbv (hy.symm.trans h2)
        · exact hne (Subtype.ext (hx.symm.trans (h1.trans hyu.symm)))
      · exact huv' (h1.symm.trans hx)
    · rcases hx with hx | ⟨_, hxu⟩
      · exact hav (hx.symm.trans h1)
      · rcases hy with hy | ⟨hy, _⟩
        · exact hne (Subtype.ext (hxu.trans (h2.symm.trans hy)))
        · exact huv' (h2.symm.trans hy)
  have := hc x y hD (cx.trans (hcc.trans cy.symm))
  rw [cx] at this
  exact this

lemma card_contract [Finite V] (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) (m : ℕ) :
    Nat.card {c' : {w : V // w ≠ v} → Option (Fin m) // IsValid (contract G u v) m c'} =
      Nat.card {c : V → Option (Fin m) // IsValid (G.deleteEdges {s(u, v)}) m c ∧ c u = c v} := by
  have hne := huv.ne
  refine Nat.card_congr
    { toFun := fun c' => ⟨fun x => c'.1 (pr u v hne x), ext_valid G u v huv c'.2, ?_⟩
      invFun := fun c => ⟨fun a => c.1 a.1, restr_valid G u v huv c.2.1 c.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h1 : pr u v hne u = pr u v hne u := rfl
    have hu : u ≠ v := hne
    show c'.1 (pr u v hne u) = c'.1 (pr u v hne v)
    unfold pr
    rw [dif_neg hu, dif_pos rfl]
  · intro c'
    apply Subtype.ext
    funext a
    show c'.1 (pr u v hne a.1) = c'.1 a
    rw [pr_of_ne]
  · intro c
    apply Subtype.ext
    funext x
    show c.1 (pr u v hne x).1 = c.1 x
    rw [pr_val]
    by_cases hx : x = v
    · rw [if_pos hx, hx]
      exact c.2.2
    · rw [if_neg hx]

/-- extension by the free colour on the two removed vertices -/
noncomputable def extn (S : Set V) {m : ℕ} (c' : S → Option (Fin m)) (x : V) : Option (Fin m) :=
  if h : x ∈ S then c' ⟨x, h⟩ else none

lemma extn_valid (G : SimpleGraph V) (u v : V) {m : ℕ} {c' : {w : V | w ≠ u ∧ w ≠ v} → Option (Fin m)}
    (hc : IsValid (G.induce {w : V | w ≠ u ∧ w ≠ v}) m c') :
    IsValid (G.deleteEdges {s(u, v)}) m (extn {w : V | w ≠ u ∧ w ≠ v} c') := by
  intro x y hD hxy
  obtain ⟨hG, -⟩ := del_adj.1 hD
  by_cases hx : x ∈ {w : V | w ≠ u ∧ w ≠ v}
  · by_cases hy : y ∈ {w : V | w ≠ u ∧ w ≠ v}
    · have h1 : extn {w : V | w ≠ u ∧ w ≠ v} c' x = c' ⟨x, hx⟩ := by
        unfold extn
        rw [dif_pos hx]
      have h2 : extn {w : V | w ≠ u ∧ w ≠ v} c' y = c' ⟨y, hy⟩ := by
        unfold extn
        rw [dif_pos hy]
      rw [h1] at hxy ⊢
      rw [h2] at hxy
      exact hc ⟨x, hx⟩ ⟨y, hy⟩ hG hxy
    · have h2 : extn {w : V | w ≠ u ∧ w ≠ v} c' y = none := by
        unfold extn
        rw [dif_neg hy]
      rw [hxy, h2]
  · unfold extn
    rw [dif_neg hx]

lemma restr2_valid (G : SimpleGraph V) (u v : V) {m : ℕ} {c : V → Option (Fin m)}
    (hc : IsValid (G.deleteEdges {s(u, v)}) m c) :
    IsValid (G.induce {w : V | w ≠ u ∧ w ≠ v}) m (fun a => c a.1) := by
  intro a b hab hcc
  refine hc a.1 b.1 (del_adj.2 ⟨hab, ?_⟩) hcc
  have ha := a.2
  have hb := b.2
  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
  · exact ha.1 h1
  · exact hb.1 h2

lemma card_extract [Finite V] (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) (m : ℕ) :
    Nat.card {c' : {w : V | w ≠ u ∧ w ≠ v} → Option (Fin m) // IsValid (G.induce {w : V | w ≠ u ∧ w ≠ v}) m c'} =
      Nat.card {c : V → Option (Fin m) //
        IsValid (G.deleteEdges {s(u, v)}) m c ∧ c u = none ∧ c v = none} := by
  have hne := huv.ne
  refine Nat.card_congr
    { toFun := fun c' => ⟨extn {w : V | w ≠ u ∧ w ≠ v} c'.1, extn_valid G u v c'.2, ?_, ?_⟩
      invFun := fun c => ⟨fun a => c.1 a.1, restr2_valid G u v c.2.1⟩
      left_inv := ?_
      right_inv := ?_ }
  · unfold extn
    rw [dif_neg (fun h => h.1 rfl)]
  · unfold extn
    rw [dif_neg (fun h => h.2 rfl)]
  · intro c'
    apply Subtype.ext
    funext a
    show extn {w : V | w ≠ u ∧ w ≠ v} c'.1 a.1 = c'.1 a
    unfold extn
    rw [dif_pos a.2]
  · intro c
    apply Subtype.ext
    funext x
    show extn {w : V | w ≠ u ∧ w ≠ v} (fun a => c.1 a.1) x = c.1 x
    unfold extn
    by_cases hx : x ∈ {w : V | w ≠ u ∧ w ≠ v}
    · rw [dif_pos hx]
    · rw [dif_neg hx]
      have : x = u ∨ x = v := by
        by_contra hcon
        push Not at hcon
        exact hx hcon
      rcases this with rfl | rfl
      · exact c.2.2.1.symm
      · exact c.2.2.2.symm

lemma recur [Finite V] (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) (m : ℕ) :
    bchi G m + bchi (contract G u v) m =
      bchi (G.deleteEdges {s(u, v)}) m + bchi (G.induce {w | w ≠ u ∧ w ≠ v}) m := by
  have h := key G u v huv m
  have e1 := card_contract G u v huv m
  have e2 := card_extract G u v huv m
  unfold bchi at h ⊢
  rw [e1, e2]
  exact h

lemma bchi_bot [Finite V] (G : SimpleGraph V) (hG : G.edgeSet = ∅) (m : ℕ) :
    bchi G m = (m + 1) ^ Nat.card V := by
  have hall : ∀ c : V → Option (Fin m), IsValid G m c := by
    intro c x y hxy
    have : s(x, y) ∈ G.edgeSet := hxy
    rw [hG] at this
    exact absurd this (Set.notMem_empty _)
  unfold bchi
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_fun, Finite.card_option]
  simp

lemma poly_aux : ∀ (N : ℕ) (k : ℕ) (V : Type) [Finite V], Nat.card V = N → ∀ G : SimpleGraph V,
    G.edgeSet.ncard = k → ∃ p : Polynomial ℤ, ∀ m : ℕ, (bchi G m : ℤ) = p.eval ((m : ℤ) + 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro V _ hN G hk
      by_cases hE : G.edgeSet = ∅
      · refine ⟨Polynomial.X ^ N, fun m => ?_⟩
        rw [bchi_bot G hE m, ← hN]
        simp
      · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 hE
        induction e using Sym2.ind with
        | _ u v =>
        have huv : G.Adj u v := he
        have hDlt : (G.deleteEdges {s(u, v)}).edgeSet.ncard < k := by
          rw [SimpleGraph.edgeSet_deleteEdges, ← hk]
          exact Set.ncard_sdiff_singleton_lt_of_mem he
        obtain ⟨pD, hpD⟩ := ihk _ hDlt V hN (G.deleteEdges {s(u, v)}) rfl
        have hClt : Nat.card {w : V // w ≠ v} < N := by
          rw [← hN]
          exact Finite.card_subtype_lt (p := fun w => w ≠ v) (x := v) (fun h => h rfl)
        obtain ⟨pC, hpC⟩ := ihN _ hClt _ {w : V // w ≠ v} rfl (contract G u v) rfl
        have hElt : Nat.card {w : V | w ≠ u ∧ w ≠ v} < N := by
          rw [← hN]
          exact Finite.card_subtype_lt (p := fun w => w ≠ u ∧ w ≠ v) (x := u) (fun h => h.1 rfl)
        obtain ⟨pE, hpE⟩ := ihN _ hElt _ {w : V | w ≠ u ∧ w ≠ v} rfl (G.induce {w | w ≠ u ∧ w ≠ v}) rfl
        refine ⟨pD - pC + pE, fun m => ?_⟩
        have hr := recur G u v huv m
        have hr' : (bchi G m : ℤ) + bchi (contract G u v) m =
            bchi (G.deleteEdges {s(u, v)}) m + bchi (G.induce {w | w ≠ u ∧ w ≠ v}) m := by
          exact_mod_cast hr
        rw [Polynomial.eval_add, Polynomial.eval_sub, ← hpD m, ← hpC m, ← hpE m]
        omega

end Aux103650

theorem OMA.solution : type_of% @OMA.S_mo_103650.main :=
  ⟨fun _ _ G u v huv m => Aux103650.recur G u v huv m,
   fun _ _ G => Aux103650.poly_aux _ _ _ rfl G rfl⟩
