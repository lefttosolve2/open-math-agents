import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

/-! Peel off the case with at most one cycle missing from the reciprocal pairs.
Removing both arcs of each reciprocal pair leaves a balanced digraph. If it is
nonempty it contains an oriented cycle, which can be added to the reciprocal
2-cycles. In particular the conjectured bound holds on at most `k + 2` vertices.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset

-- Cycle extraction adapts the argument in the merged proof of R2.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd939d6c92f66c8e8c3927ae2934788b2f83b22b/proofs/opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H1.lean
private lemma finRotate_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  rcases m with _ | _ | m
  · omega
  · omega
  simp only [finRotate_apply]
  by_cases hi : i.val + 1 < m + 2
  · rw [if_pos hi]
    have hmod : (i + 1).val = (i.val + 1) % (m + 2) := by simp [Fin.val_add]
    rw [hmod, Nat.mod_eq_of_lt hi]
  · rw [if_neg hi]
    have hmod : (i + 1).val = (i.val + 1) % (m + 2) := by simp [Fin.val_add]
    rw [hmod, show i.val + 1 = m + 2 by omega, Nat.mod_self]

private theorem cycle_of_sequence {V : Type} [Fintype V] (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) (f : ℕ → V) (hf : ∀ n, G.Adj (f n) (f (n + 1))) :
    ∃ d : ℕ, ∃ c : Fin d → V, IsDirectedCycle G c := by
  classical
  have hdup : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, f a = f (a + d) := by
    have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => f i.val) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨j.val - i.val, by omega, i.val, by rwa [show i.val + (j.val - i.val) = j.val by omega]⟩
    · exact ⟨i.val - j.val, by omega, j.val, by
        rw [show j.val + (i.val - j.val) = i.val by omega]; exact heq.symm⟩
  let d := Nat.find hdup
  obtain ⟨hd, a, ha⟩ := Nat.find_spec hdup
  have hd' : 2 ≤ d := by
    by_contra h
    have hOne : Nat.find hdup = 1 := by change ¬ 2 ≤ Nat.find hdup at h; omega
    rw [hOne] at ha
    exact hloop _ (ha ▸ hf a)
  refine ⟨d, fun i => f (a + i.val), hd', ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · apply Nat.find_min hdup (show j.val - i.val < d by omega)
      refine ⟨by omega, a + i.val, ?_⟩
      rwa [show a + i.val + (j.val - i.val) = a + j.val by omega]
    · apply Nat.find_min hdup (show i.val - j.val < d by omega)
      refine ⟨by omega, a + j.val, ?_⟩
      rw [show a + j.val + (i.val - j.val) = a + i.val by omega]
      exact hij.symm
  · intro i
    change G.Adj (f (a + i.val)) (f (a + (finRotate d i).val))
    rw [finRotate_val hd' i]
    split_ifs with hi
    · rw [← Nat.add_assoc]
      exact hf (a + i.val)
    · have hLast : a + Nat.find hdup = (a + i.val) + 1 := by change a + d = _; omega
      rw [add_zero, ha, hLast]
      exact hf (a + i.val)

private theorem asymmetricCycle {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ)
    (hout : ∀ v, (univ.filter fun w => G.Adj v w).card = k)
    (hin : ∀ v, (univ.filter fun w => G.Adj w v).card = k)
    (h : ∃ a b, G.Adj a b ∧ ¬ G.Adj b a) :
    ∃ d : ℕ, ∃ c : Fin d → V,
      IsDirectedCycle G c ∧ ∀ p ∈ arcSet c, ¬ G.Adj p.2 p.1 := by
  let A : Digraph V := { Adj := fun u v => G.Adj u v ∧ ¬ G.Adj v u }
  let out : V → Finset V := fun v => univ.filter (A.Adj v)
  let inc : V → Finset V := fun v => univ.filter (fun w => A.Adj w v)
  have hbal (v : V) : (out v).card = (inc v).card := by
    let O := univ.filter (G.Adj v)
    let I := univ.filter (fun w => G.Adj w v)
    have ho : out v = O \ I := by ext w; simp [out, O, I, A]
    have hi : inc v = I \ O := by ext w; simp [inc, O, I, A]
    rw [ho, hi]
    have hO := card_sdiff_add_card_inter O I
    have hI := card_sdiff_add_card_inter I O
    rw [inter_comm I O] at hI
    have hOcard : O.card = k := hout v
    have hIcard : I.card = k := hin v
    omega
  have step (v : V) (hv : (out v).Nonempty) : ∃ w, A.Adj v w ∧ (out w).Nonempty := by
    obtain ⟨w, hw⟩ := hv
    have hav : A.Adj v w := (mem_filter.mp hw).2
    have hinc : (inc w).Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, hav⟩⟩
    exact ⟨w, hav, card_pos.mp (hbal w ▸ card_pos.mpr hinc)⟩
  obtain ⟨a, b, hab⟩ := h
  have ha : (out a).Nonempty := ⟨b, mem_filter.mpr ⟨mem_univ _, hab⟩⟩
  choose next hnext using step
  let advance : {v : V // (out v).Nonempty} → {v : V // (out v).Nonempty} :=
    fun v => ⟨next v.val v.property, (hnext v.val v.property).2⟩
  let f : ℕ → V := fun n => (advance^[n] ⟨a, ha⟩).val
  have hf (n : ℕ) : A.Adj (f n) (f (n + 1)) := by
    change A.Adj _ ((advance^[n + 1] ⟨a, ha⟩).val)
    rw [Function.iterate_succ_apply']
    exact (hnext _ _).1
  obtain ⟨d, c, hd, hcinj, hc⟩ := cycle_of_sequence A (fun _ hv => hv.2 hv.1) f hf
  refine ⟨d, c, ⟨hd, hcinj, fun i => (hc i).1⟩, ?_⟩
  rintro p ⟨i, rfl⟩
  exact (hc i).2

-- The reciprocal-edge embedding follows the merged proof for symmetric digraphs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd939d6c92f66c8e8c3927ae2934788b2f83b22b/proofs/opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R1.H1.lean
private theorem digonPacking {V : Type} [Fintype V] (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) {m : ℕ}
    (hm : m ≤ ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard) :
    ∃ c : Fin m → Fin 2 → V,
      (∀ j, IsDirectedCycle G (c j)) ∧
      (∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j))) ∧
      ∀ j p, p ∈ arcSet (c j) → G.Adj p.2 p.1 := by
  classical
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  let : Fintype R := Fintype.ofFinite R
  have hm' : m ≤ Fintype.card R := by simpa only [Set.fintypeCard_eq_ncard] using hm
  let edge : Fin m ↪ R := (Fin.castLEEmb hm').trans (Fintype.equivFin R).symm.toEmbedding
  have ends (j : Fin m) : ∃ a b, (edge j).val = s(a, b) ∧ G.Adj a b ∧ G.Adj b a :=
    (edge j).property
  choose a b he hab hba using ends
  have hne (j : Fin m) : a j ≠ b j := fun h => hloop (a j) (h ▸ hab j)
  let c (j : Fin m) : Fin 2 → V := ![a j, b j]
  have rot0 : finRotate 2 0 = 1 := finRotate_of_lt (by omega : 0 < 1)
  have rot1 : finRotate 2 1 = 0 := finRotate_last
  have edgeAt (j : Fin m) (t : Fin 2) : s(c j t, c j (finRotate 2 t)) = (edge j).val := by
    fin_cases t
    · simpa [c, rot0] using (he j).symm
    · rw [he j]
      simp [c, rot1, Sym2.eq_swap]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro j
    refine ⟨le_rfl, ?_, ?_⟩
    · intro x y h
      fin_cases x <;> fin_cases y <;> simp_all [c]
      exact hne j h.symm
    · intro t
      fin_cases t
      · simpa [c, rot0] using hab j
      · simpa [c, rot1] using hba j
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have heq := congrArg (fun p : V × V => s(p.1, p.2)) hy
    change s(c j y, c j (finRotate 2 y)) = s(c i x, c i (finRotate 2 x)) at heq
    rw [edgeAt, edgeAt] at heq
    exact hij (edge.injective (Subtype.ext heq)).symm
  · rintro j p ⟨t, rfl⟩
    fin_cases t
    · simpa [c, rot0] using hba j
    · simpa [c, rot1] using hab j

private theorem addAsymmetricCycle {V : Type} (G : Digraph V) {m d : ℕ}
    (c : Fin m → Fin 2 → V) (w : Fin d → V)
    (hc : ∀ j, IsDirectedCycle G (c j))
    (hdis : ∀ i j, i ≠ j → Disjoint (arcSet (c i)) (arcSet (c j)))
    (hrev : ∀ j p, p ∈ arcSet (c j) → G.Adj p.2 p.1)
    (hw : IsDirectedCycle G w) (hno : ∀ p ∈ arcSet w, ¬ G.Adj p.2 p.1) :
    ∃ (len : Fin (m + 1) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  let len : Fin (m + 1) → ℕ := Fin.cases d (fun _ => 2)
  let cyc : ∀ i, Fin (len i) → V := Fin.cases (motive := fun i => Fin (len i) → V) w c
  have hcross (j : Fin m) : Disjoint (arcSet w) (arcSet (c j)) :=
    Set.disjoint_left.mpr (fun p hp hq => hno p hp (hrev j p hq))
  refine ⟨len, cyc, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hw
    · exact hc i
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact (hij rfl).elim
    · exact hcross j
    · exact (hcross i).symm
    · exact hdis i j (fun h => hij (congrArg Fin.succ h))

private theorem reciprocalLowerBound {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (k r : ℕ)
    (hloop : ∀ v, ¬ G.Adj v v)
    (hout : ∀ v, (univ.filter fun w => G.Adj v w).card = k)
    (hrec : ∀ v, r ≤ (univ.filter fun w => G.Adj v w ∧ G.Adj w v).card) :
    k + 1 ≤ Fintype.card V ∧
    Fintype.card V * r ≤ 2 *
      ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn : k + 1 ≤ Fintype.card V := by
    have hne : v ∉ univ.filter (G.Adj v) := by simpa using hloop v
    simpa [card_insert_of_notMem hne, hout v] using
      card_le_card (subset_univ (insert v (univ.filter (G.Adj v))))
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ G.Adj v u
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => hloop _ h.1⟩ }
  have hdeg (v : V) : r ≤ H.degree v := by
    rw [← H.card_neighborFinset_eq_degree]
    convert hrec v using 2
    ext w
    simp [H]
  have hedge : H.edgeSet = {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      constructor
      · intro he
        exact ⟨u, v, rfl, (H.mem_edgeSet.mp he).1, (H.mem_edgeSet.mp he).2⟩
      · rintro ⟨a, b, hab, h₁, h₂⟩
        rw [hab]
        exact H.mem_edgeSet.mpr ⟨h₁, h₂⟩
  have hsum : Fintype.card V * r ≤ ∑ v : V, H.degree v := by
    simpa using (sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hdeg v)
  rw [H.sum_degrees_eq_twice_card_edges] at hsum
  exact ⟨hn, by rw [← hedge, ← H.coe_edgeFinset, Set.ncard_coe_finset]; exact hsum⟩

private theorem symmetricEnough {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hloop : ∀ v, ¬ G.Adj v v)
    (hout : ∀ v, (univ.filter fun w => G.Adj v w).card = k)
    (hsym : ∀ u v, G.Adj u v → G.Adj v u) :
    (k + 1).choose 2 ≤
      ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard := by
  obtain ⟨hn, he⟩ := reciprocalLowerBound G k k hloop hout (fun v => by
    simpa only [and_iff_left_of_imp (hsym v _)] using (hout v).ge)
  have hmul := (Nat.mul_le_mul_right k hn).trans he
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  omega

/-- The near-complete case includes all loopless `k`-regular digraphs on `k + 2` vertices. -/
private theorem oneShortOfEnough {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hloop : ∀ v, ¬ G.Adj v v)
    (hout : ∀ v, (univ.filter fun w => G.Adj v w).card = k)
    (hin : ∀ v, (univ.filter fun w => G.Adj w v).card = k)
    (hn : Fintype.card V ≤ k + 2) :
    (k + 1).choose 2 ≤
      ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard + 1 := by
  have hrec (v : V) : 2 * k + 1 - Fintype.card V ≤
      (univ.filter fun w => G.Adj v w ∧ G.Adj w v).card := by
    let O := univ.filter (G.Adj v)
    let I := univ.filter (fun w => G.Adj w v)
    have hOI : (O ∪ I).card + 1 ≤ Fintype.card V := by
      have hv : v ∉ O ∪ I := by simp [O, I, hloop]
      simpa [card_insert_of_notMem hv] using (card_le_card (subset_univ (insert v (O ∪ I))))
    have hsum := card_union_add_card_inter O I
    have ho : O.card = k := hout v
    have hi : I.card = k := hin v
    have heq : O ∩ I = univ.filter (fun w => G.Adj v w ∧ G.Adj w v) := by
      ext w; simp [O, I]
    rw [heq, ho, hi] at hsum
    omega
  obtain ⟨hn', he⟩ := reciprocalLowerBound G k (2 * k + 1 - Fintype.card V) hloop hout hrec
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  rcases (show Fintype.card V = k + 1 ∨ Fintype.card V = k + 2 by omega) with h | h
  · rw [h, show 2 * k + 1 - (k + 1) = k by omega] at he
    omega
  · rw [h, show 2 * k + 1 - (k + 2) = k - 1 by omega] at he
    have hm : (k + 1) * k ≤ (k + 2) * (k - 1) + 2 := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_sub_one]
        nlinarith
    omega

/-- The residual mixed case needs at least two cycles beyond the reciprocal pairs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) → k + 3 ≤ Fintype.card V →
    (∃ u v, G.Adj u v ∧ G.Adj v u) →
    ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard + 1 <
      (k + 1).choose 2 →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The residual oriented case has no reciprocal pair. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) → k + 3 ≤ Fintype.card V →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H2 := by
  classical
  intro mixed oriented V _ _ _ G _ k hk hloop hout hin
  let m := (k + 1).choose 2
  let R : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  by_cases hEnough : m ≤ R.ncard
  · obtain ⟨c, hc, hd, _⟩ := digonPacking G hloop hEnough
    exact ⟨fun _ => 2, c, hc, hd⟩
  by_cases hAlmost : m ≤ R.ncard + 1
  · have hAsym : ∃ u v, G.Adj u v ∧ ¬ G.Adj v u := by
      by_contra hn
      push Not at hn
      exact hEnough (symmetricEnough G k hloop hout hn)
    obtain ⟨d, w, hw, hno⟩ := asymmetricCycle G k hout hin hAsym
    obtain ⟨c, hc, hdis, hrev⟩ := digonPacking G hloop (le_refl R.ncard)
    have hm : m = R.ncard + 1 := by omega
    change ∃ (len : Fin m → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧ ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))
    rw [hm]
    exact addAsymmetricCycle G c w hc hdis hrev hw hno
  have hOrder : k + 3 ≤ Fintype.card V := by
    by_contra hn
    exact hAlmost (oneShortOfEnough G k hloop hout hin (by omega))
  by_cases hr : ∃ u v, G.Adj u v ∧ G.Adj v u
  · exact mixed V G k hk hloop hout hin hOrder hr (show R.ncard + 1 < m by omega)
  · exact oriented V G k hk hloop hout hin hOrder (fun u v h₁ h₂ => hr ⟨u, v, h₁, h₂⟩)

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2
