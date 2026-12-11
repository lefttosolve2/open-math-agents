import OMAReductions.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1

-- Credit: @para1lel

/-!
Two chords whose endpoints are consecutive along the Hamiltonian cycle can
replace those two cycle edges. In the remaining graphs, adding one to both
indices of any chord therefore gives a nonedge. A universal vertex would
violate this condition. In fact every vertex has at least two nonneighbors:
its predecessor has two chords by 4-connectivity. The residual cases
distinguish whether any chord spans two edges of the given cycle.
-/

namespace OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1_H2_R1

open SimpleGraph
open Fin.CommRing

private theorem cycle_adj_ordered {n : ℕ} {a b : Fin n}
    (ordered : a.val < b.val) :
    (cycleGraph n).Adj a b ↔ a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val + 1 = n) := by
  rw [cycleGraph_adj']
  have an := a.isLt
  have bn := b.isLt
  simp only [Fin.sub_def]
  rw [Nat.mod_eq_of_lt (show n - b.val + a.val < n by omega)]
  rw [Nat.mod_eq_sub_mod (show n ≤ n - a.val + b.val by omega)]
  rw [Nat.mod_eq_of_lt (show n - a.val + b.val - n < n by omega)]
  omega

private def reverseSegment {n : ℕ} (k : ℕ) (hk : k < n) (i : Fin n) : Fin n :=
  if i.val ≤ k then ⟨k - i.val, by omega⟩ else i

private def reverseEquiv {n : ℕ} (k : ℕ) (hk : k < n) : Equiv.Perm (Fin n) := by
  have inverse (i : Fin n) : reverseSegment k hk (reverseSegment k hk i) = i := by
    apply Fin.ext
    by_cases hi : i.val ≤ k
    · have hki : k - i.val ≤ k := by omega
      simp [reverseSegment, hi, hki]
      omega
    · simp [reverseSegment, hi]
  exact ⟨reverseSegment k hk, reverseSegment k hk, inverse, inverse⟩

private def HasCrossingChords {V : Type} {n : ℕ} (G H : SimpleGraph V) : Prop :=
  ∃ (e : cycleGraph n ≃g H) (k : ℕ),
    1 ≤ k ∧ ∃ hk : k + 2 < n,
      G.Adj (e ⟨0, by omega⟩) (e ⟨k + 1, by omega⟩) ∧
      G.Adj (e ⟨n - 1, by omega⟩) (e ⟨k, by omega⟩)

private theorem switchedCycle {V : Type} {n : ℕ} {G H : SimpleGraph V} (sub : H ≤ G)
    (crossing : HasCrossingChords (n := n) G H) :
    ∃ K : SimpleGraph V, K ≤ G ∧ Nonempty (K ≃g cycleGraph n) ∧ K ≠ H := by
  obtain ⟨e, k, positive, hk, chord, wrapChord⟩ := crossing
  have klt : k < n := by omega
  let r := reverseEquiv k klt
  have kn : k + 2 < n := hk
  have reversal (i : Fin n) : (r i).val = if i.val ≤ k then k - i.val else i.val := by
    show (reverseSegment k klt i).val = _
    split_ifs with hi <;> simp [reverseSegment, hi]
  let f := r.trans e.toEquiv
  let K := (cycleGraph n).map f
  have image (i : Fin n) : f i = e (r i) := rfl
  have original {a b : Fin n} (adj : (cycleGraph n).Adj a b) : G.Adj (e a) (e b) :=
    sub (e.map_adj_iff.mpr adj)
  have consecutive {a b : Fin n} (adj : a.val + 1 = b.val) :
      (cycleGraph n).Adj a b :=
    (cycle_adj_ordered (show a.val < b.val by omega)).mpr (Or.inl adj)
  have orderedEdges {a b : Fin n} (ord : a.val < b.val) (edge : (cycleGraph n).Adj a b) :
      G.Adj (f a) (f b) := by
    rw [image, image]
    rcases (cycle_adj_ordered ord).mp edge with consecutiveAB | ⟨zero, last⟩
    · by_cases inside : b.val ≤ k
      · have alsoInside : a.val ≤ k := by omega
        apply Adj.symm
        apply original (consecutive ?_)
        rw [reversal, reversal, if_pos inside, if_pos alsoInside]
        omega
      · by_cases outside : k < a.val
        · apply original (consecutive ?_)
          rw [reversal, reversal, if_neg (by omega : ¬ a.val ≤ k), if_neg inside]
          exact consecutiveAB
        · have first : r a = ⟨0, by omega⟩ := by
            apply Fin.ext
            rw [reversal, if_pos (by omega : a.val ≤ k)]
            change k - a.val = 0
            omega
          have second : r b = ⟨k + 1, by omega⟩ := by
            apply Fin.ext
            rw [reversal, if_neg inside]
            change b.val = k + 1
            omega
          simpa only [first, second] using chord
    · have first : r a = ⟨k, by omega⟩ := by
        apply Fin.ext
        rw [reversal, if_pos (by omega : a.val ≤ k)]
        change k - a.val = k
        omega
      have second : r b = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        rw [reversal, if_neg (by omega : ¬ b.val ≤ k)]
        change b.val = n - 1
        omega
      simpa only [first, second] using wrapChord.symm
  refine ⟨K, ?_, ⟨(SimpleGraph.Iso.map f (cycleGraph n)).symm⟩, ?_⟩
  · intro x y adj
    obtain ⟨a, b, edge, rfl, rfl⟩ := (SimpleGraph.map_adj f.toEmbedding _ _ _).mp adj
    have ne := edge.ne
    have valsNe : a.val ≠ b.val := fun h => ne (Fin.ext h)
    rcases lt_or_gt_of_ne valsNe with ord | ord
    · exact orderedEdges ord edge
    · exact (orderedEdges ord edge.symm).symm
  · intro same
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, by omega⟩
    have av : a.val = k := rfl
    have bv : b.val = k + 1 := rfl
    have first : r a = ⟨0, by omega⟩ := by
      apply Fin.ext
      rw [reversal, av, if_pos le_rfl, Nat.sub_self]
    have second : r b = b := by
      apply Fin.ext
      rw [reversal, bv, if_neg (by omega : ¬ k + 1 ≤ k)]
    have chordInK : K.Adj (f a) (f b) :=
      (SimpleGraph.map_adj_apply (f := f.toEmbedding)).mpr (consecutive (by omega))
    have chordInH : H.Adj (e ⟨0, by omega⟩) (e b) := by
      simpa only [same, image, first, second] using chordInK
    have chordInCycle := e.map_adj_iff.mp chordInH
    have ordered : (⟨0, by omega⟩ : Fin n).val < b.val := by change 0 < b.val; omega
    have impossible := (cycle_adj_ordered ordered).mp chordInCycle
    change 0 + 1 = b.val ∨ (0 = 0 ∧ b.val + 1 = n) at impossible
    omega

private theorem cycleAdj {m : ℕ} {a b : Fin (m + 5)} :
    (cycleGraph (m + 5)).Adj a b ↔ a - b = 1 ∨ b - a = 1 :=
  cycleGraph_adj (n := m + 3)

private def rotate {m : ℕ} (a : Fin (m + 5)) :
    cycleGraph (m + 5) ≃g cycleGraph (m + 5) where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro x y
    change (cycleGraph (m + 5)).Adj (x + a) (y + a) ↔ (cycleGraph (m + 5)).Adj x y
    simp only [cycleAdj, add_sub_add_right_eq_sub]

private theorem crossingOfParallel {V : Type} {m : ℕ} {G H : SimpleGraph V}
    (e : cycleGraph (m + 5) ≃g H) {a b : Fin (m + 5)}
    (chord : G.Adj (e a) (e b)) (noncycle : ¬ (cycleGraph (m + 5)).Adj a b)
    (shifted : G.Adj (e (a + 1)) (e (b + 1))) :
    HasCrossingChords (n := m + 5) G H := by
  let n := m + 5
  let j : Fin n := b - (a + 1)
  let last : Fin n := ⟨n - 1, by dsimp [n]; omega⟩
  let penultimate : Fin n := ⟨n - 2, by dsimp [n]; omega⟩
  have succ (i : Fin n) (hi : i.val + 1 < n) : (i + 1).val = i.val + 1 := by
    rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hi]
  have lastSucc : last + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one, Fin.val_zero]
    change (n - 1 + 1) % n = 0
    rw [show n - 1 + 1 = n by simp [n], Nat.mod_self]
  have penultimateSucc : penultimate + 1 = last := by
    apply Fin.ext
    rw [succ penultimate (by change n - 2 + 1 < n; dsimp [n]; omega)]
    change n - 2 + 1 = n - 1
    dsimp [n]
    omega
  have recover : j + (a + 1) = b := sub_add_cancel _ _
  have lastRecover : last + (a + 1) = a := by
    rw [add_left_comm, lastSucc, add_zero]
  have zeroForbidden : j.val ≠ 0 := by
    intro hz
    have he : j = 0 := Fin.ext hz
    have hb : b = a + 1 := by simpa [he] using recover.symm
    exact noncycle (cycleAdj.mpr (Or.inr (by rw [hb]; ring)))
  have lastForbidden : j.val ≠ n - 1 := by
    intro hl
    have he : j = last := Fin.ext hl
    rw [he, lastRecover] at recover
    exact chord.ne (congrArg e recover)
  have penultimateForbidden : j.val ≠ n - 2 := by
    intro hp
    have he : j = penultimate := Fin.ext hp
    have hb : b + 1 = a := calc
      b + 1 = j + (a + 1) + 1 := by rw [recover]
      _ = (j + 1) + (a + 1) := by ac_rfl
      _ = a := by rw [he, penultimateSucc, lastRecover]
    exact noncycle (cycleAdj.mpr (Or.inl (by rw [← hb]; ring)))
  have jlt := j.isLt
  have hk : j.val + 2 < n := by omega
  let iso := (rotate (a + 1)).trans e
  have isoApply (i : Fin n) : iso i = e (i + (a + 1)) := rfl
  have zero : (⟨0, by dsimp [n]; omega⟩ : Fin n) = 0 := rfl
  have right : (⟨j.val + 1, by omega⟩ : Fin n) = j + 1 :=
    Fin.ext (succ j (by omega)).symm
  refine ⟨iso, j.val, by omega, hk, ?_, ?_⟩
  · rw [isoApply, isoApply, zero, zero_add, right]
    convert shifted using 2
    rw [add_right_comm, recover]
  · rw [isoApply, isoApply]
    change G.Adj (e (last + (a + 1))) (e (j + (a + 1)))
    rwa [lastRecover, recover]

private theorem chordOutside {V : Type} [Fintype V] {m : ℕ} {G H : SimpleGraph V}
    (connected : ∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected)
    (e : cycleGraph (m + 5) ≃g H) (a : Fin (m + 5)) (T : Finset V)
    (small : T.card ≤ 1) (aOutside : e a ∉ T) :
    ∃ b : Fin (m + 5), G.Adj (e a) (e b) ∧ ¬ (cycleGraph (m + 5)).Adj a b ∧
      e b ∉ T := by
  classical
  let S := insert (e (a - 1)) (insert (e (a + 1)) T)
  have cardS : S.card < 4 := by
    have h := Finset.card_insert_le (e (a - 1)) (insert (e (a + 1)) T)
    have h' := Finset.card_insert_le (e (a + 1)) T
    change S.card ≤ (insert (e (a + 1)) T).card + 1 at h
    omega
  have oneNeZero : (1 : Fin (m + 5)) ≠ 0 := by
    intro eq
    have h := congrArg Fin.val eq
    simp only [Fin.val_one, Fin.val_zero] at h
    omega
  have minusNe : e a ≠ e (a - 1) := by
    intro eq
    exact oneNeZero (by linear_combination e.injective eq)
  have plusNe : e a ≠ e (a + 1) := by
    intro eq
    exact oneNeZero (by linear_combination -(e.injective eq))
  have ha : e a ∈ ((S : Set V)ᶜ) := by simpa [S, minusNe, plusNe] using aOutside
  have cardV : Fintype.card V = m + 5 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e.toEquiv).symm
  have positive : 0 < (insert (e a) S)ᶜ.card := by
    rw [Finset.card_compl, cardV]
    have bound := Finset.card_insert_le (e a) S
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp positive
  have hy' : y ≠ e a ∧ y ∈ ((S : Set V)ᶜ) := by
    simpa only [Finset.mem_compl, Finset.mem_insert, not_or, Set.mem_compl_iff, Finset.mem_coe]
      using hy
  let x₀ : ↑((S : Set V)ᶜ) := ⟨e a, ha⟩
  let y₀ : ↑((S : Set V)ᶜ) := ⟨y, hy'.2⟩
  have distinct : x₀ ≠ y₀ := fun eq => hy'.1 (congrArg Subtype.val eq).symm
  obtain ⟨z, hz⟩ := ((connected S cardS).preconnected x₀ y₀).nonempty_neighborSet_left distinct
  let b := e.symm z.val
  have eb : e b = z.val := e.apply_symm_apply _
  have zoutside : z.val ≠ e (a - 1) ∧ z.val ≠ e (a + 1) ∧ z.val ∉ T := by
    simpa only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert, not_or] using z.property
  refine ⟨b, ?_, ?_, eb ▸ zoutside.2.2⟩
  · rw [eb]
    exact induce_adj.mp ((mem_neighborSet _ _ _).mp hz)
  · intro cycleEdge
    rcases cycleAdj.mp cycleEdge with previous | next
    · have eq : b = a - 1 := by linear_combination -previous
      exact zoutside.1 (by rw [← eb, eq])
    · have eq : b = a + 1 := by linear_combination next
      exact zoutside.2.1 (by rw [← eb, eq])

private theorem twoNonneighborsOfNoParallel {V : Type} [Fintype V] {m : ℕ}
    {G H : SimpleGraph V}
    (connected : ∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected)
    (e : cycleGraph (m + 5) ≃g H)
    (noParallel : ∀ a b, G.Adj (e a) (e b) → ¬ (cycleGraph (m + 5)).Adj a b →
      ¬ G.Adj (e (a + 1)) (e (b + 1))) :
    ∀ x : V, ∃ y z : V, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ ¬ G.Adj x y ∧ ¬ G.Adj x z := by
  classical
  intro x
  let a := e.symm x - 1
  have ea : e (a + 1) = x := by
    change e (e.symm x - 1 + 1) = x
    rw [sub_add_cancel, e.apply_symm_apply]
  obtain ⟨b, hb, hbc, _⟩ := chordOutside connected e a ∅ (by simp) (by simp)
  obtain ⟨c, hc, hcc, hcb⟩ :=
    chordOutside connected e a {e b} (by simp) (by simpa using hb.ne)
  have shiftNe {p q : Fin (m + 5)} (ne : e p ≠ e q) :
      e (p + 1) ≠ e (q + 1) := fun eq =>
    ne (congrArg e (add_right_cancel (e.injective eq)))
  rw [← ea]
  exact ⟨e (b + 1), e (c + 1), shiftNe hb.ne.symm, shiftNe hc.ne.symm,
    shiftNe (Ne.symm (by simpa only [Finset.mem_singleton] using hcb)), noParallel a b hb hbc,
    noParallel a c hc hcc⟩

/-- The remaining cyclic chord diagram contains a chord spanning two cycle edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected) →
    ∀ (m : ℕ) (H : SimpleGraph V), H ≤ G →
      ∀ e : cycleGraph (m + 5) ≃g H,
        (∀ a b, G.Adj (e a) (e b) → ¬ (cycleGraph (m + 5)).Adj a b →
          ¬ G.Adj (e (a + 1)) (e (b + 1))) →
        (∀ x : V, ∃ y z : V, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ ¬ G.Adj x y ∧ ¬ G.Adj x z) →
        (∃ a, G.Adj (e a) (e (a + 2))) →
        ∃ K : SimpleGraph V, K ≤ G ∧ Nonempty (K ≃g cycleGraph (m + 5)) ∧ K ≠ H

/-- The remaining cyclic chord diagram has no chord spanning two cycle edges. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected) →
    ∀ (m : ℕ) (H : SimpleGraph V), H ≤ G →
      ∀ e : cycleGraph (m + 5) ≃g H,
        (∀ a b, G.Adj (e a) (e b) → ¬ (cycleGraph (m + 5)).Adj a b →
          ¬ G.Adj (e (a + 1)) (e (b + 1))) →
        (∀ x : V, ∃ y z : V, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ ¬ G.Adj x y ∧ ¬ G.Adj x z) →
        (∀ a, ¬ G.Adj (e a) (e (a + 2))) →
        ∃ K : SimpleGraph V, K ≤ G ∧ Nonempty (K ≃g cycleGraph (m + 5)) ∧ K ≠ H

theorem main : H1 → H2 → OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1.H2 := by
  classical
  intro h1 h2 V _ G size connected _ H sub ⟨hamiltonian⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = m + 5 := ⟨Fintype.card V - 5, by omega⟩
  let changeSize : cycleGraph (Fintype.card V) ≃g cycleGraph (m + 5) := by
    rw [hm]
  let e := changeSize.symm.trans hamiltonian.symm
  have residual : ∃ K : SimpleGraph V, K ≤ G ∧ Nonempty (K ≃g cycleGraph (m + 5)) ∧ K ≠ H := by
    by_cases crossing : HasCrossingChords (n := m + 5) G H
    · exact switchedCycle sub crossing
    have noParallel (a b : Fin (m + 5)) (chord : G.Adj (e a) (e b))
        (noncycle : ¬ (cycleGraph (m + 5)).Adj a b) :
        ¬ G.Adj (e (a + 1)) (e (b + 1)) := by
      intro shifted
      exact crossing (crossingOfParallel e chord noncycle shifted)
    have twoNonneighbors := twoNonneighborsOfNoParallel connected e noParallel
    by_cases hasShort : ∃ a : Fin (m + 5), G.Adj (e a) (e (a + 2))
    · exact h1 V G connected m H sub e noParallel twoNonneighbors hasShort
    · exact h2 V G connected m H sub e noParallel twoNonneighbors (not_exists.mp hasShort)
  obtain ⟨K, le, ⟨iso⟩, ne⟩ := residual
  exact ⟨K, le, ⟨iso.trans changeSize.symm⟩, ne⟩

end OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1_H2_R1
