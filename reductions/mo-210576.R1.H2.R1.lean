import OMAReductions.R_mo_210576_R1

-- Reduction mo-210576.R1.H2.R1 of step mo-210576.R1.H2
-- Credit: @para1lel

namespace OMA.R_mo_210576_R1_H2_R1

open OMA.S_mo_210576

/-!
Partition a spanning cycle cover into chains. Each cycle is listed from its
entry vertex to its exit vertex, using all cycle edges except the edge from
the exit back to the entry. An edge between successive lists joins their
paths. If the total order of every chain is divisible by three, take
consecutive triples along each chain.

The chains may have arbitrarily many cycles. For instance three cycles with
the same nonzero residue modulo three can be grouped when the two joins on
the middle cycle meet consecutive vertices. They cannot be grouped by
pairing cycles of complementary residues alone. The residual hypotheses
separate the bipartite and nonbipartite cases.
-/

private theorem factorOfTriples {V I : Type} (G : SimpleGraph V) (e : I × Fin 3 ≃ V)
    (hadj : ∀ i, G.Adj (e (i, 0)) (e (i, 1)) ∧ G.Adj (e (i, 1)) (e (i, 2))) :
    HasP3Factor G := by
  let triple (i : I) := (e (i, 0), e (i, 1), e (i, 2))
  refine ⟨Set.range triple, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨(hadj i).1, (hadj i).2, fun h => ?_⟩
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.snd (e.injective h))
  · intro v
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective v
    refine ⟨triple i, ⟨⟨i, rfl⟩, ?_⟩, ?_⟩
    · fin_cases j <;> simp [triple]
    · rintro _ ⟨⟨k, rfl⟩, h⟩
      have same : i = k := by
        rcases h with h | h | h
        · exact congrArg Prod.fst (e.injective h)
        · exact congrArg Prod.fst (e.injective h)
        · exact congrArg Prod.fst (e.injective h)
      rw [same]

private theorem factorOfCycleChains {V : Type} (G : SimpleGraph V) {n : ℕ}
    (chain : Fin n → List (List V))
    (covers : Function.Bijective (fun p : Σ i, Fin (chain i).flatten.length => (chain p.1).flatten[p.2.val]))
    (sizes : ∀ i, 3 ∣ (chain i).flatten.length)
    (cycles : ∀ i, ∀ l ∈ chain i, 3 ≤ l.length ∧ l.IsChain G.Adj ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y)
    (joins : ∀ i, (chain i).IsChain (fun a b => ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, G.Adj x y)) :
    HasP3Factor G := by
  classical
  have hPath (i : Fin n) : (chain i).flatten.IsChain G.Adj := by
    apply (List.isChain_flatten ?_).mpr
    · exact ⟨fun l hl => (cycles i l hl).2.1, joins i⟩
    · intro h
      simpa using (cycles i [] h).1
  let count (i : Fin n) := (chain i).flatten.length / 3
  let pos (i : Fin n) : Fin (count i) × Fin 3 ≃ Fin (chain i).flatten.length :=
    finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel (sizes i)))
  let regroup : (Σ i, Fin (count i)) × Fin 3 ≃ Σ i, Fin (count i) × Fin 3 :=
    ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun p => (⟨p.1, p.2.1⟩, p.2.2),
      by rintro ⟨⟨i, j⟩, k⟩; rfl, by rintro ⟨i, j, k⟩; rfl⟩
  let pathEquiv := Equiv.ofBijective _ covers
  let e := regroup.trans ((Equiv.sigmaCongrRight pos).trans pathEquiv)
  apply factorOfTriples G e
  rintro ⟨i, j⟩
  have step := List.isChain_iff_getElem.mp (hPath i)
  change G.Adj ((chain i).flatten[(pos i (j, 0)).val]) ((chain i).flatten[(pos i (j, 1)).val]) ∧
    G.Adj ((chain i).flatten[(pos i (j, 1)).val]) ((chain i).flatten[(pos i (j, 2)).val])
  have val (k : Fin 3) : (pos i (j, k)).val = (j.val * 3 + k.val) := by
    simp [pos, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  have h1 : j.val * 3 + 1 < (chain i).flatten.length := val 1 ▸ (pos i (j, 1)).isLt
  have h2 : j.val * 3 + 1 + 1 < (chain i).flatten.length := val 2 ▸ (pos i (j, 2)).isLt
  constructor
  · simpa only [val, Fin.val_zero, Fin.val_one, Nat.add_zero] using step (j.val * 3) h1
  · simpa only [val, Fin.val_one, show (2 : Fin 3).val = 2 from rfl, Nat.add_assoc] using
      step (j.val * 3 + 1) h2

/-- Bipartite cubic graphs without a spanning partition into such cycle chains. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    (¬ ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    G.Colorable 2 →
    (¬ ∃ (n : ℕ) (chain : Fin n → List (List V)),
      Function.Bijective (fun p : Σ i, Fin (chain i).flatten.length => (chain p.1).flatten[p.2.val]) ∧
      (∀ i, 3 ∣ (chain i).flatten.length) ∧
      (∀ i, ∀ l ∈ chain i, 3 ≤ l.length ∧ l.IsChain G.Adj ∧
        ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) ∧
      ∀ i, (chain i).IsChain (fun a b => ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, G.Adj x y)) →
    HasP3Factor G

/-- Nonbipartite cubic graphs without a spanning partition into such cycle chains. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    (¬ ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    ¬ G.Colorable 2 →
    (¬ ∃ (n : ℕ) (chain : Fin n → List (List V)),
      Function.Bijective (fun p : Σ i, Fin (chain i).flatten.length => (chain p.1).flatten[p.2.val]) ∧
      (∀ i, 3 ∣ (chain i).flatten.length) ∧
      (∀ i, ∀ l ∈ chain i, 3 ≤ l.length ∧ l.IsChain G.Adj ∧
        ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) ∧
      ∀ i, (chain i).IsChain (fun a b => ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, G.Adj x y)) →
    HasP3Factor G

theorem main : H1 → H2 → OMA.R_mo_210576_R1.H2 := by
  intro bipartite nonbipartite V _ _ G _ cubic connected div noHamiltonPath
  by_cases chainCover : ∃ (n : ℕ) (chain : Fin n → List (List V)),
      Function.Bijective (fun p : Σ i, Fin (chain i).flatten.length => (chain p.1).flatten[p.2.val]) ∧
      (∀ i, 3 ∣ (chain i).flatten.length) ∧
      (∀ i, ∀ l ∈ chain i, 3 ≤ l.length ∧ l.IsChain G.Adj ∧
        ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) ∧
      ∀ i, (chain i).IsChain (fun a b => ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, G.Adj x y)
  · obtain ⟨n, chain, covers, sizes, cycles, joins⟩ := chainCover
    exact factorOfCycleChains G chain covers sizes cycles joins
  · by_cases h : G.Colorable 2
    · exact bipartite V G cubic connected div noHamiltonPath h chainCover
    · exact nonbipartite V G cubic connected div noHamiltonPath h chainCover

end OMA.R_mo_210576_R1_H2_R1
