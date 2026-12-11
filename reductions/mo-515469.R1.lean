import OMAStatements.S_mo_515469

-- Reduction mo-515469.R1 of For TREE(3), can an optimal bad sequence begin with either $a,bb$ or $a,bc$?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_515469_R1

open OMA.S_mo_515469

/-- The lengths of size-controlled bad sequences of three-coloured trees are bounded. -/
def H1 : Prop :=
  ∃ bound : ℕ, ∀ s : List LTree, Bad s → s.length ≤ bound

/-- Up to changing the trees, every attainable length at least two is attainable
with one of the two standard prefixes. -/
def H2 : Prop :=
  ∀ s : List LTree, Bad s → 2 ≤ s.length →
    PrefixLength 1 s.length ∨ PrefixLength 2 s.length

/-- Every attainable length after the same-label prefix is also attainable after the mixed one. -/
def H3 : Prop :=
  ∀ n : ℕ, PrefixLength 1 n → PrefixLength 2 n

/-- Every attainable length after the mixed-label prefix is also attainable after the same one. -/
def H4 : Prop :=
  ∀ n : ℕ, PrefixLength 2 n → PrefixLength 1 n

private theorem bad_length_two : Bad [firstTree, secondTree 1] := by
  constructor
  · simp [List.pairwise_cons]
    rintro ⟨f, hLabel, _⟩
    let root : firstTree.tree := (0 : Fin 1)
    have impossible := hLabel root
    have hOne : (secondTree 1).label (f root) = 1 := by
      simp [secondTree]
    rw [hOne] at impossible
    exact (by decide : (1 : Fin 3) ≠ 0) impossible
  · intro i
    fin_cases i <;> change Nat.card (Fin _) ≤ _ <;> simp

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_515469.main := by
  classical
  intro hBound hNormalize hMixed hSame
  obtain ⟨bound, hBound⟩ := hBound
  let attainable : ℕ → Prop := fun n => ∃ s : List LTree, Bad s ∧ s.length = n
  have hTwo : attainable 2 := ⟨[firstTree, secondTree 1], bad_length_two, rfl⟩
  have hTwoLe : 2 ≤ bound := hBound _ bad_length_two
  let n := Nat.findGreatest attainable bound
  have hAttainable : attainable n := Nat.findGreatest_spec hTwoLe hTwo
  have hLarge : 2 ≤ n := Nat.le_findGreatest hTwoLe hTwo
  obtain ⟨s, hs, hn⟩ := hAttainable
  have hEither := hNormalize s hs (hn ▸ hLarge)
  rw [hn] at hEither
  obtain ⟨hFirst, hSecond⟩ : PrefixLength 1 n ∧ PrefixLength 2 n :=
    hEither.elim (fun h => ⟨h, hMixed n h⟩) (fun h => ⟨hSame n h, h⟩)
  refine ⟨n, hFirst, hSecond, ?_⟩
  intro t ht
  exact Nat.le_findGreatest (hBound t ht) (show attainable t.length from ⟨t, ht, rfl⟩)

end OMA.R_mo_515469_R1
