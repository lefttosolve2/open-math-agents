import Mathlib

/-!
# Increasing towers of subsets versus linear independence over GF(2)

Source: https://mathoverflow.net/questions/156971
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question fixes `k` and considers a set `X` of subsets of `{1, ..., k}` that can be ordered as
`x_1, ..., x_n` so that the chain `Y_j = x_1 ∪ ... ∪ x_j` is strictly increasing,
`∅ ⊊ Y_1 ⊊ Y_2 ⊊ ... ⊊ Y_n`. It then says: "It appears based on some examples that `X` can be
written in this way iff the set `X` is linearly independent over `GF(2)^k` (with the obvious
correspondence between subsets of `{1, ..., k}` and vectors over `GF(2)^k`)".

`main` formalises exactly that sentence, for every `k` and every finite family `X`:
`X` is orderable with a strictly increasing chain of prefix unions iff the indicator vectors of
the members of `X` are linearly independent over `ZMod 2`. Conventions: the ground set is
`Fin k`; `x : ℕ → Finset (Fin k)` lists the members at positions `0, ..., n-1`, and
`Y m = x 0 ∪ ... ∪ x (m-1)` (so `Y 0 = ∅`); the condition is `Y m ⊂ Y (m+1)` for all `m < n`.

The accompanying answer (third answer) gives the counterexample `k = 4`,
`X = {{1,2,3},{1,2,4},{1,3,4},{2,3,4}}`: independent, but the chain cannot be strictly increasing.
So `main` is false and is disproved.
-/

namespace OMA.S_mo_156971

/-- `X` can be listed as `x 0, ..., x (n-1)` such that the prefix unions strictly increase. -/
def Orderable {k : ℕ} (X : Finset (Finset (Fin k))) : Prop :=
  ∃ (n : ℕ) (x : ℕ → Finset (Fin k)),
    X = (Finset.range n).image x ∧
    ∀ m < n, (Finset.range m).sup x ⊂ (Finset.range (m + 1)).sup x

/-- The indicator vector of a subset of `Fin k` in `(ZMod 2)^k`. -/
def indicator {k : ℕ} (s : Finset (Fin k)) : Fin k → ZMod 2 :=
  fun i => if i ∈ s then 1 else 0

theorem main : ∀ (k : ℕ) (X : Finset (Finset (Fin k))),
    Orderable X ↔ LinearIndependent (ZMod 2) (fun s : X => indicator (s : Finset (Fin k))) := by
  sorry

end OMA.S_mo_156971
