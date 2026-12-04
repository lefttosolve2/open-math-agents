import Mathlib.Computability.Partrec
import Mathlib.SetTheory.Ordinal.Notation

namespace OMA.S_mo_237188

/-- The de Jongh-Parikh subword ordinal `o(L)` of a language `L ⊆ List α`: the supremum of the
order types of all strict well-orders on `L` extending strict scattered subword embedding
`List.Sublist`. -/
noncomputable def subwordOrdinal {α : Type} (L : Set (List α)) : Ordinal.{0} :=
  sSup { o : Ordinal.{0} |
    ∃ (r : L → L → Prop) (hw : IsWellOrder L r),
      (∀ u v : L, List.Sublist u.1 v.1 → u ≠ v → r u v) ∧
      o = @Ordinal.type L r hw }

/-- Injective Godel numbering of Cantor-normal-form ordinal notations `ONote` via `Nat.pair`. -/
def encodeONote : ONote → ℕ
  | ONote.zero => 0
  | ONote.oadd e n a => Nat.pair (encodeONote e) (Nat.pair n.1 (encodeONote a)) + 1

/-- Finite code `(n, q, tr, s0, acc)` of a deterministic finite automaton over `{0, ..., n - 1}`
with state space `{0, ..., q - 1}`, transition table `tr`, start state `s0`, and accepting states
`acc`. -/
abbrev FinDFACode : Type := ℕ × ℕ × List ((ℕ × ℕ) × ℕ) × ℕ × List ℕ

/-- The rational language over `{0, ..., n - 1}` recognized by a finite DFA code `M`. -/
def dfaLanguage : FinDFACode → Set (List ℕ)
  | (n, q, tr, s0, acc) =>
    let step (s a : ℕ) : ℕ :=
      match tr.lookup (s, a) with
      | some t => if t < q then t else s
      | none => s
    { w : List ℕ | s0 < q ∧ (∀ a ∈ w, a < n) ∧ w.foldl step s0 ∈ acc }

/-- MathOverflow 237188 (Gro-Tsen): there is a computable algorithm mapping every finite DFA code
`M` to the `encodeONote` code of a Cantor-normal-form ordinal notation `o : ONote` whose ordinal
value `o.repr` equals the subword ordinal `subwordOrdinal (dfaLanguage M)`. -/
theorem main :
    ∃ f : FinDFACode → ℕ,
      Computable f ∧
      ∀ M : FinDFACode,
        ∃ o : ONote,
          o.NF ∧ encodeONote o = f M ∧ subwordOrdinal (dfaLanguage M) = o.repr := by
  sorry

end OMA.S_mo_237188
