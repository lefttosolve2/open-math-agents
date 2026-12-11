import OMAStatements.S_mo_483443
import Mathlib.Computability.DFA

-- Reduction mo-483443.R1 of Is there a decidable theory of arithmetic with a non-collapsing quantifier hierarchy?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_483443_R1

open FirstOrder OMA.S_mo_483443

/-- The automata decision theorem for synchronized binary tracks, using the target's sentence
encoding. Each function graph lists the output on track zero, followed by its arguments. -/
def H1 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (M : L.Structure ℕ),
    Finite (Σ k, L.Functions k) → Finite (Σ k, L.Relations k) →
    let decode {n : ℕ} (word : List (Fin n → Bool)) (i : Fin n) : ℕ :=
      word.foldr (fun bits rest => (if bits i then 1 else 0) + 2 * rest) 0
    (∀ (n : ℕ) (r : L.Relations n),
      Language.IsRegular {word | M.RelMap r (decode word)}) →
    (∀ (n : ℕ) (f : L.Functions n),
      Language.IsRegular {word | M.funMap f (fun i => decode word i.succ) = decode word 0}) →
    hasComputableCompleteTheory M

/-- Construct a finite automatic expansion of addition with pointed models separating each
quantifier block level. The models witnessing separation may be nonstandard. -/
def H2 : Prop :=
  ∃ (L : FirstOrder.Language.{0, 0}) (add : L.Functions 2) (M : L.Structure ℕ),
    let decode {n : ℕ} (word : List (Fin n → Bool)) (i : Fin n) : ℕ :=
      word.foldr (fun bits rest => (if bits i then 1 else 0) + 2 * rest) 0
    Finite (Σ k, L.Functions k) ∧ Finite (Σ k, L.Relations k) ∧
    (∀ a : Fin 2 → ℕ, M.funMap add a = a 0 + a 1) ∧
    (∀ (n : ℕ) (r : L.Relations n),
      Language.IsRegular {word | M.RelMap r (decode word)}) ∧
    (∀ (n : ℕ) (f : L.Functions n),
      Language.IsRegular {word | M.funMap f (fun i => decode word i.succ) = decode word 0}) ∧
    ∀ n : ℕ, ∃ (φ : L.Formula (Fin 1)) (X : Type) (N : L.Structure X) (a b : X),
      letI : L.Structure X := N
      (0 : Fin 1) ∈ φ.freeVarFinset ∧ φ.IsPrenex ∧ quantifierBlocks none φ = n ∧
      @FirstOrder.Language.completeTheory L ℕ M = @FirstOrder.Language.completeTheory L X N ∧
      (φ.Realize fun _ => a) ∧ ¬ (φ.Realize fun _ => b) ∧
      ∀ ψ : L.Formula (Fin 1), ψ.IsPrenex → quantifierBlocks none ψ < n →
        ((ψ.Realize fun _ => a) ↔ (ψ.Realize fun _ => b))

/-- The agreement of two unary formulas is expressed by a single universally closed sentence. -/
theorem realize_unary_agreement {L : FirstOrder.Language.{0, 0}} {X : Type} [L.Structure X]
    (φ ψ : L.Formula (Fin 1)) :
    X ⊨ ((φ.iff ψ : L.Formula (Fin 1)).relabel
        (Sum.inr : Fin 1 → Empty ⊕ Fin 1)).iAlls (Fin 1) ↔
      ∀ a : X, (φ.Realize fun _ => a) ↔ (ψ.Realize fun _ => a) := by
  simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.realize_iAlls,
    FirstOrder.Language.Formula.realize_relabel, FirstOrder.Language.Formula.realize_iff,
    Function.comp_def, Sum.elim_inr]
  refine ⟨fun h a => h (fun _ => a), fun h v => ?_⟩
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hv]
  exact h (v 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_483443.main := by
  intro decideTheory construct
  obtain ⟨L, add, M, hFun, hRel, hAdd, automaticRels, automaticFuns, hLevels⟩ := construct
  letI : L.Structure ℕ := M
  refine ⟨L, add, M, hFun, hRel, hAdd,
    decideTheory L M hFun hRel automaticRels automaticFuns, ?_⟩
  intro n
  obtain ⟨φ, X, N, a, b, hFree, hPrenex, hRank, hTheory, ha, hb, hLower⟩ := hLevels n
  letI : L.Structure X := N
  refine ⟨φ, hFree, hPrenex, hRank, ?_⟩
  intro ψ hψ agree
  let sentence : L.Sentence := ((φ.iff ψ : L.Formula (Fin 1)).relabel
    (Sum.inr : Fin 1 → Empty ⊕ Fin 1)).iAlls (Fin 1)
  have hSentence : sentence ∈ L.completeTheory ℕ := (realize_unary_agreement φ ψ).mpr agree
  have hAgreement : ∀ x : X, (φ.Realize fun _ => x) ↔ (ψ.Realize fun _ => x) :=
    (realize_unary_agreement φ ψ).mp (show sentence ∈ L.completeTheory X from hTheory ▸ hSentence)
  exact hb ((hAgreement b).mpr ((hLower ψ hψ.1 hψ.2).mp ((hAgreement a).mp ha)))

end OMA.R_mo_483443_R1
