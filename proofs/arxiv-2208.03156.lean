import OMAStatements.S_arxiv_2208_03156
import Mathlib

namespace OMA

open FirstOrder FirstOrder.Language OMA.S_arxiv_2208_03156 Cardinal

abbrev arLt : arithmetic.Relations 2 := S_arxiv_2208_03156.ArithmeticRelation.lt

theorem snoc_default_zero {M : Type} (a : M) :
    (Fin.snoc (α := fun _ => M) (default : Fin 0 → M) a : Fin (0 + 1) → M) 0 = a := rfl

-- trichotomy against the parameter (free variable 0)
def phi1 : arithmetic.Formula ℕ :=
  BoundedFormula.all
    ((arLt.boundedFormula₂ (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)) ⊔
      Term.bdEqual (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))) ⊔
      arLt.boundedFormula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))

-- nothing lies below the parameter (free variable 0)
def phi2 : arithmetic.Formula ℕ :=
  BoundedFormula.all
    (BoundedFormula.not (arLt.boundedFormula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))))

-- everything below free variable 1 is below or equal to free variable 0
def phi3 : arithmetic.Formula ℕ :=
  BoundedFormula.all
    (BoundedFormula.imp (arLt.boundedFormula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1)))
      (arLt.boundedFormula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊔
        Term.bdEqual (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))))

theorem realize_phi1 {M : Type} [arithmetic.Structure M] (v : ℕ → M) :
    phi1.Realize v ↔ ∀ y : M,
      (Structure.RelMap (L := arithmetic) S_arxiv_2208_03156.ArithmeticRelation.lt ![v 0, y] ∨
        y = v 0) ∨
      Structure.RelMap (L := arithmetic) S_arxiv_2208_03156.ArithmeticRelation.lt ![y, v 0] := by
  simp [phi1, Formula.Realize, snoc_default_zero]

theorem realize_phi2 {M : Type} [arithmetic.Structure M] (v : ℕ → M) :
    phi2.Realize v ↔ ∀ y : M,
      ¬ Structure.RelMap (L := arithmetic) S_arxiv_2208_03156.ArithmeticRelation.lt ![y, v 0] := by
  simp [phi2, Formula.Realize, snoc_default_zero]

theorem realize_phi3 {M : Type} [arithmetic.Structure M] (v : ℕ → M) :
    phi3.Realize v ↔ ∀ y : M,
      Structure.RelMap (L := arithmetic) S_arxiv_2208_03156.ArithmeticRelation.lt ![y, v 1] →
      (Structure.RelMap (L := arithmetic) S_arxiv_2208_03156.ArithmeticRelation.lt ![y, v 0] ∨
        y = v 0) := by
  simp [phi3, Formula.Realize, snoc_default_zero]

theorem relMap_lt_nat (a b : ℕ) :
    Structure.RelMap (L := arithmetic) S_arxiv_2208_03156.ArithmeticRelation.lt ![a, b] ↔ a < b :=
  Iff.rfl

def arFunCode : (n : ℕ) → S_arxiv_2208_03156.ArithmeticFunction n → ℕ
  | _, .zero => 0
  | _, .one => 1
  | _, .add => 2
  | _, .mul => 3

instance arFunCountable (n : ℕ) : Countable (S_arxiv_2208_03156.ArithmeticFunction n) := by
  refine Function.Injective.countable (f := arFunCode n) ?_
  intro a b h
  cases a <;> cases b <;> simp_all [arFunCode]

instance arRelCountable (n : ℕ) : Countable (S_arxiv_2208_03156.ArithmeticRelation n) := by
  refine Function.Injective.countable
    (f := fun _ : S_arxiv_2208_03156.ArithmeticRelation n => (0 : ℕ)) ?_
  intro a b _
  cases a
  cases b
  rfl

theorem card_arithmetic_le : arithmetic.card ≤ ℵ₀ := by
  have h1 : Countable (Σ l, arithmetic.Functions l) :=
    inferInstanceAs (Countable (Σ l, S_arxiv_2208_03156.ArithmeticFunction l))
  have h2 : Countable (Σ l, arithmetic.Relations l) :=
    inferInstanceAs (Countable (Σ l, S_arxiv_2208_03156.ArithmeticRelation l))
  have h3 : Countable arithmetic.Symbols := by
    unfold Language.Symbols
    infer_instance
  exact Cardinal.mk_le_aleph0

theorem below_std {N : Type} [arithmetic.Structure N] (e : ℕ ↪ₑ[arithmetic] N) (n : ℕ) :
    ∀ z : N,
      Structure.RelMap (L := arithmetic) S_arxiv_2208_03156.ArithmeticRelation.lt ![z, e n] →
      z ∈ Set.range e := by
  induction n with
  | zero =>
    intro z hz
    have h0 : phi2.Realize (fun i : ℕ => i) := by
      rw [realize_phi2]
      intro y
      rw [relMap_lt_nat]
      exact Nat.not_lt_zero y
    have h1 := (e.map_formula phi2 (fun i : ℕ => i)).2 h0
    rw [realize_phi2] at h1
    exact absurd hz (h1 z)
  | succ n ih =>
    intro z hz
    have h0 : phi3.Realize (fun i : ℕ => n + i) := by
      rw [realize_phi3]
      intro y
      rw [relMap_lt_nat, relMap_lt_nat]
      intro h
      omega
    have h1 := (e.map_formula phi3 (fun i : ℕ => n + i)).2 h0
    rw [realize_phi3] at h1
    rcases h1 z hz with h | h
    · exact ih z h
    · exact ⟨n, h.symm⟩

theorem above_std {N : Type} [arithmetic.Structure N] (e : ℕ ↪ₑ[arithmetic] N) (z : N)
    (hz : z ∉ Set.range e) (n : ℕ) :
    Structure.RelMap (L := arithmetic) S_arxiv_2208_03156.ArithmeticRelation.lt ![e n, z] := by
  have h0 : phi1.Realize (fun i : ℕ => n + i) := by
    rw [realize_phi1]
    intro y
    rw [relMap_lt_nat, relMap_lt_nat]
    omega
  have h1 := (e.map_formula phi1 (fun i : ℕ => n + i)).2 h0
  rw [realize_phi1] at h1
  rcases h1 z with (h | h) | h
  · exact h
  · exact absurd ⟨n, h.symm⟩ hz
  · exact absurd (below_std e n z h) hz

theorem exists_ext :
    ∃ N : CategoryTheory.Bundled arithmetic.Structure,
      Nonempty (ℕ ↪ₑ[arithmetic] N) ∧ Cardinal.mk N = Cardinal.continuum.{0} := by
  apply exists_elementaryEmbedding_card_eq_of_ge arithmetic ℕ Cardinal.continuum.{0}
  · rw [Cardinal.lift_id, Cardinal.lift_id]
    exact card_arithmetic_le.trans Cardinal.aleph0_le_continuum
  · rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
    exact Cardinal.aleph0_le_continuum

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_03156.main := by
  obtain ⟨N, ⟨e⟩, hN⟩ := OMA.exists_ext
  refine ⟨N, N.str, e, ?_, ?_⟩
  · intro hs
    have h1 : Cardinal.mk N ≤ Cardinal.mk ℕ := Cardinal.mk_le_of_surjective hs
    rw [hN, Cardinal.mk_nat] at h1
    exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
  · intro z hz n
    exact OMA.above_std e z hz n
