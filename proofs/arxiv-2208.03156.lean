import OMAStatements.S_arxiv_2208_03156
import Mathlib

/-! The ultrapower of `ℕ` by a nonprincipal ultrafilter is a proper elementary extension
(Łoś), and every new element lies above every standard one. -/

namespace OMA.P_arxiv_2208_03156

open FirstOrder FirstOrder.Language OMA.S_arxiv_2208_03156 Filter

noncomputable abbrev U : Ultrafilter ℕ := hyperfilter ℕ

abbrev N := (U : Filter ℕ).Product (fun _ : ℕ => ℕ)

noncomputable def emb : ℕ ↪ₑ[arithmetic] N where
  toFun n := ((fun _ : ℕ => n : ℕ → ℕ) : N)
  map_formula' := by
    intro k φ x
    have h := Ultraproduct.realize_formula_cast (u := U) (M := fun _ : ℕ => ℕ) φ
      (fun i _ => x i)
    exact h.trans eventually_const

theorem fin_lemma (f : ℕ → ℕ) : ∀ n : ℕ, (∀ᶠ i in (U : Filter ℕ), f i ≤ n) →
    ∃ m, ∀ᶠ i in (U : Filter ℕ), f i = m
  | 0 => fun h => ⟨0, h.mono fun i hi => by omega⟩
  | n + 1 => fun h => by
    have h' : ∀ᶠ i in (U : Filter ℕ), f i = n + 1 ∨ f i ≤ n := h.mono fun i hi => by omega
    rcases Ultrafilter.eventually_or.1 h' with h1 | h1
    · exact ⟨n + 1, h1⟩
    · exact fin_lemma f n h1

end OMA.P_arxiv_2208_03156

open FirstOrder FirstOrder.Language OMA.S_arxiv_2208_03156 OMA.P_arxiv_2208_03156 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_03156.main := by
  refine ⟨N, inferInstance, emb, ?_, ?_⟩
  · intro hs
    obtain ⟨m, hm⟩ := hs ((id : ℕ → ℕ) : N)
    have h : ∀ᶠ i in (U : Filter ℕ), m = i := Quotient.exact hm
    have hfin : ({m} : Set ℕ).Finite := Set.finite_singleton m
    apply notMem_hyperfilter_of_finite hfin
    exact h.mono fun i hi => hi.symm
  · intro z hz n
    induction z using Quotient.inductionOn' with
    | h f =>
    have key : ∀ᶠ i in (U : Filter ℕ), n < f i := by
      by_contra hc
      have hle : ∀ᶠ i in (U : Filter ℕ), f i ≤ n := by
        rw [← Ultrafilter.eventually_not] at hc
        exact hc.mono fun i hi => Nat.le_of_not_lt hi
      obtain ⟨m, hm⟩ := fin_lemma f n hle
      exact hz ⟨m, Quotient.sound (hm.mono fun i hi => hi.symm)⟩
    have hrel : ∀ (M : Type) [arithmetic.Structure M] (v : Fin 2 → M),
        (Relations.formula₂ (L := arithmetic) (α := Fin 2) ArithmeticRelation.lt (Term.var 0)
          (Term.var 1)).Realize v ↔
          Structure.RelMap (L := arithmetic) ArithmeticRelation.lt ![v 0, v 1] :=
      fun M _ v => Formula.realize_rel₂
    have h := (Ultraproduct.realize_formula_cast (u := U) (M := fun _ : ℕ => ℕ)
      (Relations.formula₂ (L := arithmetic) (α := Fin 2) ArithmeticRelation.lt (Term.var 0)
        (Term.var 1)) ![fun _ => n, f]).2
      (key.mono fun a ha => (hrel ℕ _).2 ha)
    rw [hrel] at h
    have e : (![emb n, Quotient.mk'' f] : Fin 2 → N) =
        ![((![fun _ => n, f] 0 : ℕ → ℕ) : N), ((![fun _ => n, f] 1 : ℕ → ℕ) : N)] := by
      ext i; fin_cases i <;> rfl
    rw [e]
    exact h
