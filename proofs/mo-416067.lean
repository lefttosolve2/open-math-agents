import OMAStatements.S_mo_416067
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Proof of `(*)_SOL` (disproof of `OMA.S_mo_416067.main`)

Source: https://mathoverflow.net/questions/416067

We prove that there is no second-order sentence `θ` in the tagged disjoint-union signature
`{E, X, Y}` such that for all nonempty graphs `A, B`, `A ≡_SOL B ↔ A ⊕ B ⊨_SOL θ`.

## Proof outline
Suppose for contradiction that such a sentence `θ` exists.
1. Define a single second-order sentence `σ(θ)` in the graph signature `{E}` stating:
   there exist a vertex `a₀` with nonempty predecessor set `I(a₀) = {z | E z a₀}`, unary
   predicates `X, Y` partitioning the domain, a binary relation `E'` with no edges between
   `X` and `Y`, and graphs of graph isomorphisms `F : (X, E'|_X) ≃ (I(a₀), E)` and
   `G : (Y, E'|_Y) ≃ (V, E)`, such that `θ[E := E', X := X, Y := Y]` holds.
2. Since `Sentence graphSig` is a small type (in fact countable), by Hartogs' theorem there
   exist two nonzero ordinals `0 < α < β < ((#(Set (Sentence graphSig)))⁺).ord` whose
   order-graphs `(α, <)` and `(β, <)` are `SOL`-equivalent.
3. Let `β₀` be the least ordinal admitting a nonzero `α₀ < β₀` with `(α₀, <) ≡_SOL (β₀, <)`.
   Every finite linear order is distinguished from smaller ones by a first-order cardinality
   sentence, so `β₀` is infinite. Hence `|α₀ ⊕ β₀| = |β₀|`.
4. Using a bijection `α₀ ⊕ β₀ ≃ β₀`, the hypothesis `(α₀, <) ⊕ (β₀, <) ⊨ θ` yields
   `(β₀, <) ⊨ σ(θ)`. By `SOL`-equivalence, `(α₀, <) ⊨ σ(θ)`.
5. Unpacking `(α₀, <) ⊨ σ(θ)` yields an element `c` of `α₀` with nonempty initial segment
   `γ = type(I(c))` (`0 < γ < α₀`) such that `(γ, <) ⊕ (α₀, <) ⊨ θ`, hence
   `(γ, <) ≡_SOL (α₀, <)`, contradicting the minimality of `β₀`.
-/

namespace Mo416067Proof

open OMA.S_mo_416067
open scoped Cardinal

/-! ### Basic assignment update lemmas -/

private lemma updateFO_self {M : Type} (ρ : Assignment M) (i : ℕ) (a : M) :
    (updateFO ρ i a).fo i = a := by
  simp [updateFO]

private lemma updateFO_ne {M : Type} (ρ : Assignment M) {i j : ℕ} (h : j ≠ i) (a : M) :
    (updateFO ρ i a).fo j = ρ.fo j := by
  simp [updateFO, h]

private lemma updateRel_self {M : Type} (ρ : Assignment M) (k i : ℕ)
    (R : (Fin k → M) → Prop) (v : Fin k → M) :
    (updateRel ρ k i R).rel k i v = R v := by
  simp [updateRel]

private lemma updateRel_ne {M : Type} (ρ : Assignment M) {k k' i j : ℕ}
    (h : ¬ (k' = k ∧ j = i)) (R : (Fin k → M) → Prop) (v : Fin k' → M) :
    (updateRel ρ k i R).rel k' j v = ρ.rel k' j v := by
  unfold updateRel
  dsimp only
  split_ifs with hk hj
  · exact (h ⟨hk, hj⟩).elim
  · rfl
  · rfl

private lemma updateFun_ne {M : Type} (ρ : Assignment M) {k k' i j : ℕ}
    (h : ¬ (k' = k ∧ j = i)) (f : (Fin k → M) → M) (v : Fin k' → M) :
    (updateFun ρ k i f).fn k' j v = ρ.fn k' j v := by
  unfold updateFun
  dsimp only
  split_ifs with hk hj
  · exact (h ⟨hk, hj⟩).elim
  · rfl
  · rfl

private def defaultAssign {M : Type} (m₀ : M) : Assignment M where
  fo _ := m₀
  rel _ _ _ := False
  fn _ _ _ := m₀

/-! ### Coincidence lemmas (free variable irrelevance) -/

private lemma term_eval_congr {M : Type} {ρ₁ ρ₂ : Assignment M} :
    ∀ t : Term,
      (∀ i, t.hasFreeFO i → ρ₁.fo i = ρ₂.fo i) →
      (∀ k i, t.hasFreeFun k i → ρ₁.fn k i = ρ₂.fn k i) →
      t.eval ρ₁ = t.eval ρ₂
  | .var j, hfo, _ => hfo j rfl
  | .fapp k idx args, hfo, hfn => by
      have hhd : ρ₁.fn k idx = ρ₂.fn k idx := hfn k idx (Or.inl ⟨rfl, rfl⟩)
      have hargs : (fun m => (args m).eval ρ₁) = (fun m => (args m).eval ρ₂) := by
        funext m
        exact term_eval_congr (args m)
          (fun i hi => hfo i ⟨m, hi⟩)
          (fun k' i hi => hfn k' i (Or.inr ⟨m, hi⟩))
      simp [Term.eval, hhd, hargs]

private lemma formula_eval_congr {S : RelSig} (M : RelStruct S) :
    ∀ (φ : Formula S) {ρ₁ ρ₂ : Assignment M.Carrier},
      (∀ i, φ.hasFreeFO i → ρ₁.fo i = ρ₂.fo i) →
      (∀ k i, φ.hasFreeRel k i → ρ₁.rel k i = ρ₂.rel k i) →
      (∀ k i, φ.hasFreeFun k i → ρ₁.fn k i = ρ₂.fn k i) →
      (φ.eval M ρ₁ ↔ φ.eval M ρ₂)
  | .eq t₁ t₂, ρ₁, ρ₂, hfo, _, hfn => by
      have h1 := term_eval_congr t₁ (fun i h => hfo i (Or.inl h)) (fun k i h => hfn k i (Or.inl h))
      have h2 := term_eval_congr t₂ (fun i h => hfo i (Or.inr h)) (fun k i h => hfn k i (Or.inr h))
      simp [Formula.eval, h1, h2]
  | .rel s args, ρ₁, ρ₂, hfo, _, hfn => by
      have hargs : (fun m => (args m).eval ρ₁) = (fun m => (args m).eval ρ₂) := by
        funext m
        exact term_eval_congr (args m) (fun i h => hfo i ⟨m, h⟩) (fun k i h => hfn k i ⟨m, h⟩)
      simp [Formula.eval, hargs]
  | .rvar k idx args, ρ₁, ρ₂, hfo, hrel, hfn => by
      have hhd := hrel k idx ⟨rfl, rfl⟩
      have hargs : (fun m => (args m).eval ρ₁) = (fun m => (args m).eval ρ₂) := by
        funext m
        exact term_eval_congr (args m) (fun i h => hfo i ⟨m, h⟩) (fun k' i h => hfn k' i ⟨m, h⟩)
      simp [Formula.eval, hhd, hargs]
  | .bot, _, _, _, _, _ => Iff.rfl
  | .imp φ ψ, ρ₁, ρ₂, hfo, hrel, hfn => by
      have h1 := formula_eval_congr M φ (ρ₁ := ρ₁) (ρ₂ := ρ₂)
        (fun i h => hfo i (Or.inl h))
        (fun k i h => hrel k i (Or.inl h))
        (fun k i h => hfn k i (Or.inl h))
      have h2 := formula_eval_congr M ψ (ρ₁ := ρ₁) (ρ₂ := ρ₂)
        (fun i h => hfo i (Or.inr h))
        (fun k i h => hrel k i (Or.inr h))
        (fun k i h => hfn k i (Or.inr h))
      exact imp_congr h1 h2
  | .exFO idx φ, ρ₁, ρ₂, hfo, hrel, hfn => by
      refine exists_congr fun a => formula_eval_congr M φ ?_ ?_ ?_
      · intro i hi
        by_cases hij : i = idx
        · subst hij; simp [updateFO]
        · simp [updateFO, hij, hfo i ⟨hij, hi⟩]
      · intro k i hi; exact hrel k i hi
      · intro k i hi; exact hfn k i hi
  | .exRel k idx φ, ρ₁, ρ₂, hfo, hrel, hfn => by
      refine exists_congr fun R => formula_eval_congr M φ ?_ ?_ ?_
      · intro i hi; exact hfo i hi
      · intro k' i hi
        funext v
        by_cases h : k' = k ∧ i = idx
        · rcases h with ⟨rfl, rfl⟩
          simp [updateRel]
        · rw [updateRel_ne ρ₁ h, updateRel_ne ρ₂ h, hrel k' i ⟨h, hi⟩]
      · intro k' i hi; exact hfn k' i hi
  | .exFun k idx φ, ρ₁, ρ₂, hfo, hrel, hfn => by
      refine exists_congr fun f => formula_eval_congr M φ ?_ ?_ ?_
      · intro i hi; exact hfo i hi
      · intro k' i hi; exact hrel k' i hi
      · intro k' i hi
        funext v
        by_cases h : k' = k ∧ i = idx
        · rcases h with ⟨rfl, rfl⟩
          simp [updateFun]
        · rw [updateFun_ne ρ₁ h, updateFun_ne ρ₂ h, hfn k' i ⟨h, hi⟩]

private lemma sentence_eval_const {S : RelSig} (M : RelStruct S) (φ : Sentence S)
    (ρ₁ ρ₂ : Assignment M.Carrier) : φ.1.eval M ρ₁ ↔ φ.1.eval M ρ₂ :=
  formula_eval_congr M φ.1
    (fun i hi => (φ.2.1 i hi).elim)
    (fun k i hi => (φ.2.2.1 k i hi).elim)
    (fun k i hi => (φ.2.2.2 k i hi).elim)

private lemma satisfies_iff_eval {S : RelSig} {M : RelStruct S} (φ : Sentence S)
    (ρ : Assignment M.Carrier) : Satisfies M φ ↔ φ.1.eval M ρ :=
  ⟨fun h => h ρ, fun h ρ' => (sentence_eval_const M φ ρ' ρ).mpr h⟩

/-! ### Isomorphism invariance of full second-order logic -/

private def mapAssign {M N : Type} (e : M ≃ N) (ρ : Assignment M) : Assignment N where
  fo i := e (ρ.fo i)
  rel k i v := ρ.rel k i (fun m => e.symm (v m))
  fn k i v := e (ρ.fn k i (fun m => e.symm (v m)))

private lemma mapAssign_updateFO {M N : Type} (e : M ≃ N) (ρ : Assignment M)
    (idx : ℕ) (a : M) :
    mapAssign e (updateFO ρ idx a) = updateFO (mapAssign e ρ) idx (e a) := by
  cases ρ
  simp only [mapAssign, updateFO, Assignment.mk.injEq, and_true]
  funext j
  split_ifs <;> rfl

private lemma mapAssign_updateRel {M N : Type} (e : M ≃ N) (ρ : Assignment M)
    (k idx : ℕ) (R : (Fin k → M) → Prop) :
    mapAssign e (updateRel ρ k idx R) =
      updateRel (mapAssign e ρ) k idx (fun v => R (fun m => e.symm (v m))) := by
  cases ρ
  unfold mapAssign updateRel
  congr 1

private lemma mapAssign_updateFun {M N : Type} (e : M ≃ N) (ρ : Assignment M)
    (k idx : ℕ) (f : (Fin k → M) → M) :
    mapAssign e (updateFun ρ k idx f) =
      updateFun (mapAssign e ρ) k idx (fun v => e (f (fun m => e.symm (v m)))) := by
  cases ρ
  unfold mapAssign updateFun
  congr 1
  funext k' j v
  by_cases hk : k' = k
  · subst hk
    by_cases hj : j = idx <;> simp [hj]
  · simp [hk]

private lemma term_eval_map {M N : Type} (e : M ≃ N) (ρ : Assignment M) :
    ∀ t : Term, t.eval (mapAssign e ρ) = e (t.eval ρ)
  | .var _ => rfl
  | .fapp k idx args => by
      change e (ρ.fn k idx (fun m => e.symm ((args m).eval (mapAssign e ρ)))) =
        e (ρ.fn k idx (fun m => (args m).eval ρ))
      congr 1
      congr 1
      funext m
      rw [term_eval_map e ρ (args m), e.symm_apply_apply]

private lemma formula_eval_map {S : RelSig} {M N : RelStruct S}
    (e : M.Carrier ≃ N.Carrier)
    (he : ∀ s v, M.interp s v ↔ N.interp s (fun m => e (v m))) :
    ∀ (φ : Formula S) (ρ : Assignment M.Carrier),
      φ.eval N (mapAssign e ρ) ↔ φ.eval M ρ
  | .eq t₁ t₂, ρ => by
      simp only [Formula.eval, term_eval_map, e.injective.eq_iff]
  | .rel s args, ρ => by
      simp only [Formula.eval, term_eval_map]
      exact (he s (fun m => (args m).eval ρ)).symm
  | .rvar k idx args, ρ => by
      change ρ.rel k idx (fun m => e.symm ((args m).eval (mapAssign e ρ))) ↔
        ρ.rel k idx (fun m => (args m).eval ρ)
      have hargs : (fun m => e.symm ((args m).eval (mapAssign e ρ))) =
          (fun m => (args m).eval ρ) := by
        funext m
        rw [term_eval_map e ρ (args m), e.symm_apply_apply]
      rw [hargs]
  | .bot, _ => Iff.rfl
  | .imp φ ψ, ρ =>
      imp_congr (formula_eval_map e he φ ρ) (formula_eval_map e he ψ ρ)
  | .exFO idx φ, ρ => by
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨e.symm b, ?_⟩
        rw [← formula_eval_map e he φ (updateFO ρ idx (e.symm b)), mapAssign_updateFO,
          e.apply_symm_apply]
        exact hb
      · rintro ⟨a, ha⟩
        refine ⟨e a, ?_⟩
        rw [← mapAssign_updateFO, formula_eval_map e he φ]
        exact ha
  | .exRel k idx φ, ρ => by
      constructor
      · rintro ⟨R', hR'⟩
        refine ⟨fun v => R' (fun m => e (v m)), ?_⟩
        rw [← formula_eval_map e he φ, mapAssign_updateRel]
        have hEq : (fun v : Fin k → N.Carrier => R' (fun m => e (e.symm (v m)))) = R' := by
          funext v; simp only [e.apply_symm_apply]
        rw [hEq]
        exact hR'
      · rintro ⟨R, hR⟩
        refine ⟨fun v => R (fun m => e.symm (v m)), ?_⟩
        rw [← mapAssign_updateRel, formula_eval_map e he φ]
        exact hR
  | .exFun k idx φ, ρ => by
      constructor
      · rintro ⟨f', hf'⟩
        refine ⟨fun v => e.symm (f' (fun m => e (v m))), ?_⟩
        rw [← formula_eval_map e he φ, mapAssign_updateFun]
        have hEq : (fun v : Fin k → N.Carrier =>
            e (e.symm (f' (fun m => e (e.symm (v m)))))) = f' := by
          funext v; simp only [e.apply_symm_apply]
        rw [hEq]
        exact hf'
      · rintro ⟨f, hf⟩
        refine ⟨fun v => e (f (fun m => e.symm (v m))), ?_⟩
        rw [← mapAssign_updateFun, formula_eval_map e he φ]
        exact hf

private lemma satisfies_congr {S : RelSig} {M N : RelStruct S}
    (e : M.Carrier ≃ N.Carrier)
    (he : ∀ s v, M.interp s v ↔ N.interp s (fun m => e (v m)))
    (φ : Sentence S) : Satisfies M φ ↔ Satisfies N φ := by
  constructor
  · intro hM ρN
    have h := (formula_eval_map e he φ.1 (mapAssign e.symm ρN)).mpr (hM _)
    have hmap : mapAssign e (mapAssign e.symm ρN) = ρN := by
      cases ρN
      simp only [mapAssign, Assignment.mk.injEq, Equiv.symm_symm]
      refine ⟨?_, ?_, ?_⟩ <;> funext <;> simp
    rw [hmap] at h
    exact h
  · intro hN ρM
    exact (formula_eval_map e he φ.1 ρM).mp (hN _)

private lemma disjointUnion_satisfies_congr {A₁ A₂ B₁ B₂ : Graph}
    (eA : A₁.Carrier ≃ A₂.Carrier) (hA : ∀ x y, A₁.edge x y ↔ A₂.edge (eA x) (eA y))
    (eB : B₁.Carrier ≃ B₂.Carrier) (hB : ∀ x y, B₁.edge x y ↔ B₂.edge (eB x) (eB y))
    (φ : Sentence sumSig) :
    Satisfies (disjointUnion A₁ B₁) φ ↔ Satisfies (disjointUnion A₂ B₂) φ := by
  refine satisfies_congr (Equiv.sumCongr eA eB) (fun s v => ?_) φ
  cases s
  · change sumEdge A₁.edge B₁.edge (v 0) (v 1) ↔
      sumEdge A₂.edge B₂.edge (Equiv.sumCongr eA eB (v 0)) (Equiv.sumCongr eA eB (v 1))
    cases v 0 <;> cases v 1 <;> simp [sumEdge, hA, hB]
  · change isLeft (v 0) ↔ isLeft (Equiv.sumCongr eA eB (v 0))
    cases v 0 <;> simp [isLeft]
  · change isRight (v 0) ↔ isRight (Equiv.sumCongr eA eB (v 0))
    cases v 0 <;> simp [isRight]

/-! ### Substituting relation symbols `{E, X, Y}` by fresh relation variables -/

private def relVarBound {S : RelSig} : Formula S → ℕ
  | .eq _ _ => 0
  | .rel _ _ => 0
  | .rvar _ idx _ => idx + 1
  | .bot => 0
  | .imp φ ψ => max (relVarBound φ) (relVarBound ψ)
  | .exFO _ φ => relVarBound φ
  | .exRel _ idx φ => max (idx + 1) (relVarBound φ)
  | .exFun _ _ φ => relVarBound φ

private def substSumSig (iE iX iY : ℕ) : Formula sumSig → Formula graphSig
  | .eq t₁ t₂ => .eq t₁ t₂
  | .rel .edge args => .rvar 2 iE args
  | .rel .inLeft args => .rvar 1 iX args
  | .rel .inRight args => .rvar 1 iY args
  | .rvar k idx args => .rvar k idx args
  | .bot => .bot
  | .imp φ ψ => .imp (substSumSig iE iX iY φ) (substSumSig iE iX iY ψ)
  | .exFO idx φ => .exFO idx (substSumSig iE iX iY φ)
  | .exRel k idx φ => .exRel k idx (substSumSig iE iX iY φ)
  | .exFun k idx φ => .exFun k idx (substSumSig iE iX iY φ)

private abbrev structFromAssign {M : Type} (iE iX iY : ℕ) (ρ : Assignment M) :
    RelStruct sumSig where
  Carrier := M
  interp
    | .edge, v => ρ.rel 2 iE v
    | .inLeft, v => ρ.rel 1 iX v
    | .inRight, v => ρ.rel 1 iY v

private lemma substSumSig_eval (iE iX iY : ℕ) (A : Graph) :
    ∀ (φ : Formula sumSig) (ρ : Assignment A.Carrier),
      relVarBound φ ≤ iE → relVarBound φ ≤ iX → relVarBound φ ≤ iY →
      ((substSumSig iE iX iY φ).eval A.toStruct ρ ↔
        φ.eval (structFromAssign iE iX iY ρ) ρ)
  | .eq _ _, _, _, _, _ => Iff.rfl
  | .rel .edge _, _, _, _, _ => Iff.rfl
  | .rel .inLeft _, _, _, _, _ => Iff.rfl
  | .rel .inRight _, _, _, _, _ => Iff.rfl
  | .rvar _ _ _, _, _, _, _ => Iff.rfl
  | .bot, _, _, _, _ => Iff.rfl
  | .imp φ ψ, ρ, hE, hX, hY => by
      have h1 := substSumSig_eval iE iX iY A φ ρ
        (le_trans (le_max_left _ _) hE)
        (le_trans (le_max_left _ _) hX)
        (le_trans (le_max_left _ _) hY)
      have h2 := substSumSig_eval iE iX iY A ψ ρ
        (le_trans (le_max_right _ _) hE)
        (le_trans (le_max_right _ _) hX)
        (le_trans (le_max_right _ _) hY)
      exact imp_congr h1 h2
  | .exFO idx φ, ρ, hE, hX, hY =>
      exists_congr fun a => substSumSig_eval iE iX iY A φ (updateFO ρ idx a) hE hX hY
  | .exRel k idx φ, ρ, hE, hX, hY => by
      have hidxE : idx ≠ iE := by
        have := le_trans (le_max_left (idx + 1) (relVarBound φ)) hE; omega
      have hidxX : idx ≠ iX := by
        have := le_trans (le_max_left (idx + 1) (relVarBound φ)) hX; omega
      have hidxY : idx ≠ iY := by
        have := le_trans (le_max_left (idx + 1) (relVarBound φ)) hY; omega
      refine exists_congr fun R => ?_
      have hs : ∀ s v, (structFromAssign iE iX iY (updateRel ρ k idx R)).interp s v ↔
          (structFromAssign iE iX iY ρ).interp s v := by
        intro s v
        cases s
        · exact Iff.of_eq (updateRel_ne ρ (fun h => hidxE h.2.symm) R v)
        · exact Iff.of_eq (updateRel_ne ρ (fun h => hidxX h.2.symm) R v)
        · exact Iff.of_eq (updateRel_ne ρ (fun h => hidxY h.2.symm) R v)
      have hmap : mapAssign (Equiv.refl A.Carrier) (updateRel ρ k idx R) =
          updateRel ρ k idx R := rfl
      have hsame : φ.eval (structFromAssign iE iX iY ρ) (updateRel ρ k idx R) ↔
          φ.eval (structFromAssign iE iX iY (updateRel ρ k idx R)) (updateRel ρ k idx R) := by
        have h := formula_eval_map (M := structFromAssign iE iX iY (updateRel ρ k idx R))
          (N := structFromAssign iE iX iY ρ) (Equiv.refl A.Carrier) hs φ (updateRel ρ k idx R)
        rwa [hmap] at h
      have ih := substSumSig_eval iE iX iY A φ (updateRel ρ k idx R)
        (le_trans (le_max_right _ _) hE)
        (le_trans (le_max_right _ _) hX)
        (le_trans (le_max_right _ _) hY)
      exact ih.trans hsame.symm
  | .exFun k idx φ, ρ, hE, hX, hY =>
      exists_congr fun f => substSumSig_eval iE iX iY A φ (updateFun ρ k idx f) hE hX hY

private lemma substSumSig_freeFO (iE iX iY : ℕ) :
    ∀ (φ : Formula sumSig) (i : ℕ),
      (substSumSig iE iX iY φ).hasFreeFO i ↔ φ.hasFreeFO i
  | .eq _ _, _ => Iff.rfl
  | .rel .edge _, _ => Iff.rfl
  | .rel .inLeft _, _ => Iff.rfl
  | .rel .inRight _, _ => Iff.rfl
  | .rvar _ _ _, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .imp φ ψ, i =>
      or_congr (substSumSig_freeFO iE iX iY φ i) (substSumSig_freeFO iE iX iY ψ i)
  | .exFO _ φ, i => and_congr_right fun _ => substSumSig_freeFO iE iX iY φ i
  | .exRel _ _ φ, i => substSumSig_freeFO iE iX iY φ i
  | .exFun _ _ φ, i => substSumSig_freeFO iE iX iY φ i

private lemma substSumSig_freeFun (iE iX iY : ℕ) :
    ∀ (φ : Formula sumSig) (k i : ℕ),
      (substSumSig iE iX iY φ).hasFreeFun k i ↔ φ.hasFreeFun k i
  | .eq _ _, _, _ => Iff.rfl
  | .rel .edge _, _, _ => Iff.rfl
  | .rel .inLeft _, _, _ => Iff.rfl
  | .rel .inRight _, _, _ => Iff.rfl
  | .rvar _ _ _, _, _ => Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .imp φ ψ, k, i =>
      or_congr (substSumSig_freeFun iE iX iY φ k i) (substSumSig_freeFun iE iX iY ψ k i)
  | .exFO _ φ, k, i => substSumSig_freeFun iE iX iY φ k i
  | .exRel _ _ φ, k, i => substSumSig_freeFun iE iX iY φ k i
  | .exFun _ _ φ, k, i => and_congr_right fun _ => substSumSig_freeFun iE iX iY φ k i

private lemma substSumSig_freeRel (iE iX iY : ℕ) :
    ∀ (φ : Formula sumSig) (k i : ℕ),
      (substSumSig iE iX iY φ).hasFreeRel k i →
        φ.hasFreeRel k i ∨ (k = 2 ∧ i = iE) ∨ (k = 1 ∧ i = iX) ∨ (k = 1 ∧ i = iY)
  | .eq _ _, _, _, h => False.elim h
  | .rel .edge _, _, _, h => Or.inr (Or.inl h)
  | .rel .inLeft _, _, _, h => Or.inr (Or.inr (Or.inl h))
  | .rel .inRight _, _, _, h => Or.inr (Or.inr (Or.inr h))
  | .rvar _ _ _, _, _, h => Or.inl h
  | .bot, _, _, h => False.elim h
  | .imp φ ψ, k, i, h => by
      rcases h with h | h
      · rcases substSumSig_freeRel iE iX iY φ k i h with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr h'
      · rcases substSumSig_freeRel iE iX iY ψ k i h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
  | .exFO _ φ, k, i, h => substSumSig_freeRel iE iX iY φ k i h
  | .exRel _ _ φ, k, i, ⟨hne, h⟩ => by
      rcases substSumSig_freeRel iE iX iY φ k i h with h' | h'
      · exact Or.inl ⟨hne, h'⟩
      · exact Or.inr h'
  | .exFun _ _ φ, k, i, h => substSumSig_freeRel iE iX iY φ k i h

/-! ### Derived connectives and quantifiers -/

private def fNot {S : RelSig} (φ : Formula S) : Formula S := .imp φ .bot
private def fOr {S : RelSig} (φ ψ : Formula S) : Formula S := .imp (fNot φ) ψ
private def fAnd {S : RelSig} (φ ψ : Formula S) : Formula S := fNot (.imp φ (fNot ψ))
private def fIff {S : RelSig} (φ ψ : Formula S) : Formula S := fAnd (.imp φ ψ) (.imp ψ φ)
private def fAll {S : RelSig} (idx : ℕ) (φ : Formula S) : Formula S :=
  fNot (.exFO idx (fNot φ))

private lemma eval_fNot {S : RelSig} (M : RelStruct S) (ρ : Assignment M.Carrier)
    (φ : Formula S) : (fNot φ).eval M ρ ↔ ¬ φ.eval M ρ := Iff.rfl

private lemma eval_fOr {S : RelSig} (M : RelStruct S) (ρ : Assignment M.Carrier)
    (φ ψ : Formula S) : (fOr φ ψ).eval M ρ ↔ φ.eval M ρ ∨ ψ.eval M ρ := by
  change ((φ.eval M ρ → False) → ψ.eval M ρ) ↔ φ.eval M ρ ∨ ψ.eval M ρ
  tauto

private lemma eval_fAnd {S : RelSig} (M : RelStruct S) (ρ : Assignment M.Carrier)
    (φ ψ : Formula S) : (fAnd φ ψ).eval M ρ ↔ φ.eval M ρ ∧ ψ.eval M ρ := by
  change ((φ.eval M ρ → ψ.eval M ρ → False) → False) ↔ φ.eval M ρ ∧ ψ.eval M ρ
  tauto

private lemma eval_fIff {S : RelSig} (M : RelStruct S) (ρ : Assignment M.Carrier)
    (φ ψ : Formula S) : (fIff φ ψ).eval M ρ ↔ (φ.eval M ρ ↔ ψ.eval M ρ) := by
  change (((φ.eval M ρ → ψ.eval M ρ) → (ψ.eval M ρ → φ.eval M ρ) → False) → False) ↔
    (φ.eval M ρ ↔ ψ.eval M ρ)
  tauto

private lemma eval_fAll {S : RelSig} (M : RelStruct S) (ρ : Assignment M.Carrier)
    (idx : ℕ) (φ : Formula S) :
    (fAll idx φ).eval M ρ ↔ ∀ a : M.Carrier, φ.eval M (updateFO ρ idx a) := by
  change ((∃ a : M.Carrier, φ.eval M (updateFO ρ idx a) → False) → False) ↔
    ∀ a : M.Carrier, φ.eval M (updateFO ρ idx a)
  constructor
  · intro h a
    by_contra ha
    exact h ⟨a, ha⟩
  · rintro h ⟨a, ha⟩
    exact ha (h a)

private lemma freeFO_fNot {S : RelSig} (i : ℕ) (φ : Formula S) :
    (fNot φ).hasFreeFO i ↔ φ.hasFreeFO i := by simp [fNot, Formula.hasFreeFO]

private lemma freeFO_fOr {S : RelSig} (i : ℕ) (φ ψ : Formula S) :
    (fOr φ ψ).hasFreeFO i ↔ φ.hasFreeFO i ∨ ψ.hasFreeFO i := by
  simp [fOr, fNot, Formula.hasFreeFO]

private lemma freeFO_fAnd {S : RelSig} (i : ℕ) (φ ψ : Formula S) :
    (fAnd φ ψ).hasFreeFO i ↔ φ.hasFreeFO i ∨ ψ.hasFreeFO i := by
  simp [fAnd, fNot, Formula.hasFreeFO]

private lemma freeFO_fIff {S : RelSig} (i : ℕ) (φ ψ : Formula S) :
    (fIff φ ψ).hasFreeFO i ↔ φ.hasFreeFO i ∨ ψ.hasFreeFO i := by
  simp [fIff, freeFO_fAnd, Formula.hasFreeFO]; tauto

private lemma freeFO_fAll {S : RelSig} (i idx : ℕ) (φ : Formula S) :
    (fAll idx φ).hasFreeFO i ↔ i ≠ idx ∧ φ.hasFreeFO i := by
  simp [fAll, fNot, Formula.hasFreeFO]

private lemma freeRel_fNot {S : RelSig} (k i : ℕ) (φ : Formula S) :
    (fNot φ).hasFreeRel k i ↔ φ.hasFreeRel k i := by simp [fNot, Formula.hasFreeRel]

private lemma freeRel_fOr {S : RelSig} (k i : ℕ) (φ ψ : Formula S) :
    (fOr φ ψ).hasFreeRel k i ↔ φ.hasFreeRel k i ∨ ψ.hasFreeRel k i := by
  simp [fOr, fNot, Formula.hasFreeRel]

private lemma freeRel_fAnd {S : RelSig} (k i : ℕ) (φ ψ : Formula S) :
    (fAnd φ ψ).hasFreeRel k i ↔ φ.hasFreeRel k i ∨ ψ.hasFreeRel k i := by
  simp [fAnd, fNot, Formula.hasFreeRel]

private lemma freeRel_fIff {S : RelSig} (k i : ℕ) (φ ψ : Formula S) :
    (fIff φ ψ).hasFreeRel k i ↔ φ.hasFreeRel k i ∨ ψ.hasFreeRel k i := by
  simp [fIff, freeRel_fAnd, Formula.hasFreeRel]; tauto

private lemma freeRel_fAll {S : RelSig} (k i idx : ℕ) (φ : Formula S) :
    (fAll idx φ).hasFreeRel k i ↔ φ.hasFreeRel k i := by
  simp [fAll, fNot, Formula.hasFreeRel]

private lemma freeFun_fNot {S : RelSig} (k i : ℕ) (φ : Formula S) :
    (fNot φ).hasFreeFun k i ↔ φ.hasFreeFun k i := by simp [fNot, Formula.hasFreeFun]

private lemma freeFun_fOr {S : RelSig} (k i : ℕ) (φ ψ : Formula S) :
    (fOr φ ψ).hasFreeFun k i ↔ φ.hasFreeFun k i ∨ ψ.hasFreeFun k i := by
  simp [fOr, fNot, Formula.hasFreeFun]

private lemma freeFun_fAnd {S : RelSig} (k i : ℕ) (φ ψ : Formula S) :
    (fAnd φ ψ).hasFreeFun k i ↔ φ.hasFreeFun k i ∨ ψ.hasFreeFun k i := by
  simp [fAnd, fNot, Formula.hasFreeFun]

private lemma freeFun_fIff {S : RelSig} (k i : ℕ) (φ ψ : Formula S) :
    (fIff φ ψ).hasFreeFun k i ↔ φ.hasFreeFun k i ∨ ψ.hasFreeFun k i := by
  simp [fIff, freeFun_fAnd, Formula.hasFreeFun]; tauto

private lemma freeFun_fAll {S : RelSig} (k i idx : ℕ) (φ : Formula S) :
    (fAll idx φ).hasFreeFun k i ↔ φ.hasFreeFun k i := by
  simp [fAll, fNot, Formula.hasFreeFun]

private def vec1 {α : Type} (x : α) : Fin 1 → α := fun _ => x

private def vec2 {α : Type} (x y : α) : Fin 2 → α :=
  fun i => if i.1 = 0 then x else y

private lemma fin1_eq (u : α) (w : Fin 1 → α) (h0 : w 0 = u) : w = vec1 u := by
  funext ⟨i, hi⟩
  have : i = 0 := by omega
  subst this
  exact h0

private lemma fin2_eq (u v : α) (w : Fin 2 → α) (h0 : w 0 = u) (h1 : w 1 = v) :
    w = vec2 u v := by
  funext ⟨i, hi⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
  · have : i = 0 := by omega
    subst this
    exact h0
  · exact h1

private def gEdge (i j : ℕ) : Formula graphSig :=
  .rel () (vec2 (.var i) (.var j))

private def rv1 (r i : ℕ) : Formula graphSig :=
  .rvar 1 r (vec1 (.var i))

private def rv2 (r i j : ℕ) : Formula graphSig :=
  .rvar 2 r (vec2 (.var i) (.var j))

private def vEq (i j : ℕ) : Formula graphSig :=
  .eq (.var i) (.var j)

private lemma eval_gEdge (A : Graph) (ρ : Assignment A.Carrier) (i j : ℕ) :
    (gEdge i j).eval A.toStruct ρ ↔ A.edge (ρ.fo i) (ρ.fo j) := Iff.rfl

private lemma eval_rv1 (A : Graph) (ρ : Assignment A.Carrier) (r i : ℕ) :
    (rv1 r i).eval A.toStruct ρ ↔ ρ.rel 1 r (vec1 (ρ.fo i)) := Iff.rfl

private lemma eval_rv2 (A : Graph) (ρ : Assignment A.Carrier) (r i j : ℕ) :
    (rv2 r i j).eval A.toStruct ρ ↔ ρ.rel 2 r (vec2 (ρ.fo i) (ρ.fo j)) := by
  change ρ.rel 2 r (fun m => (vec2 (Term.var i) (Term.var j) m).eval ρ) ↔
    ρ.rel 2 r (vec2 (ρ.fo i) (ρ.fo j))
  have h : (fun m => (vec2 (Term.var i) (Term.var j) m).eval ρ) =
      vec2 (ρ.fo i) (ρ.fo j) := fin2_eq _ _ _ rfl rfl
  rw [h]

private lemma eval_vEq (A : Graph) (ρ : Assignment A.Carrier) (i j : ℕ) :
    (vEq i j).eval A.toStruct ρ ↔ ρ.fo i = ρ.fo j := Iff.rfl

private lemma freeFO_vec1 (i j : ℕ) :
    (∃ m : Fin 1, (vec1 (Term.var j) m).hasFreeFO i) ↔ i = j :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

private lemma freeFO_vec2 (i j₁ j₂ : ℕ) :
    (∃ m : Fin 2, (vec2 (Term.var j₁) (Term.var j₂) m).hasFreeFO i) ↔ i = j₁ ∨ i = j₂ := by
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h0 | rfl
    · have : m = 0 := by omega
      subst this
      exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-! ### The self-embedding sentence `σ(θ)` -/

/-- The predecessor-induced subgraph `I(a₀) = {z | A.edge z a₀}` of a graph `A`. -/
private abbrev initGraph (A : Graph) (a₀ : A.Carrier) : Graph where
  Carrier := { z : A.Carrier // A.edge z a₀ }
  edge x y := A.edge x.1 y.1

private def sigmaBody (iX iY iE iF iG : ℕ) (θ : Formula sumSig) : Formula graphSig :=
  let c1 := Formula.exFO 1 (gEdge 1 0)
  let c2 := fAll 1 (fAnd (fOr (rv1 iX 1) (rv1 iY 1)) (fNot (fAnd (rv1 iX 1) (rv1 iY 1))))
  let c3 := fAll 1 (fAll 2 (.imp (rv2 iE 1 2)
    (fOr (fAnd (rv1 iX 1) (rv1 iX 2)) (fAnd (rv1 iY 1) (rv1 iY 2)))))
  let c4 := fAll 1 (fAll 2 (.imp (rv2 iF 1 2) (fAnd (rv1 iX 1) (gEdge 2 0))))
  let c5 := fAll 1 (.imp (rv1 iX 1) (.exFO 2 (fAnd (gEdge 2 0) (rv2 iF 1 2))))
  let c6 := fAll 1 (fAll 2 (fAll 3 (.imp (rv2 iF 1 2) (.imp (rv2 iF 1 3) (vEq 2 3)))))
  let c7 := fAll 2 (.imp (gEdge 2 0) (.exFO 1 (fAnd (rv1 iX 1) (rv2 iF 1 2))))
  let c8 := fAll 1 (fAll 3 (fAll 2 (.imp (rv2 iF 1 2) (.imp (rv2 iF 3 2) (vEq 1 3)))))
  let c9 := fAll 1 (fAll 3 (fAll 2 (fAll 4
    (.imp (rv2 iF 1 2) (.imp (rv2 iF 3 4) (fIff (rv2 iE 1 3) (gEdge 2 4)))))))
  let c10 := fAll 1 (fAll 2 (.imp (rv2 iG 1 2) (rv1 iY 1)))
  let c11 := fAll 1 (.imp (rv1 iY 1) (.exFO 2 (rv2 iG 1 2)))
  let c12 := fAll 1 (fAll 2 (fAll 3 (.imp (rv2 iG 1 2) (.imp (rv2 iG 1 3) (vEq 2 3)))))
  let c13 := fAll 2 (.exFO 1 (fAnd (rv1 iY 1) (rv2 iG 1 2)))
  let c14 := fAll 1 (fAll 3 (fAll 2 (.imp (rv2 iG 1 2) (.imp (rv2 iG 3 2) (vEq 1 3)))))
  let c15 := fAll 1 (fAll 3 (fAll 2 (fAll 4
    (.imp (rv2 iG 1 2) (.imp (rv2 iG 3 4) (fIff (rv2 iE 1 3) (gEdge 2 4)))))))
  let c16 := substSumSig iE iX iY θ
  fAnd c1 (fAnd c2 (fAnd c3 (fAnd c4 (fAnd c5 (fAnd c6 (fAnd c7 (fAnd c8
    (fAnd c9 (fAnd c10 (fAnd c11 (fAnd c12 (fAnd c13 (fAnd c14 (fAnd c15 c16))))))))))))))

private lemma eval_sigmaBody (A : Graph) (iX iY iE iF iG : ℕ) (θ : Formula sumSig)
    (ρ : Assignment A.Carrier)
    (a₀ : A.Carrier)
    (RX RY : (Fin 1 → A.Carrier) → Prop)
    (RE RF RG : (Fin 2 → A.Carrier) → Prop)
    (h0 : ρ.fo 0 = a₀)
    (hX : ∀ v, ρ.rel 1 iX v = RX v)
    (hY : ∀ v, ρ.rel 1 iY v = RY v)
    (hE : ∀ v, ρ.rel 2 iE v = RE v)
    (hF : ∀ v, ρ.rel 2 iF v = RF v)
    (hG : ∀ v, ρ.rel 2 iG v = RG v) :
    (sigmaBody iX iY iE iF iG θ).eval A.toStruct ρ ↔
      (∃ u, A.edge u a₀) ∧
      (∀ u, (RX (vec1 u) ∨ RY (vec1 u)) ∧ ¬ (RX (vec1 u) ∧ RY (vec1 u))) ∧
      (∀ u v, RE (vec2 u v) → (RX (vec1 u) ∧ RX (vec1 v)) ∨ (RY (vec1 u) ∧ RY (vec1 v))) ∧
      (∀ u v, RF (vec2 u v) → RX (vec1 u) ∧ A.edge v a₀) ∧
      (∀ u, RX (vec1 u) → ∃ v, A.edge v a₀ ∧ RF (vec2 u v)) ∧
      (∀ u v v', RF (vec2 u v) → RF (vec2 u v') → v = v') ∧
      (∀ v, A.edge v a₀ → ∃ u, RX (vec1 u) ∧ RF (vec2 u v)) ∧
      (∀ u u' v, RF (vec2 u v) → RF (vec2 u' v) → u = u') ∧
      (∀ u u' v v', RF (vec2 u v) → RF (vec2 u' v') → (RE (vec2 u u') ↔ A.edge v v')) ∧
      (∀ u v, RG (vec2 u v) → RY (vec1 u)) ∧
      (∀ u, RY (vec1 u) → ∃ v, RG (vec2 u v)) ∧
      (∀ u v v', RG (vec2 u v) → RG (vec2 u v') → v = v') ∧
      (∀ v, ∃ u, RY (vec1 u) ∧ RG (vec2 u v)) ∧
      (∀ u u' v, RG (vec2 u v) → RG (vec2 u' v) → u = u') ∧
      (∀ u u' v v', RG (vec2 u v) → RG (vec2 u' v') → (RE (vec2 u u') ↔ A.edge v v')) ∧
      (substSumSig iE iX iY θ).eval A.toStruct ρ := by
  unfold sigmaBody
  dsimp only
  have himp : ∀ (r : Assignment A.Carrier) (φ ψ : Formula graphSig),
      (Formula.imp φ ψ).eval A.toStruct r ↔ (φ.eval A.toStruct r → ψ.eval A.toStruct r) :=
    fun _ _ _ => Iff.rfl
  have hex : ∀ (r : Assignment A.Carrier) (k : ℕ) (φ : Formula graphSig),
      (Formula.exFO k φ).eval A.toStruct r ↔ ∃ a, φ.eval A.toStruct (updateFO r k a) :=
    fun _ _ _ => Iff.rfl
  simp only [eval_fAnd, eval_fOr, eval_fNot, eval_fIff, eval_fAll, himp, hex,
    eval_gEdge, eval_rv1, eval_rv2, eval_vEq, updateFO, h0, hX, hY, hE, hF, hG]
  simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, Nat.reduceEqDiff]

private def sigmaFormula (θ : Formula sumSig) : Formula graphSig :=
  let m := relVarBound θ
  .exFO 0 (.exRel 1 m (.exRel 1 (m + 1) (.exRel 2 (m + 2) (.exRel 2 (m + 3) (.exRel 2 (m + 4)
    (sigmaBody m (m + 1) (m + 2) (m + 3) (m + 4) θ))))))

private lemma sigmaFormula_isSentence (θ : Sentence sumSig) :
    (sigmaFormula θ.1).IsSentence := by
  set m := relVarBound θ.1
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [sigmaFormula, Formula.hasFreeFO] at hi
    rcases hi with ⟨hi0, hi⟩
    simp only [sigmaBody, gEdge, rv1, rv2, vEq,
      freeFO_fAnd, freeFO_fOr, freeFO_fNot, freeFO_fIff, freeFO_fAll,
      Formula.hasFreeFO, Term.hasFreeFO, freeFO_vec1, freeFO_vec2,
      substSumSig_freeFO] at hi
    have hθ : ¬ θ.1.hasFreeFO i := θ.2.1 i
    simp only [hθ, or_false] at hi
    omega
  · intro k i hi
    simp only [sigmaFormula, Formula.hasFreeRel] at hi
    rcases hi with ⟨hX, hY, hE, hF, hG, hi⟩
    simp only [sigmaBody, gEdge, rv1, rv2, vEq,
      freeRel_fAnd, freeRel_fOr, freeRel_fNot, freeRel_fIff, freeRel_fAll,
      Formula.hasFreeRel] at hi
    rcases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact h
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · rcases substSumSig_freeRel (m + 2) m (m + 1) θ.1 k i h with hθ | h' | h' | h'
      · exact θ.2.2.1 k i hθ
      · exact hE h'
      · exact hX h'
      · exact hY h'
  · intro k i hi
    simp only [sigmaFormula, Formula.hasFreeFun] at hi
    simp only [sigmaBody, gEdge, rv1, rv2, vEq,
      freeFun_fAnd, freeFun_fOr, freeFun_fNot, freeFun_fIff, freeFun_fAll,
      Formula.hasFreeFun, Term.hasFreeFun, substSumSig_freeFun] at hi
    have hvec1 : ∀ j, ¬ ∃ r : Fin 1, (vec1 (Term.var j) r).hasFreeFun k i :=
      fun _ ⟨_, h⟩ => h
    have hvec2 : ∀ j₁ j₂, ¬ ∃ r : Fin 2, (vec2 (Term.var j₁) (Term.var j₂) r).hasFreeFun k i := by
      intro j₁ j₂ ⟨⟨r, hr⟩, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h0 | rfl
      · have : r = 0 := by omega
        subst this
        exact h
      · exact h
    simp only [hvec1, hvec2, or_self, false_or] at hi
    exact θ.2.2.2 k i hi

private def sigma (θ : Sentence sumSig) : Sentence graphSig :=
  ⟨sigmaFormula θ.1, sigmaFormula_isSentence θ⟩

/-- Construct an interpretation of `σ(θ)` on `A` from a bijection `I(a₀) ⊕ A ≃ A`. -/
private lemma sigma_of_equiv {A : Graph} (θ : Sentence sumSig) (a₀ : A.Carrier)
    (hinit : ∃ z, A.edge z a₀)
    (e : (initGraph A a₀).Carrier ⊕ A.Carrier ≃ A.Carrier)
    (hsat : Satisfies (disjointUnion (initGraph A a₀) A) θ) :
    Satisfies A.toStruct (sigma θ) := by
  set m := relVarBound θ.1
  rw [satisfies_iff_eval (sigma θ) (defaultAssign a₀)]
  simp only [sigma, sigmaFormula, Formula.eval]
  let RX : (Fin 1 → A.Carrier) → Prop := fun v => isLeft (e.symm (v 0))
  let RY : (Fin 1 → A.Carrier) → Prop := fun v => isRight (e.symm (v 0))
  let RE : (Fin 2 → A.Carrier) → Prop :=
    fun v => sumEdge (initGraph A a₀).edge A.edge (e.symm (v 0)) (e.symm (v 1))
  let RF : (Fin 2 → A.Carrier) → Prop :=
    fun v => ∃ h : A.edge (v 1) a₀, e (Sum.inl ⟨v 1, h⟩) = v 0
  let RG : (Fin 2 → A.Carrier) → Prop := fun v => e (Sum.inr (v 1)) = v 0
  refine ⟨a₀, RX, RY, RE, RF, RG, ?_⟩
  set ρ := updateRel (updateRel (updateRel (updateRel (updateRel
    (updateFO (defaultAssign a₀) 0 a₀) 1 m RX) 1 (m + 1) RY) 2 (m + 2) RE)
    2 (m + 3) RF) 2 (m + 4) RG
  have hρ0 : ρ.fo 0 = a₀ := by simp [ρ, updateRel, updateFO]
  have hρX : ∀ v, ρ.rel 1 m v = RX v := fun v => by
    simp only [ρ]
    rw [updateRel_ne _ (by omega), updateRel_ne _ (by omega),
      updateRel_ne _ (by omega), updateRel_ne _ (by omega), updateRel_self]
  have hρY : ∀ v, ρ.rel 1 (m + 1) v = RY v := fun v => by
    simp only [ρ]
    rw [updateRel_ne _ (by omega), updateRel_ne _ (by omega),
      updateRel_ne _ (by omega), updateRel_self]
  have hρE : ∀ v, ρ.rel 2 (m + 2) v = RE v := fun v => by
    simp only [ρ]
    rw [updateRel_ne _ (by omega), updateRel_ne _ (by omega), updateRel_self]
  have hρF : ∀ v, ρ.rel 2 (m + 3) v = RF v := fun v => by
    simp only [ρ]
    rw [updateRel_ne _ (by omega), updateRel_self]
  have hρG : ∀ v, ρ.rel 2 (m + 4) v = RG v := fun v => by
    simp only [ρ]
    rw [updateRel_self]
  refine (eval_sigmaBody A m (m + 1) (m + 2) (m + 3) (m + 4) θ.1 ρ a₀ RX RY RE RF RG
    hρ0 hρX hρY hρE hρF hρG).mpr ?_
  refine ⟨hinit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    cases h : e.symm u <;> simp [RX, RY, vec1, isLeft, isRight, h]
  · intro u v huv
    simp only [RE, vec2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at huv
    cases hu : e.symm u <;> cases hv : e.symm v <;>
      simp [RX, RY, vec1, isLeft, isRight, sumEdge, hu, hv] at huv ⊢
  · intro u v ⟨hv, huv⟩
    simp only [vec2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hv huv
    refine ⟨?_, hv⟩
    simp [RX, vec1, isLeft, ← huv]
  · intro u hu
    simp only [RX, vec1] at hu
    cases h : e.symm u with
    | inl x =>
        refine ⟨x.1, x.2, x.2, ?_⟩
        simpa [vec2, h] using e.apply_symm_apply u
    | inr _ => simp [isLeft, h] at hu
  · intro u v v' ⟨hv, huv⟩ ⟨hv', huv'⟩
    simp only [vec2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at huv huv'
    have hEq := e.injective (huv.trans huv'.symm)
    cases hEq
    rfl
  · intro v hv
    refine ⟨e (Sum.inl ⟨v, hv⟩), ?_, hv, rfl⟩
    simp [RX, vec1, isLeft]
  · intro u u' v ⟨_, huv⟩ ⟨_, huv'⟩
    simp only [vec2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at huv huv'
    exact huv.symm.trans huv'
  · intro u u' v v' ⟨_, huv⟩ ⟨_, huv'⟩
    simp only [vec2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at huv huv'
    simp [RE, vec2, ← huv, ← huv', sumEdge, initGraph]
  · intro u v huv
    simp only [RG, vec2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at huv
    simp [RY, vec1, isRight, ← huv]
  · intro u hu
    simp only [RY, vec1] at hu
    cases h : e.symm u with
    | inl _ => simp [isRight, h] at hu
    | inr y =>
        refine ⟨y, ?_⟩
        simpa [RG, vec2, h] using e.apply_symm_apply u
  · intro u v v' huv huv'
    simp only [RG, vec2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at huv huv'
    have hEq := e.injective (huv.trans huv'.symm)
    cases hEq
    rfl
  · intro v
    refine ⟨e (Sum.inr v), ?_, rfl⟩
    simp [RY, vec1, isRight]
  · intro u u' v huv huv'
    simp only [RG, vec2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at huv huv'
    exact huv.symm.trans huv'
  · intro u u' v v' huv huv'
    simp only [RG, vec2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at huv huv'
    simp [RE, vec2, ← huv, ← huv', sumEdge]
  · rw [substSumSig_eval (m + 2) m (m + 1) A θ.1 ρ (by omega) (by omega) (by omega)]
    refine (satisfies_iff_eval (M := structFromAssign (m + 2) m (m + 1) ρ) θ ρ).mp ?_
    refine (satisfies_congr e (fun s v => ?_) θ).mp hsat
    cases s
    · change sumEdge (initGraph A a₀).edge A.edge (v 0) (v 1) ↔ ρ.rel 2 (m + 2) (fun i => e (v i))
      rw [hρE]; simp [RE]
    · change isLeft (v 0) ↔ ρ.rel 1 m (fun i => e (v i))
      rw [hρX]; simp [RX]
    · change isRight (v 0) ↔ ρ.rel 1 (m + 1) (fun i => e (v i))
      rw [hρY]; simp [RY]

/-- Unpack satisfaction of `σ(θ)` on `A` into a nonempty predecessor subgraph `I(a₀)`
whose tagged disjoint union with `A` satisfies `θ`. -/
private lemma exists_init_of_sigma {A : Graph} (hA : Nonempty A.Carrier) (θ : Sentence sumSig)
    (hsat : Satisfies A.toStruct (sigma θ)) :
    ∃ a₀ : A.Carrier, (∃ z, A.edge z a₀) ∧
      Satisfies (disjointUnion (initGraph A a₀) A) θ := by
  set m := relVarBound θ.1
  obtain ⟨m₀⟩ := hA
  have h := hsat (defaultAssign m₀)
  simp only [sigma, sigmaFormula, Formula.eval] at h
  rcases h with ⟨a₀, RX, RY, RE, RF, RG, hbody⟩
  set ρ := updateRel (updateRel (updateRel (updateRel (updateRel
    (updateFO (defaultAssign m₀) 0 a₀) 1 m RX) 1 (m + 1) RY) 2 (m + 2) RE)
    2 (m + 3) RF) 2 (m + 4) RG
  have hρ0 : ρ.fo 0 = a₀ := by simp [ρ, updateRel, updateFO]
  have hρX : ∀ v, ρ.rel 1 m v = RX v := fun v => by
    simp only [ρ]
    rw [updateRel_ne _ (by omega), updateRel_ne _ (by omega),
      updateRel_ne _ (by omega), updateRel_ne _ (by omega), updateRel_self]
  have hρY : ∀ v, ρ.rel 1 (m + 1) v = RY v := fun v => by
    simp only [ρ]
    rw [updateRel_ne _ (by omega), updateRel_ne _ (by omega),
      updateRel_ne _ (by omega), updateRel_self]
  have hρE : ∀ v, ρ.rel 2 (m + 2) v = RE v := fun v => by
    simp only [ρ]
    rw [updateRel_ne _ (by omega), updateRel_ne _ (by omega), updateRel_self]
  have hρF : ∀ v, ρ.rel 2 (m + 3) v = RF v := fun v => by
    simp only [ρ]
    rw [updateRel_ne _ (by omega), updateRel_self]
  have hρG : ∀ v, ρ.rel 2 (m + 4) v = RG v := fun v => by
    simp only [ρ]
    rw [updateRel_self]
  have hbody' := (eval_sigmaBody A m (m + 1) (m + 2) (m + 3) (m + 4) θ.1 ρ a₀ RX RY RE RF RG
    hρ0 hρX hρY hρE hρF hρG).mp hbody
  rcases hbody' with ⟨hinit, hpart, hnocross, _, hfTot, hfFun, hfSurj, hfInj, hfHom,
    _, hgTot, hgFun, hgSurj, hgInj, hgHom, hθ⟩
  rw [substSumSig_eval (m + 2) m (m + 1) A θ.1 ρ (by omega) (by omega) (by omega)] at hθ
  have hθsat : Satisfies (structFromAssign (m + 2) m (m + 1) ρ) θ :=
    (satisfies_iff_eval (M := structFromAssign (m + 2) m (m + 1) ρ) θ ρ).mpr hθ
  classical
  let toSum : A.Carrier → (initGraph A a₀).Carrier ⊕ A.Carrier := fun u =>
    if hx : RX (vec1 u) then
      Sum.inl ⟨Classical.choose (hfTot u hx), (Classical.choose_spec (hfTot u hx)).1⟩
    else
      have hy : RY (vec1 u) := (hpart u).1.resolve_left hx
      Sum.inr (Classical.choose (hgTot u hy))
  let fromSum : (initGraph A a₀).Carrier ⊕ A.Carrier → A.Carrier
    | Sum.inl x => Classical.choose (hfSurj x.1 x.2)
    | Sum.inr y => Classical.choose (hgSurj y)
  have hF_from : ∀ x : (initGraph A a₀).Carrier,
      RX (vec1 (fromSum (Sum.inl x))) ∧ RF (vec2 (fromSum (Sum.inl x)) x.1) :=
    fun x => Classical.choose_spec (hfSurj x.1 x.2)
  have hG_from : ∀ y : A.Carrier,
      RY (vec1 (fromSum (Sum.inr y))) ∧ RG (vec2 (fromSum (Sum.inr y)) y) :=
    fun y => Classical.choose_spec (hgSurj y)
  have hleft : ∀ u, fromSum (toSum u) = u := by
    intro u
    by_cases hx : RX (vec1 u)
    · simp only [toSum, dif_pos hx, fromSum]
      have h1 := (Classical.choose_spec (hfTot u hx)).2
      have h2 := (Classical.choose_spec (hfSurj _ (Classical.choose_spec (hfTot u hx)).1)).2
      exact hfInj _ u _ h2 h1
    · have hy : RY (vec1 u) := (hpart u).1.resolve_left hx
      simp only [toSum, dif_neg hx, fromSum]
      have h1 := Classical.choose_spec (hgTot u hy)
      have h2 := (Classical.choose_spec (hgSurj (Classical.choose (hgTot u hy)))).2
      exact hgInj _ u _ h2 h1
  have hright : ∀ w, toSum (fromSum w) = w := by
    intro w
    cases w with
    | inl x =>
        rcases hF_from x with ⟨hx, hfx⟩
        simp only [toSum, dif_pos hx, Sum.inl.injEq, Subtype.ext_iff]
        exact hfFun _ _ x.1 (Classical.choose_spec (hfTot _ hx)).2 hfx
    | inr y =>
        rcases hG_from y with ⟨hy, hgy⟩
        have hnx : ¬ RX (vec1 (fromSum (Sum.inr y))) := fun hx => (hpart _).2 ⟨hx, hy⟩
        simp only [toSum, dif_neg hnx, Sum.inr.injEq]
        exact hgFun _ _ y (Classical.choose_spec (hgTot _ hy)) hgy
  let e : A.Carrier ≃ (initGraph A a₀).Carrier ⊕ A.Carrier :=
    ⟨toSum, fromSum, hleft, hright⟩
  refine ⟨a₀, hinit, (satisfies_congr e (fun s v => ?_) θ).mp hθsat⟩
  cases s
  · change ρ.rel 2 (m + 2) v ↔ sumEdge (initGraph A a₀).edge A.edge (e (v 0)) (e (v 1))
    rw [hρE, fin2_eq (v 0) (v 1) v rfl rfl]
    change RE (vec2 (v 0) (v 1)) ↔
      sumEdge (initGraph A a₀).edge A.edge (toSum (v 0)) (toSum (v 1))
    by_cases hx0 : RX (vec1 (v 0)) <;> by_cases hx1 : RX (vec1 (v 1))
    · simp only [toSum, dif_pos hx0, dif_pos hx1, sumEdge, initGraph]
      exact hfHom (v 0) (v 1) _ _
        (Classical.choose_spec (hfTot (v 0) hx0)).2
        (Classical.choose_spec (hfTot (v 1) hx1)).2
    · simp only [toSum, dif_pos hx0, dif_neg hx1, sumEdge, iff_false]
      intro he'
      rcases hnocross (v 0) (v 1) he' with ⟨_, h⟩ | ⟨h, _⟩
      · exact hx1 h
      · exact (hpart (v 0)).2 ⟨hx0, h⟩
    · simp only [toSum, dif_neg hx0, dif_pos hx1, sumEdge, iff_false]
      intro he'
      rcases hnocross (v 0) (v 1) he' with ⟨h, _⟩ | ⟨_, h⟩
      · exact hx0 h
      · exact (hpart (v 1)).2 ⟨hx1, h⟩
    · have hy0 : RY (vec1 (v 0)) := (hpart (v 0)).1.resolve_left hx0
      have hy1 : RY (vec1 (v 1)) := (hpart (v 1)).1.resolve_left hx1
      simp only [toSum, dif_neg hx0, dif_neg hx1, sumEdge]
      exact hgHom (v 0) (v 1) _ _
        (Classical.choose_spec (hgTot (v 0) hy0))
        (Classical.choose_spec (hgTot (v 1) hy1))
  · change ρ.rel 1 m v ↔ isLeft (e (v 0))
    rw [hρX, fin1_eq (v 0) v rfl]
    change RX (vec1 (v 0)) ↔ isLeft (toSum (v 0))
    by_cases hx : RX (vec1 (v 0)) <;> simp [toSum, hx, isLeft]
  · change ρ.rel 1 (m + 1) v ↔ isRight (e (v 0))
    rw [hρY, fin1_eq (v 0) v rfl]
    change RY (vec1 (v 0)) ↔ isRight (toSum (v 0))
    by_cases hx : RX (vec1 (v 0))
    · simp only [toSum, dif_pos hx, isRight, iff_false]
      exact fun hy => (hpart (v 0)).2 ⟨hx, hy⟩
    · have hy : RY (vec1 (v 0)) := (hpart (v 0)).1.resolve_left hx
      simp [toSum, dif_neg hx, isRight, hy]

/-! ### First-order cardinality sentences distinguish finite domains -/

private def neqBelow (k : ℕ) : ℕ → Formula graphSig
  | 0 => fNot .bot
  | j + 1 => fAnd (fNot (vEq j k)) (neqBelow k j)

private lemma eval_neqBelow (A : Graph) (ρ : Assignment A.Carrier) (k : ℕ) :
    ∀ j, (neqBelow k j).eval A.toStruct ρ ↔ ∀ i < j, ρ.fo i ≠ ρ.fo k
  | 0 => by simp [neqBelow, fNot, Formula.eval]
  | j + 1 => by
      rw [neqBelow, eval_fAnd, eval_fNot, eval_vEq, eval_neqBelow A ρ k j]
      constructor
      · rintro ⟨hj, hlt⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact hlt i hi'
        · exact hj
      · intro h
        exact ⟨h j (Nat.lt_succ_self j), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

private lemma freeFO_neqBelow (k : ℕ) :
    ∀ j i, (neqBelow k j).hasFreeFO i → i < j ∨ i = k
  | 0, _, h => by simp [neqBelow, fNot, Formula.hasFreeFO] at h
  | j + 1, i, h => by
      rw [neqBelow, freeFO_fAnd, freeFO_fNot] at h
      rcases h with h | h'
      · simp only [vEq, Formula.hasFreeFO, Term.hasFreeFO] at h
        rcases h with rfl | rfl
        · exact Or.inl (Nat.lt_succ_self _)
        · exact Or.inr rfl
      · rcases freeFO_neqBelow k j i h' with hlt | heq
        · exact Or.inl (Nat.lt_succ_of_lt hlt)
        · exact Or.inr heq

private lemma freeRel_neqBelow (k : ℕ) :
    ∀ j r i, ¬ (neqBelow k j).hasFreeRel r i
  | 0, _, _, h => by simp [neqBelow, fNot, Formula.hasFreeRel] at h
  | j + 1, r, i, h => by
      rw [neqBelow, freeRel_fAnd, freeRel_fNot] at h
      rcases h with h | h
      · exact h
      · exact freeRel_neqBelow k j r i h

private lemma freeFun_neqBelow (k : ℕ) :
    ∀ j r i, ¬ (neqBelow k j).hasFreeFun r i
  | 0, _, _, h => by simp [neqBelow, fNot, Formula.hasFreeFun] at h
  | j + 1, r, i, h => by
      rw [neqBelow, freeFun_fAnd, freeFun_fNot] at h
      rcases h with h | h
      · simp [vEq, Formula.hasFreeFun, Term.hasFreeFun] at h
      · exact freeFun_neqBelow k j r i h

private def allDistinct : ℕ → Formula graphSig
  | 0 => fNot .bot
  | n + 1 => fAnd (neqBelow n n) (allDistinct n)

private lemma eval_allDistinct (A : Graph) (ρ : Assignment A.Carrier) :
    ∀ n, (allDistinct n).eval A.toStruct ρ ↔ ∀ i j, i < n → j < n → i ≠ j → ρ.fo i ≠ ρ.fo j
  | 0 => by simp [allDistinct, fNot, Formula.eval]
  | n + 1 => by
      rw [allDistinct, eval_fAnd, eval_neqBelow, eval_allDistinct A ρ n]
      constructor
      · rintro ⟨hnew, hold⟩ i j hi hj hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hold i j hi' hj' hij
        · exact hnew i hi'
        · exact (hnew j hj').symm
        · exact (hij rfl).elim
      · intro h
        exact ⟨fun i hi => h i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) (Nat.ne_of_lt hi),
          fun i j hi hj hij => h i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hij⟩

private lemma freeFO_allDistinct : ∀ n i, (allDistinct n).hasFreeFO i → i < n
  | 0, _, h => by simp [allDistinct, fNot, Formula.hasFreeFO] at h
  | n + 1, i, h => by
      rw [allDistinct, freeFO_fAnd] at h
      rcases h with h | h
      · rcases freeFO_neqBelow n n i h with hlt | rfl
        · exact Nat.lt_succ_of_lt hlt
        · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (freeFO_allDistinct n i h)

private lemma freeRel_allDistinct : ∀ n r i, ¬ (allDistinct n).hasFreeRel r i
  | 0, _, _, h => by simp [allDistinct, fNot, Formula.hasFreeRel] at h
  | n + 1, r, i, h => by
      rw [allDistinct, freeRel_fAnd] at h
      rcases h with h | h
      · exact freeRel_neqBelow n n r i h
      · exact freeRel_allDistinct n r i h

private lemma freeFun_allDistinct : ∀ n r i, ¬ (allDistinct n).hasFreeFun r i
  | 0, _, _, h => by simp [allDistinct, fNot, Formula.hasFreeFun] at h
  | n + 1, r, i, h => by
      rw [allDistinct, freeFun_fAnd] at h
      rcases h with h | h
      · exact freeFun_neqBelow n n r i h
      · exact freeFun_allDistinct n r i h

private def exPrefix : ℕ → Formula graphSig → Formula graphSig
  | 0, φ => φ
  | n + 1, φ => exPrefix n (.exFO n φ)

private lemma freeFO_exPrefix :
    ∀ n (φ : Formula graphSig) i, (exPrefix n φ).hasFreeFO i ↔ n ≤ i ∧ φ.hasFreeFO i
  | 0, φ, i => by simp [exPrefix]
  | n + 1, φ, i => by
      rw [exPrefix, freeFO_exPrefix n (.exFO n φ) i]
      simp only [Formula.hasFreeFO]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨by omega, by omega, h3⟩

private lemma freeRel_exPrefix :
    ∀ n (φ : Formula graphSig) r i, (exPrefix n φ).hasFreeRel r i ↔ φ.hasFreeRel r i
  | 0, _, _, _ => Iff.rfl
  | n + 1, φ, r, i => by
      rw [exPrefix, freeRel_exPrefix n (.exFO n φ) r i]; rfl

private lemma freeFun_exPrefix :
    ∀ n (φ : Formula graphSig) r i, (exPrefix n φ).hasFreeFun r i ↔ φ.hasFreeFun r i
  | 0, _, _, _ => Iff.rfl
  | n + 1, φ, r, i => by
      rw [exPrefix, freeFun_exPrefix n (.exFO n φ) r i]; rfl

private def overrideFO {M : Type} (ρ : Assignment M) (n : ℕ) (g : ℕ → M) : Assignment M where
  fo i := if i < n then g i else ρ.fo i
  rel := ρ.rel
  fn := ρ.fn

private lemma eval_exPrefix_of_fn (A : Graph) :
    ∀ n (φ : Formula graphSig) (ρ : Assignment A.Carrier) (g : ℕ → A.Carrier),
      φ.eval A.toStruct (overrideFO ρ n g) →
      (exPrefix n φ).eval A.toStruct ρ
  | 0, φ, ρ, g, h => by
      have heq : overrideFO ρ 0 g = ρ := by
        cases ρ; simp [overrideFO]
      rw [exPrefix]
      rwa [heq] at h
  | n + 1, φ, ρ, g, h => by
      refine eval_exPrefix_of_fn A n (.exFO n φ) ρ g ⟨g n, ?_⟩
      have heq : updateFO (overrideFO ρ n g) n (g n) = overrideFO ρ (n + 1) g := by
        simp only [updateFO, overrideFO, Assignment.mk.injEq, and_true]
        funext i
        by_cases h1 : i = n
        · subst h1; simp
        · by_cases h2 : i < n
          · simp [h1, h2, Nat.lt_succ_of_lt h2]
          · have h3 : ¬ i < n + 1 := by omega
            simp [h1, h2, h3]
      rwa [heq]

private lemma fn_of_eval_exPrefix (A : Graph) :
    ∀ n (φ : Formula graphSig) (ρ : Assignment A.Carrier),
      (exPrefix n φ).eval A.toStruct ρ →
      ∃ ρ' : Assignment A.Carrier, φ.eval A.toStruct ρ'
  | 0, _, ρ, h => ⟨ρ, h⟩
  | n + 1, φ, ρ, h => by
      rcases fn_of_eval_exPrefix A n (.exFO n φ) ρ h with ⟨ρ', a, ha⟩
      exact ⟨updateFO ρ' n a, ha⟩

private def atLeastN (n : ℕ) : Sentence graphSig :=
  ⟨exPrefix n (allDistinct n), by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [freeFO_exPrefix] at hi
      exact absurd (freeFO_allDistinct n i hi.2) (not_lt.mpr hi.1)
    · intro r i hi
      rw [freeRel_exPrefix] at hi
      exact freeRel_allDistinct n r i hi
    · intro r i hi
      rw [freeFun_exPrefix] at hi
      exact freeFun_allDistinct n r i hi⟩

private lemma satisfies_atLeastN_of_inj {A : Graph} (hA : Nonempty A.Carrier) {n : ℕ}
    (f : Fin n → A.Carrier) (hf : Function.Injective f) :
    Satisfies A.toStruct (atLeastN n) := by
  obtain ⟨m₀⟩ := hA
  rw [satisfies_iff_eval (atLeastN n) (defaultAssign m₀)]
  let g : ℕ → A.Carrier := fun i => if h : i < n then f ⟨i, h⟩ else m₀
  refine eval_exPrefix_of_fn A n (allDistinct n) (defaultAssign m₀) g ?_
  rw [eval_allDistinct]
  intro i j hi hj hij
  simp only [overrideFO, if_pos hi, if_pos hj, g, dif_pos hi, dif_pos hj]
  intro heq
  exact hij (congrArg Fin.val (hf heq))

private lemma exists_inj_of_satisfies_atLeastN {A : Graph} (hA : Nonempty A.Carrier) {n : ℕ}
    (hsat : Satisfies A.toStruct (atLeastN n)) :
    ∃ f : Fin n → A.Carrier, Function.Injective f := by
  obtain ⟨m₀⟩ := hA
  rcases fn_of_eval_exPrefix A n (allDistinct n) (defaultAssign m₀) (hsat _) with ⟨ρ', h'⟩
  rw [eval_allDistinct] at h'
  refine ⟨fun i => ρ'.fo i.1, fun i j hij => ?_⟩
  by_contra hne
  exact h' i.1 j.1 i.2 j.2 (fun h => hne (Fin.ext h)) hij

/-! ### Order-graphs of ordinals and minimal `SOL`-equivalent pair -/

private abbrev ordGraph (α : Ordinal.{0}) : Graph where
  Carrier := α.ToType
  edge x y := x < y

private lemma ordGraph_nonempty {α : Ordinal.{0}} (hα : 0 < α) :
    Nonempty (ordGraph α).Carrier := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  let _ : IsEmpty α.ToType := hempty
  have h0 : α = 0 := by
    have ht : Ordinal.type ((· < ·) : α.ToType → α.ToType → Prop) = α := Ordinal.type_toType α
    rw [← ht]
    exact Ordinal.type_eq_zero_of_empty _
  exact (ne_of_gt hα) h0

private lemma exists_equiv_ordGraph_pair :
    ∃ α β : Ordinal.{0}, 0 < α ∧ α < β ∧
      SolEquiv (ordGraph α).toStruct (ordGraph β).toStruct := by
  let κ : Cardinal.{0} := Order.succ #(Set (Sentence graphSig))
  have hκ : #(Set (Sentence graphSig)) < κ := Order.lt_succ _
  let emb := Ordinal.typein (α := κ.ord.ToType) (r := (· < ·))
  let th : κ.ord.ToType → Set (Sentence graphSig) := fun x =>
    { φ | Satisfies (ordGraph (Order.succ (emb x))).toStruct φ }
  have hnotinj : ¬ Function.Injective th := by
    intro hinj
    have hle : #κ.ord.ToType ≤ #(Set (Sentence graphSig)) := Cardinal.mk_le_of_injective hinj
    have hcard : #κ.ord.ToType = κ := by
      calc #κ.ord.ToType
          = (Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)).card :=
              (Ordinal.card_type _).symm
        _ = κ.ord.card := by rw [Ordinal.type_toType]
        _ = κ := Cardinal.card_ord κ
    rw [hcard] at hle
    exact not_lt_of_ge hle hκ
  have hpair : ∃ x y : κ.ord.ToType, th x = th y ∧ x ≠ y := by
    by_contra hall
    apply hnotinj
    intro x y hxy
    by_contra hne
    exact hall ⟨x, y, hxy, hne⟩
  rcases hpair with ⟨x, y, hxy, hne⟩
  have htype_ne : emb x ≠ emb y := fun h => hne (emb.injective h)
  have heq_iff : ∀ α β : Ordinal.{0},
      ({ φ | Satisfies (ordGraph α).toStruct φ } : Set (Sentence graphSig)) =
        { φ | Satisfies (ordGraph β).toStruct φ } →
      SolEquiv (ordGraph α).toStruct (ordGraph β).toStruct :=
    fun _ _ h φ => Set.ext_iff.mp h φ
  rcases lt_or_gt_of_ne htype_ne with hlt | hgt
  · refine ⟨Order.succ (emb x), Order.succ (emb y), ?_, Order.succ_lt_succ hlt, heq_iff _ _ hxy⟩
    exact lt_of_le_of_lt bot_le (Order.lt_succ _)
  · refine ⟨Order.succ (emb y), Order.succ (emb x), ?_, Order.succ_lt_succ hgt,
      heq_iff _ _ hxy.symm⟩
    exact lt_of_le_of_lt bot_le (Order.lt_succ _)

private lemma principalSeg_of_ord_lt {α β : Ordinal.{0}} (h : α < β) :
    Nonempty (PrincipalSeg ((· < ·) : α.ToType → α.ToType → Prop)
      ((· < ·) : β.ToType → β.ToType → Prop)) := by
  rw [← Ordinal.type_toType α, ← Ordinal.type_toType β] at h
  exact Ordinal.type_lt_iff.mp h

private lemma initGraph_iso_of_principalSeg {α β : Ordinal.{0}}
    (f : PrincipalSeg ((· < ·) : α.ToType → α.ToType → Prop)
      ((· < ·) : β.ToType → β.ToType → Prop)) :
    ∃ e : (ordGraph α).Carrier ≃ (initGraph (ordGraph β) f.top).Carrier,
      ∀ x y, (ordGraph α).edge x y ↔ (initGraph (ordGraph β) f.top).edge (e x) (e y) := by
  classical
  let toI : α.ToType → { z : β.ToType // z < f.top } :=
    fun x => ⟨f x, f.lt_top x⟩
  have hbij : Function.Bijective toI := by
    refine ⟨fun x y h => f.injective (congrArg Subtype.val h), fun ⟨z, hz⟩ => ?_⟩
    rcases (f.mem_range_iff_rel).mpr hz with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  let e := Equiv.ofBijective toI hbij
  refine ⟨e, fun x y => ?_⟩
  change x < y ↔ f x < f y
  exact f.map_rel_iff.symm

private lemma infinite_of_lt_solEquiv {α β : Ordinal.{0}} (hα : 0 < α) (hlt : α < β)
    (heq : SolEquiv (ordGraph α).toStruct (ordGraph β).toStruct) :
    Infinite β.ToType := by
  by_contra hnotinf
  rw [not_infinite_iff_finite] at hnotinf
  let _ : Fintype β.ToType := Fintype.ofFinite β.ToType
  obtain ⟨f⟩ := principalSeg_of_ord_lt hlt
  let _ : Finite α.ToType := Finite.of_injective f f.injective
  let _ : Fintype α.ToType := Fintype.ofFinite α.ToType
  have hα_ne : Nonempty (ordGraph α).Carrier := ordGraph_nonempty hα
  have hβ_ne : Nonempty (ordGraph β).Carrier := ordGraph_nonempty (lt_trans hα hlt)
  have hcard_lt : Fintype.card α.ToType < Fintype.card β.ToType := by
    refine Fintype.card_lt_of_injective_not_surjective f f.injective ?_
    intro hsurj
    rcases hsurj f.top with ⟨a, ha⟩
    exact (ne_of_lt (f.lt_top a)) ha
  have hsatβ : Satisfies (ordGraph β).toStruct (atLeastN (Fintype.card β.ToType)) :=
    satisfies_atLeastN_of_inj hβ_ne (Fintype.equivFin β.ToType).symm
      (Fintype.equivFin β.ToType).symm.injective
  have hsatα : Satisfies (ordGraph α).toStruct (atLeastN (Fintype.card β.ToType)) :=
    (heq _).mpr hsatβ
  rcases exists_inj_of_satisfies_atLeastN hα_ne hsatα with ⟨g, hg⟩
  have hle : Fintype.card β.ToType ≤ Fintype.card α.ToType := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hg
  exact (not_lt_of_ge hle) hcard_lt

private lemma initGraph_iso_ordGraph {α : Ordinal.{0}} (c : α.ToType) :
    ∃ (γ : Ordinal.{0}) (e : (initGraph (ordGraph α) c).Carrier ≃ (ordGraph γ).Carrier),
      γ < α ∧
      ∀ x y, (initGraph (ordGraph α) c).edge x y ↔ (ordGraph γ).edge (e x) (e y) := by
  let γ : Ordinal.{0} := Ordinal.type ((· < ·) : { z : α.ToType // z < c } →
    { z : α.ToType // z < c } → Prop)
  have hseg : PrincipalSeg ((· < ·) : { z : α.ToType // z < c } →
      { z : α.ToType // z < c } → Prop) ((· < ·) : α.ToType → α.ToType → Prop) :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := Iff.rfl
      top := c
      mem_range_iff_rel' := fun b =>
        ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hb => ⟨⟨b, hb⟩, rfl⟩⟩ }
  have hlt : γ < α := by
    rw [← Ordinal.type_toType α]
    exact Ordinal.type_lt_iff.mpr ⟨hseg⟩
  have heq_type : Ordinal.type ((· < ·) : { z : α.ToType // z < c } →
      { z : α.ToType // z < c } → Prop) =
      Ordinal.type ((· < ·) : γ.ToType → γ.ToType → Prop) :=
    (Ordinal.type_toType γ).symm
  obtain ⟨iso⟩ := Ordinal.type_eq.mp heq_type
  exact ⟨γ, iso.toEquiv, hlt, fun x y => iso.map_rel_iff.symm⟩

/-! ### Main disproof -/

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_416067.main) := by
  rintro ⟨θ, hθ⟩
  let S : Set Ordinal.{0} :=
    { β | ∃ α : Ordinal.{0}, 0 < α ∧ α < β ∧
      SolEquiv (ordGraph α).toStruct (ordGraph β).toStruct }
  have hSne : S.Nonempty := by
    rcases exists_equiv_ordGraph_pair with ⟨α, β, hα, hlt, heq⟩
    exact ⟨β, α, hα, hlt, heq⟩
  let β₀ : Ordinal.{0} := sInf S
  have hβ₀_mem : β₀ ∈ S := csInf_mem hSne
  have hβ₀_min : ∀ β ∈ S, ¬ β < β₀ := fun β hβ => not_lt_of_ge (csInf_le (OrderBot.bddBelow S) hβ)
  rcases hβ₀_mem with ⟨α₀, hα₀_pos, hα₀_lt, heq₀⟩
  have hβ₀_pos : 0 < β₀ := lt_trans hα₀_pos hα₀_lt
  have hα₀_ne : Nonempty (ordGraph α₀).Carrier := ordGraph_nonempty hα₀_pos
  have hβ₀_ne : Nonempty (ordGraph β₀).Carrier := ordGraph_nonempty hβ₀_pos
  have hβ₀_inf : Infinite β₀.ToType := infinite_of_lt_solEquiv hα₀_pos hα₀_lt heq₀
  obtain ⟨f⟩ := principalSeg_of_ord_lt hα₀_lt
  obtain ⟨eInit, heInit⟩ := initGraph_iso_of_principalSeg f
  have hcard_le : #((initGraph (ordGraph β₀) f.top).Carrier) ≤ #β₀.ToType :=
    Cardinal.mk_le_of_injective Subtype.val_injective
  have hcard_sum : #((initGraph (ordGraph β₀) f.top).Carrier ⊕ β₀.ToType) = #β₀.ToType := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, add_comm,
      Cardinal.add_eq_max (Cardinal.aleph0_le_mk β₀.ToType), max_eq_left hcard_le]
  obtain ⟨eSum⟩ := Cardinal.eq.mp hcard_sum
  have hsat_pair : Satisfies (disjointUnion (ordGraph α₀) (ordGraph β₀)) θ :=
    (hθ (ordGraph α₀) (ordGraph β₀) hα₀_ne hβ₀_ne).mp heq₀
  have hsat_init_pair :
      Satisfies (disjointUnion (initGraph (ordGraph β₀) f.top) (ordGraph β₀)) θ :=
    (disjointUnion_satisfies_congr eInit heInit (Equiv.refl _) (fun _ _ => Iff.rfl) θ).mp hsat_pair
  have hinit_ne : ∃ z : β₀.ToType, z < f.top := by
    obtain ⟨a⟩ := hα₀_ne
    exact ⟨f a, f.lt_top a⟩
  have hsat_β₀ : Satisfies (ordGraph β₀).toStruct (sigma θ) :=
    sigma_of_equiv θ f.top hinit_ne eSum hsat_init_pair
  have hsat_α₀ : Satisfies (ordGraph α₀).toStruct (sigma θ) :=
    (heq₀ (sigma θ)).mpr hsat_β₀
  rcases exists_init_of_sigma hα₀_ne θ hsat_α₀ with ⟨c, ⟨z, hz⟩, hsat_c⟩
  rcases initGraph_iso_ordGraph c with ⟨γ, eγ, hγ_lt, heγ⟩
  have hγ_ne : Nonempty (ordGraph γ).Carrier := ⟨eγ ⟨z, hz⟩⟩
  have hγ_pos : 0 < γ := by
    by_contra hle
    have hγ0 : γ = 0 := le_antisymm (not_lt.mp hle) bot_le
    subst hγ0
    obtain ⟨w⟩ := hγ_ne
    exact Ordinal.isEmpty_toType_zero.false w
  have hsat_γα : Satisfies (disjointUnion (ordGraph γ) (ordGraph α₀)) θ :=
    (disjointUnion_satisfies_congr eγ heγ (Equiv.refl _) (fun _ _ => Iff.rfl) θ).mp hsat_c
  have heq_γα : SolEquiv (ordGraph γ).toStruct (ordGraph α₀).toStruct :=
    (hθ (ordGraph γ) (ordGraph α₀) hγ_ne hα₀_ne).mpr hsat_γα
  exact hβ₀_min α₀ ⟨γ, hγ_pos, hγ_lt, heq_γα⟩ hα₀_lt

end Mo416067Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416067.main) :=
  Mo416067Proof.main_disproof
