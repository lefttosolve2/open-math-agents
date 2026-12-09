import OMAStatements.S_mo_14435

namespace OMA.P_mo_14435

open OMA.S_mo_14435

/-! ### Helper Lemmas for Term Evaluation and `snocEnv` -/

private theorem snocEnv_comp {α β : Type} {k : Nat} (φ : α → β) (a : α) (ρ : Fin k → α) :
    (fun i : Fin (k + 1) => φ (snocEnv a ρ i)) = snocEnv (φ a) (fun i => φ (ρ i)) := by
  funext i
  rcases i with ⟨v, hv⟩
  cases v with
  | zero => rfl
  | succ j => rfl

private theorem evalTerm_map {L : FOSig} {M N : Struct L} {φ : M.Dom → N.Dom} {k : Nat}
    (hfunc : ∀ {n : Nat} (f : L.Func n) (v : Fin n → M.Dom),
      φ (M.func f v) = N.func f (fun i => φ (v i)))
    (ρ : Fin k → M.Dom) :
    ∀ (t : Term L k), φ (evalTerm M ρ t) = evalTerm N (fun i => φ (ρ i)) t
  | Term.var _ => rfl
  | Term.app f args => by
      dsimp [evalTerm]
      rw [hfunc f (fun j => evalTerm M ρ (args j))]
      congr 1
      funext j
      exact evalTerm_map hfunc ρ (args j)

private theorem elemEmb_inj {L : FOSig} {M N : Struct L} {φ : M.Dom → N.Dom}
    (he : IsElemEmb M N φ) : Function.Injective φ := by
  intro x y hxy
  let ψ : Formula L 2 := Formula.eq (Term.var ⟨0, by decide⟩) (Term.var ⟨1, by decide⟩)
  let ρ : Fin 2 → M.Dom := fun i => if i.val = 0 then x else y
  exact (he ψ ρ).mpr hxy

private theorem elemEmb_strongHom {L : FOSig} {M N : Struct L} {φ : M.Dom → N.Dom}
    (he : IsElemEmb M N φ) : IsStrongHom M N φ := by
  constructor
  · intro n f v
    let ψ : Formula L (n + 1) :=
      Formula.eq (Term.var ⟨0, Nat.zero_lt_succ n⟩)
        (Term.app f (fun i => Term.var ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
    let ρ : Fin (n + 1) → M.Dom := snocEnv (M.func f v) v
    have hM : Eval M ψ ρ := rfl
    exact (he ψ ρ).mp hM
  · intro n r v
    let ψ : Formula L n := Formula.rel r (fun i => Term.var i)
    exact he ψ v

private theorem modIso_eval_iff {L : FOSig} {M N : Struct L}
    {φ : M.Dom → N.Dom} {ψinv : N.Dom → M.Dom}
    (hφ : IsHom M N φ) (hψ : IsHom N M ψinv)
    (hL : ∀ x, ψinv (φ x) = x) (hR : ∀ y, φ (ψinv y) = y) :
    ∀ {k : Nat} (χ : Formula L k) (ρ : Fin k → M.Dom),
      Eval M χ ρ ↔ Eval N χ (fun i => φ (ρ i))
  | _, Formula.eq t₁ t₂, ρ => by
      dsimp [Eval]
      rw [← evalTerm_map hφ.1 ρ t₁, ← evalTerm_map hφ.1 ρ t₂]
      constructor
      · intro h; exact congrArg φ h
      · intro h
        have h1 := congrArg ψinv h
        rw [hL, hL] at h1
        exact h1
  | _, Formula.rel r args, ρ => by
      dsimp [Eval]
      have harg : (fun j => evalTerm N (fun i => φ (ρ i)) (args j)) =
          (fun j => φ (evalTerm M ρ (args j))) := by
        funext j
        exact (evalTerm_map hφ.1 ρ (args j)).symm
      rw [harg]
      constructor
      · intro hM
        exact hφ.2 r (fun j => evalTerm M ρ (args j)) hM
      · intro hN
        have hM := hψ.2 r (fun j => φ (evalTerm M ρ (args j))) hN
        have heq : (fun i => ψinv (φ (evalTerm M ρ (args i)))) =
            (fun i => evalTerm M ρ (args i)) := by
          funext i
          exact hL _
        rw [heq] at hM
        exact hM
  | _, Formula.falsum, _ => Iff.rfl
  | _, Formula.imp χ₁ χ₂, ρ => by
      dsimp [Eval]
      have ih1 := modIso_eval_iff hφ hψ hL hR χ₁ ρ
      have ih2 := modIso_eval_iff hφ hψ hL hR χ₂ ρ
      exact ⟨fun h h1 => ih2.mp (h (ih1.mpr h1)), fun h h1 => ih2.mpr (h (ih1.mp h1))⟩
  | _, Formula.all χ, ρ => by
      dsimp [Eval]
      constructor
      · intro hM b
        have h1 := (modIso_eval_iff hφ hψ hL hR χ (snocEnv (ψinv b) ρ)).mp (hM (ψinv b))
        rw [snocEnv_comp, hR b] at h1
        exact h1
      · intro hN a
        have h1 := hN (φ a)
        rw [← snocEnv_comp] at h1
        exact (modIso_eval_iff hφ hψ hL hR χ (snocEnv a ρ)).mpr h1

/-! ### Part 1: Wide Subcategory Hierarchy & Shared Isomorphisms -/

theorem hierarchy_and_iso :
    (∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
      IsElemEmb M N φ → Function.Injective φ ∧ IsStrongHom M N φ) ∧
    (∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
      IsStrongHom M N φ → IsHom M N φ) ∧
    (∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
      IsModIso M N φ → IsElemEmb M N φ) := by
  refine ⟨fun _ _ _ he => ⟨elemEmb_inj he, elemEmb_strongHom he⟩,
          fun _ _ _ hs => ⟨hs.1, fun r v h => (hs.2 r v).mp h⟩,
          ?_⟩
  intro L M N φ ⟨hφ, ψinv, hψ, hL, hR⟩ k χ ρ
  exact modIso_eval_iff hφ hψ hL hR χ ρ

/-! ### Part 2: Exact Morleyization Theorem -/

theorem morleyization_thm :
    (∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
      IsElemEmb M N φ ↔ IsStrongHom (morleyize M) (morleyize N) φ) ∧
    (∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
      (∀ {k : Nat} (ψ : Formula L k) (ρ : Fin k → M.Dom), Eval M ψ ρ ∨ ¬ Eval M ψ ρ) →
      (IsElemEmb M N φ ↔ IsHom (morleyize M) (morleyize N) φ)) := by
  constructor
  · intro L M N φ
    constructor
    · intro he
      exact ⟨(elemEmb_strongHom he).1, fun ψ ρ => he ψ ρ⟩
    · intro hs k ψ ρ
      exact hs.2 ψ ρ
  · intro L M N φ hdec
    constructor
    · intro he
      exact ⟨(elemEmb_strongHom he).1, fun ψ ρ h => (he ψ ρ).mp h⟩
    · intro hh k ψ ρ
      constructor
      · exact hh.2 ψ ρ
      · intro hN
        rcases hdec ψ ρ with hM | hnM
        · exact hM
        · exfalso
          exact hh.2 (Formula.imp ψ Formula.falsum) ρ hnM hN

/-! ### Parts 3, 4, 5: Three Strict Separation Witnesses -/

theorem separation_strong_mod :
    IsHom structBoolTrue structBoolAll id ∧
    Function.Bijective (id : Bool → Bool) ∧
    ¬ IsStrongHom structBoolTrue structBoolAll id := by
  refine ⟨⟨fun f _ => Empty.elim f, fun {n} r v _ => ?_⟩,
          ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩,
          ?_⟩
  · cases n with
    | zero => exact Empty.elim r
    | succ m =>
      cases m with
      | zero => trivial
      | succ _ => exact Empty.elim r
  · intro hs
    have hiff := hs.2 (n := 1) () (fun _ => false)
    have hf : false = true := hiff.mpr trivial
    exact Bool.noConfusion hf

theorem separation_nonmono_strong :
    IsStrongHom structBoolAll structUnitAll (fun _ => ()) ∧
    ¬ Function.Injective (fun _ : Bool => ()) ∧
    ¬ IsElemEmb structBoolAll structUnitAll (fun _ => ()) := by
  have hstrong : IsStrongHom structBoolAll structUnitAll (fun _ => ()) := by
    refine ⟨fun f _ => Empty.elim f, fun {n} r _ => ?_⟩
    cases n with
    | zero => exact Empty.elim r
    | succ m =>
      cases m with
      | zero => exact Iff.rfl
      | succ _ => exact Empty.elim r
  have hnotinj : ¬ Function.Injective (fun _ : Bool => ()) := by
    intro hinj
    have h := hinj (a₁ := false) (a₂ := true) rfl
    exact Bool.noConfusion h
  exact ⟨hstrong, hnotinj, fun he => hnotinj (elemEmb_inj (M := structBoolAll) (N := structUnitAll) he)⟩

theorem separation_inj_strong_elem :
    IsStrongHom structUnitNone structBoolTrue (fun _ => false) ∧
    Function.Injective (fun _ : Unit => false) ∧
    ¬ IsElemEmb structUnitNone structBoolTrue (fun _ => false) := by
  refine ⟨⟨fun f _ => Empty.elim f, fun {n} r _ => ?_⟩,
          fun ⟨⟩ ⟨⟩ _ => rfl,
          ?_⟩
  · cases n with
    | zero => exact Empty.elim r
    | succ m =>
      cases m with
      | zero =>
        exact ⟨fun h => False.elim h, fun h => Bool.noConfusion h⟩
      | succ _ => exact Empty.elim r
  · intro he
    -- The first-order sentence `∀ x, ¬ P(x)` holds in `structUnitNone`
    -- but fails in `structBoolTrue` (at `x = true`).
    let notP : Formula unarySig 1 :=
      Formula.imp (Formula.rel (n := 1) () (fun _ => Term.var ⟨0, by decide⟩)) Formula.falsum
    let sent : Formula unarySig 0 := Formula.all notP
    have hM : Eval structUnitNone sent (fun i => Fin.elim0 i) := fun _ h => h
    have hN : Eval structBoolTrue sent (fun i => Fin.elim0 i) :=
      (he sent (fun i => Fin.elim0 i)).mp hM
    exact hN true rfl

end OMA.P_mo_14435

/-! ### Final Theorem Binding (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_14435.main :=
  ⟨OMA.P_mo_14435.hierarchy_and_iso,
   OMA.P_mo_14435.morleyization_thm,
   OMA.P_mo_14435.separation_strong_mod,
   OMA.P_mo_14435.separation_nonmono_strong,
   OMA.P_mo_14435.separation_inj_strong_elem⟩
