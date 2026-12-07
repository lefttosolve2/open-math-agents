import OMAStatements.S_mo_508574

/-!
# Disproof of MathOverflow 508574

We answer MathOverflow 508574 in the negative: there is no `ZFC`-scheme `Φ` such that `[Φ : L]` is
unbounded in `Ord` for every nice logic `L` while for every stationary class of ordinals `Λ` there
exists a nice logic `L` with `[Φ : L] ⊆ Λ`.

The proof combines three ingredients:
1. For every infinite regular cardinal `κ`, the cofinality class `{λ ∈ Ord | cf(λ) = κ}` is
   stationary in `Ord`; in particular `Λ₀ = {λ | cf(λ) = ℵ₀}` and `Λ₁ = {λ | cf(λ) = ℵ₁}` are
   disjoint stationary classes of ordinals.
2. Nice logics are upward directed: given any two set-sized nice logics `L₀` and `L₁`, their
   depth-stratified free closure `joinLogic L₀ L₁` under negation, conjunction, existential
   quantification, bounded relativization, definable-function substitution, and unary predicate
   substitution is again a set-sized nice logic (with occurrence cardinal `max κ₀ κ₁`).
3. The assignment `L ↦ [Φ : L]` is antitone with respect to extensions of nice logics, so
   `[Φ : joinLogic L₀ L₁] ⊆ [Φ : L₀] ∩ [Φ : L₁] ⊆ Λ₀ ∩ Λ₁ = ∅`, contradicting (i).
-/

namespace Mo508574Disproof

open Cardinal FirstOrder FirstOrder.Language OMA.S_mo_508574
open scoped FirstOrder

noncomputable section

/-! ### Section 1: Disjoint stationary cofinality classes -/

private def nextInClub {C : Set Ordinal.{0}} (hUnb : IsUnboundedClass C)
    (α : Ordinal.{0}) : Ordinal.{0} :=
  Classical.choose (hUnb α)

private lemma nextInClub_mem {C : Set Ordinal.{0}} (hUnb : IsUnboundedClass C)
    (α : Ordinal.{0}) : nextInClub hUnb α ∈ C :=
  (Classical.choose_spec (hUnb α)).1

private lemma lt_nextInClub {C : Set Ordinal.{0}} (hUnb : IsUnboundedClass C)
    (α : Ordinal.{0}) : α < nextInClub hUnb α :=
  (Classical.choose_spec (hUnb α)).2

private def clubSeq {C : Set Ordinal.{0}} (hUnb : IsUnboundedClass C) :
    Ordinal.{0} → Ordinal.{0} :=
  WellFoundedLT.fix fun ξ rec =>
    nextInClub hUnb (sSup (Set.range fun η : Set.Iio ξ => rec η.val η.property))

private lemma clubSeq_eq {C : Set Ordinal.{0}} (hUnb : IsUnboundedClass C)
    (ξ : Ordinal.{0}) :
    clubSeq hUnb ξ =
      nextInClub hUnb (sSup (Set.range fun η : Set.Iio ξ => clubSeq hUnb η.val)) :=
  WellFoundedLT.fix_eq _ ξ

private lemma clubSeq_mem {C : Set Ordinal.{0}} (hUnb : IsUnboundedClass C)
    (ξ : Ordinal.{0}) : clubSeq hUnb ξ ∈ C := by
  rw [clubSeq_eq]
  exact nextInClub_mem hUnb _

private lemma clubSeq_strictMono {C : Set Ordinal.{0}} (hUnb : IsUnboundedClass C) :
    StrictMono (clubSeq hUnb) := by
  intro η ξ hlt
  rw [clubSeq_eq hUnb ξ]
  have hbdd : BddAbove (Set.range fun ζ : Set.Iio ξ => clubSeq hUnb ζ.val) :=
    Ordinal.bddAbove_of_small
  have hle : clubSeq hUnb η ≤ sSup (Set.range fun ζ : Set.Iio ξ => clubSeq hUnb ζ.val) :=
    le_csSup hbdd ⟨⟨η, hlt⟩, rfl⟩
  exact hle.trans_lt (lt_nextInClub hUnb _)

/-- For every infinite regular cardinal `κ`, `{λ : Ordinal.{0} | λ.cof = κ}` is stationary. -/
theorem isStationaryClass_cof {κ : Cardinal.{0}} (hreg : κ.IsRegular) (hinf : ℵ₀ ≤ κ) :
    IsStationaryClass {lam : Ordinal.{0} | lam.cof = κ} := by
  intro C ⟨hClosed, hUnb⟩
  let f : Ordinal.{0} → Ordinal.{0} := clubSeq hUnb
  have hfmono : StrictMono f := clubSeq_strictMono hUnb
  let s : Set Ordinal.{0} := Set.range fun ξ : Set.Iio κ.ord => f ξ.val
  let lam : Ordinal.{0} := sSup s
  have hpos : (0 : Ordinal.{0}) < κ.ord :=
    Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le hinf)
  have hs_ne : s.Nonempty := ⟨f 0, ⟨⟨0, hpos⟩, rfl⟩⟩
  have hs_bdd : BddAbove s := Ordinal.bddAbove_of_small
  have hs_sub : s ⊆ C := by
    rintro _ ⟨ξ, rfl⟩
    exact clubSeq_mem hUnb ξ.val
  have hlam_mem : lam ∈ C := hClosed s hs_ne hs_bdd hs_sub
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hinf
  have hlt_lam : ∀ ξ : Set.Iio κ.ord, f ξ.val < lam := by
    intro ⟨ξ, hξ⟩
    have hsucc : Order.succ ξ < κ.ord := hlim.succ_lt hξ
    exact (hfmono (Order.lt_succ ξ)).trans_le (le_csSup hs_bdd ⟨⟨Order.succ ξ, hsucc⟩, rfl⟩)
  have hmono' : StrictMono (fun ξ : Set.Iio κ.ord => f ξ.val) := fun _ _ h => hfmono h
  have hlam_eq : lam = ⨆ ξ : Set.Iio κ.ord, f ξ.val + 1 := by
    apply le_antisymm
    · refine csSup_le hs_ne ?_
      rintro _ ⟨ξ, rfl⟩
      exact (lt_add_one (f ξ.val)).le.trans
        (Ordinal.le_iSup (fun ζ : Set.Iio κ.ord => f ζ.val + 1) ξ)
    · rw [Ordinal.iSup_le_iff]
      intro ξ
      exact Order.add_one_le_iff.mpr (hlt_lam ξ)
  have hcof : lam.cof = κ := by
    rw [hlam_eq, Ordinal.cof_iSup_Iio_add_one hmono', hreg.cof_ord]
  exact ⟨lam, hlam_mem, hcof⟩

/-! ### Section 2: Signature operations and structure transports -/

private def funcSubLang (τ : FirstOrder.Language.{0, 0})
    (S : ∀ n : ℕ, Set (τ.Functions n)) : FirstOrder.Language.{0, 0} :=
  ⟨fun n => {g : τ.Functions n // g ∈ S n}, τ.Relations⟩

private def funcSubIncl (τ : FirstOrder.Language.{0, 0})
    (S : ∀ n : ℕ, Set (τ.Functions n)) : funcSubLang τ S →ᴸ τ where
  onFunction _ g := g.val
  onRelation _ r := r

private def funcSetCard {τ : FirstOrder.Language.{0, 0}}
    (S : ∀ n : ℕ, Set (τ.Functions n)) : Cardinal.{0} :=
  Cardinal.sum fun n : ℕ => #(S n)

private def mapFuncSet {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ')
    (S : ∀ n : ℕ, Set (τ.Functions n)) : ∀ n : ℕ, Set (τ'.Functions n) :=
  fun n => f.onFunction (n := n) '' S n

private lemma funcSetCard_map_le {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ')
    (S : ∀ n : ℕ, Set (τ.Functions n)) :
    funcSetCard (mapFuncSet f S) ≤ funcSetCard S :=
  Cardinal.sum_le_sum _ _ fun _ => Cardinal.mk_image_le

private def liftAddConst {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ') :
    addConst τ →ᴸ addConst τ' where
  onFunction
    | _, Sum.inl g => Sum.inl (f.onFunction g)
    | _, Sum.inr c => Sum.inr c
  onRelation _ r := f.onRelation r

private lemma liftAddConst_injective {τ τ' : FirstOrder.Language.{0, 0}} {f : τ →ᴸ τ'}
    (hf : IsSymbolInjective f) : IsSymbolInjective (liftAddConst f) := by
  refine ⟨fun n a b h => ?_, hf.2⟩
  cases a <;> cases b
  · exact congrArg Sum.inl (hf.1 n (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

private def liftAddConsts {τ τ' : FirstOrder.Language.{0, 0}} (k : ℕ) (f : τ →ᴸ τ') :
    addConsts τ k →ᴸ addConsts τ' k where
  onFunction
    | _, Sum.inl g => Sum.inl (f.onFunction g)
    | _, Sum.inr c => Sum.inr c
  onRelation _ r := f.onRelation r

private lemma liftAddConsts_injective {τ τ' : FirstOrder.Language.{0, 0}} (k : ℕ) {f : τ →ᴸ τ'}
    (hf : IsSymbolInjective f) : IsSymbolInjective (liftAddConsts k f) := by
  refine ⟨fun n a b h => ?_, hf.2⟩
  cases a <;> cases b
  · exact congrArg Sum.inl (hf.1 n (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

private def liftAddFunc {τ τ' : FirstOrder.Language.{0, 0}} (m : ℕ) (f : τ →ᴸ τ') :
    addFunc τ m →ᴸ addFunc τ' m where
  onFunction
    | _, Sum.inl g => Sum.inl (f.onFunction g)
    | _, Sum.inr c => Sum.inr c
  onRelation _ r := f.onRelation r

private lemma liftAddFunc_injective {τ τ' : FirstOrder.Language.{0, 0}} (m : ℕ) {f : τ →ᴸ τ'}
    (hf : IsSymbolInjective f) : IsSymbolInjective (liftAddFunc m f) := by
  refine ⟨fun n a b h => ?_, hf.2⟩
  cases a <;> cases b
  · exact congrArg Sum.inl (hf.1 n (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

private lemma liftAddUnaryRel_injective {τ τ' : FirstOrder.Language.{0, 0}} {f : τ →ᴸ τ'}
    (hf : IsSymbolInjective f) : IsSymbolInjective (liftAddUnaryRel f) := by
  refine ⟨hf.1, fun n a b h => ?_⟩
  cases a <;> cases b
  · exact congrArg Sum.inl (hf.2 n (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

private lemma addConstsIncl_injective (τ : FirstOrder.Language.{0, 0}) (k : ℕ) :
    IsSymbolInjective (addConstsIncl τ k) :=
  ⟨fun _ _ _ h => Sum.inl.inj h, fun _ _ _ h => h⟩

private def liftFuncSub {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ')
    (S : ∀ n : ℕ, Set (τ.Functions n)) :
    funcSubLang τ S →ᴸ funcSubLang τ' (mapFuncSet f S) where
  onFunction _ g := ⟨f.onFunction g.val, ⟨g.val, g.property, rfl⟩⟩
  onRelation _ r := f.onRelation r

private lemma liftFuncSub_injective {τ τ' : FirstOrder.Language.{0, 0}} {f : τ →ᴸ τ'}
    (hf : IsSymbolInjective f) (S : ∀ n : ℕ, Set (τ.Functions n)) :
    IsSymbolInjective (liftFuncSub f S) :=
  ⟨fun n _ _ h => Subtype.ext (hf.1 n (congrArg Subtype.val h)), hf.2⟩

private lemma struct_eq {τ : FirstOrder.Language.{0, 0}} {M : Type 0}
    (S₁ S₂ : τ.Structure M)
    (hf : ∀ {n} (g : τ.Functions n) (v : Fin n → M), S₁.funMap g v = S₂.funMap g v)
    (hr : ∀ {n} (r : τ.Relations n) (v : Fin n → M), S₁.RelMap r v = S₂.RelMap r v) :
    S₁ = S₂ := by
  cases S₁; cases S₂
  congr
  · funext n g v; exact hf g v
  · funext n r v; exact hr r v

private lemma reduct_withConst {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ')
    (M : Type 0) [τ'.Structure M] (a : M) :
    @reductStructure _ _ (liftAddConst f) M (withConst M a) =
      @withConst τ M (reductStructure f M) a := by
  refine struct_eq _ _ (fun g _ => ?_) (fun _ _ => rfl)
  cases g with
  | inl _ => rfl
  | inr c => cases c; rfl

private lemma reduct_withConsts {τ τ' : FirstOrder.Language.{0, 0}} (k : ℕ) (f : τ →ᴸ τ')
    (M : Type 0) [τ'.Structure M] (p : Fin k → M) :
    @reductStructure _ _ (liftAddConsts k f) M (withConsts M p) =
      @withConsts τ M (reductStructure f M) k p := by
  refine struct_eq _ _ (fun g _ => ?_) (fun _ _ => rfl)
  cases g with
  | inl _ => rfl
  | inr c => cases c; rfl

private lemma reduct_withFunc {τ τ' : FirstOrder.Language.{0, 0}} (m : ℕ) (f : τ →ᴸ τ')
    (M : Type 0) [τ'.Structure M] (F : (Fin m → M) → M) :
    @reductStructure _ _ (liftAddFunc m f) M (withFunc M F) =
      @withFunc τ M (reductStructure f M) m F := by
  refine struct_eq _ _ (fun g _ => ?_) (fun _ _ => rfl)
  cases g with
  | inl _ => rfl
  | inr c => cases c; rfl

private lemma reduct_withUnaryRel {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ')
    (M : Type 0) [τ'.Structure M] (A : Set M) :
    @reductStructure _ _ (liftAddUnaryRel f) M (withUnaryRel M A) =
      @withUnaryRel τ M (reductStructure f M) A := by
  refine struct_eq _ _ (fun _ _ => rfl) (fun r _ => ?_)
  cases r with
  | inl _ => rfl
  | inr u => cases u; rfl

private lemma isRelDomain_funcSub_map {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ')
    (S : ∀ n : ℕ, Set (τ.Functions n)) (M : Type 0) [τ'.Structure M] (D : Set M) :
    @IsRelDomain (funcSubLang τ' (mapFuncSet f S)) M
        (reductStructure (funcSubIncl τ' (mapFuncSet f S)) M) D ↔
      @IsRelDomain (funcSubLang τ S) M
        (@reductStructure _ _ (funcSubIncl τ S) M (reductStructure f M)) D := by
  constructor
  · rintro ⟨hne, hcl⟩
    exact ⟨hne, fun n g v hv => hcl n ⟨f.onFunction g.val, ⟨g.val, g.property, rfl⟩⟩ v hv⟩
  · rintro ⟨hne, hcl⟩
    refine ⟨hne, fun n g v hv => ?_⟩
    rcases g with ⟨_, ⟨g₀, hg₀, rfl⟩⟩
    exact hcl n ⟨g₀, hg₀⟩ v hv

private def isoWithConst {τ : FirstOrder.Language.{0, 0}} {M N : Type 0}
    [τ.Structure M] [τ.Structure N] (e : M ≃[τ] N) (a : M) :
    @Language.Equiv (addConst τ) M N (withConst M a) (withConst N (e a)) := by
  letI : (addConst τ).Structure M := withConst M a
  letI : (addConst τ).Structure N := withConst N (e a)
  exact
    { toEquiv := e.toEquiv
      map_fun' := fun {n} g v => by
        cases g with
        | inl g => exact e.map_fun g v
        | inr c => cases c; rfl
      map_rel' := fun {n} r v => e.map_rel r v }

private def isoWithConsts {τ : FirstOrder.Language.{0, 0}} {M N : Type 0}
    [τ.Structure M] [τ.Structure N] {k : ℕ} (e : M ≃[τ] N) (p : Fin k → M) :
    @Language.Equiv (addConsts τ k) M N (withConsts M p) (withConsts N (e ∘ p)) := by
  letI : (addConsts τ k).Structure M := withConsts M p
  letI : (addConsts τ k).Structure N := withConsts N (e ∘ p)
  exact
    { toEquiv := e.toEquiv
      map_fun' := fun {n} g v => by
        cases g with
        | inl g => exact e.map_fun g v
        | inr c => cases c; rfl
      map_rel' := fun {n} r v => e.map_rel r v }

private def isoWithFunc {τ : FirstOrder.Language.{0, 0}} {M N : Type 0}
    [τ.Structure M] [τ.Structure N] {m : ℕ} (e : M ≃[τ] N)
    (FM : (Fin m → M) → M) (FN : (Fin m → N) → N)
    (hF : ∀ v : Fin m → M, e (FM v) = FN (e ∘ v)) :
    @Language.Equiv (addFunc τ m) M N (withFunc M FM) (withFunc N FN) := by
  letI : (addFunc τ m).Structure M := withFunc M FM
  letI : (addFunc τ m).Structure N := withFunc N FN
  exact
    { toEquiv := e.toEquiv
      map_fun' := fun {n} g v => by
        cases g with
        | inl g => exact e.map_fun g v
        | inr c => cases c; exact hF v
      map_rel' := fun {n} r v => e.map_rel r v }

private def isoWithUnaryRel {τ : FirstOrder.Language.{0, 0}} {M N : Type 0}
    [τ.Structure M] [τ.Structure N] (e : M ≃[τ] N) (AM : Set M) (AN : Set N)
    (hA : ∀ a : M, e a ∈ AN ↔ a ∈ AM) :
    @Language.Equiv (addUnaryRel τ) M N (withUnaryRel M AM) (withUnaryRel N AN) := by
  letI : (addUnaryRel τ).Structure M := withUnaryRel M AM
  letI : (addUnaryRel τ).Structure N := withUnaryRel N AN
  exact
    { toEquiv := e.toEquiv
      map_fun' := fun {n} g v => e.map_fun g v
      map_rel' := fun {n} r v => by
        cases r with
        | inl r => exact e.map_rel r v
        | inr u => cases u; exact hA (v 0) }

private def isoReduct {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ') {M N : Type 0}
    [τ'.Structure M] [τ'.Structure N] (e : M ≃[τ'] N) :
    @Language.Equiv τ M N (reductStructure f M) (reductStructure f N) := by
  letI : τ.Structure M := reductStructure f M
  letI : τ.Structure N := reductStructure f N
  exact
    { toEquiv := e.toEquiv
      map_fun' := fun {n} g v => e.map_fun (f.onFunction g) v
      map_rel' := fun {n} r v => e.map_rel (f.onRelation r) v }

private lemma isRelDomain_iso {τ : FirstOrder.Language.{0, 0}} {M N : Type 0}
    [SM : τ.Structure M] [SN : τ.Structure N] (e : M ≃[τ] N) (DM : Set M) (DN : Set N)
    (hD : ∀ a : M, e a ∈ DN ↔ a ∈ DM) :
    @IsRelDomain τ N SN DN ↔ @IsRelDomain τ M SM DM := by
  constructor
  · rintro ⟨⟨b, hb⟩, hcl⟩
    refine ⟨⟨e.symm b, (hD (e.symm b)).mp (by simpa using hb)⟩, fun n g v hv => ?_⟩
    rw [← hD, e.map_fun g v]
    exact hcl n g (e ∘ v) fun i => (hD (v i)).mpr (hv i)
  · rintro ⟨⟨a, ha⟩, hcl⟩
    refine ⟨⟨e a, (hD a).mpr ha⟩, fun n g v hv => ?_⟩
    have hv' : ∀ i, e.symm (v i) ∈ DM := fun i =>
      (hD (e.symm (v i))).mp (by simpa using hv i)
    have hmem : e (SM.funMap g (fun i => e.symm (v i))) ∈ DN := (hD _).mpr (hcl n g _ hv')
    have heq : e (SM.funMap g (fun i => e.symm (v i))) = SN.funMap g v := by
      rw [e.map_fun g]
      congr 1
      funext i
      exact e.apply_symm_apply (v i)
    rwa [heq] at hmem

private def isoRel {τ : FirstOrder.Language.{0, 0}} {M N : Type 0}
    [SM : τ.Structure M] [SN : τ.Structure N] (e : M ≃[τ] N) {DM : Set M} {DN : Set N}
    (hD : ∀ a : M, e a ∈ DN ↔ a ∈ DM)
    (hDM : @IsRelDomain τ M SM DM) (hDN : @IsRelDomain τ N SN DN) :
    @Language.Equiv τ DM DN (relStructure hDM) (relStructure hDN) := by
  letI : τ.Structure DM := relStructure hDM
  letI : τ.Structure DN := relStructure hDN
  exact
    { toEquiv :=
        { toFun := fun x => ⟨e x.val, (hD x.val).mpr x.property⟩
          invFun := fun y => ⟨e.symm y.val, (hD (e.symm y.val)).mp (by simp [y.property])⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
      map_fun' := fun {n} g v => Subtype.ext (e.map_fun g (fun i => (v i).val))
      map_rel' := fun {n} r v => e.map_rel r (fun i => (v i).val) }

/-! ### Section 3: Depth-stratified free join of two set-sized nice logics -/

private inductive JoinStep (κ : Cardinal.{0}) (τ : FirstOrder.Language.{0, 0})
    (R : FirstOrder.Language.{0, 0} → Type 0) : Type 0
  | keep : R τ → JoinStep κ τ R
  | neg : R τ → JoinStep κ τ R
  | conj : R τ → R τ → JoinStep κ τ R
  | exConst : R (addConst τ) → JoinStep κ τ R
  | relativize (S : ∀ n : ℕ, Set (τ.Functions n)) (hS : funcSetCard S < κ) :
      R (addConst τ) → R (funcSubLang τ S) → JoinStep κ τ R
  | substFunc (m : ℕ) :
      R (addConsts τ (m + 1)) → R (addFunc τ m) → JoinStep κ τ R
  | substUnary :
      R (addConst τ) → R (addUnaryRel τ) → JoinStep κ τ R

private def JoinAt (L₀ L₁ : NiceLogic) (κ : Cardinal.{0}) :
    ℕ → FirstOrder.Language.{0, 0} → Type 0
  | 0, τ => L₀.Sent τ ⊕ L₁.Sent τ
  | d + 1, τ => JoinStep κ τ (JoinAt L₀ L₁ κ d)

private abbrev JoinSent (L₀ L₁ : NiceLogic) (κ : Cardinal.{0})
    (τ : FirstOrder.Language.{0, 0}) : Type 0 :=
  Σ d : ℕ, JoinAt L₀ L₁ κ d τ

private def JoinAt.sat {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}} :
    ∀ {d : ℕ} {τ : FirstOrder.Language.{0, 0}}, JoinAt L₀ L₁ κ d τ →
      ∀ (M : Type 0) [Nonempty M] [τ.Structure M], Prop
  | 0, _, Sum.inl φ, M, _, _ => L₀.Sat M φ
  | 0, _, Sum.inr φ, M, _, _ => L₁.Sat M φ
  | _ + 1, _, .keep φ, M, _, _ => φ.sat M
  | _ + 1, _, .neg φ, M, _, _ => ¬ φ.sat M
  | _ + 1, _, .conj φ₁ φ₂, M, _, _ => φ₁.sat M ∧ φ₂.sat M
  | d + 1, τ, .exConst φ, M, hne, inst =>
      ∃ a : M, @JoinAt.sat L₀ L₁ κ d (addConst τ) φ M hne (@withConst τ M inst a)
  | d + 1, τ, .relativize S _ θ φ, M, hne, inst =>
      let D : Set M :=
        {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) θ M hne (@withConst τ M inst a)}
      ∃ hD : @IsRelDomain (funcSubLang τ S) M
          (@reductStructure _ _ (funcSubIncl τ S) M inst) D,
        @JoinAt.sat L₀ L₁ κ d (funcSubLang τ S) φ D hD.1.to_subtype
          (@relStructure (funcSubLang τ S) M
            (@reductStructure _ _ (funcSubIncl τ S) M inst) D hD)
  | d + 1, τ, .substFunc m χ φ, M, hne, inst =>
      ∃ hF : ∀ v : Fin m → M, ∃! y : M,
          @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ M hne
            (@withConsts τ M inst (m + 1) (Fin.snoc v y)),
        @JoinAt.sat L₀ L₁ κ d (addFunc τ m) φ M hne
          (@withFunc τ M inst m (fun v => Classical.choose (hF v)))
  | d + 1, τ, .substUnary φ ψ, M, hne, inst =>
      let A : Set M :=
        {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) φ M hne (@withConst τ M inst a)}
      @JoinAt.sat L₀ L₁ κ d (addUnaryRel τ) ψ M hne (@withUnaryRel τ M inst A)

private def JoinAt.raiseTo {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {τ : FirstOrder.Language.{0, 0}} :
    ∀ {d d' : ℕ}, d ≤ d' → JoinAt L₀ L₁ κ d τ → JoinAt L₀ L₁ κ d' τ
  | _, 0, h, φ => Nat.eq_zero_of_le_zero h ▸ φ
  | d, d' + 1, h, φ =>
      if hle : d ≤ d' then JoinStep.keep (φ.raiseTo hle)
      else (Nat.le_antisymm h (Nat.gt_of_not_le hle)) ▸ φ

private lemma JoinAt.sat_raiseTo {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {τ : FirstOrder.Language.{0, 0}} {d d' : ℕ} (h : d ≤ d')
    (φ : JoinAt L₀ L₁ κ d τ) (M : Type 0) [Nonempty M] [τ.Structure M] :
    (φ.raiseTo h).sat M ↔ φ.sat M := by
  induction d' with
  | zero =>
      obtain rfl : d = 0 := Nat.eq_zero_of_le_zero h
      rfl
  | succ d' ih =>
      by_cases hle : d ≤ d'
      · have hrt : φ.raiseTo h = JoinStep.keep (φ.raiseTo hle) := dif_pos hle
        rw [hrt]
        exact ih hle
      · obtain rfl : d = d' + 1 := Nat.le_antisymm h (Nat.gt_of_not_le hle)
        have hrt : φ.raiseTo h = φ := dif_neg hle
        rw [hrt]

private lemma substFunc_congr {m : ℕ} {M : Type 0}
    {P₁ P₂ : (Fin m → M) → M → Prop}
    {Q₁ Q₂ : ((Fin m → M) → M) → Prop}
    (hP : ∀ v y, P₁ v y ↔ P₂ v y) (hQ : ∀ F, Q₁ F ↔ Q₂ F) :
    (∃ hF : ∀ v, ∃! y, P₁ v y, Q₁ (fun v => Classical.choose (hF v))) ↔
    (∃ hF : ∀ v, ∃! y, P₂ v y, Q₂ (fun v => Classical.choose (hF v))) := by
  have heq : P₁ = P₂ := funext fun v => funext fun y => propext (hP v y)
  subst heq
  exact exists_congr fun hF => hQ _

private lemma relExist_congr {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {d : ℕ} {τ : FirstOrder.Language.{0, 0}} (φ : JoinAt L₀ L₁ κ d τ)
    {M : Type 0} (SM : τ.Structure M) {D₁ D₂ : Set M} (h : D₁ = D₂) :
    (∃ hD : @IsRelDomain τ M SM D₁,
      @JoinAt.sat L₀ L₁ κ d τ φ D₁ hD.1.to_subtype (@relStructure τ M SM D₁ hD)) ↔
    (∃ hD : @IsRelDomain τ M SM D₂,
      @JoinAt.sat L₀ L₁ κ d τ φ D₂ hD.1.to_subtype (@relStructure τ M SM D₂ hD)) := by
  subst h; rfl

private def JoinAt.map {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}} :
    ∀ {d : ℕ} {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ'), IsSymbolInjective f →
      JoinAt L₀ L₁ κ d τ → JoinAt L₀ L₁ κ d τ'
  | 0, _, _, f, hf, Sum.inl φ => Sum.inl (L₀.map f hf φ)
  | 0, _, _, f, hf, Sum.inr φ => Sum.inr (L₁.map f hf φ)
  | _ + 1, _, _, f, hf, .keep φ => .keep (φ.map f hf)
  | _ + 1, _, _, f, hf, .neg φ => .neg (φ.map f hf)
  | _ + 1, _, _, f, hf, .conj φ₁ φ₂ => .conj (φ₁.map f hf) (φ₂.map f hf)
  | _ + 1, _, _, f, hf, .exConst φ =>
      .exConst (φ.map (liftAddConst f) (liftAddConst_injective hf))
  | _ + 1, _, _, f, hf, .relativize S hS θ φ =>
      .relativize (mapFuncSet f S) ((funcSetCard_map_le f S).trans_lt hS)
        (θ.map (liftAddConst f) (liftAddConst_injective hf))
        (φ.map (liftFuncSub f S) (liftFuncSub_injective hf S))
  | _ + 1, _, _, f, hf, .substFunc m χ φ =>
      .substFunc m
        (χ.map (liftAddConsts (m + 1) f) (liftAddConsts_injective (m + 1) hf))
        (φ.map (liftAddFunc m f) (liftAddFunc_injective m hf))
  | _ + 1, _, _, f, hf, .substUnary φ ψ =>
      .substUnary
        (φ.map (liftAddConst f) (liftAddConst_injective hf))
        (ψ.map (liftAddUnaryRel f) (liftAddUnaryRel_injective hf))

private def JoinSent.sat {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {τ : FirstOrder.Language.{0, 0}} (φ : JoinSent L₀ L₁ κ τ)
    (M : Type 0) [Nonempty M] [τ.Structure M] : Prop :=
  φ.2.sat M

private def JoinSent.map {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ') (hf : IsSymbolInjective f)
    (φ : JoinSent L₀ L₁ κ τ) : JoinSent L₀ L₁ κ τ' :=
  ⟨φ.1, φ.2.map f hf⟩

private def JoinSent.mkConj {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {τ : FirstOrder.Language.{0, 0}} (φ₁ φ₂ : JoinSent L₀ L₁ κ τ) : JoinSent L₀ L₁ κ τ :=
  ⟨max φ₁.1 φ₂.1 + 1,
    .conj (φ₁.2.raiseTo (le_max_left _ _)) (φ₂.2.raiseTo (le_max_right _ _))⟩

private def JoinSent.mkRelativize {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {τ : FirstOrder.Language.{0, 0}} (S : ∀ n : ℕ, Set (τ.Functions n))
    (hS : funcSetCard S < κ) (θ : JoinSent L₀ L₁ κ (addConst τ))
    (φ : JoinSent L₀ L₁ κ (funcSubLang τ S)) : JoinSent L₀ L₁ κ τ :=
  ⟨max θ.1 φ.1 + 1,
    .relativize S hS (θ.2.raiseTo (le_max_left _ _)) (φ.2.raiseTo (le_max_right _ _))⟩

private def JoinSent.mkSubstFunc {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {τ : FirstOrder.Language.{0, 0}} (m : ℕ) (χ : JoinSent L₀ L₁ κ (addConsts τ (m + 1)))
    (φ : JoinSent L₀ L₁ κ (addFunc τ m)) : JoinSent L₀ L₁ κ τ :=
  ⟨max χ.1 φ.1 + 1,
    .substFunc m (χ.2.raiseTo (le_max_left _ _)) (φ.2.raiseTo (le_max_right _ _))⟩

private def JoinSent.mkSubstUnary {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {τ : FirstOrder.Language.{0, 0}} (φ : JoinSent L₀ L₁ κ (addConst τ))
    (ψ : JoinSent L₀ L₁ κ (addUnaryRel τ)) : JoinSent L₀ L₁ κ τ :=
  ⟨max φ.1 ψ.1 + 1,
    .substUnary (φ.2.raiseTo (le_max_left _ _)) (ψ.2.raiseTo (le_max_right _ _))⟩

private lemma JoinAt.sat_iso {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}} :
    ∀ {d : ℕ} {τ : FirstOrder.Language.{0, 0}} (φ : JoinAt L₀ L₁ κ d τ)
      {M N : Type 0} [Nonempty M] [Nonempty N] [τ.Structure M] [τ.Structure N],
      (M ≃[τ] N) → (φ.sat N ↔ φ.sat M)
  | 0, _, Sum.inl φ, _, _, _, _, _, _, e => L₀.sat_iso ⟨e⟩ φ
  | 0, _, Sum.inr φ, _, _, _, _, _, _, e => L₁.sat_iso ⟨e⟩ φ
  | _ + 1, _, .keep φ, _, _, _, _, _, _, e => φ.sat_iso e
  | _ + 1, _, .neg φ, _, _, _, _, _, _, e => not_congr (φ.sat_iso e)
  | _ + 1, _, .conj φ₁ φ₂, _, _, _, _, _, _, e => and_congr (φ₁.sat_iso e) (φ₂.sat_iso e)
  | d + 1, τ, .exConst φ, M, N, hM, hN, _, _, e => by
      simp only [JoinAt.sat]
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨e.symm b, ?_⟩
        have hiso := @JoinAt.sat_iso L₀ L₁ κ d (addConst τ) φ M N hM hN
          (withConst M (e.symm b)) (withConst N (e (e.symm b))) (isoWithConst e (e.symm b))
        rw [e.apply_symm_apply] at hiso
        exact hiso.mp hb
      · rintro ⟨a, ha⟩
        exact ⟨e a, (@JoinAt.sat_iso L₀ L₁ κ d (addConst τ) φ M N hM hN
          (withConst M a) (withConst N (e a)) (isoWithConst e a)).mpr ha⟩
  | d + 1, τ, .relativize S _ θ φ, M, N, hM, hN, _, _, e => by
      simp only [JoinAt.sat]
      let DM : Set M := {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) θ M hM (withConst M a)}
      let DN : Set N := {b : N | @JoinAt.sat L₀ L₁ κ d (addConst τ) θ N hN (withConst N b)}
      have hD : ∀ a : M, e a ∈ DN ↔ a ∈ DM := fun a =>
        @JoinAt.sat_iso L₀ L₁ κ d (addConst τ) θ M N hM hN
          (withConst M a) (withConst N (e a)) (isoWithConst e a)
      let eSub := isoReduct (funcSubIncl τ S) e
      have hDom := @isRelDomain_iso (funcSubLang τ S) M N
        (reductStructure (funcSubIncl τ S) M) (reductStructure (funcSubIncl τ S) N)
        eSub DM DN hD
      constructor
      · rintro ⟨hDN, hsat⟩
        have hDM := hDom.mp hDN
        have erel := @isoRel (funcSubLang τ S) M N
          (reductStructure (funcSubIncl τ S) M) (reductStructure (funcSubIncl τ S) N)
          eSub DM DN hD hDM hDN
        exact ⟨hDM, (@JoinAt.sat_iso L₀ L₁ κ d (funcSubLang τ S) φ DM DN
          hDM.1.to_subtype hDN.1.to_subtype
          (@relStructure (funcSubLang τ S) M (reductStructure (funcSubIncl τ S) M) DM hDM)
          (@relStructure (funcSubLang τ S) N (reductStructure (funcSubIncl τ S) N) DN hDN)
          erel).mp hsat⟩
      · rintro ⟨hDM, hsat⟩
        have hDN := hDom.mpr hDM
        have erel := @isoRel (funcSubLang τ S) M N
          (reductStructure (funcSubIncl τ S) M) (reductStructure (funcSubIncl τ S) N)
          eSub DM DN hD hDM hDN
        exact ⟨hDN, (@JoinAt.sat_iso L₀ L₁ κ d (funcSubLang τ S) φ DM DN
          hDM.1.to_subtype hDN.1.to_subtype
          (@relStructure (funcSubLang τ S) M (reductStructure (funcSubIncl τ S) M) DM hDM)
          (@relStructure (funcSubLang τ S) N (reductStructure (funcSubIncl τ S) N) DN hDN)
          erel).mpr hsat⟩
  | d + 1, τ, .substFunc m χ φ, M, N, hM, hN, _, _, e => by
      simp only [JoinAt.sat]
      have hχ : ∀ (v : Fin m → M) (y : M),
          @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ N hN
            (withConsts N (Fin.snoc (e ∘ v) (e y))) ↔
          @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ M hM
            (withConsts M (Fin.snoc v y)) := by
        intro v y
        have hsnoc : (e ∘ Fin.snoc v y : Fin (m + 1) → N) = Fin.snoc (e ∘ v) (e y) := by
          funext i
          exact Fin.lastCases (by simp) (fun j => by simp) i
        rw [← hsnoc]
        exact @JoinAt.sat_iso L₀ L₁ κ d (addConsts τ (m + 1)) χ M N hM hN
          (withConsts M (Fin.snoc v y)) (withConsts N (e ∘ Fin.snoc v y))
          (isoWithConsts e (Fin.snoc v y))
      have hEx :
          (∀ w : Fin m → N, ∃! z : N,
            @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ N hN
              (withConsts N (Fin.snoc w z))) ↔
          (∀ v : Fin m → M, ∃! y : M,
            @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ M hM
              (withConsts M (Fin.snoc v y))) := by
        constructor
        · intro hFN v
          rcases hFN (e ∘ v) with ⟨z, hz, hunique⟩
          refine ⟨e.symm z, (hχ v (e.symm z)).mp (by rwa [e.apply_symm_apply]), fun y hy => ?_⟩
          have := hunique (e y) ((hχ v y).mpr hy)
          simpa using congrArg e.symm this
        · intro hFM w
          rcases hFM (e.symm ∘ w) with ⟨y, hy, hunique⟩
          have hw : e ∘ (e.symm ∘ w) = w := by funext i; exact e.apply_symm_apply (w i)
          refine ⟨e y, ?_, fun z hz => ?_⟩
          · have := (hχ (e.symm ∘ w) y).mpr hy
            rwa [hw] at this
          · have hz' : @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ N hN
                (withConsts N (Fin.snoc (e ∘ (e.symm ∘ w)) (e (e.symm z)))) := by
              rwa [hw, e.apply_symm_apply]
            have := hunique (e.symm z) ((hχ (e.symm ∘ w) (e.symm z)).mp hz')
            simpa using congrArg e this
      have hFcomm : ∀ (hFM : ∀ v : Fin m → M, ∃! y : M,
            @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ M hM
              (withConsts M (Fin.snoc v y)))
          (hFN : ∀ w : Fin m → N, ∃! z : N,
            @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ N hN
              (withConsts N (Fin.snoc w z)))
          (v : Fin m → M),
          e (Classical.choose (hFM v)) = Classical.choose (hFN (e ∘ v)) := fun hFM hFN v =>
        (Classical.choose_spec (hFN (e ∘ v))).2 _
          ((hχ v _).mpr (Classical.choose_spec (hFM v)).1)
      constructor
      · rintro ⟨hFN, hsat⟩
        have hFM := hEx.mp hFN
        exact ⟨hFM, (@JoinAt.sat_iso L₀ L₁ κ d (addFunc τ m) φ M N hM hN
          (withFunc M _) (withFunc N _) (isoWithFunc e _ _ (hFcomm hFM hFN))).mp hsat⟩
      · rintro ⟨hFM, hsat⟩
        have hFN := hEx.mpr hFM
        exact ⟨hFN, (@JoinAt.sat_iso L₀ L₁ κ d (addFunc τ m) φ M N hM hN
          (withFunc M _) (withFunc N _) (isoWithFunc e _ _ (hFcomm hFM hFN))).mpr hsat⟩
  | d + 1, τ, .substUnary φ ψ, M, N, hM, hN, _, _, e => by
      simp only [JoinAt.sat]
      have hA : ∀ a : M,
          @JoinAt.sat L₀ L₁ κ d (addConst τ) φ N hN (withConst N (e a)) ↔
          @JoinAt.sat L₀ L₁ κ d (addConst τ) φ M hM (withConst M a) := fun a =>
        @JoinAt.sat_iso L₀ L₁ κ d (addConst τ) φ M N hM hN
          (withConst M a) (withConst N (e a)) (isoWithConst e a)
      exact @JoinAt.sat_iso L₀ L₁ κ d (addUnaryRel τ) ψ M N hM hN
        (withUnaryRel M _) (withUnaryRel N _) (isoWithUnaryRel e _ _ hA)

private lemma JoinAt.sat_map {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}} :
    ∀ {d : ℕ} {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ') (hf : IsSymbolInjective f)
      (φ : JoinAt L₀ L₁ κ d τ) (M : Type 0) [Nonempty M] [τ'.Structure M],
      (φ.map f hf).sat M ↔ @JoinAt.sat L₀ L₁ κ d τ φ M _ (reductStructure f M)
  | 0, _, _, f, hf, Sum.inl φ, M, _, _ => L₀.sat_map f hf M φ
  | 0, _, _, f, hf, Sum.inr φ, M, _, _ => L₁.sat_map f hf M φ
  | _ + 1, _, _, f, hf, .keep φ, M, _, _ => φ.sat_map f hf M
  | _ + 1, _, _, f, hf, .neg φ, M, _, _ => not_congr (φ.sat_map f hf M)
  | _ + 1, _, _, f, hf, .conj φ₁ φ₂, M, _, _ => and_congr (φ₁.sat_map f hf M) (φ₂.sat_map f hf M)
  | d + 1, τ, τ', f, hf, .exConst φ, M, hne, _ => by
      simp only [JoinAt.map, JoinAt.sat]
      refine exists_congr fun a => ?_
      have ih := @JoinAt.sat_map L₀ L₁ κ d (addConst τ) (addConst τ')
        (liftAddConst f) (liftAddConst_injective hf) φ M hne (withConst M a)
      rwa [reduct_withConst] at ih
  | d + 1, τ, τ', f, hf, .relativize S _ θ φ, M, hne, _ => by
      simp only [JoinAt.map, JoinAt.sat]
      have hD :
          {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ')
            (θ.map (liftAddConst f) (liftAddConst_injective hf)) M hne (withConst M a)} =
          {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) θ M hne
            (@withConst τ M (reductStructure f M) a)} := by
        ext a
        have ih := @JoinAt.sat_map L₀ L₁ κ d (addConst τ) (addConst τ')
          (liftAddConst f) (liftAddConst_injective hf) θ M hne (withConst M a)
        rwa [reduct_withConst] at ih
      set D : Set M := {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) θ M hne
        (@withConst τ M (reductStructure f M) a)}
      let SM₁ := reductStructure (funcSubIncl τ' (mapFuncSet f S)) M
      let SM₂ := @reductStructure _ _ (funcSubIncl τ S) M (reductStructure f M)
      refine (relExist_congr (φ.map (liftFuncSub f S) (liftFuncSub_injective hf S))
        SM₁ hD).trans ?_
      have hDom := isRelDomain_funcSub_map f S M D
      have hbody : ∀ (hD₁ : @IsRelDomain _ M SM₁ D) (hD₂ : @IsRelDomain _ M SM₂ D),
          @JoinAt.sat L₀ L₁ κ d _ (φ.map (liftFuncSub f S) (liftFuncSub_injective hf S)) D
            hD₁.1.to_subtype (@relStructure _ M SM₁ D hD₁) ↔
          @JoinAt.sat L₀ L₁ κ d _ φ D hD₂.1.to_subtype (@relStructure _ M SM₂ D hD₂) := by
        intro hD₁ hD₂
        have ih := @JoinAt.sat_map L₀ L₁ κ d (funcSubLang τ S)
          (funcSubLang τ' (mapFuncSet f S)) (liftFuncSub f S) (liftFuncSub_injective hf S) φ D
          hD₁.1.to_subtype (@relStructure _ M SM₁ D hD₁)
        have hstr : @reductStructure _ _ (liftFuncSub f S) D (@relStructure _ M SM₁ D hD₁) =
            @relStructure _ M SM₂ D hD₂ := struct_eq _ _ (fun _ _ => rfl) (fun _ _ => rfl)
        have hhne : hD₁.1.to_subtype = hD₂.1.to_subtype := Subsingleton.elim _ _
        rwa [hstr, hhne] at ih
      exact ⟨fun ⟨hD₁, hs⟩ => ⟨hDom.mp hD₁, (hbody hD₁ (hDom.mp hD₁)).mp hs⟩,
        fun ⟨hD₂, hs⟩ => ⟨hDom.mpr hD₂, (hbody (hDom.mpr hD₂) hD₂).mpr hs⟩⟩
  | d + 1, τ, τ', f, hf, .substFunc m χ φ, M, hne, _ => by
      simp only [JoinAt.map, JoinAt.sat]
      have hχ : ∀ (v : Fin m → M) (y : M),
          @JoinAt.sat L₀ L₁ κ d (addConsts τ' (m + 1))
            (χ.map (liftAddConsts (m + 1) f) (liftAddConsts_injective (m + 1) hf)) M hne
            (withConsts M (Fin.snoc v y)) ↔
          @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ M hne
            (@withConsts τ M (reductStructure f M) (m + 1) (Fin.snoc v y)) := by
        intro v y
        have ih := @JoinAt.sat_map L₀ L₁ κ d (addConsts τ (m + 1)) (addConsts τ' (m + 1))
          (liftAddConsts (m + 1) f) (liftAddConsts_injective (m + 1) hf) χ M hne
          (withConsts M (Fin.snoc v y))
        rwa [reduct_withConsts] at ih
      refine substFunc_congr
        (Q₁ := fun F => @JoinAt.sat L₀ L₁ κ d (addFunc τ' m)
          (φ.map (liftAddFunc m f) (liftAddFunc_injective m hf)) M hne (withFunc M F))
        (Q₂ := fun F => @JoinAt.sat L₀ L₁ κ d (addFunc τ m) φ M hne
          (@withFunc τ M (reductStructure f M) m F)) hχ fun F => ?_
      have ih := @JoinAt.sat_map L₀ L₁ κ d (addFunc τ m) (addFunc τ' m)
        (liftAddFunc m f) (liftAddFunc_injective m hf) φ M hne (withFunc M F)
      rwa [reduct_withFunc] at ih
  | d + 1, τ, τ', f, hf, .substUnary φ ψ, M, hne, _ => by
      simp only [JoinAt.map, JoinAt.sat]
      have hA :
          {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ')
            (φ.map (liftAddConst f) (liftAddConst_injective hf)) M hne (withConst M a)} =
          {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) φ M hne
            (@withConst τ M (reductStructure f M) a)} := by
        ext a
        have ih := @JoinAt.sat_map L₀ L₁ κ d (addConst τ) (addConst τ')
          (liftAddConst f) (liftAddConst_injective hf) φ M hne (withConst M a)
        rwa [reduct_withConst] at ih
      set A : Set M := {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) φ M hne
        (@withConst τ M (reductStructure f M) a)}
      rw [hA]
      have ih := @JoinAt.sat_map L₀ L₁ κ d (addUnaryRel τ) (addUnaryRel τ')
        (liftAddUnaryRel f) (liftAddUnaryRel_injective hf) ψ M hne (withUnaryRel M A)
      rwa [reduct_withUnaryRel] at ih

private lemma JoinSent.sat_map {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ') (hf : IsSymbolInjective f)
    (φ : JoinSent L₀ L₁ κ τ) (M : Type 0) [Nonempty M] [τ'.Structure M] :
    (φ.map f hf).sat M ↔ @JoinSent.sat L₀ L₁ κ τ φ M _ (reductStructure f M) :=
  φ.2.sat_map f hf M

/-! ### Section 4: Bounded occurrence cardinal of `JoinSent` -/

private structure SymSub (τ : FirstOrder.Language.{0, 0}) : Type 0 where
  funcs : ∀ n : ℕ, Set (τ.Functions n)
  rels : ∀ n : ℕ, Set (τ.Relations n)

private def SymSub.le {τ : FirstOrder.Language.{0, 0}} (W₁ W₂ : SymSub τ) : Prop :=
  (∀ n, W₁.funcs n ⊆ W₂.funcs n) ∧ (∀ n, W₁.rels n ⊆ W₂.rels n)

private def SymSub.union {τ : FirstOrder.Language.{0, 0}} (W₁ W₂ : SymSub τ) : SymSub τ :=
  ⟨fun n => W₁.funcs n ∪ W₂.funcs n, fun n => W₁.rels n ∪ W₂.rels n⟩

private lemma SymSub.le_union_left {τ : FirstOrder.Language.{0, 0}} (W₁ W₂ : SymSub τ) :
    W₁.le (W₁.union W₂) :=
  ⟨fun _ => Set.subset_union_left, fun _ => Set.subset_union_left⟩

private lemma SymSub.le_union_right {τ : FirstOrder.Language.{0, 0}} (W₁ W₂ : SymSub τ) :
    W₂.le (W₁.union W₂) :=
  ⟨fun _ => Set.subset_union_right, fun _ => Set.subset_union_right⟩

private def subLang (τ : FirstOrder.Language.{0, 0}) (W : SymSub τ) :
    FirstOrder.Language.{0, 0} :=
  ⟨fun n => {g : τ.Functions n // g ∈ W.funcs n},
    fun n => {r : τ.Relations n // r ∈ W.rels n}⟩

private def subIncl (τ : FirstOrder.Language.{0, 0}) (W : SymSub τ) : subLang τ W →ᴸ τ where
  onFunction _ g := g.val
  onRelation _ r := r.val

private lemma subIncl_injective (τ : FirstOrder.Language.{0, 0}) (W : SymSub τ) :
    IsSymbolInjective (subIncl τ W) :=
  ⟨fun _ _ _ h => Subtype.ext h, fun _ _ _ h => Subtype.ext h⟩

private def subStep {τ : FirstOrder.Language.{0, 0}} {W₁ W₂ : SymSub τ} (h : W₁.le W₂) :
    subLang τ W₁ →ᴸ subLang τ W₂ where
  onFunction _ g := ⟨g.val, h.1 _ g.property⟩
  onRelation _ r := ⟨r.val, h.2 _ r.property⟩

private lemma subStep_injective {τ : FirstOrder.Language.{0, 0}} {W₁ W₂ : SymSub τ}
    (h : W₁.le W₂) : IsSymbolInjective (subStep h) :=
  ⟨fun _ a b he => by cases a; cases b; cases he; rfl,
    fun _ a b he => by cases a; cases b; cases he; rfl⟩

private lemma symbolCard_union_lt {τ : FirstOrder.Language.{0, 0}} {κ : Cardinal.{0}}
    (hinf : ℵ₀ ≤ κ) {W₁ W₂ : SymSub τ}
    (h₁ : symbolCard (subLang τ W₁) < κ) (h₂ : symbolCard (subLang τ W₂) < κ) :
    symbolCard (subLang τ (W₁.union W₂)) < κ := by
  have hle : symbolCard (subLang τ (W₁.union W₂)) ≤
      symbolCard (subLang τ W₁) + symbolCard (subLang τ W₂) := by
    unfold symbolCard subLang SymSub.union
    have hf : Cardinal.sum (fun n : ℕ => #(↑(W₁.funcs n ∪ W₂.funcs n))) ≤
        Cardinal.sum (fun n : ℕ => #(↑(W₁.funcs n))) +
          Cardinal.sum (fun n : ℕ => #(↑(W₂.funcs n))) := by
      rw [← Cardinal.sum_add_distrib']
      exact Cardinal.sum_le_sum _ _ fun n => Cardinal.mk_union_le _ _
    have hr : Cardinal.sum (fun n : ℕ => #(↑(W₁.rels n ∪ W₂.rels n))) ≤
        Cardinal.sum (fun n : ℕ => #(↑(W₁.rels n))) +
          Cardinal.sum (fun n : ℕ => #(↑(W₂.rels n))) := by
      rw [← Cardinal.sum_add_distrib']
      exact Cardinal.sum_le_sum _ _ fun n => Cardinal.mk_union_le _ _
    calc _ ≤ (Cardinal.sum (fun n => #(↑(W₁.funcs n))) +
              Cardinal.sum (fun n => #(↑(W₂.funcs n)))) +
            (Cardinal.sum (fun n => #(↑(W₁.rels n))) +
              Cardinal.sum (fun n => #(↑(W₂.rels n)))) := add_le_add hf hr
      _ = _ := by ac_rfl
  exact hle.trans_lt (Cardinal.add_lt_of_lt hinf h₁ h₂)

private def HasSmallOcc {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    {d : ℕ} {τ : FirstOrder.Language.{0, 0}} (φ : JoinAt L₀ L₁ κ d τ) : Prop :=
  ∃ (W : SymSub τ) (φ₀ : JoinSent L₀ L₁ κ (subLang τ W)),
    symbolCard (subLang τ W) < κ ∧
      ∀ (M : Type 0) [Nonempty M] [τ.Structure M],
        φ.sat M ↔ (φ₀.map (subIncl τ W) (subIncl_injective τ W)).sat M

private lemma range_occ {τ₀ τ : FirstOrder.Language.{0, 0}} {κ : Cardinal.{0}}
    (f : τ₀ →ᴸ τ) (hf : IsSymbolInjective f) (hcard : symbolCard τ₀ < κ) :
    ∃ (W : SymSub τ) (g : τ₀ →ᴸ subLang τ W),
      IsSymbolInjective g ∧ symbolCard (subLang τ W) < κ ∧
        ∀ (M : Type 0) [τ.Structure M],
          @reductStructure _ _ g M (reductStructure (subIncl τ W) M) = reductStructure f M := by
  let W : SymSub τ :=
    ⟨fun n => Set.range (f.onFunction (n := n)), fun n => Set.range (f.onRelation (n := n))⟩
  let g : τ₀ →ᴸ subLang τ W :=
    { onFunction := fun _ x => ⟨f.onFunction x, ⟨x, rfl⟩⟩
      onRelation := fun _ r => ⟨f.onRelation r, ⟨r, rfl⟩⟩ }
  have hg : IsSymbolInjective g :=
    ⟨fun n _ _ h => hf.1 n (congrArg Subtype.val h),
      fun n _ _ h => hf.2 n (congrArg Subtype.val h)⟩
  have hle : symbolCard (subLang τ W) ≤ symbolCard τ₀ :=
    add_le_add
      (Cardinal.sum_le_sum _ _ fun _ => Cardinal.mk_range_le)
      (Cardinal.sum_le_sum _ _ fun _ => Cardinal.mk_range_le)
  exact ⟨W, g, hg, hle.trans_lt hcard, fun _ _ => rfl⟩

private lemma pullSub_card_le {τ τ' : FirstOrder.Language.{0, 0}} (i : τ →ᴸ τ')
    (hi : IsSymbolInjective i) (W : SymSub τ') :
    symbolCard (subLang τ ⟨fun n => i.onFunction (n := n) ⁻¹' W.funcs n,
      fun n => i.onRelation (n := n) ⁻¹' W.rels n⟩) ≤ symbolCard (subLang τ' W) :=
  add_le_add
    (Cardinal.sum_le_sum _ _ fun n => Cardinal.mk_le_of_injective
      (f := fun x => (⟨i.onFunction x.val, x.property⟩ : {g // g ∈ W.funcs n}))
      fun _ _ h => Subtype.ext (hi.1 n (congrArg Subtype.val h)))
    (Cardinal.sum_le_sum _ _ fun n => Cardinal.mk_le_of_injective
      (f := fun x => (⟨i.onRelation x.val, x.property⟩ : {r // r ∈ W.rels n}))
      fun _ _ h => Subtype.ext (hi.2 n (congrArg Subtype.val h)))

private lemma JoinAt.hasSmallOcc {L₀ L₁ : NiceLogic} {κ : Cardinal.{0}}
    (hinf : ℵ₀ ≤ κ)
    (hocc₀ : ∀ (τ : FirstOrder.Language.{0, 0}) (φ : L₀.Sent τ),
      ∃ (τ₀ : FirstOrder.Language.{0, 0}) (f : τ₀ →ᴸ τ)
        (hf : IsSymbolInjective f) (φ₀ : L₀.Sent τ₀),
        symbolCard τ₀ < κ ∧
          ∀ (M : Type 0) [Nonempty M] [τ.Structure M], L₀.Sat M φ ↔ L₀.Sat M (L₀.map f hf φ₀))
    (hocc₁ : ∀ (τ : FirstOrder.Language.{0, 0}) (φ : L₁.Sent τ),
      ∃ (τ₀ : FirstOrder.Language.{0, 0}) (f : τ₀ →ᴸ τ)
        (hf : IsSymbolInjective f) (φ₀ : L₁.Sent τ₀),
        symbolCard τ₀ < κ ∧
          ∀ (M : Type 0) [Nonempty M] [τ.Structure M], L₁.Sat M φ ↔ L₁.Sat M (L₁.map f hf φ₀)) :
    ∀ {d : ℕ} {τ : FirstOrder.Language.{0, 0}} (φ : JoinAt L₀ L₁ κ d τ), HasSmallOcc φ
  | 0, τ, Sum.inl φ => by
      obtain ⟨τ₀, f, hf, φ₀, hcard, hsat⟩ := hocc₀ τ φ
      obtain ⟨W, g, hg, hW, hred⟩ := range_occ f hf hcard
      refine ⟨W, ⟨0, Sum.inl (L₀.map g hg φ₀)⟩, hW, fun M _ _ => ?_⟩
      change L₀.Sat M φ ↔ L₀.Sat M (L₀.map _ _ (L₀.map g hg φ₀))
      rw [hsat M, L₀.sat_map, L₀.sat_map, L₀.sat_map, hred M]
  | 0, τ, Sum.inr φ => by
      obtain ⟨τ₀, f, hf, φ₀, hcard, hsat⟩ := hocc₁ τ φ
      obtain ⟨W, g, hg, hW, hred⟩ := range_occ f hf hcard
      refine ⟨W, ⟨0, Sum.inr (L₁.map g hg φ₀)⟩, hW, fun M _ _ => ?_⟩
      change L₁.Sat M φ ↔ L₁.Sat M (L₁.map _ _ (L₁.map g hg φ₀))
      rw [hsat M, L₁.sat_map, L₁.sat_map, L₁.sat_map, hred M]
  | _ + 1, _, .keep φ => φ.hasSmallOcc hinf hocc₀ hocc₁
  | _ + 1, _, .neg φ => by
      obtain ⟨W, φ₀, hW, hsat⟩ := φ.hasSmallOcc hinf hocc₀ hocc₁
      exact ⟨W, ⟨φ₀.1 + 1, .neg φ₀.2⟩, hW, fun M _ _ => not_congr (hsat M)⟩
  | _ + 1, τ, .conj φ₁ φ₂ => by
      obtain ⟨W₁, ψ₁, hW₁, hs₁⟩ := φ₁.hasSmallOcc hinf hocc₀ hocc₁
      obtain ⟨W₂, ψ₂, hW₂, hs₂⟩ := φ₂.hasSmallOcc hinf hocc₀ hocc₁
      let W := W₁.union W₂
      let ψ₁' := ψ₁.map (subStep (W₁.le_union_left W₂)) (subStep_injective _)
      let ψ₂' := ψ₂.map (subStep (W₁.le_union_right W₂)) (subStep_injective _)
      refine ⟨W, JoinSent.mkConj ψ₁' ψ₂', symbolCard_union_lt hinf hW₁ hW₂, fun M hne _ => ?_⟩
      rw [JoinSent.sat_map]
      let MW : (subLang τ W).Structure M := reductStructure (subIncl τ W) M
      change (φ₁.sat M ∧ φ₂.sat M) ↔
        @JoinAt.sat L₀ L₁ κ _ (subLang τ W) (ψ₁'.2.raiseTo _) M hne MW ∧
        @JoinAt.sat L₀ L₁ κ _ (subLang τ W) (ψ₂'.2.raiseTo _) M hne MW
      rw [@JoinAt.sat_raiseTo L₀ L₁ κ (subLang τ W) _ _ _ ψ₁'.2 M hne MW,
        @JoinAt.sat_raiseTo L₀ L₁ κ (subLang τ W) _ _ _ ψ₂'.2 M hne MW,
        hs₁ M, hs₂ M, JoinSent.sat_map, JoinSent.sat_map]
      exact and_congr
        (@JoinSent.sat_map L₀ L₁ κ _ _ _ (subStep_injective _) ψ₁ M hne MW).symm
        (@JoinSent.sat_map L₀ L₁ κ _ _ _ (subStep_injective _) ψ₂ M hne MW).symm
  | d + 1, τ, .exConst φ => by
      obtain ⟨Wc, φ₀, hWc, hsat⟩ := φ.hasSmallOcc hinf hocc₀ hocc₁
      let inc : τ →ᴸ addConst τ := { onFunction := fun _ => Sum.inl, onRelation := fun _ => id }
      have hinc : IsSymbolInjective inc := ⟨fun _ _ _ h => Sum.inl.inj h, fun _ _ _ h => h⟩
      let W : SymSub τ := ⟨fun n => Sum.inl ⁻¹' Wc.funcs n, Wc.rels⟩
      have hW : symbolCard (subLang τ W) < κ := (pullSub_card_le inc hinc Wc).trans_lt hWc
      let j : subLang (addConst τ) Wc →ᴸ addConst (subLang τ W) :=
        { onFunction := fun _ x => match x.val, x.property with
            | Sum.inl g, hg => Sum.inl ⟨g, hg⟩
            | Sum.inr c, _ => Sum.inr c
          onRelation := fun _ r => ⟨r.val, r.property⟩ }
      have hj : IsSymbolInjective j := by
        refine ⟨fun _ a b h => Subtype.ext ?_,
          fun _ a b h => by cases a; cases b; cases h; rfl⟩
        rcases a with ⟨fa, _⟩; rcases b with ⟨fb, _⟩
        cases fa <;> cases fb
        · exact congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      refine ⟨W, ⟨φ₀.1 + 1, .exConst (φ₀.2.map j hj)⟩, hW, fun M hne _ => ?_⟩
      simp only [JoinAt.sat]
      rw [JoinSent.sat_map]
      simp only [JoinSent.sat, JoinAt.sat]
      refine exists_congr fun a => ?_
      rw [@hsat M hne (withConst M a),
        @JoinSent.sat_map L₀ L₁ κ _ _ _ _ φ₀ M hne (withConst M a)]
      have h1 := @JoinAt.sat_map L₀ L₁ κ φ₀.1 _ _ j hj φ₀.2 M hne
        (@withConst (subLang τ W) M (reductStructure (subIncl τ W) M) a)
      rw [h1]
      have hstr : @reductStructure _ _ j M
          (@withConst (subLang τ W) M (reductStructure (subIncl τ W) M) a) =
          @reductStructure _ _ (subIncl (addConst τ) Wc) M (withConst M a) := by
        refine struct_eq _ _ (fun g _ => ?_) (fun _ _ => rfl)
        rcases g with ⟨fg, _⟩
        cases fg with
        | inl _ => rfl
        | inr c => cases c; rfl
      rw [hstr]; rfl
  | d + 1, τ, .relativize S hS θ φ => by
      obtain ⟨Wc, θ₀, hWc, hsθ⟩ := θ.hasSmallOcc hinf hocc₀ hocc₁
      obtain ⟨Wf, φ₀, hWf, hsφ⟩ := φ.hasSmallOcc hinf hocc₀ hocc₁
      let inc : τ →ᴸ addConst τ := { onFunction := fun _ => Sum.inl, onRelation := fun _ => id }
      have hinc : IsSymbolInjective inc := ⟨fun _ _ _ h => Sum.inl.inj h, fun _ _ _ h => h⟩
      let W₁ : SymSub τ := ⟨fun n => Sum.inl ⁻¹' Wc.funcs n, Wc.rels⟩
      have hW₁ : symbolCard (subLang τ W₁) < κ := (pullSub_card_le inc hinc Wc).trans_lt hWc
      let W₂ : SymSub τ := ⟨S, Wf.rels⟩
      have hW₂ : symbolCard (subLang τ W₂) < κ :=
        Cardinal.add_lt_of_lt hinf hS ((le_add_left le_rfl).trans_lt hWf)
      let W := W₁.union W₂
      have hW : symbolCard (subLang τ W) < κ := symbolCard_union_lt hinf hW₁ hW₂
      let jθ : subLang (addConst τ) Wc →ᴸ addConst (subLang τ W) :=
        { onFunction := fun _ x => match x.val, x.property with
            | Sum.inl g, hg => Sum.inl ⟨g, Or.inl hg⟩
            | Sum.inr c, _ => Sum.inr c
          onRelation := fun _ r => ⟨r.val, Or.inl r.property⟩ }
      have hjθ : IsSymbolInjective jθ := by
        refine ⟨fun _ a b h => Subtype.ext ?_,
          fun _ a b h => by cases a; cases b; cases h; rfl⟩
        rcases a with ⟨fa, _⟩; rcases b with ⟨fb, _⟩
        cases fa <;> cases fb
        · exact congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      let S₀ : ∀ n : ℕ, Set ((subLang τ W).Functions n) := fun n => {x | x.val ∈ S n}
      have hS₀ : funcSetCard S₀ < κ :=
        (Cardinal.sum_le_sum _ _ fun n => Cardinal.mk_le_of_injective
          (f := fun x : S₀ n => (⟨x.val.val, x.property⟩ : S n))
          fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl).trans_lt hS
      let jφ : subLang (funcSubLang τ S) Wf →ᴸ funcSubLang (subLang τ W) S₀ :=
        { onFunction := fun _ x => ⟨⟨x.val.val, Or.inr x.val.property⟩, x.val.property⟩
          onRelation := fun _ r => ⟨r.val, Or.inr r.property⟩ }
      have hjφ : IsSymbolInjective jφ :=
        ⟨fun _ ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl,
          fun _ a b h => by cases a; cases b; cases h; rfl⟩
      refine ⟨W, JoinSent.mkRelativize S₀ hS₀ (θ₀.map jθ hjθ) (φ₀.map jφ hjφ), hW,
        fun M hne _ => ?_⟩
      rw [JoinSent.sat_map]
      let MW : (subLang τ W).Structure M := reductStructure (subIncl τ W) M
      have hD :
          {a : M | @JoinAt.sat L₀ L₁ κ (max θ₀.1 φ₀.1) (addConst (subLang τ W))
            ((θ₀.2.map jθ hjθ).raiseTo (le_max_left θ₀.1 φ₀.1)) M hne
            (@withConst (subLang τ W) M MW a)} =
          {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) θ M hne (withConst M a)} := by
        ext a
        refine (@JoinAt.sat_raiseTo L₀ L₁ κ (addConst (subLang τ W)) _ _ _ _ M hne
          (@withConst (subLang τ W) M MW a)).trans ?_
        refine (@JoinAt.sat_map L₀ L₁ κ θ₀.1 _ _ jθ hjθ θ₀.2 M hne
          (@withConst (subLang τ W) M MW a)).trans (Iff.trans ?_
            ((@hsθ M hne (withConst M a)).trans
              (@JoinSent.sat_map L₀ L₁ κ _ _ _ _ θ₀ M hne (withConst M a))).symm)
        have hstr : @reductStructure _ _ jθ M (@withConst (subLang τ W) M MW a) =
            @reductStructure _ _ (subIncl (addConst τ) Wc) M (withConst M a) := by
          refine struct_eq _ _ (fun g _ => ?_) (fun _ _ => rfl)
          rcases g with ⟨fg, _⟩
          cases fg with
          | inl _ => rfl
          | inr c => cases c; rfl
        rw [hstr]; rfl
      set D : Set M := {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) θ M hne (withConst M a)}
      let SM₁ := reductStructure (funcSubIncl τ S) M
      let SM₂ := @reductStructure _ _ (funcSubIncl (subLang τ W) S₀) M MW
      refine Iff.trans ?_
        (relExist_congr ((φ₀.2.map jφ hjφ).raiseTo (le_max_right θ₀.1 φ₀.1)) SM₂ hD).symm
      have hDom : @IsRelDomain _ M SM₁ D ↔ @IsRelDomain _ M SM₂ D :=
        ⟨fun ⟨hd, hcl⟩ => ⟨hd, fun n g v hv => hcl n ⟨g.val.val, g.property⟩ v hv⟩,
          fun ⟨hd, hcl⟩ => ⟨hd, fun n g v hv =>
            hcl n ⟨⟨g.val, Or.inr g.property⟩, g.property⟩ v hv⟩⟩
      have hbody : ∀ (hD₁ : @IsRelDomain _ M SM₁ D) (hD₂ : @IsRelDomain _ M SM₂ D),
          @JoinAt.sat L₀ L₁ κ d _ φ D hD₁.1.to_subtype (@relStructure _ M SM₁ D hD₁) ↔
          @JoinAt.sat L₀ L₁ κ (max θ₀.1 φ₀.1) _
            ((φ₀.2.map jφ hjφ).raiseTo (le_max_right θ₀.1 φ₀.1)) D
            hD₂.1.to_subtype (@relStructure _ M SM₂ D hD₂) := by
        intro hD₁ hD₂
        let RD₁ := @relStructure _ M SM₁ D hD₁
        let RD₂ := @relStructure _ M SM₂ D hD₂
        rw [@JoinAt.sat_raiseTo L₀ L₁ κ _ _ _ _ _ D hD₂.1.to_subtype RD₂,
          @JoinAt.sat_map L₀ L₁ κ φ₀.1 _ _ jφ hjφ φ₀.2 D hD₂.1.to_subtype RD₂,
          @hsφ D hD₁.1.to_subtype RD₁,
          @JoinSent.sat_map L₀ L₁ κ _ _ _ _ φ₀ D hD₁.1.to_subtype RD₁]
        have hstr : @reductStructure _ _ jφ D RD₂ =
            @reductStructure _ _ (subIncl (funcSubLang τ S) Wf) D RD₁ :=
          struct_eq _ _ (fun _ _ => rfl) (fun _ _ => rfl)
        have hhne : hD₂.1.to_subtype = hD₁.1.to_subtype := Subsingleton.elim _ _
        rw [hstr, hhne]; rfl
      exact ⟨fun ⟨hD₁, hs⟩ => ⟨hDom.mp hD₁, (hbody hD₁ (hDom.mp hD₁)).mp hs⟩,
        fun ⟨hD₂, hs⟩ => ⟨hDom.mpr hD₂, (hbody (hDom.mpr hD₂) hD₂).mpr hs⟩⟩
  | d + 1, τ, .substFunc m χ φ => by
      obtain ⟨Wχ, χ₀, hWχ, hsχ⟩ := χ.hasSmallOcc hinf hocc₀ hocc₁
      obtain ⟨Wφ, φ₀, hWφ, hsφ⟩ := φ.hasSmallOcc hinf hocc₀ hocc₁
      let inc₁ : τ →ᴸ addConsts τ (m + 1) :=
        { onFunction := fun _ => Sum.inl, onRelation := fun _ => id }
      have hinc₁ : IsSymbolInjective inc₁ := ⟨fun _ _ _ h => Sum.inl.inj h, fun _ _ _ h => h⟩
      let inc₂ : τ →ᴸ addFunc τ m :=
        { onFunction := fun _ => Sum.inl, onRelation := fun _ => id }
      have hinc₂ : IsSymbolInjective inc₂ := ⟨fun _ _ _ h => Sum.inl.inj h, fun _ _ _ h => h⟩
      let W₁ : SymSub τ := ⟨fun n => Sum.inl ⁻¹' Wχ.funcs n, Wχ.rels⟩
      let W₂ : SymSub τ := ⟨fun n => Sum.inl ⁻¹' Wφ.funcs n, Wφ.rels⟩
      let W := W₁.union W₂
      have hW : symbolCard (subLang τ W) < κ :=
        symbolCard_union_lt hinf
          ((pullSub_card_le inc₁ hinc₁ Wχ).trans_lt hWχ)
          ((pullSub_card_le inc₂ hinc₂ Wφ).trans_lt hWφ)
      let jχ : subLang (addConsts τ (m + 1)) Wχ →ᴸ addConsts (subLang τ W) (m + 1) :=
        { onFunction := fun _ x => match x.val, x.property with
            | Sum.inl g, hg => Sum.inl ⟨g, Or.inl hg⟩
            | Sum.inr c, _ => Sum.inr c
          onRelation := fun _ r => ⟨r.val, Or.inl r.property⟩ }
      have hjχ : IsSymbolInjective jχ := by
        refine ⟨fun _ a b h => Subtype.ext ?_,
          fun _ a b h => by cases a; cases b; cases h; rfl⟩
        rcases a with ⟨fa, _⟩; rcases b with ⟨fb, _⟩
        cases fa <;> cases fb
        · exact congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      let jφ : subLang (addFunc τ m) Wφ →ᴸ addFunc (subLang τ W) m :=
        { onFunction := fun _ x => match x.val, x.property with
            | Sum.inl g, hg => Sum.inl ⟨g, Or.inr hg⟩
            | Sum.inr c, _ => Sum.inr c
          onRelation := fun _ r => ⟨r.val, Or.inr r.property⟩ }
      have hjφ : IsSymbolInjective jφ := by
        refine ⟨fun _ a b h => Subtype.ext ?_,
          fun _ a b h => by cases a; cases b; cases h; rfl⟩
        rcases a with ⟨fa, _⟩; rcases b with ⟨fb, _⟩
        cases fa <;> cases fb
        · exact congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      refine ⟨W, JoinSent.mkSubstFunc m (χ₀.map jχ hjχ) (φ₀.map jφ hjφ), hW, fun M hne _ => ?_⟩
      rw [JoinSent.sat_map]
      let MW : (subLang τ W).Structure M := reductStructure (subIncl τ W) M
      have hχeq : ∀ (v : Fin m → M) (y : M),
          @JoinAt.sat L₀ L₁ κ d (addConsts τ (m + 1)) χ M hne
            (withConsts M (Fin.snoc v y)) ↔
          @JoinAt.sat L₀ L₁ κ (max χ₀.1 φ₀.1) (addConsts (subLang τ W) (m + 1))
            ((χ₀.2.map jχ hjχ).raiseTo (le_max_left χ₀.1 φ₀.1)) M hne
            (@withConsts (subLang τ W) M MW (m + 1) (Fin.snoc v y)) := by
        intro v y
        rw [@JoinAt.sat_raiseTo L₀ L₁ κ (addConsts (subLang τ W) (m + 1)) _ _ _ _ M hne
            (@withConsts (subLang τ W) M MW (m + 1) (Fin.snoc v y)),
          @JoinAt.sat_map L₀ L₁ κ χ₀.1 _ _ jχ hjχ χ₀.2 M hne
            (@withConsts (subLang τ W) M MW (m + 1) (Fin.snoc v y)),
          @hsχ M hne (withConsts M (Fin.snoc v y)),
          @JoinSent.sat_map L₀ L₁ κ _ _ _ _ χ₀ M hne (withConsts M (Fin.snoc v y))]
        have hstr : @reductStructure _ _ jχ M
            (@withConsts (subLang τ W) M MW (m + 1) (Fin.snoc v y)) =
            @reductStructure _ _ (subIncl (addConsts τ (m + 1)) Wχ) M
              (withConsts M (Fin.snoc v y)) := by
          refine struct_eq _ _ (fun g _ => ?_) (fun _ _ => rfl)
          rcases g with ⟨fg, _⟩
          cases fg with
          | inl _ => rfl
          | inr c => cases c; rfl
        rw [hstr]; rfl
      refine substFunc_congr
        (Q₁ := fun F => @JoinAt.sat L₀ L₁ κ d (addFunc τ m) φ M hne (withFunc M F))
        (Q₂ := fun F => @JoinAt.sat L₀ L₁ κ (max χ₀.1 φ₀.1) (addFunc (subLang τ W) m)
          ((φ₀.2.map jφ hjφ).raiseTo (le_max_right χ₀.1 φ₀.1)) M hne
          (@withFunc (subLang τ W) M MW m F)) hχeq fun F => ?_
      rw [@JoinAt.sat_raiseTo L₀ L₁ κ (addFunc (subLang τ W) m) _ _ _ _ M hne
          (@withFunc (subLang τ W) M MW m F),
        @JoinAt.sat_map L₀ L₁ κ φ₀.1 _ _ jφ hjφ φ₀.2 M hne (@withFunc (subLang τ W) M MW m F),
        @hsφ M hne (withFunc M F),
        @JoinSent.sat_map L₀ L₁ κ _ _ _ _ φ₀ M hne (withFunc M F)]
      have hstr : @reductStructure _ _ jφ M (@withFunc (subLang τ W) M MW m F) =
          @reductStructure _ _ (subIncl (addFunc τ m) Wφ) M (withFunc M F) := by
        refine struct_eq _ _ (fun g _ => ?_) (fun _ _ => rfl)
        rcases g with ⟨fg, _⟩
        cases fg with
        | inl _ => rfl
        | inr c => cases c; rfl
      rw [hstr]; rfl
  | d + 1, τ, .substUnary φ ψ => by
      obtain ⟨Wφ, φ₀, hWφ, hsφ⟩ := φ.hasSmallOcc hinf hocc₀ hocc₁
      obtain ⟨Wψ, ψ₀, hWψ, hsψ⟩ := ψ.hasSmallOcc hinf hocc₀ hocc₁
      let inc₁ : τ →ᴸ addConst τ := { onFunction := fun _ => Sum.inl, onRelation := fun _ => id }
      have hinc₁ : IsSymbolInjective inc₁ := ⟨fun _ _ _ h => Sum.inl.inj h, fun _ _ _ h => h⟩
      let inc₂ : τ →ᴸ addUnaryRel τ :=
        { onFunction := fun _ => id, onRelation := fun _ => Sum.inl }
      have hinc₂ : IsSymbolInjective inc₂ := ⟨fun _ _ _ h => h, fun _ _ _ h => Sum.inl.inj h⟩
      let W₁ : SymSub τ := ⟨fun n => Sum.inl ⁻¹' Wφ.funcs n, Wφ.rels⟩
      let W₂ : SymSub τ := ⟨Wψ.funcs, fun n => Sum.inl ⁻¹' Wψ.rels n⟩
      let W := W₁.union W₂
      have hW : symbolCard (subLang τ W) < κ :=
        symbolCard_union_lt hinf
          ((pullSub_card_le inc₁ hinc₁ Wφ).trans_lt hWφ)
          ((pullSub_card_le inc₂ hinc₂ Wψ).trans_lt hWψ)
      let jφ : subLang (addConst τ) Wφ →ᴸ addConst (subLang τ W) :=
        { onFunction := fun _ x => match x.val, x.property with
            | Sum.inl g, hg => Sum.inl ⟨g, Or.inl hg⟩
            | Sum.inr c, _ => Sum.inr c
          onRelation := fun _ r => ⟨r.val, Or.inl r.property⟩ }
      have hjφ : IsSymbolInjective jφ := by
        refine ⟨fun _ a b h => Subtype.ext ?_,
          fun _ a b h => by cases a; cases b; cases h; rfl⟩
        rcases a with ⟨fa, _⟩; rcases b with ⟨fb, _⟩
        cases fa <;> cases fb
        · exact congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      let jψ : subLang (addUnaryRel τ) Wψ →ᴸ addUnaryRel (subLang τ W) :=
        { onFunction := fun _ g => ⟨g.val, Or.inr g.property⟩
          onRelation := fun _ x => match x.val, x.property with
            | Sum.inl r, hr => Sum.inl ⟨r, Or.inr hr⟩
            | Sum.inr u, _ => Sum.inr u }
      have hjψ : IsSymbolInjective jψ := by
        refine ⟨fun _ a b h => by cases a; cases b; cases h; rfl,
          fun _ a b h => Subtype.ext ?_⟩
        rcases a with ⟨ra, _⟩; rcases b with ⟨rb, _⟩
        cases ra <;> cases rb
        · exact congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h)
      refine ⟨W, JoinSent.mkSubstUnary (φ₀.map jφ hjφ) (ψ₀.map jψ hjψ), hW, fun M hne _ => ?_⟩
      rw [JoinSent.sat_map]
      let MW : (subLang τ W).Structure M := reductStructure (subIncl τ W) M
      have hA :
          {a : M | @JoinAt.sat L₀ L₁ κ (max φ₀.1 ψ₀.1) (addConst (subLang τ W))
            ((φ₀.2.map jφ hjφ).raiseTo (le_max_left φ₀.1 ψ₀.1)) M hne
            (@withConst (subLang τ W) M MW a)} =
          {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) φ M hne (withConst M a)} := by
        ext a
        refine (@JoinAt.sat_raiseTo L₀ L₁ κ (addConst (subLang τ W)) _ _ _ _ M hne
          (@withConst (subLang τ W) M MW a)).trans ?_
        refine (@JoinAt.sat_map L₀ L₁ κ φ₀.1 _ _ jφ hjφ φ₀.2 M hne
          (@withConst (subLang τ W) M MW a)).trans (Iff.trans ?_
            ((@hsφ M hne (withConst M a)).trans
              (@JoinSent.sat_map L₀ L₁ κ _ _ _ _ φ₀ M hne (withConst M a))).symm)
        have hstr : @reductStructure _ _ jφ M (@withConst (subLang τ W) M MW a) =
            @reductStructure _ _ (subIncl (addConst τ) Wφ) M (withConst M a) := by
          refine struct_eq _ _ (fun g _ => ?_) (fun _ _ => rfl)
          rcases g with ⟨fg, _⟩
          cases fg with
          | inl _ => rfl
          | inr c => cases c; rfl
        rw [hstr]; rfl
      set A : Set M := {a : M | @JoinAt.sat L₀ L₁ κ d (addConst τ) φ M hne (withConst M a)}
      show @JoinAt.sat L₀ L₁ κ d (addUnaryRel τ) ψ M hne (withUnaryRel M A) ↔
        @JoinAt.sat L₀ L₁ κ (max φ₀.1 ψ₀.1) (addUnaryRel (subLang τ W))
          ((ψ₀.2.map jψ hjψ).raiseTo (le_max_right φ₀.1 ψ₀.1)) M hne
          (@withUnaryRel (subLang τ W) M MW
            {a : M | @JoinAt.sat L₀ L₁ κ (max φ₀.1 ψ₀.1) (addConst (subLang τ W))
              ((φ₀.2.map jφ hjφ).raiseTo (le_max_left φ₀.1 ψ₀.1)) M hne
              (@withConst (subLang τ W) M MW a)})
      rw [hA,
        @JoinAt.sat_raiseTo L₀ L₁ κ (addUnaryRel (subLang τ W)) _ _ _ _ M hne
          (@withUnaryRel (subLang τ W) M MW A),
        @JoinAt.sat_map L₀ L₁ κ ψ₀.1 _ _ jψ hjψ ψ₀.2 M hne
          (@withUnaryRel (subLang τ W) M MW A),
        @hsψ M hne (withUnaryRel M A),
        @JoinSent.sat_map L₀ L₁ κ _ _ _ _ ψ₀ M hne (withUnaryRel M A)]
      have hstr : @reductStructure _ _ jψ M (@withUnaryRel (subLang τ W) M MW A) =
          @reductStructure _ _ (subIncl (addUnaryRel τ) Wψ) M (withUnaryRel M A) := by
        refine struct_eq _ _ (fun _ _ => rfl) (fun r _ => ?_)
        rcases r with ⟨rr, _⟩
        cases rr with
        | inl _ => rfl
        | inr u => cases u; rfl
      rw [hstr]; rfl

private def joinCard (L₀ L₁ : NiceLogic) : Cardinal.{0} :=
  max (Classical.choose L₀.occurrence) (Classical.choose L₁.occurrence)

/-- The join `joinLogic L₀ L₁` of two set-sized nice logics is again a set-sized nice logic. -/
def joinLogic (L₀ L₁ : NiceLogic) : NiceLogic := by
  let κ := joinCard L₀ L₁
  have h₀ := Classical.choose_spec L₀.occurrence
  have h₁ := Classical.choose_spec L₁.occurrence
  have hinf : ℵ₀ ≤ κ := h₀.1.trans (le_max_left _ _)
  have hocc₀ : ∀ (τ : FirstOrder.Language.{0, 0}) (φ : L₀.Sent τ),
      ∃ (τ₀ : FirstOrder.Language.{0, 0}) (f : τ₀ →ᴸ τ)
        (hf : IsSymbolInjective f) (φ₀ : L₀.Sent τ₀),
        symbolCard τ₀ < κ ∧
          ∀ (M : Type 0) [Nonempty M] [τ.Structure M],
            L₀.Sat M φ ↔ L₀.Sat M (L₀.map f hf φ₀) := fun τ φ => by
    obtain ⟨τ₀, f, hf, φ₀, hc, hs⟩ := h₀.2 τ φ
    exact ⟨τ₀, f, hf, φ₀, hc.trans_le (le_max_left _ _), hs⟩
  have hocc₁ : ∀ (τ : FirstOrder.Language.{0, 0}) (φ : L₁.Sent τ),
      ∃ (τ₀ : FirstOrder.Language.{0, 0}) (f : τ₀ →ᴸ τ)
        (hf : IsSymbolInjective f) (φ₀ : L₁.Sent τ₀),
        symbolCard τ₀ < κ ∧
          ∀ (M : Type 0) [Nonempty M] [τ.Structure M],
            L₁.Sat M φ ↔ L₁.Sat M (L₁.map f hf φ₀) := fun τ φ => by
    obtain ⟨τ₀, f, hf, φ₀, hc, hs⟩ := h₁.2 τ φ
    exact ⟨τ₀, f, hf, φ₀, hc.trans_le (le_max_right _ _), hs⟩
  exact
    { Sent := JoinSent L₀ L₁ κ
      Sat := fun M _ _ φ => φ.sat M
      sat_iso := fun ⟨e⟩ φ => φ.2.sat_iso e
      map := fun f hf φ => φ.map f hf
      sat_map := fun f hf M _ _ φ => φ.sat_map f hf M
      occurrence := ⟨κ, hinf, fun τ φ => by
        obtain ⟨W, φ₀, hW, hs⟩ := φ.2.hasSmallOcc hinf hocc₀ hocc₁
        exact ⟨subLang τ W, subIncl τ W, subIncl_injective τ W, φ₀, hW, hs⟩⟩
      hasFOL := fun θ => by
        obtain ⟨φ, hφ⟩ := L₀.hasFOL θ
        exact ⟨⟨0, Sum.inl φ⟩, hφ⟩
      hasNot := fun φ => ⟨⟨φ.1 + 1, .neg φ.2⟩, fun _ _ _ => Iff.rfl⟩
      hasAnd := fun φ₁ φ₂ =>
        ⟨JoinSent.mkConj φ₁ φ₂, fun M _ _ =>
          and_congr (φ₁.2.sat_raiseTo _ M) (φ₂.2.sat_raiseTo _ M)⟩
      hasEx := fun φ => ⟨⟨φ.1 + 1, .exConst φ.2⟩, fun _ _ _ => Iff.rfl⟩
      hasRelativize := fun {τ} θ φ => by
        obtain ⟨W, φ₀, hW, hs⟩ := φ.2.hasSmallOcc hinf hocc₀ hocc₁
        let relInc : subLang τ W →ᴸ funcSubLang τ W.funcs :=
          { onFunction := fun _ => id, onRelation := fun _ => Subtype.val }
        have hrelInc : IsSymbolInjective relInc :=
          ⟨fun _ _ _ h => h, fun _ _ _ h => Subtype.ext h⟩
        have hWf : funcSetCard W.funcs < κ := (le_add_right le_rfl).trans_lt hW
        refine ⟨JoinSent.mkRelativize W.funcs hWf θ (φ₀.map relInc hrelInc),
          fun M hne _ hD => ?_⟩
        have hDeq :
            {a : M | @JoinAt.sat L₀ L₁ κ (max θ.1 φ₀.1) (addConst τ)
              (θ.2.raiseTo (le_max_left θ.1 φ₀.1)) M hne (withConst M a)} =
            {a : M | @JoinSent.sat L₀ L₁ κ (addConst τ) θ M hne (withConst M a)} := by
          ext a
          exact @JoinAt.sat_raiseTo L₀ L₁ κ (addConst τ) _ _ _ θ.2 M hne (withConst M a)
        set D : Set M := {a : M | @JoinSent.sat L₀ L₁ κ (addConst τ) θ M hne (withConst M a)}
        let SMsub := reductStructure (funcSubIncl τ W.funcs) M
        refine (relExist_congr ((φ₀.2.map relInc hrelInc).raiseTo (le_max_right θ.1 φ₀.1))
          SMsub hDeq).trans ?_
        have hDsub : @IsRelDomain _ M SMsub D := ⟨hD.1, fun n g v hv => hD.2 n g.val v hv⟩
        let RD := relStructure hD
        constructor
        · rintro ⟨hD', hsat⟩
          let RD' := @relStructure _ M SMsub D hD'
          rw [@JoinAt.sat_raiseTo L₀ L₁ κ _ _ _ _ _ D hD'.1.to_subtype RD',
            @JoinAt.sat_map L₀ L₁ κ φ₀.1 _ _ relInc hrelInc φ₀.2 D hD'.1.to_subtype RD'] at hsat
          have hgoal := (@hs D hD.1.to_subtype RD).trans
            (@JoinSent.sat_map L₀ L₁ κ _ _ _ _ φ₀ D hD.1.to_subtype RD)
          have hhne : hD'.1.to_subtype = hD.1.to_subtype := Subsingleton.elim _ _
          have hstr : @reductStructure _ _ relInc D RD' =
              @reductStructure _ _ (subIncl τ W) D RD :=
            struct_eq _ _ (fun _ _ => rfl) (fun _ _ => rfl)
          rw [hhne, hstr] at hsat
          exact hgoal.mpr hsat
        · intro hsat
          let RD' := @relStructure _ M SMsub D hDsub
          have h1 := ((@hs D hD.1.to_subtype RD).trans
            (@JoinSent.sat_map L₀ L₁ κ _ _ _ _ φ₀ D hD.1.to_subtype RD)).mp hsat
          have hhne : hDsub.1.to_subtype = hD.1.to_subtype := Subsingleton.elim _ _
          have hstr : @reductStructure _ _ relInc D RD' =
              @reductStructure _ _ (subIncl τ W) D RD :=
            struct_eq _ _ (fun _ _ => rfl) (fun _ _ => rfl)
          refine ⟨hDsub, ?_⟩
          rw [@JoinAt.sat_raiseTo L₀ L₁ κ _ _ _ _ _ D hDsub.1.to_subtype RD',
            @JoinAt.sat_map L₀ L₁ κ φ₀.1 _ _ relInc hrelInc φ₀.2 D hDsub.1.to_subtype RD',
            hstr, hhne]
          exact h1
      hasSubstFunc := fun {τ} m χ φ => by
        refine ⟨JoinSent.mkSubstFunc m χ φ, fun M hne _ F hF => ?_⟩
        have hF' : ∀ (v : Fin m → M) (y : M),
            @JoinAt.sat L₀ L₁ κ (max χ.1 φ.1) (addConsts τ (m + 1))
              (χ.2.raiseTo (le_max_left χ.1 φ.1)) M hne (withConsts M (Fin.snoc v y)) ↔
            y = F v := fun v y =>
          (@JoinAt.sat_raiseTo L₀ L₁ κ (addConsts τ (m + 1)) _ _ _ χ.2 M hne
            (withConsts M (Fin.snoc v y))).trans (hF v y)
        have hex : ∀ v : Fin m → M, ∃! y : M,
            @JoinAt.sat L₀ L₁ κ (max χ.1 φ.1) (addConsts τ (m + 1))
              (χ.2.raiseTo (le_max_left χ.1 φ.1)) M hne (withConsts M (Fin.snoc v y)) :=
          fun v => ⟨F v, (hF' v (F v)).mpr rfl, fun y hy => (hF' v y).mp hy⟩
        have hFeq : ∀ (h : ∀ v : Fin m → M, ∃! y : M,
            @JoinAt.sat L₀ L₁ κ (max χ.1 φ.1) (addConsts τ (m + 1))
              (χ.2.raiseTo (le_max_left χ.1 φ.1)) M hne (withConsts M (Fin.snoc v y))),
            (fun v => Classical.choose (h v)) = F := fun h => by
          funext v; exact (hF' v _).mp (Classical.choose_spec (h v)).1
        constructor
        · rintro ⟨h, hs⟩
          rw [hFeq h] at hs
          exact (@JoinAt.sat_raiseTo L₀ L₁ κ (addFunc τ m) _ _ _ φ.2 M hne (withFunc M F)).mp hs
        · intro hs
          refine ⟨hex, ?_⟩
          rw [hFeq hex]
          exact (@JoinAt.sat_raiseTo L₀ L₁ κ (addFunc τ m) _ _ _ φ.2 M hne (withFunc M F)).mpr hs
      hasSubstUnary := fun {τ} φ ψ => by
        refine ⟨JoinSent.mkSubstUnary φ ψ, fun M hne _ => ?_⟩
        have hA :
            {a : M | @JoinAt.sat L₀ L₁ κ (max φ.1 ψ.1) (addConst τ)
              (φ.2.raiseTo (le_max_left φ.1 ψ.1)) M hne (withConst M a)} =
            {a : M | @JoinSent.sat L₀ L₁ κ (addConst τ) φ M hne (withConst M a)} := by
          ext a
          exact @JoinAt.sat_raiseTo L₀ L₁ κ (addConst τ) _ _ _ φ.2 M hne (withConst M a)
        change @JoinAt.sat L₀ L₁ κ (max φ.1 ψ.1) (addUnaryRel τ)
            (ψ.2.raiseTo (le_max_right φ.1 ψ.1)) M hne (withUnaryRel M _) ↔ _
        rw [hA]
        exact @JoinAt.sat_raiseTo L₀ L₁ κ (addUnaryRel τ) _ _ _ ψ.2 M hne (withUnaryRel M _) }

/-! ### Section 5: Antitonicity of `[Φ : L]` and refutation of `main` -/

private lemma embed_schemeLevels {Φ : setULang.Sentence} {L J : NiceLogic}
    (emb : ∀ {τ : FirstOrder.Language.{0, 0}}, L.Sent τ → J.Sent τ)
    (hemb : ∀ {τ : FirstOrder.Language.{0, 0}} (M : Type 0) [Nonempty M] [τ.Structure M]
      (φ : L.Sent τ), J.Sat M (emb φ) ↔ L.Sat M φ) :
    schemeLevels Φ J ⊆ schemeLevels Φ L := by
  rintro lam ⟨hne, hzfc, hsch⟩
  refine ⟨hne, hzfc, fun k φ ψ hψ hf χ hχ p => ?_⟩
  let V : Type 0 := VStage lam
  let sv : setLang.Structure V := vStageStructure lam
  let sp : (addConsts setLang k).Structure V := @withConsts setLang V sv k p
  have hfinj : IsSymbolInjective (liftAddUnaryRel (addConstsIncl setLang k)) :=
    liftAddUnaryRel_injective (addConstsIncl_injective setLang k)
  obtain ⟨ψJ, hψJ⟩ := J.hasFOL Φ
  let φJ : J.Sent (addConst (addConsts setLang k)) := emb φ
  let ψJk : J.Sent (addUnaryRel (addConsts setLang k)) :=
    J.map (liftAddUnaryRel (addConstsIncl setLang k)) hfinj ψJ
  obtain ⟨χJ, hχJ⟩ := J.hasSubstUnary φJ ψJk
  have hsatJ : @NiceLogic.Sat J (addConsts setLang k) V hne sp χJ :=
    hsch k φJ ψJ hψJ hfinj χJ hχJ p
  let A : Set V :=
    {a : V | @NiceLogic.Sat L (addConst (addConsts setLang k)) V hne
      (@withConst (addConsts setLang k) V sp a) φ}
  let AJ : Set V :=
    {a : V | @NiceLogic.Sat J (addConst (addConsts setLang k)) V hne
      (@withConst (addConsts setLang k) V sp a) φJ}
  have hAeq : AJ = A := by
    ext a
    exact @hemb (addConst (addConsts setLang k)) V hne
      (@withConst (addConsts setLang k) V sp a) φ
  rw [@hχJ V hne sp] at hsatJ
  have hmapJ := @NiceLogic.sat_map J _ _ (liftAddUnaryRel (addConstsIncl setLang k)) hfinj V hne
    (@withUnaryRel (addConsts setLang k) V sp AJ) ψJ
  rw [hmapJ, hAeq] at hsatJ
  have hred :
      @reductStructure _ _ (liftAddUnaryRel (addConstsIncl setLang k)) V
        (@withUnaryRel (addConsts setLang k) V sp A) =
      @withUnaryRel setLang V sv A := by
    refine struct_eq _ _ (fun g _ => Empty.elim g) (fun r _ => ?_)
    cases r with
    | inl _ => rfl
    | inr u => cases u; rfl
  rw [hred] at hsatJ
  have hΦ : @Sentence.Realize setULang V (@withUnaryRel setLang V sv A) Φ :=
    (@hψJ V hne (@withUnaryRel setLang V sv A)).mp hsatJ
  have hsatL : @NiceLogic.Sat L setULang V hne (@withUnaryRel setLang V sv A) ψ :=
    (@hψ V hne (@withUnaryRel setLang V sv A)).mpr hΦ
  rw [← hred] at hsatL
  have hsatLk := (@NiceLogic.sat_map L _ _ (liftAddUnaryRel (addConstsIncl setLang k)) hf V hne
    (@withUnaryRel (addConsts setLang k) V sp A) ψ).mpr hsatL
  exact (@hχ V hne sp).mpr hsatLk

theorem schemeLevels_join_subset_left (Φ : setULang.Sentence) (L₀ L₁ : NiceLogic) :
    schemeLevels Φ (joinLogic L₀ L₁) ⊆ schemeLevels Φ L₀ :=
  embed_schemeLevels (fun φ => ⟨0, Sum.inl φ⟩) (fun _ _ _ _ => Iff.rfl)

theorem schemeLevels_join_subset_right (Φ : setULang.Sentence) (L₀ L₁ : NiceLogic) :
    schemeLevels Φ (joinLogic L₀ L₁) ⊆ schemeLevels Φ L₁ :=
  embed_schemeLevels (fun φ => ⟨0, Sum.inr φ⟩) (fun _ _ _ _ => Iff.rfl)

theorem disproof : ¬ (type_of% @OMA.S_mo_508574.main) := by
  rintro ⟨Φ, _, hUnb, hStat⟩
  let Λ₀ : Set Ordinal.{0} := {lam : Ordinal.{0} | lam.cof = ℵ₀}
  let Λ₁ : Set Ordinal.{0} := {lam : Ordinal.{0} | lam.cof = aleph 1}
  obtain ⟨L₀, hL₀⟩ := hStat Λ₀ (isStationaryClass_cof Cardinal.isRegular_aleph0 le_rfl)
  obtain ⟨L₁, hL₁⟩ := hStat Λ₁
    (isStationaryClass_cof Cardinal.isRegular_aleph_one (Cardinal.aleph0_le_aleph 1))
  obtain ⟨lam, hlam, _⟩ := hUnb (joinLogic L₀ L₁) 0
  have hcof₀ : lam.cof = ℵ₀ := hL₀ (schemeLevels_join_subset_left Φ L₀ L₁ hlam)
  have hcof₁ : lam.cof = aleph 1 := hL₁ (schemeLevels_join_subset_right Φ L₀ L₁ hlam)
  exact Cardinal.aleph0_lt_aleph_one.ne (hcof₀.symm.trans hcof₁)

end

end Mo508574Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508574.main) := Mo508574Disproof.disproof
