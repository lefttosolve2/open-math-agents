import OMAStatements.S_mo_414787

namespace OMA.P_mo_414787

open OMA.S_mo_414787
open FirstOrder Language

/-!
# Proof of First-Order Sentences Preserved under Directed Inverse Limits (mo-414787)
-/

section UniversalPreservation

def proj {L : Language} {I : Type} [Preorder I]
    (S : DirectedInverseSystem L I) (i : I) : L.Hom (InvLimit S) (S.obj i) where
  toFun x := x.1 i
  map_fun' _ _ := rfl
  map_rel' _ _ h := h i

private lemma term_realize_proj {L : Language} {I : Type} [Preorder I]
    (S : DirectedInverseSystem L I) {α : Type} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) (v : α → InvLimit S) (xs : Fin n → InvLimit S) (i : I) :
    t.realize (Sum.elim (proj S i ∘ v) (proj S i ∘ xs)) =
      (t.realize (Sum.elim v xs)).1 i := by
  rw [← Sum.comp_elim, HomClass.realize_term]
  rfl

private lemma isAtomic_map_hom {L : Language} {M N : Type}
    [L.Structure M] [L.Structure N] (f : L.Hom M N)
    {α : Type} {n : ℕ} {φ : L.BoundedFormula α n} (hA : φ.IsAtomic)
    {v : α → M} {xs : Fin n → M} :
    φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) := by
  induction hA with
  | equal t₁ t₂ =>
    simp only [BoundedFormula.realize_bdEqual, ← Sum.comp_elim, HomClass.realize_term]
    intro h
    rw [h]
  | rel R ts =>
    simp only [BoundedFormula.realize_rel, ← Sum.comp_elim, HomClass.realize_term]
    exact f.map_rel R (fun k => Term.realize (Sum.elim v xs) (ts k))

private lemma isAtomic_realize_mono {L : Language} {I : Type} [Preorder I]
    (S : DirectedInverseSystem L I) {α : Type} {n : ℕ}
    {φ : L.BoundedFormula α n} (hA : φ.IsAtomic)
    {v : α → InvLimit S} {xs : Fin n → InvLimit S} {i j : I} (h : i ≤ j) :
    φ.Realize (proj S j ∘ v) (proj S j ∘ xs) →
      φ.Realize (proj S i ∘ v) (proj S i ∘ xs) := by
  have hv : (S.map h) ∘ (proj S j ∘ v) = proj S i ∘ v := by
    ext x
    exact (v x).2 h
  have hxs : (S.map h) ∘ (proj S j ∘ xs) = proj S i ∘ xs := by
    ext k
    exact (xs k).2 h
  intro hreal
  have hmap := isAtomic_map_hom (S.map h) hA hreal
  rwa [hv, hxs] at hmap

private lemma isAtomic_realize_iff {L : Language} {I : Type} [Preorder I]
    (S : DirectedInverseSystem L I) {α : Type} {n : ℕ}
    {φ : L.BoundedFormula α n} (hA : φ.IsAtomic)
    (v : α → InvLimit S) (xs : Fin n → InvLimit S) :
    φ.Realize v xs ↔ ∀ i : I, φ.Realize (proj S i ∘ v) (proj S i ∘ xs) := by
  induction hA with
  | equal t₁ t₂ =>
    simp only [BoundedFormula.realize_bdEqual, term_realize_proj]
    exact ⟨fun h i => congrArg (fun x => x.1 i) h, fun h => Subtype.ext (funext h)⟩
  | rel R ts =>
    simp only [BoundedFormula.realize_rel, term_realize_proj]
    rfl

private lemma isQF_realize_iff {L : Language} {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (S : DirectedInverseSystem L I) {α : Type} {n : ℕ}
    {φ : L.BoundedFormula α n} (hQF : φ.IsQF) :
    ∀ (v : α → InvLimit S) (xs : Fin n → InvLimit S),
      (φ.Realize v xs ↔
        ∃ i₀ : I, ∀ j : I, i₀ ≤ j → φ.Realize (proj S j ∘ v) (proj S j ∘ xs)) ∧
      (φ.Realize v xs ↔
        ∀ i₀ : I, ∃ j : I, i₀ ≤ j ∧ φ.Realize (proj S j ∘ v) (proj S j ∘ xs)) := by
  induction hQF with
  | of_isAtomic hA =>
    intro v xs
    constructor
    · constructor
      · intro h
        exact ⟨Classical.arbitrary I, fun j _ => (isAtomic_realize_iff S hA v xs).mp h j⟩
      · rintro ⟨i₀, hi₀⟩
        refine (isAtomic_realize_iff S hA v xs).mpr fun i => ?_
        obtain ⟨j, hij, hi₀j⟩ := directed_of (· ≤ ·) i i₀
        exact isAtomic_realize_mono S hA hij (hi₀ j hi₀j)
    · constructor
      · intro h i₀
        exact ⟨i₀, le_rfl, (isAtomic_realize_iff S hA v xs).mp h i₀⟩
      · intro h
        refine (isAtomic_realize_iff S hA v xs).mpr fun i => ?_
        obtain ⟨j, hij, hj⟩ := h i
        exact isAtomic_realize_mono S hA hij hj
  | falsum =>
    intro v xs
    constructor
    · constructor
      · intro h; exact False.elim h
      · rintro ⟨i₀, hi₀⟩; exact hi₀ i₀ le_rfl
    · constructor
      · intro h; exact False.elim h
      · intro h
        obtain ⟨_, _, hj⟩ := h (Classical.arbitrary I)
        exact hj
  | @imp φ ψ _ _ ihφ ihψ =>
    intro v xs
    have h1 : (φ.imp ψ).Realize v xs ↔
        ∃ i₀ : I, ∀ j : I, i₀ ≤ j → (φ.imp ψ).Realize (proj S j ∘ v) (proj S j ∘ xs) := by
      constructor
      · intro himp
        by_contra hneg
        simp only [BoundedFormula.realize_imp, not_forall, not_exists] at hneg
        have hφ : φ.Realize v xs :=
          (ihφ v xs).2.mpr fun i₀ =>
            let ⟨j, hij, hj, _⟩ := hneg i₀
            ⟨j, hij, hj⟩
        have hψ : ψ.Realize v xs := himp hφ
        obtain ⟨i₀, hi₀⟩ := (ihψ v xs).1.mp hψ
        obtain ⟨j, hij, _, hnψ⟩ := hneg i₀
        exact hnψ (hi₀ j hij)
      · rintro ⟨i₀, hi₀⟩ hφ
        obtain ⟨i₁, hi₁⟩ := (ihφ v xs).1.mp hφ
        refine (ihψ v xs).2.mpr fun i => ?_
        obtain ⟨k, hik, hi₀k⟩ := directed_of (· ≤ ·) i i₀
        obtain ⟨j, hkj, hi₁j⟩ := directed_of (· ≤ ·) k i₁
        exact ⟨j, hik.trans hkj, hi₀ j (hi₀k.trans hkj) (hi₁ j hi₁j)⟩
    have h2 : (φ.imp ψ).Realize v xs ↔
        ∀ i₀ : I, ∃ j : I, i₀ ≤ j ∧ (φ.imp ψ).Realize (proj S j ∘ v) (proj S j ∘ xs) := by
      constructor
      · intro himp i₀
        obtain ⟨i₁, hi₁⟩ := h1.mp himp
        obtain ⟨j, hi₀j, hi₁j⟩ := directed_of (· ≤ ·) i₀ i₁
        exact ⟨j, hi₀j, hi₁ j hi₁j⟩
      · intro hcof hφ
        obtain ⟨i₁, hi₁⟩ := (ihφ v xs).1.mp hφ
        refine (ihψ v xs).2.mpr fun i₀ => ?_
        obtain ⟨k, hi₀k, hi₁k⟩ := directed_of (· ≤ ·) i₀ i₁
        obtain ⟨j, hkj, himpj⟩ := hcof k
        exact ⟨j, hi₀k.trans hkj, himpj (hi₁ j (hi₁k.trans hkj))⟩
    exact ⟨h1, h2⟩

lemma isUniversal_preserved {L : Language} {I : Type}
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (S : DirectedInverseSystem L I) {α : Type} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal →
      ∀ (v : α → InvLimit S) (xs : Fin n → InvLimit S),
        (∀ i : I, φ.Realize (proj S i ∘ v) (proj S i ∘ xs)) → φ.Realize v xs := by
  intro n φ hU
  induction hU with
  | of_isQF hQF =>
    intro v xs hall
    exact (isQF_realize_iff S hQF v xs).1.mpr ⟨Classical.arbitrary I, fun j _ => hall j⟩
  | all _ ih =>
    intro v xs hall x
    refine ih v (Fin.snoc xs x) fun i => ?_
    have hcomp : proj S i ∘ Fin.snoc xs x = Fin.snoc (proj S i ∘ xs) (proj S i x) := by
      ext k
      refine Fin.lastCases ?_ ?_ k <;> simp [Function.comp_def]
    rw [hcomp]
    exact hall i (proj S i x)

end UniversalPreservation

section ExistentialCounterexample

private inductive CounterRel.{v} : ℕ → Type v
  | pos : CounterRel 1

def counterLang.{u, v} : Language.{u, v} :=
  ⟨fun _ => PEmpty, CounterRel⟩

private def counterObj (n : ℕ) : Type :=
  Option { k : ℕ // n ≤ k }

private instance instCounterStruct.{u, v} (n : ℕ) :
    counterLang.{u, v}.Structure (counterObj n) where
  funMap {_} f _ := nomatch f
  RelMap {m} r v :=
    match m, r with
    | 1, CounterRel.pos => (v 0).isSome = true

private def counterMap.{u, v} {m n : ℕ} (h : m ≤ n) :
    counterLang.{u, v}.Hom (counterObj n) (counterObj m) where
  toFun x := x.map fun k => ⟨k.1, h.trans k.2⟩
  map_fun' {_} f _ := nomatch f
  map_rel' {d} r v hv := by
    cases r with
    | pos =>
      change ((v 0).map _).isSome = true
      have hv' : (v 0).isSome = true := hv
      cases h0 : v 0 <;> simp_all

def counterSys.{u, v} : DirectedInverseSystem counterLang.{u, v} ℕ where
  obj := counterObj
  instStruct := instCounterStruct.{u, v}
  map _ _ h := counterMap.{u, v} h
  map_id _ := by
    ext x
    cases x <;> rfl
  map_comp _ _ _ _ _ := by
    ext x
    cases x <;> rfl

def counterSentence.{u, v} : counterLang.{u, v}.Sentence :=
  (Relations.boundedFormula (L := counterLang.{u, v}) CounterRel.pos ![Term.var (Sum.inr 0)]).ex

lemma counterSentence_isExistential.{u, v} : counterSentence.{u, v}.IsExistential :=
  BoundedFormula.IsExistential.ex
    (BoundedFormula.IsAtomic.rel (L := counterLang.{u, v}) CounterRel.pos
      ![Term.var (Sum.inr 0)]).isExistential

lemma counterSys_nonempty_limit.{u, v} : Nonempty (InvLimit counterSys.{u, v}) :=
  ⟨⟨fun _ => none, fun _ _ _ => rfl⟩⟩

lemma counterSys_all_satisfy.{u, v} :
    ∀ n : ℕ, (counterSys.{u, v}.obj n) ⊨ counterSentence.{u, v} := by
  intro n
  unfold Sentence.Realize Formula.Realize counterSentence
  rw [BoundedFormula.realize_ex]
  refine ⟨(some ⟨n, le_rfl⟩ : counterObj n), ?_⟩
  change Structure.RelMap (L := counterLang.{u, v}) (M := counterObj n) CounterRel.pos
    (fun i => Term.realize (Sum.elim default (Fin.snoc default (some ⟨n, le_rfl⟩)))
      (![Term.var (Sum.inr 0)] i))
  rfl

lemma counterSys_limit_not_satisfy.{u, v} :
    ¬ ((InvLimit counterSys.{u, v}) ⊨ counterSentence.{u, v}) := by
  intro h
  unfold Sentence.Realize Formula.Realize counterSentence at h
  rw [BoundedFormula.realize_ex] at h
  obtain ⟨x, hx⟩ := h
  change Structure.RelMap (L := counterLang.{u, v}) (M := InvLimit counterSys.{u, v})
    CounterRel.pos (fun i => Term.realize (Sum.elim default (Fin.snoc default x))
      (![Term.var (Sum.inr 0)] i)) at hx
  dsimp [instStructureInvLimit, instCounterStruct] at hx
  have hrel : ∀ n : ℕ, (x.1 n).isSome = true := hx
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hrel 0)
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hrel (k.1 + 1))
  have hcompat := x.2 (Nat.zero_le (k.1 + 1))
  change (counterMap.{u, v} (Nat.zero_le (k.1 + 1))) (x.1 (k.1 + 1)) = x.1 0 at hcompat
  rw [hm, hk] at hcompat
  have hmk : m.1 = k.1 := by
    have hopt := Option.some.inj hcompat
    exact congrArg Subtype.val hopt
  have hm2 : k.1 + 1 ≤ m.1 := m.2
  omega

end ExistentialCounterexample

end OMA.P_mo_414787

theorem OMA.solution : type_of% @OMA.S_mo_414787.main := by
  constructor
  · intro L I _ _ _ S φ hU hall
    unfold FirstOrder.Language.Sentence.Realize FirstOrder.Language.Formula.Realize
    refine OMA.P_mo_414787.isUniversal_preserved S hU default ![] fun i => ?_
    have hcomp1 : OMA.P_mo_414787.proj S i ∘ default = (default : Empty → S.obj i) :=
      Subsingleton.elim _ _
    have hcomp2 :
        OMA.P_mo_414787.proj S i ∘ (![] : Fin 0 → OMA.S_mo_414787.InvLimit S) = ![] :=
      Subsingleton.elim _ _
    rw [hcomp1, hcomp2]
    exact hall i
  · exact ⟨OMA.P_mo_414787.counterLang, ℕ, inferInstance, inferInstance, inferInstance,
      OMA.P_mo_414787.counterSys, OMA.P_mo_414787.counterSentence,
      OMA.P_mo_414787.counterSentence_isExistential,
      OMA.P_mo_414787.counterSys_nonempty_limit,
      OMA.P_mo_414787.counterSys_all_satisfy,
      OMA.P_mo_414787.counterSys_limit_not_satisfy⟩
