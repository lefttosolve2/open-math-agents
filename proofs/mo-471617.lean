import OMAStatements.S_mo_471617
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Small.Defs
import Mathlib.SetTheory.ZFC.Basic

/-!
# Disproof of Relative Interpretability of Structure Theory in ZFC (MO 471617)

We refute `OMA.S_mo_471617.main` in two steps:

1. **Unsatisfiability of Structure Theory**: In any model `S` of Structure Theory, pick an element
   `s₀ ε x₀` (Axiom II.b). By Flatness (II.c), `s₀` is its own sole rudimentary element; either
   `s₀` is an edge (yielding a node as its source) or `s₀` is a single-element simple continuous
   graph, so Axiom V.a (Nodes) yields a node `a₀`. Applying first-order Comprehension (II.d) to
   `φ(y, a₀) := Node(y) ∨ ∃ b, Node(b) ∧ b ≠ a₀ ∧ (y : a₀ ⇀ b)` produces a rudimentary set `K`
   containing every node and every non-loop directed edge out of `a₀`. By Axioms III.a–d, `K` is
   a simple continuous star graph (`scg`), contradicting Axiom V.a applied to `K`.
2. **Existence of a `Type 0` model of `ZFC`**: `ZFSet.{0}` satisfies every axiom and schema of
   `IsZFCModel`; taking its countable Tarski–Vaught Skolem hull around `{∅}` gives a countable
   elementary submodel satisfying `IsZFCModel`, which shrinks to `Type 0`.
-/

namespace OMA.P_mo_471617

open OMA.S_mo_471617

private def fIsNode {n : ℕ} (a : Fin n) : STFormula n :=
  .neg (.all (.all (.conj
    (.neg (.dedge 0 (Fin.succ (Fin.succ a)) 1))
    (.neg (.dedge 0 1 (Fin.succ (Fin.succ a)))))))

private lemma realize_fIsNode {M : Type*} (S : STStruct M) {n : ℕ} (a : Fin n) (v : Fin n → M) :
    S.realize (fIsNode a) v ↔ S.IsNode (v a) := by
  simp only [fIsNode, STStruct.realize, STStruct.IsNode]
  constructor
  · intro h
    by_contra hno
    exact h fun b x => ⟨fun h1 => hno ⟨b, x, Or.inl h1⟩, fun h2 => hno ⟨b, x, Or.inr h2⟩⟩
  · rintro ⟨b, x, h1 | h2⟩ hall
    · exact (hall b x).1 h1
    · exact (hall b x).2 h2

private def fStar : STFormula 2 :=
  .neg (.conj
    (.neg (fIsNode 0))
    (.all (.neg (.conj (fIsNode 0)
      (.conj (.neg (.eq 0 2)) (.dedge 1 2 0))))))

private lemma realize_fStar {M : Type*} (S : STStruct M) (y a₀ : M) :
    S.realize fStar (Fin.cons y (Fin.cons a₀ Fin.elim0)) ↔
      S.IsNode y ∨ ∃ b : M, S.IsNode b ∧ b ≠ a₀ ∧ S.dedge y a₀ b := by
  have h1 : ∀ b : M,
      S.realize (fIsNode (0 : Fin 3)) (Fin.cons b (Fin.cons y (Fin.cons a₀ Fin.elim0))) ↔
        S.IsNode b := fun _ => realize_fIsNode S 0 _
  have hy : S.realize (fIsNode (0 : Fin 2)) (Fin.cons y (Fin.cons a₀ Fin.elim0)) ↔ S.IsNode y :=
    realize_fIsNode S 0 _
  change ¬ (¬ S.realize (fIsNode 0) (Fin.cons y (Fin.cons a₀ Fin.elim0)) ∧
    ∀ b : M, ¬ (S.realize (fIsNode 0) (Fin.cons b (Fin.cons y (Fin.cons a₀ Fin.elim0))) ∧
      b ≠ a₀ ∧ S.dedge y a₀ b)) ↔ _
  simp only [hy, h1]
  constructor
  · intro h
    by_cases hny : S.IsNode y
    · exact Or.inl hny
    · refine Or.inr ?_
      by_contra hnb
      exact h ⟨hny, fun b hb => hnb ⟨b, hb⟩⟩
  · rintro (hny | ⟨b, hb⟩) ⟨hn1, hn2⟩
    · exact hn1 hny
    · exact hn2 b hb

private lemma atom_mem_iff {M : Type*} {S : STStruct M} (hM : S.IsModel) {a : M}
    (ha : S.IsAtom a) (y : M) : S.rmem y a ↔ y = a := by
  rw [ha y]
  refine ⟨fun h => h.2, fun h => ?_⟩
  rw [h]
  obtain ⟨w, hw⟩ := hM.elements a
  have hwa : w = a := ((ha w).1 hw).2
  rw [hwa] at hw
  exact ⟨⟨a, hw⟩, rfl⟩

private lemma elm_mem_iff {M : Type*} {S : STStruct M} (hM : S.IsModel) {a : M}
    (ha : S.IsElm a) (y : M) : S.rmem y a ↔ y = a := by
  rcases ha with ⟨z, haz⟩
  refine ⟨fun hya => ?_, fun h => ?_⟩
  · by_contra hne
    exact hM.flatness y a z hya (Ne.symm hne) haz
  · rw [h]
    obtain ⟨w, hwa⟩ := hM.elements a
    by_cases haw : a = w
    · rwa [← haw] at hwa
    · exact (hM.flatness w a z hwa haw haz).elim

private lemma singleton_no_edge_scg {M : Type*} {S : STStruct M} (hM : S.IsModel) {s : M}
    (hs : ∀ y, S.rmem y s ↔ y = s) (hne : ¬ S.IsEdge s) : S.IsSCG s := by
  have hG : S.IsGraph s := by
    intro x a b hx hxe
    rw [hs] at hx; rw [hx] at hxe
    exact (hne ⟨a, b, hxe⟩).elim
  refine ⟨⟨hG, ?_⟩, ⟨hG, ?_⟩⟩
  · intro x _ _ _ hx _ hxe _
    rw [hs] at hx; rw [hx] at hxe
    rcases hxe with h | h <;> exact (hne ⟨_, _, h⟩).elim
  · rintro ⟨G₁, G₂, _, _, hdisj, _, hunion⟩
    obtain ⟨u₁, hu₁⟩ := hM.elements G₁
    obtain ⟨u₂, hu₂⟩ := hM.elements G₂
    have e₁ : u₁ = s := (hs u₁).1 ((hunion u₁).2 (Or.inl hu₁))
    have e₂ : u₂ = s := (hs u₂).1 ((hunion u₂).2 (Or.inr hu₂))
    rw [e₁] at hu₁; rw [e₂] at hu₂
    exact hdisj s ⟨hu₁, hu₂⟩

private lemma node_isAtom {M : Type*} {S : STStruct M} (hM : S.IsModel) {a : M}
    (ha : S.IsNode a) : S.IsAtom a := by
  rcases ha with ⟨b, x, h | h⟩
  · exact (hM.simplicity x a b h).2.1
  · exact (hM.simplicity x b a h).2.2

private lemma node_isElm {M : Type*} {S : STStruct M} (hM : S.IsModel) {a : M}
    (ha : S.IsNode a) : S.IsElm a :=
  ⟨a, (atom_mem_iff hM (node_isAtom hM ha) a).2 rfl⟩

/-- Structure Theory is unsatisfiable: the universal directed star centered at any node is an
`scg` containing all nodes, contradicting Axiom V.a (`nodes`). -/
private theorem no_st_model {M : Type*} (S : STStruct M) : ¬ S.IsModel := by
  intro hM
  obtain ⟨x₀⟩ := hM.nonempty
  obtain ⟨s₀, hs₀⟩ := hM.elements x₀
  have hexNode : ∃ a : M, S.IsNode a := by
    by_cases he : S.IsEdge s₀
    · rcases he with ⟨a, b, hab⟩
      exact ⟨a, b, s₀, Or.inl hab⟩
    · obtain ⟨a, ha, _⟩ := hM.nodes s₀ (singleton_no_edge_scg hM (elm_mem_iff hM ⟨x₀, hs₀⟩) he)
      exact ⟨a, ha⟩
  obtain ⟨a₀, ha₀⟩ := hexNode
  obtain ⟨K, hK⟩ := hM.comprehension 1 fStar (Fin.cons a₀ Fin.elim0)
    ⟨a₀, node_isElm hM ha₀, (realize_fStar S a₀ a₀).2 (Or.inl ha₀)⟩
  have hmemK : ∀ y : M, S.rmem y K ↔
      S.IsNode y ∨ ∃ b : M, S.IsNode b ∧ b ≠ a₀ ∧ S.dedge y a₀ b := by
    intro y
    rw [hK y, realize_fStar]
    refine ⟨fun h => h.2, ?_⟩
    rintro (hy | ⟨b, hb, hbne, hye⟩)
    · exact ⟨node_isElm hM hy, Or.inl hy⟩
    · have hya : S.IsAtom y := (hM.simplicity y a₀ b hye).1
      exact ⟨⟨y, (atom_mem_iff hM hya y).2 rfl⟩, Or.inr ⟨b, hb, hbne, hye⟩⟩
  have hedgeK : ∀ x c d : M, S.rmem x K → S.dedge x c d →
      c = a₀ ∧ S.IsNode d ∧ d ≠ a₀ := by
    intro x c d hx hcd
    rcases (hmemK x).1 hx with hxn | ⟨b, hb, hbne, hxb⟩
    · exact (hM.dichotomy x hxn ⟨c, d, hcd⟩).elim
    · obtain ⟨rfl, rfl⟩ := (hM.directionality x c d x a₀ b hcd hxb).1 rfl
      exact ⟨rfl, hb, hbne⟩
  have hGK : S.IsGraph K := by
    intro x c d hx hcd
    obtain ⟨rfl, hd, _⟩ := hedgeK x c d hx hcd
    exact ⟨(hmemK c).2 (Or.inl ha₀), (hmemK d).2 (Or.inl hd)⟩
  have hSimpK : S.IsSimpleGraph K := by
    refine ⟨hGK, fun x y c d hx hy hxe hye => ?_⟩
    have h1 : (c = a₀ ∧ d ≠ a₀ ∧ S.dedge x a₀ d) ∨ (d = a₀ ∧ c ≠ a₀ ∧ S.dedge x a₀ c) := by
      rcases hxe with h | h
      · obtain ⟨rfl, _, hne⟩ := hedgeK x c d hx h; exact Or.inl ⟨rfl, hne, h⟩
      · obtain ⟨rfl, _, hne⟩ := hedgeK x d c hx h; exact Or.inr ⟨rfl, hne, h⟩
    have h2 : (c = a₀ ∧ d ≠ a₀ ∧ S.dedge y a₀ d) ∨ (d = a₀ ∧ c ≠ a₀ ∧ S.dedge y a₀ c) := by
      rcases hye with h | h
      · obtain ⟨rfl, _, hne⟩ := hedgeK y c d hy h; exact Or.inl ⟨rfl, hne, h⟩
      · obtain ⟨rfl, _, hne⟩ := hedgeK y d c hy h; exact Or.inr ⟨rfl, hne, h⟩
    rcases h1 with ⟨rfl, hne, hx'⟩ | ⟨rfl, hne, hx'⟩ <;>
      rcases h2 with ⟨hca, _, hy'⟩ | ⟨hda, _, hy'⟩
    · exact (hM.directionality x c d y c d hx' hy').2 ⟨rfl, rfl⟩
    · exact (hne hda).elim
    · exact (hne hca).elim
    · exact (hM.directionality x d c y d c hx' hy').2 ⟨rfl, rfl⟩
  have hContK : S.IsContinuousGraph K := by
    refine ⟨hGK, ?_⟩
    rintro ⟨G₁, G₂, hG₁, hG₂, hdisj, hsep, hunion⟩
    have hasNode : ∀ G : M, S.IsGraph G → (∀ z, S.rmem z G → S.rmem z K) →
        ∃ v : M, S.IsNode v ∧ S.rmem v G := by
      intro G hG hsub
      obtain ⟨u, hu⟩ := hM.elements G
      rcases (hmemK u).1 (hsub u hu) with hun | ⟨b, _, _, hub⟩
      · exact ⟨u, hun, hu⟩
      · exact ⟨a₀, ha₀, (hG u a₀ b hu hub).1⟩
    rcases (hunion a₀).1 ((hmemK a₀).2 (Or.inl ha₀)) with ha₁ | ha₂
    · obtain ⟨v, hv, hv₂⟩ := hasNode G₂ hG₂ fun z hz => (hunion z).2 (Or.inr hz)
      have hvne : v ≠ a₀ := fun h => hdisj a₀ ⟨ha₁, h ▸ hv₂⟩
      obtain ⟨e, _, he, _⟩ := hM.edges a₀ v ha₀ hv
      exact hsep ⟨e, a₀, v, ha₁, hv₂, (hunion e).1 ((hmemK e).2 (Or.inr ⟨v, hv, hvne, he⟩)),
        Or.inl he⟩
    · obtain ⟨v, hv, hv₁⟩ := hasNode G₁ hG₁ fun z hz => (hunion z).2 (Or.inl hz)
      have hvne : v ≠ a₀ := fun h => hdisj a₀ ⟨h ▸ hv₁, ha₂⟩
      obtain ⟨e, _, he, _⟩ := hM.edges a₀ v ha₀ hv
      exact hsep ⟨e, v, a₀, hv₁, ha₂, (hunion e).1 ((hmemK e).2 (Or.inr ⟨v, hv, hvne, he⟩)),
        Or.inr he⟩
  obtain ⟨a, ha, hna⟩ := hM.nodes K ⟨hSimpK, hContK⟩
  exact hna ((hmemK a).2 (Or.inl ha))

private theorem zfset_isZFCModel : IsZFCModel ZFSet.{0} (· ∈ ·) where
  nonempty := ⟨∅⟩
  ext := fun _ _ h => ZFSet.ext h
  empty := ⟨∅, fun _ => ZFSet.notMem_empty _⟩
  pairing := fun a b => ⟨{a, b}, fun _ => by simp⟩
  sUnion := fun x => ⟨ZFSet.sUnion x, fun _ => ZFSet.mem_sUnion⟩
  powerset := fun x => ⟨ZFSet.powerset x, fun _ =>
    ZFSet.mem_powerset.trans ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩⟩
  infinity := ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, fun _ => ZFSet.notMem_empty _⟩,
    fun x hx => ⟨insert x x, ZFSet.omega_succ hx, fun _ => by simp [or_comm]⟩⟩
  regularity := by
    intro x ⟨y, hy⟩
    obtain ⟨m, hm, hdisj⟩ := ZFSet.regularity x fun h => ZFSet.notMem_empty y (h ▸ hy)
    refine ⟨m, hm, fun z ⟨hzx, hzm⟩ => ?_⟩
    have hz : z ∈ x ∩ m := ZFSet.mem_inter.2 ⟨hzx, hzm⟩
    rw [hdisj] at hz
    exact ZFSet.notMem_empty z hz
  separation := fun _ φ p x =>
    ⟨ZFSet.sep (fun z => φ.realize (· ∈ ·) (Fin.cons z p)) x, fun _ => ZFSet.mem_sep⟩
  replacement := by
    intro _ φ p x huniq
    classical
    let f : ZFSet.{0} → ZFSet.{0} := fun u =>
      if h : ∃ v : ZFSet.{0}, φ.realize (· ∈ ·) (Fin.cons u (Fin.cons v p))
      then Classical.choose h else ∅
    have : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
    refine ⟨ZFSet.image f x, ?_⟩
    rintro v ⟨u, hux, huv⟩
    rw [ZFSet.mem_image]
    have hex : ∃ w, φ.realize (· ∈ ·) (Fin.cons u (Fin.cons w p)) := ⟨v, huv⟩
    have hfu : f u = Classical.choose hex := dif_pos hex
    exact ⟨u, hux, hfu.trans (huniq u hux _ v (Classical.choose_spec hex) huv)⟩
  choice := by
    intro x hdisj
    classical
    refine ⟨ZFSet.sep (fun z => ∃ a ∈ x, ∃ h : ∃ w : ZFSet.{0}, w ∈ a,
      z = Classical.choose h) (ZFSet.sUnion x), fun a hax => ?_⟩
    obtain ⟨hex, hpw⟩ := hdisj a hax
    refine ⟨Classical.choose hex, ⟨Classical.choose_spec hex, ?_⟩, ?_⟩
    · rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
      exact ⟨⟨a, hax, Classical.choose_spec hex⟩, a, hax, hex, rfl⟩
    · rintro w ⟨hwa, hwc⟩
      rw [ZFSet.mem_sep] at hwc
      rcases hwc.2 with ⟨b, hbx, hexb, rfl⟩
      by_cases hab : a = b
      · subst hab; rfl
      · exact (hpw b hbx hab _ ⟨hwa, Classical.choose_spec hexb⟩).elim

private def formulaCode : {n : ℕ} → SetFormula n → ℕ
  | _, .eq i j => Nat.pair 0 (Nat.pair i.1 j.1)
  | _, .mem i j => Nat.pair 1 (Nat.pair i.1 j.1)
  | _, .neg φ => Nat.pair 2 (formulaCode φ)
  | _, .conj φ ψ => Nat.pair 3 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | _, .all φ => Nat.pair 4 (formulaCode φ)

private lemma formulaCode_injective (n : ℕ) : Function.Injective (@formulaCode n) := by
  intro φ
  induction φ with
  | eq _ _ =>
    rintro (_ | _ | _ | _ | _) h <;> simp [formulaCode, Nat.pair_eq_pair] at h
    cases Fin.ext h.1; cases Fin.ext h.2; rfl
  | mem _ _ =>
    rintro (_ | _ | _ | _ | _) h <;> simp [formulaCode, Nat.pair_eq_pair] at h
    cases Fin.ext h.1; cases Fin.ext h.2; rfl
  | neg _ ih =>
    rintro (_ | _ | ψ | _ | _) h <;> simp [formulaCode, Nat.pair_eq_pair] at h
    exact congrArg _ (ih h)
  | conj _ _ ih₁ ih₂ =>
    rintro (_ | _ | _ | ⟨ψ₁, ψ₂⟩ | _) h <;> simp [formulaCode, Nat.pair_eq_pair] at h
    exact congrArg₂ _ (ih₁ h.1) (ih₂ h.2)
  | all _ ih =>
    rintro (_ | _ | _ | _ | ψ) h <;> simp [formulaCode, Nat.pair_eq_pair] at h
    exact congrArg _ (ih h)

private instance (n : ℕ) : Countable (SetFormula n) :=
  Function.Injective.countable (formulaCode_injective n)

private noncomputable def skolemStep (A : Set ZFSet.{0}) : Set ZFSet.{0} := by
  classical
  exact A ∪ ⋃ (n : ℕ) (φ : SetFormula (n + 1)) (v : Fin n → A),
    if h : ∃ x : ZFSet.{0}, φ.realize (· ∈ ·) (Fin.cons x fun i => (v i).1)
    then {Classical.choose h} else ∅

private lemma countable_skolemStep {A : Set ZFSet.{0}} (hA : A.Countable) :
    (skolemStep A).Countable := by
  classical
  have : Countable A := hA.to_subtype
  refine hA.union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
    Set.countable_iUnion fun _ => ?_)
  split_ifs
  · exact Set.countable_singleton _
  · exact Set.countable_empty

private noncomputable def skolemHull : Set ZFSet.{0} :=
  ⋃ m : ℕ, (skolemStep^[m]) ({∅} : Set ZFSet.{0})

private lemma skolemIter_mono : Monotone fun m : ℕ => (skolemStep^[m]) ({∅} : Set ZFSet.{0}) :=
  monotone_nat_of_le_succ fun _ => by
    rw [Function.iterate_succ_apply']
    exact Set.subset_union_left

private lemma countable_skolemHull : skolemHull.Countable :=
  Set.countable_iUnion fun m => by
    induction m with
    | zero => exact Set.countable_singleton _
    | succ _ ih => rw [Function.iterate_succ_apply']; exact countable_skolemStep ih

private lemma empty_mem_skolemHull : (∅ : ZFSet.{0}) ∈ skolemHull :=
  Set.mem_iUnion.2 ⟨0, Set.mem_singleton ∅⟩

private lemma fin_mem_skolemStep {n : ℕ} (v : Fin n → skolemHull) :
    ∃ m : ℕ, ∀ i : Fin n, (v i).1 ∈ (skolemStep^[m]) ({∅} : Set ZFSet.{0}) := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ _ ih =>
    obtain ⟨m₁, hm₁⟩ := ih fun i => v i.succ
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.1 (v 0).2
    refine ⟨max m₀ m₁, fun i => Fin.cases ?_ ?_ i⟩
    · exact skolemIter_mono (le_max_left _ _) hm₀
    · intro j; exact skolemIter_mono (le_max_right _ _) (hm₁ j)

private lemma val_cons {α : Type*} {s : Set α} {n : ℕ} (x : s) (v : Fin n → s) :
    (fun i : Fin (n + 1) => (@Fin.cons n (fun _ => s) x v i).1) =
      Fin.cons x.1 (fun i => (v i).1) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

private lemma skolemHull_realize :
    ∀ {n : ℕ} (φ : SetFormula n) (v : Fin n → skolemHull),
      φ.realize (fun a b : skolemHull => a.1 ∈ b.1) v ↔
        φ.realize (· ∈ ·) (fun i => (v i).1)
  | _, .eq _ _, _ => Subtype.ext_iff
  | _, .mem _ _, _ => Iff.rfl
  | _, .neg φ, v => not_congr (skolemHull_realize φ v)
  | _, .conj φ ψ, v => and_congr (skolemHull_realize φ v) (skolemHull_realize ψ v)
  | n, .all φ, v => by
    constructor
    · intro h
      by_contra hnot
      have hex' : ∃ x : ZFSet.{0}, ¬ φ.realize (· ∈ ·) (Fin.cons x fun i => (v i).1) :=
        Classical.not_forall.1 hnot
      obtain ⟨m, hm⟩ := fin_mem_skolemStep v
      let v' : Fin n → (skolemStep^[m]) ({∅} : Set ZFSet.{0}) := fun i => ⟨(v i).1, hm i⟩
      have hex : ∃ x : ZFSet.{0}, (SetFormula.neg φ).realize (· ∈ ·)
          (Fin.cons x fun i => (v' i).1) := hex'
      let w : ZFSet.{0} := Classical.choose hex
      have hw_mem : w ∈ skolemHull := by
        refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        refine Set.mem_union_right _ (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2
          ⟨.neg φ, Set.mem_iUnion.2 ⟨v', ?_⟩⟩⟩)
        simp only [dif_pos hex, Set.mem_singleton_iff, w]
      have hspec : ¬ φ.realize (· ∈ ·) (Fin.cons w fun i => (v i).1) :=
        Classical.choose_spec hex
      have hsub := (skolemHull_realize φ (Fin.cons ⟨w, hw_mem⟩ v)).1 (h ⟨w, hw_mem⟩)
      rw [val_cons] at hsub
      exact hspec hsub
    · intro h x
      rw [skolemHull_realize φ, val_cons]
      exact h x.1

private def fImp {n : ℕ} (p q : SetFormula n) : SetFormula n := .neg (.conj p (.neg q))
private def fIff {n : ℕ} (p q : SetFormula n) : SetFormula n := .conj (fImp p q) (fImp q p)
private def fOr {n : ℕ} (p q : SetFormula n) : SetFormula n := .neg (.conj (.neg p) (.neg q))
private def fEx {n : ℕ} (p : SetFormula (n + 1)) : SetFormula n := .neg (.all (.neg p))

private lemma realize_fImp {M : Type*} (mm : M → M → Prop) {n} (p q : SetFormula n) (v) :
    (fImp p q).realize mm v ↔ (p.realize mm v → q.realize mm v) := by
  simp only [fImp, SetFormula.realize]; tauto

private lemma realize_fIff {M : Type*} (mm : M → M → Prop) {n} (p q : SetFormula n) (v) :
    (fIff p q).realize mm v ↔ (p.realize mm v ↔ q.realize mm v) := by
  simp only [fIff, SetFormula.realize, realize_fImp]; tauto

private lemma realize_fOr {M : Type*} (mm : M → M → Prop) {n} (p q : SetFormula n) (v) :
    (fOr p q).realize mm v ↔ (p.realize mm v ∨ q.realize mm v) := by
  simp only [fOr, SetFormula.realize]; tauto

private lemma realize_fEx {M : Type*} (mm : M → M → Prop) {n} (p : SetFormula (n + 1)) (v) :
    (fEx p).realize mm v ↔ ∃ x : M, p.realize mm (Fin.cons x v) := by
  simp only [fEx, SetFormula.realize]
  exact ⟨fun h => by by_contra hn; exact h fun x hx => hn ⟨x, hx⟩, fun ⟨x, hx⟩ h => h x hx⟩

private def renameFormula : {m r : ℕ} → SetFormula m → (Fin m → Fin r) → SetFormula r
  | _, _, .eq i j, g => .eq (g i) (g j)
  | _, _, .mem i j, g => .mem (g i) (g j)
  | _, _, .neg f, g => .neg (renameFormula f g)
  | _, _, .conj f₁ f₂, g => .conj (renameFormula f₁ g) (renameFormula f₂ g)
  | _, _, .all f, g => .all (renameFormula f (Fin.cons 0 fun i => (g i).succ))

private lemma realize_renameFormula {M : Type*} (mm : M → M → Prop) :
    ∀ {m r : ℕ} (f : SetFormula m) (g : Fin m → Fin r) (u : Fin r → M),
      (renameFormula f g).realize mm u ↔ f.realize mm (u ∘ g)
  | _, _, .eq _ _, _, _ => Iff.rfl
  | _, _, .mem _ _, _, _ => Iff.rfl
  | _, _, .neg f, g, u => not_congr (realize_renameFormula mm f g u)
  | _, _, .conj f₁ f₂, g, u =>
      and_congr (realize_renameFormula mm f₁ g u) (realize_renameFormula mm f₂ g u)
  | _, _, .all f, g, u => forall_congr' fun a => (realize_renameFormula mm f _ _).trans <| by
      have : Fin.cons a u ∘ Fin.cons 0 (fun i => (g i).succ) = Fin.cons a (u ∘ g) :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      rw [this]

private lemma skolem_exists {n : ℕ} (φ : SetFormula (n + 1)) (v : Fin n → skolemHull)
    (h : ∃ x : ZFSet.{0}, φ.realize (· ∈ ·) (Fin.cons x fun i => (v i).1)) :
    ∃ x : skolemHull, φ.realize (fun a b : skolemHull => a.1 ∈ b.1) (Fin.cons x v) := by
  by_contra hno
  have hall : (SetFormula.all (.neg φ)).realize (fun a b : skolemHull => a.1 ∈ b.1) v :=
    fun x hx => hno ⟨x, hx⟩
  have hall' := (skolemHull_realize (.all (.neg φ)) v).1 hall
  rcases h with ⟨x, hx⟩
  exact hall' x hx

private lemma c2 {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 2) → α) :
    @Fin.cons (n + 2) (fun _ => α) a v 2 = v 1 := rfl

private lemma c3 {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 3) → α) :
    @Fin.cons (n + 3) (fun _ => α) a v 3 = v 2 := rfl

private lemma exists_type0_zfc : ∃ (M : Type) (mem : M → M → Prop), IsZFCModel M mem := by
  let H := skolemHull
  let memH : H → H → Prop := fun a b => a.1 ∈ b.1
  have hZ := zfset_isZFCModel
  have hModelH : IsZFCModel H memH :=
    { nonempty := ⟨⟨∅, empty_mem_skolemHull⟩⟩
      ext := fun x y h => by
        let f : SetFormula 2 := .all (fIff (.mem 0 1) (.mem 0 2))
        have hf : f.realize memH (Fin.cons x (Fin.cons y Fin.elim0)) := fun z => by
          simpa only [realize_fIff, SetFormula.realize, Fin.cons_zero, Fin.cons_one, c2] using h z
        have hf' := (skolemHull_realize f (Fin.cons x (Fin.cons y Fin.elim0))).1 hf
        exact Subtype.ext (ZFSet.ext fun z => by
          simpa only [realize_fIff, SetFormula.realize, Fin.cons_zero, Fin.cons_one, c2] using hf' z)
      empty := ⟨⟨∅, empty_mem_skolemHull⟩, fun z => ZFSet.notMem_empty z.1⟩
      pairing := fun a b => by
        let φ : SetFormula 3 := .all (fIff (.mem 0 1) (fOr (.eq 0 2) (.eq 0 3)))
        obtain ⟨p, hp⟩ := hZ.pairing a.1 b.1
        obtain ⟨p', hp'⟩ := skolem_exists φ (Fin.cons a (Fin.cons b Fin.elim0)) ⟨p, fun z => by
          simpa only [realize_fIff, realize_fOr, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2, c3] using hp z⟩
        exact ⟨p', fun z => by
          simpa only [realize_fIff, realize_fOr, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2, c3] using hp' z⟩
      sUnion := fun x => by
        let φ : SetFormula 2 := .all (fIff (.mem 0 1) (fEx (.conj (.mem 0 3) (.mem 1 0))))
        obtain ⟨u, hu⟩ := hZ.sUnion x.1
        obtain ⟨u', hu'⟩ := skolem_exists φ (Fin.cons x Fin.elim0) ⟨u, fun z => by
          simpa only [realize_fIff, realize_fEx, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2, c3] using hu z⟩
        exact ⟨u', fun z => by
          simpa only [realize_fIff, realize_fEx, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2, c3] using hu' z⟩
      powerset := fun x => by
        let φ : SetFormula 2 := .all (fIff (.mem 0 1) (.all (fImp (.mem 0 1) (.mem 0 3))))
        obtain ⟨p, hp⟩ := hZ.powerset x.1
        obtain ⟨p', hp'⟩ := skolem_exists φ (Fin.cons x Fin.elim0) ⟨p, fun z => by
          simpa only [realize_fIff, realize_fImp, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2, c3] using hp z⟩
        exact ⟨p', fun z => by
          simpa only [realize_fIff, realize_fImp, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2, c3] using hp' z⟩
      infinity := by
        let φ : SetFormula 1 := .conj
          (fEx (.conj (.mem 0 1) (.all (.neg (.mem 0 1)))))
          (.all (fImp (.mem 0 1) (fEx (.conj (.mem 0 2)
            (.all (fIff (.mem 0 1) (fOr (.mem 0 2) (.eq 0 2))))))))
        obtain ⟨w, hw⟩ := hZ.infinity
        obtain ⟨w', hw'⟩ := skolem_exists φ Fin.elim0 ⟨w, by
          simpa only [φ, realize_fEx, realize_fImp, realize_fIff, realize_fOr, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2] using hw⟩
        exact ⟨w', by
          simpa only [φ, realize_fEx, realize_fImp, realize_fIff, realize_fOr, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2] using hw'⟩
      regularity := fun x ⟨y, hy⟩ => by
        let φ : SetFormula 2 := .conj (.mem 0 1) (.all (.neg (.conj (.mem 0 2) (.mem 0 1))))
        obtain ⟨m, hm⟩ := hZ.regularity x.1 ⟨y.1, hy⟩
        exact skolem_exists φ (Fin.cons x Fin.elim0) ⟨m, hm⟩
      separation := fun k ψ p x => by
        let g : Fin (k + 1) → Fin (k + 3) := Fin.cases 0 fun i => i.succ.succ.succ
        let φ : SetFormula (k + 2) :=
          .all (fIff (.mem 0 1) (.conj (.mem 0 2) (renameFormula ψ g)))
        obtain ⟨s, hs⟩ := hZ.separation k ψ (fun i => (p i).1) x.1
        obtain ⟨s', hs'⟩ := skolem_exists φ (Fin.cons x p) ⟨s, fun z => by
          simp only [realize_fIff, SetFormula.realize, realize_renameFormula,
            Fin.cons_zero, Fin.cons_one, c2]
          rw [val_cons]
          have hg : (Fin.cons z (Fin.cons s (Fin.cons x.1 fun i => (p i).1)) ∘ g) =
              Fin.cons z (fun i => (p i).1) :=
            funext fun i => Fin.cases rfl (fun _ => rfl) i
          rw [hg]; exact hs z⟩
        refine ⟨s', fun z => ?_⟩
        have hz := hs' z
        simp only [realize_fIff, SetFormula.realize, realize_renameFormula,
          Fin.cons_zero, Fin.cons_one, c2] at hz
        have hg : Fin.cons z (Fin.cons s' (Fin.cons x p)) ∘ g = Fin.cons z p :=
          funext fun i => Fin.cases rfl (fun _ => rfl) i
        rwa [hg] at hz
      replacement := fun k ψ p x huniq => by
        let gu1 : Fin (k + 2) → Fin (k + 4) :=
          Fin.cases 2 (Fin.cases 1 fun i => i.succ.succ.succ.succ)
        let gu2 : Fin (k + 2) → Fin (k + 4) :=
          Fin.cases 2 (Fin.cases 0 fun i => i.succ.succ.succ.succ)
        let funiq : SetFormula (k + 1) :=
          .all (fImp (.mem 0 1) (.all (.all
            (fImp (renameFormula ψ gu1) (fImp (renameFormula ψ gu2) (.eq 1 0))))))
        have huniqH : funiq.realize memH (Fin.cons x p) := by
          intro u
          simp only [realize_fImp, SetFormula.realize, realize_renameFormula,
            Fin.cons_zero, Fin.cons_one]
          intro hux v₁ v₂ h1 h2
          have e1 : Fin.cons v₂ (Fin.cons v₁ (Fin.cons u (Fin.cons x p))) ∘ gu1 =
              Fin.cons u (Fin.cons v₁ p) :=
            funext fun i => Fin.cases rfl (Fin.cases rfl fun _ => rfl) i
          have e2 : Fin.cons v₂ (Fin.cons v₁ (Fin.cons u (Fin.cons x p))) ∘ gu2 =
              Fin.cons u (Fin.cons v₂ p) :=
            funext fun i => Fin.cases rfl (Fin.cases rfl fun _ => rfl) i
          rw [e1] at h1; rw [e2] at h2
          exact huniq u hux v₁ v₂ h1 h2
        have huniqZ : ∀ u ∈ x.1, ∀ v₁ v₂ : ZFSet.{0},
            ψ.realize (· ∈ ·) (Fin.cons u (Fin.cons v₁ fun i => (p i).1)) →
            ψ.realize (· ∈ ·) (Fin.cons u (Fin.cons v₂ fun i => (p i).1)) → v₁ = v₂ := by
          have hf := (skolemHull_realize funiq (Fin.cons x p)).1 huniqH
          intro u hux v₁ v₂ h1 h2
          have hu := hf u
          simp only [realize_fImp, SetFormula.realize, realize_renameFormula,
            Fin.cons_zero, Fin.cons_one] at hu
          rw [val_cons] at hu
          have e1 : (Fin.cons v₂ (Fin.cons v₁ (Fin.cons u (Fin.cons x.1 fun i => (p i).1))) ∘ gu1) =
              Fin.cons u (Fin.cons v₁ fun i => (p i).1) :=
            funext fun i => Fin.cases rfl (Fin.cases rfl fun _ => rfl) i
          have e2 : (Fin.cons v₂ (Fin.cons v₁ (Fin.cons u (Fin.cons x.1 fun i => (p i).1))) ∘ gu2) =
              Fin.cons u (Fin.cons v₂ fun i => (p i).1) :=
            funext fun i => Fin.cases rfl (Fin.cases rfl fun _ => rfl) i
          exact hu hux v₁ v₂ (e1.symm ▸ h1) (e2.symm ▸ h2)
        obtain ⟨y, hy⟩ := hZ.replacement k ψ (fun i => (p i).1) x.1 huniqZ
        let gr : Fin (k + 2) → Fin (k + 4) :=
          Fin.cases 0 (Fin.cases 1 fun i => i.succ.succ.succ.succ)
        let φ : SetFormula (k + 2) :=
          .all (fImp (fEx (.conj (.mem 0 3) (renameFormula ψ gr))) (.mem 0 1))
        obtain ⟨y', hy'⟩ := skolem_exists φ (Fin.cons x p) ⟨y, fun v => by
          simp only [realize_fImp, realize_fEx, SetFormula.realize, realize_renameFormula,
            Fin.cons_zero, Fin.cons_one, c3, val_cons]
          rintro ⟨u, hux, huv⟩
          have er : (Fin.cons u (Fin.cons v (Fin.cons y (Fin.cons x.1 fun i => (p i).1))) ∘ gr) =
              Fin.cons u (Fin.cons v fun i => (p i).1) :=
            funext fun i => Fin.cases rfl (Fin.cases rfl fun _ => rfl) i
          rw [er] at huv
          exact hy v ⟨u, hux, huv⟩⟩
        refine ⟨y', fun v ⟨u, hux, huv⟩ => ?_⟩
        have hv := hy' v
        simp only [realize_fImp, realize_fEx, SetFormula.realize, realize_renameFormula,
          Fin.cons_zero, Fin.cons_one, c3] at hv
        refine hv ⟨u, hux, ?_⟩
        have er : Fin.cons u (Fin.cons v (Fin.cons y' (Fin.cons x p))) ∘ gr =
            Fin.cons u (Fin.cons v p) :=
          funext fun i => Fin.cases rfl (Fin.cases rfl fun _ => rfl) i
        rwa [er]
      choice := fun x hdisj => by
        let fdisj : SetFormula 1 := .all (fImp (.mem 0 1) (.conj
          (fEx (.mem 0 1))
          (.all (fImp (.mem 0 2) (fImp (.neg (.eq 1 0))
            (.all (.neg (.conj (.mem 0 2) (.mem 0 1)))))))))
        have hdH : fdisj.realize memH (Fin.cons x Fin.elim0) := fun a => by
          simpa only [realize_fImp, realize_fEx, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2] using hdisj a
        have hdZ := (skolemHull_realize fdisj (Fin.cons x Fin.elim0)).1 hdH
        obtain ⟨c, hc⟩ := hZ.choice x.1 fun a => by
          simpa only [realize_fImp, realize_fEx, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2] using hdZ a
        let φ : SetFormula 2 := .all (fImp (.mem 0 2) (fEx (.conj
          (.conj (.mem 0 1) (.mem 0 2))
          (.all (fImp (.conj (.mem 0 2) (.mem 0 3)) (.eq 0 1))))))
        obtain ⟨c', hc'⟩ := skolem_exists φ (Fin.cons x Fin.elim0) ⟨c, fun a => by
          simpa only [realize_fImp, realize_fEx, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2, c3] using hc a⟩
        exact ⟨c', fun a => by
          simpa only [realize_fImp, realize_fEx, SetFormula.realize,
            Fin.cons_zero, Fin.cons_one, c2, c3] using hc' a⟩ }
  have : Countable H := countable_skolemHull.to_subtype
  obtain ⟨_, hfn⟩ := exists_injective_nat H
  have : Small.{0} H := small_of_injective hfn
  let e : H ≃ Shrink.{0} H := equivShrink H
  let M : Type := Shrink.{0} H
  let memM : M → M → Prop := fun a b => memH (e.symm a) (e.symm b)
  have htr : ∀ {n} (f : SetFormula n) (u : Fin n → M),
      f.realize memM u ↔ f.realize memH (e.symm ∘ u) := by
    intro n f
    induction f with
    | eq _ _ => intro _; exact e.symm.injective.eq_iff.symm
    | mem _ _ => intro _; rfl
    | neg _ ih => intro u; exact not_congr (ih u)
    | conj _ _ ih1 ih2 => intro u; exact and_congr (ih1 u) (ih2 u)
    | all _ ih =>
      intro u
      refine ⟨fun h a => ?_, fun h a => ?_⟩
      · have ha := (ih (Fin.cons (e a) u)).1 (h (e a))
        have heq : e.symm ∘ Fin.cons (e a) u = Fin.cons a (e.symm ∘ u) :=
          funext fun i => Fin.cases (e.symm_apply_apply a) (fun _ => rfl) i
        rwa [heq] at ha
      · refine (ih (Fin.cons a u)).2 ?_
        have heq : e.symm ∘ Fin.cons a u = Fin.cons (e.symm a) (e.symm ∘ u) :=
          funext fun i => Fin.cases rfl (fun _ => rfl) i
        rw [heq]; exact h (e.symm a)
  refine ⟨M, memM,
    { nonempty := hModelH.nonempty.map e
      ext := fun _ _ h => e.symm.injective (hModelH.ext _ _ fun z => by
        simpa [memM] using h (e z))
      empty := let ⟨a, ha⟩ := hModelH.empty; ⟨e a, fun z => by simpa [memM] using ha (e.symm z)⟩
      pairing := fun a b => by
        obtain ⟨p, hp⟩ := hModelH.pairing (e.symm a) (e.symm b)
        exact ⟨e p, fun z => by
          simp only [memM, e.symm_apply_apply, hp (e.symm z), e.symm.injective.eq_iff]⟩
      sUnion := fun x => by
        obtain ⟨u, hu⟩ := hModelH.sUnion (e.symm x)
        refine ⟨e u, fun z => ?_⟩
        simp only [memM, e.symm_apply_apply, hu (e.symm z)]
        exact ⟨fun ⟨y, h⟩ => ⟨e y, by simpa using h⟩, fun ⟨y, h⟩ => ⟨e.symm y, h⟩⟩
      powerset := fun x => by
        obtain ⟨p, hp⟩ := hModelH.powerset (e.symm x)
        refine ⟨e p, fun z => ?_⟩
        simp only [memM, e.symm_apply_apply, hp (e.symm z)]
        exact ⟨fun h w hw => h (e.symm w) hw,
          fun h w hw => by simpa using h (e w) (by simpa using hw)⟩
      infinity := by
        obtain ⟨w, ⟨a, haw, ha⟩, hs⟩ := hModelH.infinity
        refine ⟨e w, ⟨e a, by simpa [memM], fun z => by simpa [memM] using ha (e.symm z)⟩,
          fun x hx => ?_⟩
        obtain ⟨s, hsw, hss⟩ := hs (e.symm x) (by simpa [memM] using hx)
        exact ⟨e s, by simpa [memM], fun z => by
          simp only [memM, e.symm_apply_apply, hss (e.symm z), e.symm.injective.eq_iff]⟩
      regularity := fun x ⟨y, hy⟩ => by
        obtain ⟨m, hmx, hm⟩ := hModelH.regularity (e.symm x) ⟨e.symm y, hy⟩
        exact ⟨e m, by simpa [memM], fun z hz => hm (e.symm z) (by simpa [memM] using hz)⟩
      separation := fun k φ p x => by
        obtain ⟨s, hs⟩ := hModelH.separation k φ (e.symm ∘ p) (e.symm x)
        refine ⟨e s, fun z => ?_⟩
        simp only [memM, e.symm_apply_apply, hs (e.symm z), htr]
        have heq : e.symm ∘ Fin.cons z p = Fin.cons (e.symm z) (e.symm ∘ p) :=
          funext fun i => Fin.cases rfl (fun _ => rfl) i
        rw [heq]
      replacement := fun k φ p x huniq => by
        have huniq' : ∀ u, memH u (e.symm x) → ∀ v₁ v₂,
            φ.realize memH (Fin.cons u (Fin.cons v₁ (e.symm ∘ p))) →
            φ.realize memH (Fin.cons u (Fin.cons v₂ (e.symm ∘ p))) → v₁ = v₂ := by
          intro u hux v₁ v₂ h1 h2
          refine e.injective (huniq (e u) (by simpa [memM]) (e v₁) (e v₂) ?_ ?_)
          · rw [htr]
            have heq : e.symm ∘ Fin.cons (e u) (Fin.cons (e v₁) p) =
                Fin.cons u (Fin.cons v₁ (e.symm ∘ p)) :=
              funext fun i => Fin.cases (e.symm_apply_apply u)
                (Fin.cases (e.symm_apply_apply v₁) fun _ => rfl) i
            rwa [heq]
          · rw [htr]
            have heq : e.symm ∘ Fin.cons (e u) (Fin.cons (e v₂) p) =
                Fin.cons u (Fin.cons v₂ (e.symm ∘ p)) :=
              funext fun i => Fin.cases (e.symm_apply_apply u)
                (Fin.cases (e.symm_apply_apply v₂) fun _ => rfl) i
            rwa [heq]
        obtain ⟨y, hy⟩ := hModelH.replacement k φ (e.symm ∘ p) (e.symm x) huniq'
        refine ⟨e y, fun v ⟨u, hux, huv⟩ => ?_⟩
        simp only [memM, e.symm_apply_apply]
        refine hy (e.symm v) ⟨e.symm u, hux, ?_⟩
        rw [htr] at huv
        have heq : e.symm ∘ Fin.cons u (Fin.cons v p) =
            Fin.cons (e.symm u) (Fin.cons (e.symm v) (e.symm ∘ p)) :=
          funext fun i => Fin.cases rfl (Fin.cases rfl fun _ => rfl) i
        rwa [heq] at huv
      choice := fun x hdisj => by
        obtain ⟨c, hc⟩ := hModelH.choice (e.symm x) fun a hax => by
          obtain ⟨⟨z, hz⟩, hpw⟩ := hdisj (e a) (by simpa [memM])
          exact ⟨⟨e.symm z, by simpa [memM] using hz⟩, fun b hbx hab z hz =>
            hpw (e b) (by simpa [memM]) (fun h => hab (e.injective h))
              (e z) (by simpa [memM] using hz)⟩
        refine ⟨e c, fun a hax => ?_⟩
        obtain ⟨z, hz, huniq⟩ := hc (e.symm a) hax
        exact ⟨e z, by simpa [memM] using hz, fun w hw =>
          e.symm.injective (by simpa using huniq (e.symm w) (by simpa [memM] using hw))⟩ }⟩

theorem disproof : ¬ (∃ I : RelativeInterpretation, I.ValidInZFC) := by
  rintro ⟨I, hI⟩
  obtain ⟨M, mem, hM⟩ := exists_type0_zfc
  obtain ⟨_, _, _, _, _, Q, _, _, _, S, _, _, _, hS⟩ := hI M mem hM
  exact no_st_model S hS

end OMA.P_mo_471617

/-- `ZFC` cannot relatively interpret the Structure Theory of MathOverflow question 471617. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471617.main) :=
  OMA.P_mo_471617.disproof
