import OMAStatements.S_mo_469845

/-!
# Solution for MathOverflow 469845

Given any nonempty finite graph `G` on `V`, we let `n = Nat.card (RootedCycles G)` and form
`H` on `V ⊕ Fin n` by placing `G` on the left summand and `n` isolated vertices on the right.
- `Sum.inl` gives an induced graph embedding `G ↪g H`.
- Because `n` isolated vertices have no incident edges, every cycle in `H` lies entirely in the
  left summand, yielding an injection `RootedCycles H → RootedCycles G`.
- Thus `Nat.card (RootedCycles H) ≤ n ≤ Fintype.card (V ⊕ Fin n)`.
-/

namespace OMA.S_mo_469845_Proof

private lemma walk_support_head? {V : Type} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), w.support.head? = some u
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl

private lemma walk_support_eq_imp {V : Type} {G : SimpleGraph V} :
    ∀ {u v : V} (w₁ w₂ : G.Walk u v), w₁.support = w₂.support → w₁ = w₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, hs => by
    have := congrArg List.length hs
    simp [SimpleGraph.Walk.support_cons] at this
  | _, _, .cons _ _, .nil, hs => by
    have := congrArg List.length hs
    simp [SimpleGraph.Walk.support_cons] at this
  | _, _, .cons (v := v₁) h₁ w₁, .cons (v := v₂) h₂ w₂, hs => by
    simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hs
    rcases hs with ⟨_, htail⟩
    have hmid := congrArg List.head? htail
    rw [walk_support_head?, walk_support_head?] at hmid
    injection hmid with hv
    subst hv
    congr 1
    exact walk_support_eq_imp w₁ w₂ htail

private lemma support_length_le_of_isCycle {V : Type} [Fintype V] {G : SimpleGraph V}
    {v : V} {w : G.Walk v v} (hw : w.IsCycle) :
    w.support.length ≤ Fintype.card V + 1 := by
  have hnd : w.support.tail.Nodup := hw.support_nodup
  have hle : w.support.tail.length ≤ Fintype.card V := hnd.length_le_card
  have hpos : w.support ≠ [] := SimpleGraph.Walk.support_ne_nil w
  rw [List.length_tail] at hle
  omega

private lemma finite_rootedCycles {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finite (OMA.S_mo_469845.RootedCycles G) := by
  let φ : OMA.S_mo_469845.RootedCycles G → (Fin (Fintype.card V + 1) → Option V) :=
    fun c i => c.2.1.support[i.val]?
  refine Finite.of_injective φ ?_
  rintro ⟨v₁, w₁, hw₁⟩ ⟨v₂, w₂, hw₂⟩ hφ
  have hsupp : w₁.support = w₂.support := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < Fintype.card V + 1
    · exact congrFun hφ ⟨i, hi⟩
    · have hl₁ := support_length_le_of_isCycle hw₁
      have hl₂ := support_length_le_of_isCycle hw₂
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hv : v₁ = v₂ := by
    have hhd := congrArg List.head? hsupp
    rw [walk_support_head?, walk_support_head?] at hhd
    injection hhd
  subst hv
  congr 1
  exact Subtype.ext (walk_support_eq_imp w₁ w₂ hsupp)

private def padGraph {V : Type} (G : SimpleGraph V) (n : ℕ) : SimpleGraph (V ⊕ Fin n) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | _, _ => False
  symm := ⟨by
    rintro (u | i) (v | j) h
    · dsimp at h ⊢
      have := G.symm
      apply this.symm
      exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | i) h
    · dsimp at h
      have := G.loopless
      exact absurd h (this.irrefl u)
    · exact h⟩

private def padEmbed {V : Type} (G : SimpleGraph V) (n : ℕ) : G ↪g padGraph G n where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by intro a b; rfl

private lemma padAdj_inl {V : Type} {G : SimpleGraph V} {n : ℕ} {u v : V}
    (h : (padGraph G n).Adj (Sum.inl u) (Sum.inl v)) : G.Adj u v := h

private def padWalkProj {V : Type} {G : SimpleGraph V} {n : ℕ} :
    ∀ {u v : V}, (padGraph G n).Walk (Sum.inl u) (Sum.inl v) → G.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons (v := Sum.inl _) h w => .cons (padAdj_inl h) (padWalkProj w)
  | _, _, .cons (v := Sum.inr _) h _ => False.elim h

private lemma padWalkProj_support {V : Type} {G : SimpleGraph V} {n : ℕ} :
    ∀ {u v : V} (w : (padGraph G n).Walk (Sum.inl u) (Sum.inl v)),
      w.support = (padWalkProj w).support.map Sum.inl
  | _, _, .nil => by
    simp [padWalkProj, SimpleGraph.Walk.support_nil]
  | _, _, .cons (v := Sum.inl _) h w => by
    simp [padWalkProj, SimpleGraph.Walk.support_cons, padWalkProj_support w]
  | _, _, .cons (v := Sum.inr _) h _ => False.elim h

private lemma padWalkProj_map {V : Type} {G : SimpleGraph V} {n : ℕ}
    {u v : V} (w : (padGraph G n).Walk (Sum.inl u) (Sum.inl v)) :
    (padWalkProj w).map (padEmbed G n).toHom = w := by
  have h1 : ((padWalkProj w).map (padEmbed G n).toHom :
      (padGraph G n).Walk (Sum.inl u) (Sum.inl v)).support =
      (padWalkProj w).support.map Sum.inl := by
    rw [SimpleGraph.Walk.support_map]
    rfl
  exact walk_support_eq_imp
    ((padWalkProj w).map (padEmbed G n).toHom : (padGraph G n).Walk (Sum.inl u) (Sum.inl v))
    w (h1.trans (padWalkProj_support w).symm)

private lemma padWalkProj_inj {V : Type} {G : SimpleGraph V} {n : ℕ}
    {u v : V} {w₁ w₂ : (padGraph G n).Walk (Sum.inl u) (Sum.inl v)}
    (h : padWalkProj w₁ = padWalkProj w₂) : w₁ = w₂ := by
  apply walk_support_eq_imp
  rw [padWalkProj_support w₁, padWalkProj_support w₂, h]

end OMA.S_mo_469845_Proof

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  intro V _ _ G
  let n : ℕ := Nat.card (OMA.S_mo_469845.RootedCycles G)
  refine ⟨n, OMA.S_mo_469845_Proof.padGraph G n, ⟨OMA.S_mo_469845_Proof.padEmbed G n⟩, ?_⟩
  have : Finite (OMA.S_mo_469845.RootedCycles G) :=
    OMA.S_mo_469845_Proof.finite_rootedCycles G
  let ψ : OMA.S_mo_469845.RootedCycles (OMA.S_mo_469845_Proof.padGraph G n) →
      OMA.S_mo_469845.RootedCycles G := fun c =>
    match c with
    | ⟨Sum.inl v, w, hw⟩ =>
      ⟨v, OMA.S_mo_469845_Proof.padWalkProj w, by
        have hmap := OMA.S_mo_469845_Proof.padWalkProj_map w
        rw [← hmap] at hw
        exact hw.of_map⟩
    | ⟨Sum.inr i, w, hw⟩ =>
      False.elim (by
        cases w with
        | nil => exact hw.ne_nil rfl
        | cons h _ => exact h)
  have hψ : Function.Injective ψ := by
    rintro ⟨u₁ | i₁, w₁, hw₁⟩ ⟨u₂ | i₂, w₂, hw₂⟩ heq
    · have hu : u₁ = u₂ := congrArg Sigma.fst heq
      subst hu
      congr 1
      have hw : OMA.S_mo_469845_Proof.padWalkProj w₁ =
          OMA.S_mo_469845_Proof.padWalkProj w₂ :=
        congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp heq).2)
      exact Subtype.ext (OMA.S_mo_469845_Proof.padWalkProj_inj hw)
    · exfalso
      cases w₂ with
      | nil => exact hw₂.ne_nil rfl
      | cons h _ => exact h
    · exfalso
      cases w₁ with
      | nil => exact hw₁.ne_nil rfl
      | cons h _ => exact h
    · exfalso
      cases w₁ with
      | nil => exact hw₁.ne_nil rfl
      | cons h _ => exact h
  calc Nat.card (OMA.S_mo_469845.RootedCycles (OMA.S_mo_469845_Proof.padGraph G n))
      ≤ n := Nat.card_le_card_of_injective ψ hψ
    _ ≤ Fintype.card (V ⊕ Fin n) := by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact Nat.le_add_left n _
