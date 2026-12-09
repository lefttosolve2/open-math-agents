import OMAStatements.S_mo_471617
import Mathlib.Logic.Equiv.Defs

/-!
Proof of inconsistency for MathOverflow 471617:
1. From `nonempty`, `elements`, `comprehension`, and `nodes_exhaust`, there exists at least one node `a₀`.
2. Using `edges_total` from `a₀`, for every node `b` there is a unique edge `e_b` with `edge e_b a₀ b`.
   By `comprehension`, form the star graph `G` consisting of all nodes together with `{e_b | isNode b}`.
3. `G` is a graph (`isGraph`), simple (`isSimple`, via `directionality` and `dichotomy`), and
   continuous (`isContinuous`, since every node in any piece is connected to `a₀` by `e_b`).
4. Thus `isSCG M.mem M.edge G`, so `nodes_exhaust` gives a node `a ∉ G`, contradicting `a ∈ G`.
-/

open OMA.S_mo_471617

private theorem atom_isElm {U : Type} (M : StructureTheory U) {a : U}
    (ha : isAtom M.mem a) : isElm M.mem a := by
  obtain ⟨y, hy⟩ := M.elements a
  have hya : y = a := ((ha y).1 hy).2
  exact ⟨a, hya ▸ hy⟩

private theorem node_isElm {U : Type} (M : StructureTheory U) {a : U}
    (ha : isNode M.edge a) : isElm M.mem a := by
  rcases ha with ⟨b, x, h | h⟩
  · exact atom_isElm M (M.simplicity x a b h).2.1
  · exact atom_isElm M (M.simplicity x b a h).2.2

private theorem exists_node {U : Type} (M : StructureTheory U) : ∃ a : U, isNode M.edge a := by
  obtain ⟨x₀⟩ := M.nonempty
  obtain ⟨y₀, hy₀⟩ := M.elements x₀
  have hy₀_elm : isElm M.mem y₀ := ⟨x₀, hy₀⟩
  by_cases h : ∃ a : U, isNode M.edge a
  · exact h
  · obtain ⟨G₀, hG₀⟩ := M.comprehension (fun y => y = y₀) ⟨y₀, hy₀_elm, rfl⟩
    have hG₀_mem : ∀ y : U, M.mem y G₀ ↔ y = y₀ := fun y =>
      ⟨fun hy => ((hG₀ y).1 hy).2, fun hy => (hG₀ y).2 ⟨hy ▸ hy₀_elm, hy⟩⟩
    have hG₀_graph : isGraph M.mem M.edge G₀ := by
      intro x a b _ hxab
      exact False.elim (h ⟨a, b, x, Or.inl hxab⟩)
    have hG₀_simple : isSimple M.mem M.edge G₀ := by
      refine ⟨hG₀_graph, fun u v e₁ e₂ _ _ he₁ _ => ?_⟩
      rcases he₁ with h1 | h1
      · exact False.elim (h ⟨u, v, e₁, Or.inl h1⟩)
      · exact False.elim (h ⟨v, u, e₁, Or.inl h1⟩)
    have hG₀_cont : isContinuous M.mem M.edge G₀ := by
      refine ⟨hG₀_graph, ?_⟩
      rintro ⟨X, Y, hXY, _, hUnion⟩
      have hXsub : ∀ z : U, M.mem z X → z = y₀ := fun z hz =>
        (hG₀_mem z).1 ((hUnion z).2 (Or.inl hz))
      have hYsub : ∀ z : U, M.mem z Y → z = y₀ := fun z hz =>
        (hG₀_mem z).1 ((hUnion z).2 (Or.inr hz))
      obtain ⟨x₁, hx₁⟩ := M.elements X
      obtain ⟨y₁, hy₁⟩ := M.elements Y
      have hx₁_eq : x₁ = y₀ := hXsub x₁ hx₁
      have hy₁_eq : y₁ = y₀ := hYsub y₁ hy₁
      have hXeq : ∀ z : U, M.mem z X ↔ z = y₀ := fun z =>
        ⟨hXsub z, fun hz => hz ▸ hx₁_eq ▸ hx₁⟩
      have hYeq : ∀ z : U, M.mem z Y ↔ z = y₀ := fun z =>
        ⟨hYsub z, fun hz => hz ▸ hy₁_eq ▸ hy₁⟩
      exact hXY (M.extensionality X Y (fun z => (hXeq z).trans (hYeq z).symm))
    obtain ⟨a, ha, _⟩ := M.nodes_exhaust G₀ ⟨hG₀_simple, hG₀_cont⟩
    exact ⟨a, ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_471617.main := by
  intro U M
  obtain ⟨a₀, ha₀⟩ := exists_node M
  let φ : U → Prop := fun y => isNode M.edge y ∨ ∃ b : U, isNode M.edge b ∧ M.edge y a₀ b
  obtain ⟨G, hG⟩ := M.comprehension φ ⟨a₀, node_isElm M ha₀, Or.inl ha₀⟩
  have hG_mem : ∀ y : U, M.mem y G ↔ φ y := by
    intro y
    constructor
    · intro hy
      exact ((hG y).1 hy).2
    · intro hy
      rcases hy with hyn | ⟨b, hb, hye⟩
      · exact (hG y).2 ⟨node_isElm M hyn, Or.inl hyn⟩
      · exact (hG y).2 ⟨atom_isElm M (M.simplicity y a₀ b hye).1, Or.inr ⟨b, hb, hye⟩⟩
  have hG_graph : isGraph M.mem M.edge G := by
    intro x u v hx hxu
    rcases (hG_mem x).1 hx with hxn | ⟨b, hb, hxb⟩
    · exact False.elim (M.dichotomy x hxn ⟨u, v, hxu⟩)
    · have hpair := (M.directionality x a₀ b x u v hxb hxu).1 rfl
      rw [← hpair.1, ← hpair.2]
      exact ⟨(hG_mem a₀).2 (Or.inl ha₀), (hG_mem b).2 (Or.inl hb)⟩
  have hG_simple : isSimple M.mem M.edge G := by
    refine ⟨hG_graph, fun u v e₁ e₂ he₁ he₂ h1 h2 => ?_⟩
    rcases (hG_mem e₁).1 he₁ with h1n | ⟨b₁, _, he₁b⟩
    · rcases h1 with h1a | h1a
      · exact False.elim (M.dichotomy e₁ h1n ⟨u, v, h1a⟩)
      · exact False.elim (M.dichotomy e₁ h1n ⟨v, u, h1a⟩)
    · rcases (hG_mem e₂).1 he₂ with h2n | ⟨b₂, _, he₂b⟩
      · rcases h2 with h2a | h2a
        · exact False.elim (M.dichotomy e₂ h2n ⟨u, v, h2a⟩)
        · exact False.elim (M.dichotomy e₂ h2n ⟨v, u, h2a⟩)
      · have hp1 : (a₀ = u ∧ b₁ = v) ∨ (a₀ = v ∧ b₁ = u) := by
          rcases h1 with h1a | h1a
          · exact Or.inl ((M.directionality e₁ a₀ b₁ e₁ u v he₁b h1a).1 rfl)
          · exact Or.inr ((M.directionality e₁ a₀ b₁ e₁ v u he₁b h1a).1 rfl)
        have hp2 : (a₀ = u ∧ b₂ = v) ∨ (a₀ = v ∧ b₂ = u) := by
          rcases h2 with h2a | h2a
          · exact Or.inl ((M.directionality e₂ a₀ b₂ e₂ u v he₂b h2a).1 rfl)
          · exact Or.inr ((M.directionality e₂ a₀ b₂ e₂ v u he₂b h2a).1 rfl)
        have hb12 : b₁ = b₂ := by
          rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp2 with ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩
          · exact huv2.symm
          · exact huv1.symm.trans huv2.symm
          · exact huv1.symm.trans huv2.symm
          · exact huv2.symm
        subst hb12
        exact (M.directionality e₁ a₀ b₁ e₂ a₀ b₁ he₁b he₂b).2 ⟨rfl, rfl⟩
  have sub_has_node : ∀ X : U, isGraph M.mem M.edge X → (∀ z : U, M.mem z X → M.mem z G) →
      ∃ b : U, M.mem b X ∧ isNode M.edge b := by
    intro X hX hsub
    obtain ⟨z, hz⟩ := M.elements X
    rcases (hG_mem z).1 (hsub z hz) with hzn | ⟨b, hb, hzb⟩
    · exact ⟨z, hz, hzn⟩
    · exact ⟨b, (hX z a₀ b hz hzb).2, hb⟩
  have hG_cont : isContinuous M.mem M.edge G := by
    refine ⟨hG_graph, ?_⟩
    rintro ⟨X, Y, _, ⟨hXg, hYg, hNConn⟩, hUnion⟩
    have hXsub : ∀ z : U, M.mem z X → M.mem z G := fun z hz => (hUnion z).2 (Or.inl hz)
    have hYsub : ∀ z : U, M.mem z Y → M.mem z G := fun z hz => (hUnion z).2 (Or.inr hz)
    obtain ⟨c, hcX, hcnode⟩ := sub_has_node X hXg hXsub
    obtain ⟨b, hbY, hbnode⟩ := sub_has_node Y hYg hYsub
    obtain ⟨eb, _, heb, _⟩ := M.edges_total a₀ b ha₀ hbnode
    obtain ⟨ec, _, hec, _⟩ := M.edges_total a₀ c ha₀ hcnode
    have hebG : M.mem eb G := (hG_mem eb).2 (Or.inr ⟨b, hbnode, heb⟩)
    have hecG : M.mem ec G := (hG_mem ec).2 (Or.inr ⟨c, hcnode, hec⟩)
    rcases (hUnion eb).1 hebG with hebX | hebY
    · exact hNConn ⟨eb, a₀, b, heb, Or.inl ⟨(hXg eb a₀ b hebX heb).1, hbY⟩⟩
    · have ha₀Y : M.mem a₀ Y := (hYg eb a₀ b hebY heb).1
      exact hNConn ⟨ec, a₀, c, hec, Or.inr ⟨ha₀Y, hcX⟩⟩
  obtain ⟨a, ha, haNotG⟩ := M.nodes_exhaust G ⟨hG_simple, hG_cont⟩
  exact haNotG ((hG_mem a).2 (Or.inl ha))
