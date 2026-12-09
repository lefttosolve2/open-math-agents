import OMAStatements.S_mo_397581
import Mathlib.Logic.Equiv.Defs

/-!
Proof of inconsistency for MathOverflow 397581:
From `Infinity`, there exist two distinct nodes `a ≠ b`. By `Comprehension` on
the singleton predicates `y = a` and `y = b`, we obtain two distinct small
continuous single-node graphs `Ga = {a}` and `Gb = {b}`. They are isomorphic
(`Ga ≈ Gb`), so `Abstraction` gives `M.S Ga = M.S Gb`. Meanwhile `Separateness`
gives that `M.S Ga` and `M.S Gb` are disjoint, forcing `M.S Ga` to be empty,
which contradicts `Atomicity`.
-/

open OMA.S_mo_397581

private theorem node_isSingleton {U : Type} (M : StructureTheory U) {a : U}
    (ha : isNode M.arrow a) : isSingleton M.mem a := by
  rcases ha with ⟨x, b, h | h⟩
  · exact (M.naturality x a b h).2.1
  · exact (M.naturality x b a h).2.2

private theorem singleton_graph {U : Type} (M : StructureTheory U) {a : U}
    (ha : isNode M.arrow a) :
    ∃ G : U, (∀ y : U, M.mem y G ↔ y = a) ∧
      isGraph M.mem M.arrow G ∧
      isContinuous M.mem M.arrow G ∧
      (∃ s : U, isScatterOf M.mem M.arrow s G ∧ StrictlySubnumerous M.mem s M.nodesSet) := by
  have haSing : isSingleton M.mem a := node_isSingleton M ha
  obtain ⟨G, hG⟩ := M.comprehension (fun y => y = a) ⟨a, haSing, rfl⟩
  have hGmem : ∀ y : U, M.mem y G ↔ y = a := by
    intro y
    constructor
    · intro hy
      exact ((hG y).1 hy).2
    · intro hy
      exact (hG y).2 ⟨hy ▸ haSing, hy⟩
  have hGgraph : isGraph M.mem M.arrow G := by
    intro x u v hx hax
    have hxa : x = a := (hGmem x).1 hx
    subst hxa
    exact False.elim (M.dichotomy x ha ⟨u, v, hax⟩)
  have hGcont : isContinuous M.mem M.arrow G := by
    refine ⟨hGgraph, ?_⟩
    rintro ⟨X, Y, hXY, _, hUnion⟩
    have hXsub : ∀ z : U, M.mem z X → z = a := fun z hz =>
      (hGmem z).1 ((hUnion z).2 (Or.inl hz))
    have hYsub : ∀ z : U, M.mem z Y → z = a := fun z hz =>
      (hGmem z).1 ((hUnion z).2 (Or.inr hz))
    obtain ⟨x₀, hx₀⟩ := M.atomicity X
    obtain ⟨y₀, hy₀⟩ := M.atomicity Y
    have hx₀a : x₀ = a := hXsub x₀ hx₀
    have hy₀a : y₀ = a := hYsub y₀ hy₀
    have hXeq : ∀ z : U, M.mem z X ↔ z = a := fun z =>
      ⟨hXsub z, fun hza => hza ▸ hx₀a ▸ hx₀⟩
    have hYeq : ∀ z : U, M.mem z Y ↔ z = a := fun z =>
      ⟨hYsub z, fun hza => hza ▸ hy₀a ▸ hy₀⟩
    exact hXY (M.extensionality X Y (fun z => (hXeq z).trans (hYeq z).symm))
  have hGscat : isScatterOf M.mem M.arrow G G := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [(hGmem x).1 hx]
      exact ha
    · intro x
      constructor
      · intro hx
        refine ⟨hx, ?_⟩
        rw [(hGmem x).1 hx]
        exact ha
      · intro hx
        exact hx.1
  have hGsub : Subnumerous M.mem G M.nodesSet := by
    refine ⟨fun _ => ⟨a, (M.nodesSet_spec a).2 ha⟩, ?_⟩
    intro x₁ x₂ _
    apply Subtype.ext
    exact ((hGmem x₁.1).1 x₁.2).trans ((hGmem x₂.1).1 x₂.2).symm
  refine ⟨G, hGmem, hGgraph, hGcont, G, hGscat, hGsub, ?_⟩
  intro hSurj
  rcases hSurj with ⟨f, hf⟩
  rcases M.infinity with ⟨I, _, sI, hsI, _, g, hg⟩
  have h01 : (g 0).1 ≠ (g 1).1 := by
    intro heq
    exact Nat.zero_ne_one (hg (Subtype.ext heq))
  have hg0node : isNode M.arrow (g 0).1 := hsI.1 (g 0).1 (g 0).2
  have hg1node : isNode M.arrow (g 1).1 := hsI.1 (g 1).1 (g 1).2
  let x0 : {x : U // M.mem x M.nodesSet} := ⟨(g 0).1, (M.nodesSet_spec _).2 hg0node⟩
  let x1 : {x : U // M.mem x M.nodesSet} := ⟨(g 1).1, (M.nodesSet_spec _).2 hg1node⟩
  have heq_f : f x0 = f x1 :=
    Subtype.ext (((hGmem _).1 (f x0).2).trans ((hGmem _).1 (f x1).2).symm)
  exact h01 (congrArg (fun z : {x : U // M.mem x M.nodesSet} => z.1) (hf heq_f))

theorem OMA.solution : type_of% @OMA.S_mo_397581.main := by
  intro U M
  rcases M.infinity with ⟨I, _, sI, hsI, _, g, hg⟩
  have ha : isNode M.arrow (g 0).1 := hsI.1 (g 0).1 (g 0).2
  have hb : isNode M.arrow (g 1).1 := hsI.1 (g 1).1 (g 1).2
  have hab : (g 0).1 ≠ (g 1).1 := fun h => Nat.zero_ne_one (hg (Subtype.ext h))
  obtain ⟨Ga, hGa_mem, hGa_graph, hGa_cont, sGa, hsGa, hGa_small⟩ := singleton_graph M ha
  obtain ⟨Gb, hGb_mem, hGb_graph, hGb_cont, sGb, hsGb, hGb_small⟩ := singleton_graph M hb
  have hGaGb_ne : Ga ≠ Gb := by
    intro heq
    have hmem : M.mem (g 0).1 Gb := heq ▸ (hGa_mem (g 0).1).2 rfl
    exact hab ((hGb_mem (g 0).1).1 hmem)
  have hIso : isGraphIso M.mem M.arrow Ga Gb := by
    refine ⟨sGa, sGb, hsGa, hsGb, ?_⟩
    have hSa : ∀ x : {x : U // M.mem x sGa}, x.1 = (g 0).1 := fun x =>
      (hGa_mem x.1).1 ((hsGa.2 x.1).1 x.2).1
    have hSb : ∀ y : {y : U // M.mem y sGb}, y.1 = (g 1).1 := fun y =>
      (hGb_mem y.1).1 ((hsGb.2 y.1).1 y.2).1
    have ha_sGa : M.mem (g 0).1 sGa := (hsGa.2 (g 0).1).2 ⟨(hGa_mem _).2 rfl, ha⟩
    have hb_sGb : M.mem (g 1).1 sGb := (hsGb.2 (g 1).1).2 ⟨(hGb_mem _).2 rfl, hb⟩
    let f : {x : U // M.mem x sGa} ≃ {y : U // M.mem y sGb} :=
      { toFun := fun _ => ⟨(g 1).1, hb_sGb⟩
        invFun := fun _ => ⟨(g 0).1, ha_sGa⟩
        left_inv := fun x => Subtype.ext (hSa x).symm
        right_inv := fun y => Subtype.ext (hSb y).symm }
    refine ⟨f, fun x y => ?_⟩
    constructor
    · rintro ⟨k, hkGa, hkar⟩
      have hka : k = (g 0).1 := (hGa_mem k).1 hkGa
      subst hka
      exact False.elim (M.dichotomy (g 0).1 ha ⟨x.1, y.1, hkar⟩)
    · rintro ⟨l, hlGb, hlar⟩
      have hlb : l = (g 1).1 := (hGb_mem l).1 hlGb
      subst hlb
      exact False.elim (M.dichotomy (g 1).1 hb ⟨(f x).1, (f y).1, hlar⟩)
  have hSeq : M.S Ga = M.S Gb := M.abstraction Ga Gb hGa_graph hGb_graph hIso
  have hDisj := M.separateness Ga Gb hGaGb_ne hGa_cont ⟨sGa, hsGa, hGa_small⟩
    hGb_cont ⟨sGb, hsGb, hGb_small⟩
  obtain ⟨z, hz⟩ := M.atomicity (M.S Ga)
  exact hDisj z ⟨hz, hSeq ▸ hz⟩
