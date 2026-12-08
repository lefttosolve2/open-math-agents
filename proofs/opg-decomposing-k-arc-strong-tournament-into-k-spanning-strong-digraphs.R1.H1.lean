-- Credit: @longvvy
import OMAReductions.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1

/-!
# Proof of Bang-Jensen–Yeo Theorem (`k = 2`) for Tournaments

Every 2-arc-strong tournament decomposes into two arc-disjoint spanning strong digraphs
(Bang-Jensen & Yeo, Combinatorica 24, 2004).

We give a self-contained proof by strong induction on `|V|`, using Lovász's (1976) proof of
Edmonds' `k = 2` branching theorem.
-/

open Finset OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs

namespace BJY2

open Classical

/-! ## Section 0: Core Definitions, Reversal, Cuts, and Degrees -/

private lemma rtg_mono {V : Type} {P Q : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen P u v) (hf : ∀ a b, P a b → Q a b) :
    Relation.ReflTransGen Q u v := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hf _ _ hbc)

private abbrev rtg1 {V : Type} {P : V → V → Prop} {u v : V} (h : P u v) :
    Relation.ReflTransGen P u v := Relation.ReflTransGen.single h

private lemma rtg_head {V : Type} {P : V → V → Prop} {u v w : V}
    (h1 : P u v) (h2 : Relation.ReflTransGen P v w) :
    Relation.ReflTransGen P u w := Relation.ReflTransGen.head h1 h2

def HasStrongDecomp {V : Type} (G : Digraph V) : Prop :=
  ∃ col : V → V → Fin 2, ∀ i : Fin 2,
    IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

private lemma hasStrongDecomp_of_pred {V : Type} {G : Digraph V} (P0 P1 : V → V → Prop)
    (h0 : ∀ u v, P0 u v → G.Adj u v)
    (h1 : ∀ u v, P1 u v → G.Adj u v)
    (hdisj : ∀ u v, ¬ (P0 u v ∧ P1 u v))
    (hs0 : IsStrong ⟨P0⟩) (hs1 : IsStrong ⟨P1⟩) : HasStrongDecomp G := by
  classical
  refine ⟨fun u v => if P0 u v then 0 else 1, fun i => ?_⟩
  fin_cases i
  · intro u v
    exact rtg_mono (hs0 u v) (fun a b hab => ⟨h0 a b hab, by have hp : P0 a b := hab; simp [hp]⟩)
  · intro u v
    exact rtg_mono (hs1 u v) (fun a b hab =>
      ⟨h1 a b hab, by
        have hnp : ¬ P0 a b := fun hp => hdisj a b ⟨hp, hab⟩
        simp [hnp]⟩)

private lemma isStrong_of_hub {V : Type} {P : V → V → Prop} (r : V)
    (hout : ∀ v, Relation.ReflTransGen P r v)
    (hin : ∀ v, Relation.ReflTransGen P v r) : IsStrong ⟨P⟩ :=
  fun u v => (hin u).trans (hout v)

private def rev {V : Type} (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

private lemma isTournament_rev {V : Type} {G : Digraph V} (hT : IsTournament G) :
    IsTournament (rev G) :=
  ⟨hT.1, fun u v hne => hT.2 v u hne.symm⟩

private lemma reflTransGen_rev {V : Type} {R : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen R u v) :
    Relation.ReflTransGen (fun a b => R b a) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact rtg_head hbc ih

private lemma isStrong_rev {V : Type} {G : Digraph V} (hS : IsStrong G) :
    IsStrong (rev G) :=
  fun u v => reflTransGen_rev (hS v u)

private lemma isKArcStrong_rev {V : Type} {G : Digraph V} {k : ℕ} (hS : IsKArcStrong G k) :
    IsKArcStrong (rev G) k := by
  classical
  intro F hF
  let F' : Finset (V × V) := F.image Prod.swap
  have hF' : F'.card < k := (Finset.card_image_le).trans_lt hF
  have hs := hS F' hF'
  intro u v
  have hpath := reflTransGen_rev (hs v u)
  exact rtg_mono hpath fun a b ⟨hab, hnot⟩ => ⟨hab, fun hmem => hnot (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)⟩

private lemma hasStrongDecomp_of_rev {V : Type} {G : Digraph V}
    (h : HasStrongDecomp (rev G)) : HasStrongDecomp G := by
  rcases h with ⟨col, hcol⟩
  refine ⟨fun u v => col v u, fun i => ?_⟩
  intro u v
  exact rtg_mono (reflTransGen_rev (hcol i v u)) (fun a b hab => hab)

private noncomputable def cutArcs {V : Type} [DecidableEq V] (G : Digraph V)
    (A B : Finset V) : Finset (V × V) := by
  classical
  exact (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)

private lemma mem_cutArcs {V : Type} [DecidableEq V] {G : Digraph V} {A B : Finset V}
    {p : V × V} :
    p ∈ cutArcs G A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
  classical
  simp [cutArcs, Finset.mem_product, and_assoc]

private lemma isKArcStrong_iff_cut {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {k : ℕ} :
    IsKArcStrong G k ↔
      ∀ S : Finset V, S.Nonempty → (univ \ S).Nonempty →
        k ≤ (cutArcs G S (univ \ S)).card := by
  classical
  constructor
  · intro hS S hSne hCne
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu⟩ := hSne
    obtain ⟨v, hv⟩ := hCne
    have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have hpath := hS (cutArcs G S (univ \ S)) hlt u v
    have hstay : ∀ w, Relation.ReflTransGen (deleteArcs G (cutArcs G S (univ \ S))).Adj u w →
        w ∈ S := by
      intro w hw
      induction hw with
      | refl => exact hu
      | tail _ hbc ih =>
        by_contra hnot
        exact hbc.2 (mem_cutArcs.mpr ⟨ih, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, hbc.1⟩)
    exact hv' (hstay v hpath)
  · intro hcut F hF u v
    let S : Finset V := univ.filter (fun w => Relation.ReflTransGen (deleteArcs G F).Adj u w)
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    by_contra hnot
    have hvC : v ∈ univ \ S := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [S, hnot]
    have hsub : cutArcs G S (univ \ S) ⊆ F := by
      intro p hp
      rcases mem_cutArcs.mp hp with ⟨hp1, hp2, hadj⟩
      by_contra hnp
      have hp1' : Relation.ReflTransGen (deleteArcs G F).Adj u p.1 := (Finset.mem_filter.mp hp1).2
      have hp2' : p.2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1'.tail ⟨hadj, hnp⟩⟩
      exact (Finset.mem_sdiff.mp hp2).2 hp2'
    have hle : (cutArcs G S (univ \ S)).card ≤ F.card := Finset.card_le_card hsub
    have hge := hcut S ⟨u, huS⟩ ⟨v, hvC⟩
    omega

private lemma isStrong_iff_cut {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} :
    IsStrong G ↔
      ∀ S : Finset V, S.Nonempty → (univ \ S).Nonempty →
        1 ≤ (cutArcs G S (univ \ S)).card := by
  have h1 : IsStrong G ↔ IsKArcStrong G 1 := by
    constructor
    · intro hs F hF
      have hFe : F = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hFe
      intro u v
      exact rtg_mono (hs u v) (fun a b hab => ⟨hab, by simp⟩)
    · intro h1 u v
      exact rtg_mono (h1 ∅ (by simp) u v) (fun a b hab => hab.1)
  rw [h1, isKArcStrong_iff_cut]

private noncomputable def outNbrs {V : Type} [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical
  exact univ.filter (fun w => G.Adj v w)

private noncomputable def inNbrs {V : Type} [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical
  exact univ.filter (fun u => G.Adj u v)

private lemma mem_outNbrs {V : Type} [Fintype V] {G : Digraph V} {v w : V} :
    w ∈ outNbrs G v ↔ G.Adj v w := by
  classical simp [outNbrs]

private lemma mem_inNbrs {V : Type} [Fintype V] {G : Digraph V} {v u : V} :
    u ∈ inNbrs G v ↔ G.Adj u v := by
  classical simp [inNbrs]

private lemma outNbrs_rev {V : Type} [Fintype V] (G : Digraph V) (v : V) :
    outNbrs (rev G) v = inNbrs G v := by
  ext u; simp [mem_outNbrs, mem_inNbrs, rev]

private lemma inNbrs_rev {V : Type} [Fintype V] (G : Digraph V) (v : V) :
    inNbrs (rev G) v = outNbrs G v := by
  ext u; simp [mem_outNbrs, mem_inNbrs, rev]

private lemma tour_adj_or {V : Type} {G : Digraph V} (hT : IsTournament G)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (by have := (hT.2 u v hne).not.mp h; push Not at this; exact this)

private lemma tour_not_symm {V : Type} {G : Digraph V} (hT : IsTournament G)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u := by
  have hne : u ≠ v := fun heq => by subst heq; exact hT.1 u h
  exact (hT.2 u v hne).mp h

private lemma outDeg_ge_of_kArcStrong {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {k : ℕ} (hT : IsTournament G) (hS : IsKArcStrong G k)
    (hcard : 2 ≤ Fintype.card V) (v : V) : k ≤ (outNbrs G v).card := by
  classical
  have hne : (univ \ {v}).Nonempty := by
    have : (univ \ ({v} : Finset V)).card = Fintype.card V - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]
    exact Finset.card_pos.mp (by omega)
  have hcut := isKArcStrong_iff_cut.mp hS {v} (Finset.singleton_nonempty v) hne
  have heq : (cutArcs G {v} (univ \ {v})).card = (outNbrs G v).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rcases mem_cutArcs.mp hp with ⟨hp1, _, hadj⟩
      rw [Finset.mem_singleton.mp hp1] at hadj
      exact mem_outNbrs.mpr hadj
    · intro p1 hp1 p2 hp2 h2
      have h1a := Finset.mem_singleton.mp (mem_cutArcs.mp hp1).1
      have h1b := Finset.mem_singleton.mp (mem_cutArcs.mp hp2).1
      exact Prod.ext (h1a.trans h1b.symm) h2
    · intro w hw
      have hadj := mem_outNbrs.mp hw
      have hne' : w ≠ v := fun h => by subst h; exact hT.1 w hadj
      refine ⟨(v, w), mem_cutArcs.mpr ⟨Finset.mem_singleton_self v, ?_, hadj⟩, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr hne'⟩
  omega

private lemma inDeg_ge_of_kArcStrong {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} {k : ℕ} (hT : IsTournament G) (hS : IsKArcStrong G k)
    (hcard : 2 ≤ Fintype.card V) (v : V) : k ≤ (inNbrs G v).card := by
  have h := outDeg_ge_of_kArcStrong (isTournament_rev hT) (isKArcStrong_rev hS) hcard v
  rwa [outNbrs_rev] at h

private lemma outDeg_add_inDeg_tournament {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (v : V) :
    (outNbrs G v).card + (inNbrs G v).card + 1 = Fintype.card V := by
  classical
  have hdisj : Disjoint (outNbrs G v) (inNbrs G v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact tour_not_symm hT (mem_outNbrs.mp h1) (mem_inNbrs.mp h2)
  have hunion : outNbrs G v ∪ inNbrs G v = univ.erase v := by
    ext w
    simp only [Finset.mem_union, mem_outNbrs, mem_inNbrs, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro (h | h) <;> exact fun heq => by subst heq; exact hT.1 w h
    · intro hne
      exact tour_adj_or hT hne.symm
  have h1 : (outNbrs G v).card + (inNbrs G v).card = (univ.erase v).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h2 : (univ.erase v).card + 1 = Fintype.card V := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  omega

private lemma sum_outDeg_eq_sum_inDeg {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) :
    ∑ v : V, (outNbrs G v).card = ∑ v : V, (inNbrs G v).card := by
  classical
  have h1 : ∑ v : V, (outNbrs G v).card =
      ∑ v : V, ∑ w : V, if G.Adj v w then 1 else 0 :=
    Finset.sum_congr rfl fun v _ => by unfold outNbrs; rw [Finset.card_filter]
  have h2 : ∑ v : V, (inNbrs G v).card =
      ∑ v : V, ∑ u : V, if G.Adj u v then 1 else 0 :=
    Finset.sum_congr rfl fun v _ => by unfold inNbrs; rw [Finset.card_filter]
  rw [h1, h2, Finset.sum_comm]

private lemma two_mul_sum_outDeg_tournament {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) :
    2 * ∑ v : V, (outNbrs G v).card = Fintype.card V * (Fintype.card V - 1) := by
  have hsum : ∑ v : V, ((outNbrs G v).card + (inNbrs G v).card + 1) =
      ∑ _v : V, Fintype.card V :=
    Finset.sum_congr rfl fun v _ => outDeg_add_inDeg_tournament hT v
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at hsum
  rw [← sum_outDeg_eq_sum_inDeg G] at hsum
  have hcard : Fintype.card V * Fintype.card V =
      Fintype.card V * (Fintype.card V - 1) + Fintype.card V := by
    cases h : Fintype.card V with
    | zero => simp
    | succ m => simp [Nat.mul_succ]
  omega

private lemma tournament_arcs_in_subset {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (A : Finset V) :
    2 * (cutArcs G A A).card = A.card * (A.card - 1) := by
  classical
  let G' : Digraph {v : V // v ∈ A} := ⟨fun u w => G.Adj u.1 w.1⟩
  have hT' : IsTournament G' :=
    ⟨fun v => hT.1 v.1, fun u w hne => hT.2 u.1 w.1 (fun h => hne (Subtype.ext h))⟩
  have h := two_mul_sum_outDeg_tournament hT'
  have hcard : Fintype.card {v : V // v ∈ A} = A.card := Fintype.card_coe A
  rw [hcard] at h
  have hsum : ∑ v : {v : V // v ∈ A}, (outNbrs G' v).card = (cutArcs G A A).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      have hp2 := mem_outNbrs.mp (Finset.mem_sigma.mp hp).2
      exact mem_cutArcs.mpr ⟨p.1.2, p.2.2, hp2⟩
    · intro p1 _ p2 _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Sigma.ext (Subtype.ext h1) (heq_of_eq (Subtype.ext h2))
    · intro q hq
      rcases mem_cutArcs.mp hq with ⟨h1, h2, hadj⟩
      exact ⟨⟨⟨q.1, h1⟩, ⟨q.2, h2⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_outNbrs.mpr hadj⟩, rfl⟩
  omega

private lemma cutArcs_subset_add_internal {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (A : Finset V) :
    (cutArcs G A (univ \ A)).card + (cutArcs G A A).card =
      ∑ u ∈ A, (outNbrs G u).card := by
  classical
  have hdisj : Disjoint (cutArcs G A (univ \ A)) (cutArcs G A A) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_sdiff.mp (mem_cutArcs.mp h1).2.1).2 (mem_cutArcs.mp h2).2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : cutArcs G A (univ \ A) ∪ cutArcs G A A = cutArcs G A univ := by
    ext p
    simp only [Finset.mem_union, mem_cutArcs, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hp : p.2 ∈ A <;> tauto
  rw [hunion, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    rcases mem_cutArcs.mp hp with ⟨h1, _, hadj⟩
    exact Finset.mem_sigma.mpr ⟨h1, mem_outNbrs.mpr hadj⟩
  · intro p1 _ p2 _ heq
    cases p1; cases p2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    exact Prod.ext heq.1 heq.2
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
    exact ⟨(q.1, q.2), mem_cutArcs.mpr ⟨h1, Finset.mem_univ _, mem_outNbrs.mp h2⟩, rfl⟩

/-! ## Section 1: Lovász (1976) Proof of Edmonds' `k = 2` Out-Branching Theorem -/

private structure MultiDigraph (V E : Type) where
  src : E → V
  tgt : E → V

private noncomputable def inCut {V E : Type} [DecidableEq V] [DecidableEq E]
    (M : MultiDigraph V E) (A : Finset E) (S : Finset V) : Finset E := by
  classical
  exact A.filter (fun e => M.src e ∉ S ∧ M.tgt e ∈ S)

private lemma mem_inCut {V E : Type} [DecidableEq V] [DecidableEq E]
    {M : MultiDigraph V E} {A : Finset E} {S : Finset V} {e : E} :
    e ∈ inCut M A S ↔ e ∈ A ∧ M.src e ∉ S ∧ M.tgt e ∈ S := by
  classical simp [inCut]

private lemma inCut_submodular {V E : Type} [DecidableEq V] [DecidableEq E]
    (M : MultiDigraph V E) (A : Finset E) (X Y : Finset V) :
    (inCut M A (X ∩ Y)).card + (inCut M A (X ∪ Y)).card ≤
      (inCut M A X).card + (inCut M A Y).card := by
  classical
  have hcard : ∀ S : Finset V,
      (inCut M A S).card = ∑ e ∈ A, if (M.src e ∉ S ∧ M.tgt e ∈ S) then 1 else 0 := fun S => by
    unfold inCut; rw [Finset.card_filter]
  rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hsX : M.src e ∈ X <;> by_cases hsY : M.src e ∈ Y <;>
    by_cases htX : M.tgt e ∈ X <;> by_cases htY : M.tgt e ∈ Y <;>
    simp [Finset.mem_inter, Finset.mem_union, hsX, hsY, htX, htY]

private def BranchAdj {V E : Type} (M : MultiDigraph V E) (B : Finset E) (u v : V) : Prop :=
  ∃ e ∈ B, M.src e = u ∧ M.tgt e = v

private structure IsOutBranching {V E : Type} (M : MultiDigraph V E) (r : V)
    (R : Finset V) (B : Finset E) : Prop where
  root_mem : r ∈ R
  ends_mem : ∀ e ∈ B, M.src e ∈ R ∧ M.tgt e ∈ R ∧ M.tgt e ≠ r
  unique_in : ∀ v ∈ R, v ≠ r → ∃! e, e ∈ B ∧ M.tgt e = v
  reach : ∀ v ∈ R, Relation.ReflTransGen (BranchAdj M B) r v

private lemma isOutBranching_insert {V E : Type} [DecidableEq V] [DecidableEq E]
    {M : MultiDigraph V E} {r : V} {R : Finset V} {B : Finset E}
    (hB : IsOutBranching M r R B) {e : E}
    (hsrc : M.src e ∈ R) (htgt : M.tgt e ∉ R) :
    IsOutBranching M r (insert (M.tgt e) R) (insert e B) where
  root_mem := Finset.mem_insert_of_mem hB.root_mem
  ends_mem := by
    intro e' he'
    rcases Finset.mem_insert.mp he' with rfl | he'
    · exact ⟨Finset.mem_insert_of_mem hsrc, Finset.mem_insert_self _ _,
        fun h => htgt (h ▸ hB.root_mem)⟩
    · rcases hB.ends_mem e' he' with ⟨h1, h2, h3⟩
      exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
  unique_in := by
    intro v hv hvr
    rcases Finset.mem_insert.mp hv with rfl | hvR
    · refine ⟨e, ⟨Finset.mem_insert_self _ _, rfl⟩, ?_⟩
      rintro e' ⟨he', ht'⟩
      rcases Finset.mem_insert.mp he' with rfl | he'B
      · rfl
      · exfalso; exact htgt (ht' ▸ (hB.ends_mem e' he'B).2.1)
    · obtain ⟨e0, ⟨he0B, he0t⟩, huniq⟩ := hB.unique_in v hvR hvr
      refine ⟨e0, ⟨Finset.mem_insert_of_mem he0B, he0t⟩, ?_⟩
      rintro e' ⟨he', ht'⟩
      rcases Finset.mem_insert.mp he' with rfl | he'B
      · exfalso; exact htgt (ht' ▸ hvR)
      · exact huniq e' ⟨he'B, ht'⟩
  reach := by
    intro v hv
    have hmono : ∀ a b, BranchAdj M B a b → BranchAdj M (insert e B) a b :=
      fun a b ⟨e', he', h1, h2⟩ => ⟨e', Finset.mem_insert_of_mem he', h1, h2⟩
    rcases Finset.mem_insert.mp hv with rfl | hvR
    · exact (rtg_mono (hB.reach (M.src e) hsrc) hmono).tail
        ⟨e, Finset.mem_insert_self _ _, rfl, rfl⟩
    · exact rtg_mono (hB.reach v hvR) hmono

private lemma exists_outBranching_of_cut_one {V E : Type} [DecidableEq V] [DecidableEq E]
    (M : MultiDigraph V E) (r : V) (W : Finset V) (A : Finset E)
    (hrW : r ∈ W) (hA : ∀ e ∈ A, M.src e ∈ W ∧ M.tgt e ∈ W)
    (h1 : ∀ S : Finset V, S ⊆ W → S.Nonempty → r ∉ S → 1 ≤ (inCut M A S).card) :
    ∃ B ⊆ A, IsOutBranching M r W B := by
  classical
  suffices ∀ m : ℕ, ∀ R : Finset V, ∀ B : Finset E,
      R ⊆ W → B ⊆ A → IsOutBranching M r R B → W.card - R.card ≤ m →
      ∃ B' ⊆ A, IsOutBranching M r W B' by
    exact this W.card {r} ∅ (Finset.singleton_subset_iff.mpr hrW) (Finset.empty_subset _)
      ⟨Finset.mem_singleton_self r, by simp, by simp, fun v hv => by
        rw [Finset.mem_singleton.mp hv]⟩ (by omega)
  intro m
  induction m with
  | zero =>
    intro R B hRW hBA hB hm
    have hR : R = W := Finset.eq_of_subset_of_card_le hRW (by omega)
    exact ⟨B, hBA, hR ▸ hB⟩
  | succ m ih =>
    intro R B hRW hBA hB hm
    by_cases hR : R = W
    · exact ⟨B, hBA, hR ▸ hB⟩
    · have hCne : (W \ R).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
        hR (Finset.Subset.antisymm hRW hsub)
      have hrnot : r ∉ W \ R := fun h => (Finset.mem_sdiff.mp h).2 hB.root_mem
      have hpos : 0 < (inCut M A (W \ R)).card := by
        have := h1 (W \ R) Finset.sdiff_subset hCne hrnot; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      rcases mem_inCut.mp he with ⟨heA, hsrc, htgt⟩
      have hsrcR : M.src e ∈ R := by
        by_contra hns
        exact hsrc (Finset.mem_sdiff.mpr ⟨(hA e heA).1, hns⟩)
      have htgtR : M.tgt e ∉ R := (Finset.mem_sdiff.mp htgt).2
      have hcard' : (insert (M.tgt e) R).card = R.card + 1 := Finset.card_insert_of_notMem htgtR
      exact ih (insert (M.tgt e) R) (insert e B)
        (Finset.insert_subset (hA e heA).2 hRW) (Finset.insert_subset heA hBA)
        (isOutBranching_insert hB hsrcR htgtR) (by omega)

private lemma lovasz_step {V E : Type} [DecidableEq V] [DecidableEq E]
    (M : MultiDigraph V E) (r : V) (W : Finset V) (A : Finset E)
    (R : Finset V) (B : Finset E)
    (hA : ∀ e ∈ A, M.src e ∈ W ∧ M.tgt e ∈ W)
    (hRW : R ⊆ W) (_hBA : B ⊆ A) (_hB : IsOutBranching M r R B) (hR : R ≠ W)
    (h1 : ∀ S : Finset V, S ⊆ W → S.Nonempty → r ∉ S → 1 ≤ (inCut M (A \ B) S).card)
    (h2 : ∀ S : Finset V, S ⊆ W → S.Nonempty → Disjoint S R → 2 ≤ (inCut M (A \ B) S).card) :
    ∃ e ∈ A \ B, M.src e ∈ R ∧ M.tgt e ∉ R ∧ M.tgt e ∈ W ∧
      (∀ S : Finset V, S ⊆ W → S.Nonempty → r ∉ S →
        1 ≤ (inCut M (A \ insert e B) S).card) ∧
      (∀ S : Finset V, S ⊆ W → S.Nonempty → Disjoint S (insert (M.tgt e) R) →
        2 ≤ (inCut M (A \ insert e B) S).card) := by
  classical
  let Tight : Finset V → Prop := fun S =>
    S ⊆ W ∧ S.Nonempty ∧ r ∉ S ∧ (S \ R).Nonempty ∧ (inCut M (A \ B) S).card = 1
  have hcut_erase : ∀ (e : E) (S : Finset V),
      inCut M (A \ insert e B) S = (inCut M (A \ B) S).erase e := by
    intro e S
    ext e'
    simp only [mem_inCut, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto
  have h2_preserve : ∀ (e : E),
      ∀ S : Finset V, S ⊆ W → S.Nonempty → Disjoint S (insert (M.tgt e) R) →
        2 ≤ (inCut M (A \ insert e B) S).card := by
    intro e S hSW hSne hdisj
    have hdisjR : Disjoint S R := hdisj.mono_right (Finset.subset_insert _ _)
    have htnot : M.tgt e ∉ S := fun ht =>
      Finset.disjoint_left.mp hdisj ht (Finset.mem_insert_self _ _)
    have henot : e ∉ inCut M (A \ B) S := fun hm => htnot (mem_inCut.mp hm).2.2
    rw [hcut_erase, Finset.erase_eq_of_notMem henot]
    exact h2 S hSW hSne hdisjR
  by_cases hT : ∃ S : Finset V, Tight S
  · let Tset : Finset (Finset V) := W.powerset.filter Tight
    have hTne : Tset.Nonempty := by
      rcases hT with ⟨S, hS⟩
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS⟩⟩
    obtain ⟨S0, hS0mem, hS0min⟩ := Finset.exists_min_image Tset Finset.card hTne
    have hS0 : Tight S0 := (Finset.mem_filter.mp hS0mem).2
    rcases hS0 with ⟨hS0W, hS0ne, hS0r, hS0out, hS0card⟩
    have hge2 := h2 (S0 \ R) (Finset.sdiff_subset.trans hS0W) hS0out Finset.sdiff_disjoint
    have hdiff_ne : (inCut M (A \ B) (S0 \ R) \ inCut M (A \ B) S0).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h1' := Finset.card_sdiff_add_card_inter (inCut M (A \ B) (S0 \ R)) (inCut M (A \ B) S0)
      have h2' : (inCut M (A \ B) (S0 \ R) ∩ inCut M (A \ B) S0).card ≤
          (inCut M (A \ B) S0).card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨e, he⟩ := hdiff_ne
    rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
    rcases mem_inCut.mp he1 with ⟨heRem, hsrcNotOut, htgtOut⟩
    rcases Finset.mem_sdiff.mp htgtOut with ⟨htgtS0, htgtNotR⟩
    have hsrcS0 : M.src e ∈ S0 := by
      by_contra hns
      exact he2 (mem_inCut.mpr ⟨heRem, hns, htgtS0⟩)
    have hsrcR : M.src e ∈ R := by
      by_contra hnr
      exact hsrcNotOut (Finset.mem_sdiff.mpr ⟨hsrcS0, hnr⟩)
    refine ⟨e, heRem, hsrcR, htgtNotR, hS0W htgtS0, ?_, h2_preserve e⟩
    intro S hSW hSne hSr
    rw [hcut_erase]
    by_cases heS : e ∈ inCut M (A \ B) S
    · have hSge : 1 ≤ (inCut M (A \ B) S).card := h1 S hSW hSne hSr
      by_contra hlt
      have hScard : (inCut M (A \ B) S).card = 1 := by
        rw [Finset.card_erase_of_mem heS] at hlt; omega
      rcases mem_inCut.mp heS with ⟨_, hsrcNotS, htgtS⟩
      have hinter_W : S ∩ S0 ⊆ W := Finset.inter_subset_left.trans hSW
      have hinter_ne : (S ∩ S0).Nonempty := ⟨M.tgt e, Finset.mem_inter.mpr ⟨htgtS, htgtS0⟩⟩
      have hinter_r : r ∉ S ∩ S0 := fun hr => hSr (Finset.mem_inter.mp hr).1
      have hinter_out : ((S ∩ S0) \ R).Nonempty :=
        ⟨M.tgt e, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨htgtS, htgtS0⟩, htgtNotR⟩⟩
      have hunion_W : S ∪ S0 ⊆ W := Finset.union_subset hSW hS0W
      have hunion_ne : (S ∪ S0).Nonempty := hSne.mono Finset.subset_union_left
      have hunion_r : r ∉ S ∪ S0 := fun hr => by
        rcases Finset.mem_union.mp hr with hr | hr
        · exact hSr hr
        · exact hS0r hr
      have hsub := inCut_submodular M (A \ B) S S0
      have hi1 := h1 (S ∩ S0) hinter_W hinter_ne hinter_r
      have hu1 := h1 (S ∪ S0) hunion_W hunion_ne hunion_r
      have hicard : (inCut M (A \ B) (S ∩ S0)).card = 1 := by omega
      have hTight_inter : Tight (S ∩ S0) := ⟨hinter_W, hinter_ne, hinter_r, hinter_out, hicard⟩
      have hle_min := hS0min (S ∩ S0)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hinter_W, hTight_inter⟩)
      have hstrict : (S ∩ S0).card < S0.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
          fun heq => hsrcNotS (Finset.mem_inter.mp (heq ▸ hsrcS0)).1⟩)
      omega
    · rw [Finset.erase_eq_of_notMem heS]
      exact h1 S hSW hSne hSr
  · have hCne : (W \ R).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
      hR (Finset.Subset.antisymm hRW hsub)
    have hge2 := h2 (W \ R) Finset.sdiff_subset hCne Finset.sdiff_disjoint
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (inCut M (A \ B) (W \ R)).card)
    rcases mem_inCut.mp he with ⟨heRem, hsrc, htgt⟩
    have heA : e ∈ A := (Finset.mem_sdiff.mp heRem).1
    have hsrcR : M.src e ∈ R := by
      by_contra hns; exact hsrc (Finset.mem_sdiff.mpr ⟨(hA e heA).1, hns⟩)
    have htgtR : M.tgt e ∉ R := (Finset.mem_sdiff.mp htgt).2
    refine ⟨e, heRem, hsrcR, htgtR, (hA e heA).2, ?_, h2_preserve e⟩
    intro S hSW hSne hSr
    rw [hcut_erase]
    by_cases hSout : (S \ R).Nonempty
    · have hne1 : (inCut M (A \ B) S).card ≠ 1 := fun hc => hT ⟨S, hSW, hSne, hSr, hSout, hc⟩
      have hge1 := h1 S hSW hSne hSr
      by_cases heS : e ∈ inCut M (A \ B) S
      · rw [Finset.card_erase_of_mem heS]; omega
      · rw [Finset.erase_eq_of_notMem heS]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hSout
      have htnotS : M.tgt e ∉ S := fun ht => by
        have : M.tgt e ∈ S \ R := Finset.mem_sdiff.mpr ⟨ht, htgtR⟩
        rw [hSout] at this; exact Finset.notMem_empty _ this
      have henot : e ∉ inCut M (A \ B) S := fun hm => htnotS (mem_inCut.mp hm).2.2
      rw [Finset.erase_eq_of_notMem henot]
      exact h1 S hSW hSne hSr

private lemma edmonds_k2 {V E : Type} [DecidableEq V] [DecidableEq E]
    (M : MultiDigraph V E) (r : V) (W : Finset V) (A : Finset E)
    (hrW : r ∈ W) (hA : ∀ e ∈ A, M.src e ∈ W ∧ M.tgt e ∈ W)
    (hcut : ∀ S : Finset V, S ⊆ W → S.Nonempty → r ∉ S → 2 ≤ (inCut M A S).card) :
    ∃ B0 B1 : Finset E, B0 ⊆ A ∧ B1 ⊆ A ∧ Disjoint B0 B1 ∧
      IsOutBranching M r W B0 ∧ IsOutBranching M r W B1 := by
  classical
  have hbuild : ∀ m : ℕ, ∀ R : Finset V, ∀ B : Finset E,
      R ⊆ W → B ⊆ A → IsOutBranching M r R B →
      (∀ S : Finset V, S ⊆ W → S.Nonempty → r ∉ S → 1 ≤ (inCut M (A \ B) S).card) →
      (∀ S : Finset V, S ⊆ W → S.Nonempty → Disjoint S R → 2 ≤ (inCut M (A \ B) S).card) →
      W.card - R.card ≤ m →
      ∃ B0 : Finset E, B0 ⊆ A ∧ IsOutBranching M r W B0 ∧
        (∀ S : Finset V, S ⊆ W → S.Nonempty → r ∉ S → 1 ≤ (inCut M (A \ B0) S).card) := by
    intro m
    induction m with
    | zero =>
      intro R B hRW hBA hB h1 _ hm
      have hR : R = W := Finset.eq_of_subset_of_card_le hRW (by omega)
      exact ⟨B, hBA, hR ▸ hB, h1⟩
    | succ m ih =>
      intro R B hRW hBA hB h1 h2 hm
      by_cases hR : R = W
      · exact ⟨B, hBA, hR ▸ hB, h1⟩
      · obtain ⟨e, heRem, hsrcR, htgtR, htgtW, h1', h2'⟩ :=
          lovasz_step M r W A R B hA hRW hBA hB hR h1 h2
        have hcard' : (insert (M.tgt e) R).card = R.card + 1 :=
          Finset.card_insert_of_notMem htgtR
        exact ih (insert (M.tgt e) R) (insert e B)
          (Finset.insert_subset htgtW hRW)
          (Finset.insert_subset (Finset.mem_sdiff.mp heRem).1 hBA)
          (isOutBranching_insert hB hsrcR htgtR) h1' h2' (by omega)
  have hinit1 : ∀ S : Finset V, S ⊆ W → S.Nonempty → r ∉ S → 1 ≤ (inCut M (A \ ∅) S).card := by
    intro S hSW hSne hSr; simp only [Finset.sdiff_empty]; have := hcut S hSW hSne hSr; omega
  have hinit2 : ∀ S : Finset V, S ⊆ W → S.Nonempty → Disjoint S {r} →
      2 ≤ (inCut M (A \ ∅) S).card := by
    intro S hSW hSne hdisj
    simp only [Finset.sdiff_empty]
    exact hcut S hSW hSne (fun hr => Finset.disjoint_left.mp hdisj hr (Finset.mem_singleton_self r))
  obtain ⟨B0, hB0A, hB0, hrem1⟩ := hbuild W.card {r} ∅
    (Finset.singleton_subset_iff.mpr hrW) (Finset.empty_subset _)
    ⟨Finset.mem_singleton_self r, by simp, by simp, fun v hv => by
      rw [Finset.mem_singleton.mp hv]⟩ hinit1 hinit2 (by omega)
  obtain ⟨B1, hB1sub, hB1⟩ := exists_outBranching_of_cut_one M r W (A \ B0) hrW
    (fun e he => hA e (Finset.mem_sdiff.mp he).1) hrem1
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    exact (Finset.mem_sdiff.mp (hB1sub he1)).2 he0
  exact ⟨B0, B1, hB0A, hB1sub.trans Finset.sdiff_subset, hdisj, hB0, hB1⟩

/-! ### Out-branching swap & helper lemmas -/

private lemma branching_swap_root_child {V E : Type} [DecidableEq V] [DecidableEq E]
    {M : MultiDigraph V E} {r : V} {W : Finset V} {B : Finset E}
    (hB : IsOutBranching M r W B)
    {ep eq epq : E} (hep : ep ∈ B) (heq : eq ∈ B)
    (hsp : M.src ep = r) (hsq : M.src eq = r)
    (hspq : M.src epq = M.tgt ep) (htpq : M.tgt epq = M.tgt eq)
    (hpq : M.tgt ep ≠ M.tgt eq) :
    IsOutBranching M r W (insert epq (B.erase eq)) where
  root_mem := hB.root_mem
  ends_mem := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨hspq ▸ (hB.ends_mem ep hep).2.1, htpq ▸ (hB.ends_mem eq heq).2.1,
        htpq ▸ (hB.ends_mem eq heq).2.2⟩
    · exact hB.ends_mem e (Finset.mem_of_mem_erase he')
  unique_in := by
    intro v hvW hvr
    by_cases hv : v = M.tgt eq
    · subst hv
      refine ⟨epq, ⟨Finset.mem_insert_self _ _, htpq⟩, ?_⟩
      rintro e ⟨he, ht⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · rfl
      · rcases Finset.mem_erase.mp he' with ⟨hne, heB⟩
        obtain ⟨_, _, huniq⟩ := hB.unique_in (M.tgt eq) hvW hvr
        exact absurd ((huniq e ⟨heB, ht⟩).trans (huniq eq ⟨heq, rfl⟩).symm) hne
    · obtain ⟨e0, ⟨he0B, he0t⟩, huniq⟩ := hB.unique_in v hvW hvr
      have he0ne : e0 ≠ eq := fun h => hv (he0t ▸ h ▸ rfl)
      refine ⟨e0, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he0ne, he0B⟩), he0t⟩, ?_⟩
      rintro e ⟨he, ht⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact absurd (ht.symm.trans htpq) hv
      · exact huniq e ⟨Finset.mem_of_mem_erase he', ht⟩
  reach := by
    intro v hvW
    have hep_ne : ep ≠ eq := fun h => hpq (h ▸ rfl)
    have hpath := hB.reach v hvW
    clear hvW
    induction hpath with
    | refl => exact .refl
    | tail _ hbc ih =>
      rcases hbc with ⟨e, heB, hs, ht⟩
      by_cases he : e = eq
      · subst he
        rw [← ht]
        have h1 : BranchAdj M (insert epq (B.erase e)) r (M.tgt ep) :=
          ⟨ep, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hep_ne, hep⟩), hsp, rfl⟩
        have h2 : BranchAdj M (insert epq (B.erase e)) (M.tgt ep) (M.tgt e) :=
          ⟨epq, Finset.mem_insert_self _ _, hspq, htpq⟩
        exact (Relation.ReflTransGen.single h1).tail h2
      · exact ih.tail ⟨e, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, heB⟩), hs, ht⟩

private lemma branching_replace_with_root_arc {V E : Type} [DecidableEq V] [DecidableEq E]
    {M : MultiDigraph V E} {r : V} {W : Finset V} {B : Finset E}
    (hB : IsOutBranching M r W B)
    {e_old e_new : E} (hold : e_old ∈ B)
    (hsnew : M.src e_new = r) (htnew : M.tgt e_new = M.tgt e_old) :
    IsOutBranching M r W (insert e_new (B.erase e_old)) where
  root_mem := hB.root_mem
  ends_mem := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨hsnew ▸ hB.root_mem, htnew ▸ (hB.ends_mem e_old hold).2.1,
        htnew ▸ (hB.ends_mem e_old hold).2.2⟩
    · exact hB.ends_mem e (Finset.mem_of_mem_erase he')
  unique_in := by
    intro v hvW hvr
    by_cases hv : v = M.tgt e_old
    · subst hv
      refine ⟨e_new, ⟨Finset.mem_insert_self _ _, htnew⟩, ?_⟩
      rintro e ⟨he, ht⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · rfl
      · rcases Finset.mem_erase.mp he' with ⟨hne, heB⟩
        obtain ⟨_, _, huniq⟩ := hB.unique_in (M.tgt e_old) hvW hvr
        exact absurd ((huniq e ⟨heB, ht⟩).trans (huniq e_old ⟨hold, rfl⟩).symm) hne
    · obtain ⟨e0, ⟨he0B, he0t⟩, huniq⟩ := hB.unique_in v hvW hvr
      have he0ne : e0 ≠ e_old := fun h => hv (he0t ▸ h ▸ rfl)
      refine ⟨e0, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he0ne, he0B⟩), he0t⟩, ?_⟩
      rintro e ⟨he, ht⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact absurd (ht.symm.trans htnew) hv
      · exact huniq e ⟨Finset.mem_of_mem_erase he', ht⟩
  reach := by
    intro v hvW
    have hpath := hB.reach v hvW
    clear hvW
    induction hpath with
    | refl => exact .refl
    | tail _ hbc ih =>
      rcases hbc with ⟨e, heB, hs, ht⟩
      by_cases he : e = e_old
      · subst he
        rw [← ht]
        exact Relation.ReflTransGen.single ⟨e_new, Finset.mem_insert_self _ _, hsnew, htnew⟩
      · exact ih.tail ⟨e, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, heB⟩), hs, ht⟩

private lemma branching_unique_root_child_has_out {V E : Type} [DecidableEq V] [DecidableEq E]
    {M : MultiDigraph V E} {r b : V} {W : Finset V} {B : Finset E}
    (hB : IsOutBranching M r W B)
    (honly : ∀ e ∈ B, M.src e = r → M.tgt e = b)
    (hother : ∃ v ∈ W, v ≠ r ∧ v ≠ b) :
    ∃ e ∈ B, M.src e = b ∧ M.tgt e ∈ W ∧ M.tgt e ≠ r ∧ M.tgt e ≠ b := by
  obtain ⟨v, hvW, hvr, hvb⟩ := hother
  have hpath := hB.reach v hvW
  suffices ∀ w, Relation.ReflTransGen (BranchAdj M B) r w → w ≠ r → w ≠ b →
      ∃ e ∈ B, M.src e = b ∧ M.tgt e ∈ W ∧ M.tgt e ≠ r ∧ M.tgt e ≠ b from this v hpath hvr hvb
  intro w hw
  induction hw with
  | refl => intro h; exact absurd rfl h
  | @tail u w _ hstep ih =>
    intro hwr hwb
    rcases hstep with ⟨e, heB, hsu, htw⟩
    by_cases hur : u = r
    · subst hur
      exact absurd (htw.symm.trans (honly e heB hsu)) hwb
    · by_cases hub : u = b
      · subst hub
        exact ⟨e, heB, hsu, (hB.ends_mem e heB).2.1, htw ▸ hwr, htw ▸ hwb⟩
      · exact ih hur hub

private lemma branching_reach_without_one {V E : Type} [DecidableEq V] [DecidableEq E]
    {M : MultiDigraph V E} {r : V} {W : Finset V} {B : Finset E}
    (hB : IsOutBranching M r W B) (ev : E) {v : V} (hvW : v ∈ W) :
    Relation.ReflTransGen (BranchAdj M (B.erase ev)) r v ∨
      Relation.ReflTransGen (BranchAdj M (B.erase ev)) (M.tgt ev) v := by
  have hpath := hB.reach v hvW
  clear hvW
  induction hpath with
  | refl => exact Or.inl .refl
  | tail _ hbc ih =>
    rcases hbc with ⟨e, heB, hs, ht⟩
    by_cases he : e = ev
    · subst he; rw [← ht]; exact Or.inr .refl
    · have hstep : BranchAdj M (B.erase ev) _ _ := ⟨e, Finset.mem_erase.mpr ⟨he, heB⟩, hs, ht⟩
      rcases ih with h | h
      · exact Or.inl (h.tail hstep)
      · exact Or.inr (h.tail hstep)

/-! ### Direct Subgraph Edmonds `k = 2` (plain and with one virtual arc) -/

private lemma edmonds_k2_on_subset {V : Type} [DecidableEq V]
    {G : Digraph V} (r : V) (Y : Finset V) (hrY : r ∉ Y)
    (hcut : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      2 ≤ (cutArcs G (insert r Y \ S) S).card) :
    ∃ D0 D1 : Finset (V × V), Disjoint D0 D1 ∧
      (∀ p ∈ D0, p.1 ∈ insert r Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ D1, p.1 ∈ insert r Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
      (∀ v ∈ insert r Y, Relation.ReflTransGen (fun a b => (a, b) ∈ D0) r v) ∧
      (∀ v ∈ insert r Y, Relation.ReflTransGen (fun a b => (a, b) ∈ D1) r v) := by
  classical
  let W := insert r Y
  let A := cutArcs G W W
  let M : MultiDigraph V (V × V) := ⟨Prod.fst, Prod.snd⟩
  have hA : ∀ e ∈ A, M.src e ∈ W ∧ M.tgt e ∈ W := fun e he => by
    rcases mem_cutArcs.mp he with ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  have hM : ∀ S : Finset V, S ⊆ W → S.Nonempty → r ∉ S → 2 ≤ (inCut M A S).card := by
    intro S hSW hSne hrS
    have hSY : S ⊆ Y := fun v hv => by
      rcases Finset.mem_insert.mp (hSW hv) with rfl | hvY
      · exact absurd hv hrS
      · exact hvY
    have heq : inCut M A S = cutArcs G (W \ S) S := by
      ext p
      simp only [mem_inCut, mem_cutArcs, Finset.mem_sdiff, M, A]
      constructor
      · rintro ⟨⟨h1, _, hadj⟩, hns, h2⟩; exact ⟨⟨h1, hns⟩, h2, hadj⟩
      · rintro ⟨⟨h1, hns⟩, h2, hadj⟩; exact ⟨⟨h1, hSW h2, hadj⟩, hns, h2⟩
    rw [heq]; exact hcut S hSY hSne
  obtain ⟨B0, B1, hB0A, hB1A, hdisj, hB0, hB1⟩ :=
    edmonds_k2 M r W A (Finset.mem_insert_self r Y) hA hM
  refine ⟨B0, B1, hdisj, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_cutArcs.mp (hB0A hp) with ⟨h1, _, hadj⟩
    have h2 := (hB0.ends_mem p hp).2
    have hpY : p.2 ∈ Y := by
      rcases Finset.mem_insert.mp h2.1 with h | h
      · exact absurd h h2.2
      · exact h
    exact ⟨h1, hpY, hadj⟩
  · intro p hp
    rcases mem_cutArcs.mp (hB1A hp) with ⟨h1, _, hadj⟩
    have h2 := (hB1.ends_mem p hp).2
    have hpY : p.2 ∈ Y := by
      rcases Finset.mem_insert.mp h2.1 with h | h
      · exact absurd h h2.2
      · exact h
    exact ⟨h1, hpY, hadj⟩
  · intro v hv
    exact rtg_mono (hB0.reach v hv) (fun a b ⟨e, he, hs, ht⟩ => by
      have : e = (a, b) := Prod.ext hs ht; rwa [← this])
  · intro v hv
    exact rtg_mono (hB1.reach v hv) (fun a b ⟨e, he, hs, ht⟩ => by
      have : e = (a, b) := Prod.ext hs ht; rwa [← this])

/-- Edmonds `k = 2` on `Y ∪ {x}` with one virtual arc `(x, b0)`, refined via the root-child
swap lemma so that either both out-branchings are completely real, or `R1` is real while `R0`
contains a real arc `(x, b_star)` (`b_star ≠ b0`) and every `y ∈ Y` is `R0`-reachable from
`x` or `b0`. -/
private lemma edmonds_with_virtual_arc {V : Type} [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G)
    (x b0 : V) (Y : Finset V) (hxY : x ∉ Y) (hb0Y : b0 ∈ Y)
    (hcut : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      2 ≤ (cutArcs G (insert x Y \ S) S).card + if b0 ∈ S then 1 else 0)
    (hxout : 2 ≤ (Y.filter (fun b => G.Adj x b)).card) :
    (∃ R0 R1 : Finset (V × V), Disjoint R0 R1 ∧
      (∀ p ∈ R0, p.1 ∈ insert x Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ R1, p.1 ∈ insert x Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
      (∀ v ∈ insert x Y, Relation.ReflTransGen (fun a b => (a, b) ∈ R0) x v) ∧
      (∀ v ∈ insert x Y, Relation.ReflTransGen (fun a b => (a, b) ∈ R1) x v)) ∨
    (∃ R0 R1 : Finset (V × V), ∃ b_star ∈ Y, b_star ≠ b0 ∧ Disjoint R0 R1 ∧
      (∀ p ∈ R0, p.1 ∈ insert x Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ R1, p.1 ∈ insert x Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
      (x, b_star) ∈ R0 ∧
      (∀ v ∈ insert x Y, Relation.ReflTransGen (fun a b => (a, b) ∈ R0) x v ∨
        Relation.ReflTransGen (fun a b => (a, b) ∈ R0) b0 v) ∧
      (∀ v ∈ insert x Y, Relation.ReflTransGen (fun a b => (a, b) ∈ R1) x v)) := by
  classical
  let W := insert x Y
  -- Edge type: `none` = virtual arc `(x, b0)`, `some p` = real arc `p`
  let M : MultiDigraph V (Option (V × V)) :=
    ⟨fun e => Option.elim e x Prod.fst, fun e => Option.elim e b0 Prod.snd⟩
  let A_real : Finset (Option (V × V)) := (cutArcs G W W).image some
  let A : Finset (Option (V × V)) := insert none A_real
  have hA : ∀ e ∈ A, M.src e ∈ W ∧ M.tgt e ∈ W := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨Finset.mem_insert_self x Y, Finset.mem_insert_of_mem hb0Y⟩
    · rcases Finset.mem_image.mp he' with ⟨p, hp, rfl⟩
      rcases mem_cutArcs.mp hp with ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
  have hM : ∀ S : Finset V, S ⊆ W → S.Nonempty → x ∉ S → 2 ≤ (inCut M A S).card := by
    intro S hSW hSne hxS
    have hSY : S ⊆ Y := fun v hv => by
      rcases Finset.mem_insert.mp (hSW hv) with rfl | hvY
      · exact absurd hv hxS
      · exact hvY
    have hreal : (inCut M A_real S).card = (cutArcs G (W \ S) S).card := by
      refine Finset.card_bij (fun e _ => e.getD (x, x)) ?_ ?_ ?_
      · intro e he
        rcases mem_inCut.mp he with ⟨heA, hns, h2⟩
        rcases Finset.mem_image.mp heA with ⟨p, hp, rfl⟩
        rcases mem_cutArcs.mp hp with ⟨h1, _, hadj⟩
        exact mem_cutArcs.mpr ⟨Finset.mem_sdiff.mpr ⟨h1, hns⟩, h2, hadj⟩
      · intro e1 he1 e2 he2 heq
        rcases Finset.mem_image.mp (mem_inCut.mp he1).1 with ⟨p1, _, rfl⟩
        rcases Finset.mem_image.mp (mem_inCut.mp he2).1 with ⟨p2, _, rfl⟩
        simpa using congrArg some heq
      · intro p hp
        rcases mem_cutArcs.mp hp with ⟨h1, h2, hadj⟩
        rcases Finset.mem_sdiff.mp h1 with ⟨h1W, h1nS⟩
        refine ⟨some p, mem_inCut.mpr ⟨Finset.mem_image.mpr
          ⟨p, mem_cutArcs.mpr ⟨h1W, hSW h2, hadj⟩, rfl⟩, h1nS, h2⟩, rfl⟩
    have hnone_not : none ∉ A_real := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨_, _, h⟩; cases h
    have hsplit : (inCut M A S).card = (inCut M A_real S).card + if b0 ∈ S then 1 else 0 := by
      by_cases hb0S : b0 ∈ S
      · have heq : inCut M A S = insert none (inCut M A_real S) := by
          ext e
          simp only [mem_inCut, Finset.mem_insert, A]
          cases e with
          | none => simp [M, hxS, hb0S]
          | some p => simp [M]
        rw [heq, Finset.card_insert_of_notMem (fun hm => hnone_not (mem_inCut.mp hm).1), if_pos hb0S]
      · have heq : inCut M A S = inCut M A_real S := by
          ext e
          simp only [mem_inCut, Finset.mem_insert, A]
          cases e with
          | none => simp [M, hb0S]
          | some p => simp [M]
        rw [heq, if_neg hb0S, add_zero]
    rw [hsplit, hreal]
    exact hcut S hSY hSne
  obtain ⟨B0, B1, hB0A, hB1A, hdisj, hB0, hB1⟩ :=
    edmonds_k2 M x W A (Finset.mem_insert_self x Y) hA hM
  -- Helper: extract real pairs from a branching subset of A_real
  let toReal : Finset (Option (V × V)) → Finset (V × V) := fun B =>
    (cutArcs G W W).filter (fun p => some p ∈ B)
  have hmem_toReal : ∀ B : Finset (Option (V × V)), B ⊆ A →
      ∀ p : V × V, p ∈ toReal B ↔ some p ∈ B := by
    intro B hBA p
    simp only [toReal, Finset.mem_filter, and_iff_right_iff_imp]
    intro hp
    rcases Finset.mem_insert.mp (hBA hp) with h | h
    · cases h
    · rcases Finset.mem_image.mp h with ⟨q, hq, hqp⟩
      cases Option.some.inj hqp
      exact hq
  have hreal_ok : ∀ B : Finset (Option (V × V)), B ⊆ A → IsOutBranching M x W B →
      ∀ p ∈ toReal B, p.1 ∈ W ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2 := by
    intro B hBA hB p hp
    have hpB : some p ∈ B := (hmem_toReal B hBA p).mp hp
    rcases mem_cutArcs.mp (Finset.mem_filter.mp hp).1 with ⟨h1, _, hadj⟩
    have h2 := (hB.ends_mem (some p) hpB).2
    have hpY : p.2 ∈ Y := by
      rcases Finset.mem_insert.mp h2.1 with h | h
      · exact absurd h h2.2
      · exact h
    exact ⟨h1, hpY, hadj⟩
  have hreal_reach : ∀ B : Finset (Option (V × V)), B ⊆ A → none ∉ B →
      IsOutBranching M x W B →
      ∀ v ∈ W, Relation.ReflTransGen (fun a b => (a, b) ∈ toReal B) x v := by
    intro B hBA hno hB v hv
    refine rtg_mono (hB.reach v hv) fun a b hstep => by
      rcases hstep with ⟨e, heB, hs, ht⟩
      cases e with
      | none => exact absurd heB hno
      | some p =>
        have hp : p = (a, b) := Prod.ext hs ht
        exact (hmem_toReal B hBA (a, b)).mpr (hp ▸ heB)
  have hreal_reach_wo : ∀ B : Finset (Option (V × V)), B ⊆ A →
      IsOutBranching M x W B →
      ∀ v ∈ W, Relation.ReflTransGen (fun a b => (a, b) ∈ toReal B) x v ∨
        Relation.ReflTransGen (fun a b => (a, b) ∈ toReal B) b0 v := by
    intro B hBA hB v hv
    have hmono : ∀ a b, BranchAdj M (B.erase none) a b → (a, b) ∈ toReal B := by
      rintro a b ⟨e, he, hs, ht⟩
      rcases Finset.mem_erase.mp he with ⟨hne, heB⟩
      cases e with
      | none => exact absurd rfl hne
      | some p =>
        have hp : p = (a, b) := Prod.ext hs ht
        exact (hmem_toReal B hBA (a, b)).mpr (hp ▸ heB)
    rcases branching_reach_without_one hB none hv with h | h
    · exact Or.inl (rtg_mono h hmono)
    · exact Or.inr (rtg_mono h hmono)
  have hdisj_toReal : ∀ B0' B1' : Finset (Option (V × V)), B0' ⊆ A → B1' ⊆ A →
      Disjoint B0' B1' → Disjoint (toReal B0') (toReal B1') := by
    intro B0' B1' h0A h1A hd
    rw [Finset.disjoint_left]
    intro p h0 h1
    exact Finset.disjoint_left.mp hd ((hmem_toReal B0' h0A p).mp h0) ((hmem_toReal B1' h1A p).mp h1)
  -- WLOG `none ∉ B1`
  have hwlog : ∀ B0' B1' : Finset (Option (V × V)), B0' ⊆ A → B1' ⊆ A → Disjoint B0' B1' →
      IsOutBranching M x W B0' → IsOutBranching M x W B1' → none ∉ B1' →
      (∃ R0 R1 : Finset (V × V), Disjoint R0 R1 ∧
        (∀ p ∈ R0, p.1 ∈ W ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
        (∀ p ∈ R1, p.1 ∈ W ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
        (∀ v ∈ W, Relation.ReflTransGen (fun a b => (a, b) ∈ R0) x v) ∧
        (∀ v ∈ W, Relation.ReflTransGen (fun a b => (a, b) ∈ R1) x v)) ∨
      (∃ R0 R1 : Finset (V × V), ∃ b_star ∈ Y, b_star ≠ b0 ∧ Disjoint R0 R1 ∧
        (∀ p ∈ R0, p.1 ∈ W ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
        (∀ p ∈ R1, p.1 ∈ W ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
        (x, b_star) ∈ R0 ∧
        (∀ v ∈ W, Relation.ReflTransGen (fun a b => (a, b) ∈ R0) x v ∨
          Relation.ReflTransGen (fun a b => (a, b) ∈ R0) b0 v) ∧
        (∀ v ∈ W, Relation.ReflTransGen (fun a b => (a, b) ∈ R1) x v)) := by
    intro B0' B1' h0A h1A hd' hB0' hB1' hno1
    by_cases hno0 : none ∉ B0'
    · exact Or.inl ⟨toReal B0', toReal B1', hdisj_toReal B0' B1' h0A h1A hd',
        hreal_ok B0' h0A hB0', hreal_ok B1' h1A hB1',
        hreal_reach B0' h0A hno0 hB0', hreal_reach B1' h1A hno1 hB1'⟩
    · push Not at hno0
      -- Case A: some `b_star ∈ Y \ {b0}` has `G.Adj x b_star` and `some (x, b_star) ∉ B1'`
      by_cases hfree : ∃ b_star ∈ Y, b_star ≠ b0 ∧ G.Adj x b_star ∧ some (x, b_star) ∉ B1'
      · obtain ⟨b_star, hbsY, hbsne, hadj, hnotB1⟩ := hfree
        let R0 := insert (x, b_star) (toReal B0')
        let R1 := toReal B1'
        refine Or.inr ⟨R0, R1, b_star, hbsY, hbsne, ?_, ?_, hreal_ok B1' h1A hB1',
          Finset.mem_insert_self _ _, ?_, hreal_reach B1' h1A hno1 hB1'⟩
        · rw [Finset.disjoint_left]
          intro p hp0 hp1
          rcases Finset.mem_insert.mp hp0 with rfl | hp0'
          · exact hnotB1 ((hmem_toReal B1' h1A _).mp hp1)
          · exact Finset.disjoint_left.mp (hdisj_toReal B0' B1' h0A h1A hd') hp0' hp1
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact ⟨Finset.mem_insert_self x Y, hbsY, hadj⟩
          · exact hreal_ok B0' h0A hB0' p hp'
        · intro v hv
          rcases hreal_reach_wo B0' h0A hB0' v hv with h | h
          · exact Or.inl (rtg_mono h fun _ _ hp => Finset.mem_insert_of_mem hp)
          · exact Or.inr (rtg_mono h fun _ _ hp => Finset.mem_insert_of_mem hp)
      -- Case B: `G.Adj x b0` and `some (x, b0) ∉ B1'` -> replace `none` by `some (x, b0)` in `B0'`
      · by_cases hrealb0 : G.Adj x b0 ∧ some (x, b0) ∉ B1'
        · let e_new : Option (V × V) := some (x, b0)
          let B0'' := insert e_new (B0'.erase none)
          have henewA : e_new ∈ A := Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(x, b0), mem_cutArcs.mpr ⟨Finset.mem_insert_self x Y,
              Finset.mem_insert_of_mem hb0Y, hrealb0.1⟩, rfl⟩)
          have h0''A : B0'' ⊆ A :=
            Finset.insert_subset henewA ((Finset.erase_subset _ _).trans h0A)
          have hB0'' : IsOutBranching M x W B0'' :=
            branching_replace_with_root_arc hB0' hno0 rfl rfl
          have hno0'' : none ∉ B0'' := by
            simp [B0'', e_new]
          have hd'' : Disjoint B0'' B1' := by
            rw [Finset.disjoint_left]
            intro e he0 he1
            rcases Finset.mem_insert.mp he0 with rfl | he0'
            · exact hrealb0.2 he1
            · exact Finset.disjoint_left.mp hd' (Finset.mem_of_mem_erase he0') he1
          exact Or.inl ⟨toReal B0'', toReal B1', hdisj_toReal B0'' B1' h0''A h1A hd'',
            hreal_ok B0'' h0''A hB0'', hreal_ok B1' h1A hB1',
            hreal_reach B0'' h0''A hno0'' hB0'', hreal_reach B1' h1A hno1 hB1'⟩
        -- Case C: ALL real out-arcs from `x` to `Y` are in `B1'`!
        · have hallB1 : ∀ b ∈ Y, G.Adj x b → some (x, b) ∈ B1' := by
            intro b hbY hadj
            by_cases hbb0 : b = b0
            · subst hbb0; by_contra hnot; exact hrealb0 ⟨hadj, hnot⟩
            · by_contra hnot; exact hfree ⟨b, hbY, hbb0, hadj, hnot⟩
          obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := Finset.one_lt_card.mp (by omega : 1 < (Y.filter (fun b => G.Adj x b)).card)
          rcases Finset.mem_filter.mp hp0 with ⟨hp0Y, hadj_xp0⟩
          rcases Finset.mem_filter.mp hq0 with ⟨hq0Y, hadj_xq0⟩
          have hpair : ∃ p q : V, p ∈ Y ∧ q ∈ Y ∧ p ≠ q ∧ G.Adj x p ∧ G.Adj x q ∧ G.Adj p q := by
            rcases tour_adj_or hT hpq0 with h | h
            · exact ⟨p0, q0, hp0Y, hq0Y, hpq0, hadj_xp0, hadj_xq0, h⟩
            · exact ⟨q0, p0, hq0Y, hp0Y, hpq0.symm, hadj_xq0, hadj_xp0, h⟩
          obtain ⟨p, q, hpY, hqY, hpq, hadj_xp, hadj_xq, hadj_pq⟩ := hpair
          have hepB1 : some (x, p) ∈ B1' := hallB1 p hpY hadj_xp
          have heqB1 : some (x, q) ∈ B1' := hallB1 q hqY hadj_xq
          have hepqA : some (p, q) ∈ A := Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(p, q), mem_cutArcs.mpr ⟨Finset.mem_insert_of_mem hpY,
              Finset.mem_insert_of_mem hqY, hadj_pq⟩, rfl⟩)
          let B1'' := insert (some (p, q)) (B1'.erase (some (x, q)))
          have h1''A : B1'' ⊆ A :=
            Finset.insert_subset hepqA ((Finset.erase_subset _ _).trans h1A)
          have hB1'' : IsOutBranching M x W B1'' :=
            branching_swap_root_child hB1' hepB1 heqB1 rfl rfl rfl rfl hpq
          have hno1'' : none ∉ B1'' := by
            intro hm
            rcases Finset.mem_insert.mp hm with h | h
            · cases h
            · exact hno1 (Finset.mem_of_mem_erase h)
          have heq_notB1'' : some (x, q) ∉ B1'' := by
            intro hm
            rcases Finset.mem_insert.mp hm with h | h
            · have hp_eq : p = x := (Prod.mk.inj (Option.some.inj h)).1.symm
              exact hxY (hp_eq ▸ hpY)
            · exact (Finset.mem_erase.mp h).1 rfl
          by_cases hqb0 : q = b0
          · subst q
            -- `some (p, b0) ∉ B0'` because `none ∈ B0'` already has target `b0`!
            have hepq_notB0 : some (p, b0) ∉ B0' := by
              intro hm
              have hb0_ne_x : b0 ≠ x := fun h => hxY (h ▸ hb0Y)
              obtain ⟨_, _, huniq⟩ := hB0'.unique_in b0 (Finset.mem_insert_of_mem hb0Y) hb0_ne_x
              have h1 := huniq (some (p, b0)) ⟨hm, rfl⟩
              have h2 := huniq none ⟨hno0, rfl⟩
              exact absurd (h1.trans h2.symm) (by simp)
            let B0'' := insert (some (x, b0)) (B0'.erase none)
            have h0''A : B0'' ⊆ A :=
              Finset.insert_subset (h1A heqB1) ((Finset.erase_subset _ _).trans h0A)
            have hB0'' : IsOutBranching M x W B0'' :=
              branching_replace_with_root_arc hB0' hno0 rfl rfl
            have hno0'' : none ∉ B0'' := by simp [B0'']
            have hd'' : Disjoint B0'' B1'' := by
              rw [Finset.disjoint_left]
              intro e he0 he1
              rcases Finset.mem_insert.mp he0 with rfl | he0'
              · exact heq_notB1'' he1
              · rcases Finset.mem_insert.mp he1 with rfl | he1'
                · exact hepq_notB0 (Finset.mem_of_mem_erase he0')
                · exact Finset.disjoint_left.mp hd' (Finset.mem_of_mem_erase he0')
                    (Finset.mem_of_mem_erase he1')
            exact Or.inl ⟨toReal B0'', toReal B1'', hdisj_toReal B0'' B1'' h0''A h1''A hd'',
              hreal_ok B0'' h0''A hB0'', hreal_ok B1'' h1''A hB1'',
              hreal_reach B0'' h0''A hno0'' hB0'', hreal_reach B1'' h1''A hno1'' hB1''⟩
          · -- `q ≠ b0`!
            by_cases hepqB0 : some (p, q) ∈ B0'
            · let B0'' := insert (some (x, q)) (B0'.erase (some (p, q)))
              have h0''A : B0'' ⊆ A :=
                Finset.insert_subset (h1A heqB1) ((Finset.erase_subset _ _).trans h0A)
              have hB0'' : IsOutBranching M x W B0'' :=
                branching_replace_with_root_arc hB0' hepqB0 rfl rfl
              have hd'' : Disjoint B0'' B1'' := by
                rw [Finset.disjoint_left]
                intro e he0 he1
                rcases Finset.mem_insert.mp he0 with rfl | he0'
                · exact heq_notB1'' he1
                · rcases Finset.mem_insert.mp he1 with rfl | he1'
                  · exact (Finset.mem_erase.mp he0').1 rfl
                  · exact Finset.disjoint_left.mp hd' (Finset.mem_of_mem_erase he0')
                      (Finset.mem_of_mem_erase he1')
              exact Or.inr ⟨toReal B0'', toReal B1'', q, hqY, hqb0,
                hdisj_toReal B0'' B1'' h0''A h1''A hd'',
                hreal_ok B0'' h0''A hB0'', hreal_ok B1'' h1''A hB1'',
                (hmem_toReal B0'' h0''A _).mpr (Finset.mem_insert_self _ _),
                hreal_reach_wo B0'' h0''A hB0'', hreal_reach B1'' h1''A hno1'' hB1''⟩
            · -- `some (p, q) ∉ B0'`: add `(x, q)` to `toReal B0'`
              have hd'' : Disjoint B0' B1'' := by
                rw [Finset.disjoint_left]
                intro e he0 he1
                rcases Finset.mem_insert.mp he1 with rfl | he1'
                · exact hepqB0 he0
                · exact Finset.disjoint_left.mp hd' he0 (Finset.mem_of_mem_erase he1')
              let R0 := insert (x, q) (toReal B0')
              let R1 := toReal B1''
              refine Or.inr ⟨R0, R1, q, hqY, hqb0, ?_, ?_, hreal_ok B1'' h1''A hB1'',
                Finset.mem_insert_self _ _, ?_, hreal_reach B1'' h1''A hno1'' hB1''⟩
              · rw [Finset.disjoint_left]
                intro e he0 he1
                rcases Finset.mem_insert.mp he0 with rfl | he0'
                · exact heq_notB1'' ((hmem_toReal B1'' h1''A _).mp he1)
                · exact Finset.disjoint_left.mp (hdisj_toReal B0' B1'' h0A h1''A hd'') he0' he1
              · intro e he
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact ⟨Finset.mem_insert_self x Y, hqY, hadj_xq⟩
                · exact hreal_ok B0' h0A hB0' e he'
              · intro v hv
                rcases hreal_reach_wo B0' h0A hB0' v hv with h | h
                · exact Or.inl (rtg_mono h fun _ _ hp => Finset.mem_insert_of_mem hp)
                · exact Or.inr (rtg_mono h fun _ _ hp => Finset.mem_insert_of_mem hp)
  by_cases h1 : none ∉ B1
  · exact hwlog B0 B1 hB0A hB1A hdisj hB0 hB1 h1
  · push Not at h1
    have h0 : none ∉ B0 := fun h0 => Finset.disjoint_left.mp hdisj h0 h1
    exact hwlog B1 B0 hB1A hB0A hdisj.symm hB1 hB0 h0

/-! ## Section 2: Base Cases (`n ≤ 5`) and Vertex Deletion Extension (`Step 1`) -/

private lemma decomp_card_le_one {V : Type} [Fintype V] {G : Digraph V}
    (hcard : Fintype.card V ≤ 1) : HasStrongDecomp G := by
  refine ⟨fun _ _ => 0, fun _ u v => ?_⟩
  have heq : u = v := Fintype.card_le_one_iff.mp hcard u v
  subst heq; exact .refl

private lemma card_ge_five_of_two_arc_strong {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (hcard : 2 ≤ Fintype.card V) : 5 ≤ Fintype.card V := by
  have hsum_ge : 2 * Fintype.card V ≤ ∑ v : V, (outNbrs G v).card := by
    calc 2 * Fintype.card V
        = ∑ _v : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, (outNbrs G v).card :=
          Finset.sum_le_sum fun v _ => outDeg_ge_of_kArcStrong hT hS hcard v
  have htwo := two_mul_sum_outDeg_tournament hT
  by_contra hlt
  have hn : Fintype.card V = 2 ∨ Fintype.card V = 3 ∨ Fintype.card V = 4 := by omega
  rcases hn with h | h | h <;> rw [h] at hsum_ge htwo <;> omega

private lemma exists_distinct_two {V : Type} [DecidableEq V] {S : Finset V} (h : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact ⟨a, ha, b, hb, hab⟩

private lemma exists_distinct_three {V : Type} [DecidableEq V] {S : Finset V} (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h2 : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := exists_distinct_two h2
  rcases Finset.mem_erase.mp hb with ⟨hba, hbS⟩
  rcases Finset.mem_erase.mp hc with ⟨hca, hcS⟩
  exact ⟨a, ha, b, hbS, c, hcS, hba.symm, hca.symm, hbc⟩

private lemma decomp_card_five {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (hcard : Fintype.card V = 5) : HasStrongDecomp G := by
  classical
  have hge2 : ∀ v : V, 2 ≤ (outNbrs G v).card := fun v =>
    outDeg_ge_of_kArcStrong hT hS (by omega) v
  have hsum : ∑ v : V, (outNbrs G v).card = 10 := by
    have := two_mul_sum_outDeg_tournament hT; rw [hcard] at this; omega
  have hout2 : ∀ v : V, (outNbrs G v).card = 2 := by
    intro v
    have hsum_rest : ∑ w ∈ univ.erase v, 2 ≤ ∑ w ∈ univ.erase v, (outNbrs G w).card :=
      Finset.sum_le_sum fun w _ => hge2 w
    have hcard_er : (univ.erase v).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    simp only [Finset.sum_const, smul_eq_mul, hcard_er] at hsum_rest
    have hsplit := Finset.add_sum_erase univ (fun w => (outNbrs G w).card) (Finset.mem_univ v)
    have := hge2 v
    omega
  have hin2 : ∀ v : V, (inNbrs G v).card = 2 := fun v => by
    have h1 := outDeg_add_inDeg_tournament hT v; have h2 := hout2 v; omega
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_distinct_two (by rw [hout2 v0])
  obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_distinct_two (by rw [hin2 v0])
  have hv12 : ∃ v1 v2 : V, v1 ∈ outNbrs G v0 ∧ v2 ∈ outNbrs G v0 ∧ v1 ≠ v2 ∧ G.Adj v1 v2 := by
    rcases tour_adj_or hT ha12 with h | h
    · exact ⟨a1, a2, ha1, ha2, ha12, h⟩
    · exact ⟨a2, a1, ha2, ha1, ha12.symm, h⟩
  have hv34 : ∃ v3 v4 : V, v3 ∈ inNbrs G v0 ∧ v4 ∈ inNbrs G v0 ∧ v3 ≠ v4 ∧ G.Adj v3 v4 := by
    rcases tour_adj_or hT hb12 with h | h
    · exact ⟨b1, b2, hb1, hb2, hb12, h⟩
    · exact ⟨b2, b1, hb2, hb1, hb12.symm, h⟩
  obtain ⟨v1, v2, hv1, hv2, h12, hadj12⟩ := hv12
  obtain ⟨v3, v4, hv3, hv4, h34, hadj34⟩ := hv34
  have h01 : G.Adj v0 v1 := mem_outNbrs.mp hv1
  have h02 : G.Adj v0 v2 := mem_outNbrs.mp hv2
  have h30 : G.Adj v3 v0 := mem_inNbrs.mp hv3
  have h40 : G.Adj v4 v0 := mem_inNbrs.mp hv4
  have h0_ne1 : v0 ≠ v1 := fun h => hT.1 v0 (h ▸ h01)
  have h0_ne2 : v0 ≠ v2 := fun h => hT.1 v0 (h ▸ h02)
  have h0_ne3 : v0 ≠ v3 := fun h => hT.1 v0 (h ▸ h30)
  have h0_ne4 : v0 ≠ v4 := fun h => hT.1 v0 (h ▸ h40)
  have h1_ne3 : v1 ≠ v3 := fun h => tour_not_symm hT h01 (h ▸ h30)
  have h1_ne4 : v1 ≠ v4 := fun h => tour_not_symm hT h01 (h ▸ h40)
  have h2_ne3 : v2 ≠ v3 := fun h => tour_not_symm hT h02 (h ▸ h30)
  have h2_ne4 : v2 ≠ v4 := fun h => tour_not_symm hT h02 (h ▸ h40)
  -- `outNbrs G v3 = {v4, v0}`, so `v1 → v3` and `v2 → v3`
  have hout_v3 : outNbrs G v3 = {v4, v0} := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact mem_outNbrs.mpr hadj34
      · rw [Finset.mem_singleton.mp hw']; exact mem_outNbrs.mpr h30
    · rw [hout2 v3, Finset.card_pair h0_ne4.symm]
  have h13 : G.Adj v1 v3 := by
    have hnot : ¬ G.Adj v3 v1 := by
      intro h; have hm : v1 ∈ ({v4, v0} : Finset V) := hout_v3 ▸ mem_outNbrs.mpr h
      simp [h1_ne4, h0_ne1.symm] at hm
    exact (tour_adj_or hT h1_ne3).resolve_right hnot
  have h23 : G.Adj v2 v3 := by
    have hnot : ¬ G.Adj v3 v2 := by
      intro h; have hm : v2 ∈ ({v4, v0} : Finset V) := hout_v3 ▸ mem_outNbrs.mpr h
      simp [h2_ne4, h0_ne2.symm] at hm
    exact (tour_adj_or hT h2_ne3).resolve_right hnot
  -- `outNbrs G v1 = {v2, v3}`, so `v4 → v1`
  have hout_v1 : outNbrs G v1 = {v2, v3} := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact mem_outNbrs.mpr hadj12
      · rw [Finset.mem_singleton.mp hw']; exact mem_outNbrs.mpr h13
    · rw [hout2 v1, Finset.card_pair h2_ne3]
  have h41 : G.Adj v4 v1 := by
    have hnot : ¬ G.Adj v1 v4 := by
      intro h; have hm : v4 ∈ ({v2, v3} : Finset V) := hout_v1 ▸ mem_outNbrs.mpr h
      simp [h2_ne4.symm, h34.symm] at hm
    exact (tour_adj_or hT h1_ne4.symm).resolve_right hnot
  -- `inNbrs G v2 = {v0, v1}`, so `v2 → v4`
  have hin_v2 : inNbrs G v2 = {v0, v1} := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact mem_inNbrs.mpr h02
      · rw [Finset.mem_singleton.mp hw']; exact mem_inNbrs.mpr hadj12
    · rw [hin2 v2, Finset.card_pair h0_ne1]
  have h24 : G.Adj v2 v4 := by
    have hnot : ¬ G.Adj v4 v2 := by
      intro h; have hm : v4 ∈ ({v0, v1} : Finset V) := hin_v2 ▸ mem_inNbrs.mpr h
      simp [h0_ne4.symm, h1_ne4.symm] at hm
    exact (tour_adj_or hT h2_ne4).resolve_right hnot
  -- Every vertex is one of `v0, v1, v2, v3, v4`
  have hall : ∀ v : V, v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4 := by
    have hS : ({v0, v1, v2, v3, v4} : Finset V) = univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne2, h0_ne3, h0_ne4]),
        Finset.card_insert_of_notMem (by simp [h12, h1_ne3, h1_ne4]),
        Finset.card_insert_of_notMem (by simp [h2_ne3, h2_ne4]),
        Finset.card_pair h34, hcard]
    intro v
    have hv : v ∈ ({v0, v1, v2, v3, v4} : Finset V) := hS ▸ Finset.mem_univ v
    simpa using hv
  -- Two disjoint 5-cycles:
  -- C0: v0 -> v1 -> v2 -> v3 -> v4 -> v0
  -- C1: v0 -> v2 -> v4 -> v1 -> v3 -> v0
  let P0 : V → V → Prop := fun u w =>
    (u = v0 ∧ w = v1) ∨ (u = v1 ∧ w = v2) ∨ (u = v2 ∧ w = v3) ∨
    (u = v3 ∧ w = v4) ∨ (u = v4 ∧ w = v0)
  let P1 : V → V → Prop := fun u w =>
    (u = v0 ∧ w = v2) ∨ (u = v2 ∧ w = v4) ∨ (u = v4 ∧ w = v1) ∨
    (u = v1 ∧ w = v3) ∨ (u = v3 ∧ w = v0)
  refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
  · rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h01, hadj12, h23, hadj34, h40]
  · rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h02, h24, h41, h13, h30]
  · rintro u w ⟨h0, h1⟩
    rcases h0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all
  · refine isStrong_of_hub v0 ?_ ?_
    · intro v
      have e01 : P0 v0 v1 := Or.inl ⟨rfl, rfl⟩
      have e12 : P0 v1 v2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have e23 : P0 v2 v3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have e34 : P0 v3 v4 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      rcases hall v with rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact .single e01
      · exact (rtg1 e01).tail e12
      · exact ((rtg1 e01).tail e12).tail e23
      · exact (((rtg1 e01).tail e12).tail e23).tail e34
    · intro v
      have e12 : P0 v1 v2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have e23 : P0 v2 v3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have e34 : P0 v3 v4 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have e40 : P0 v4 v0 := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      rcases hall v with rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact (((rtg1 e12).tail e23).tail e34).tail e40
      · exact ((rtg1 e23).tail e34).tail e40
      · exact (rtg1 e34).tail e40
      · exact .single e40
  · refine isStrong_of_hub v0 ?_ ?_
    · intro v
      have e02 : P1 v0 v2 := Or.inl ⟨rfl, rfl⟩
      have e24 : P1 v2 v4 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have e41 : P1 v4 v1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have e13 : P1 v1 v3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      rcases hall v with rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact ((rtg1 e02).tail e24).tail e41
      · exact .single e02
      · exact (((rtg1 e02).tail e24).tail e41).tail e13
      · exact (rtg1 e02).tail e24
    · intro v
      have e24 : P1 v2 v4 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have e41 : P1 v4 v1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have e13 : P1 v1 v3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have e30 : P1 v3 v0 := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      rcases hall v with rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact (rtg1 e13).tail e30
      · exact (((rtg1 e24).tail e41).tail e13).tail e30
      · exact .single e30
      · exact ((rtg1 e41).tail e13).tail e30

/-- Induced digraph after deleting a single vertex `x`. -/
private def delVertex {V : Type} (G : Digraph V) (x : V) : Digraph {v : V // v ≠ x} where
  Adj u v := G.Adj u.1 v.1

private lemma isTournament_delVertex {V : Type} {G : Digraph V} (hT : IsTournament G) (x : V) :
    IsTournament (delVertex G x) :=
  ⟨fun v => hT.1 v.1, fun u v hne => hT.2 u.1 v.1 (fun h => hne (Subtype.ext h))⟩

/-- Step 1: If `G - x` admits a strong 2-decomposition and `d⁺(x) ≥ 2, d⁻(x) ≥ 2`, then so does `G`. -/
private lemma extend_coloring {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (hcard : 2 ≤ Fintype.card V) (x : V)
    (hsub : HasStrongDecomp (delVertex G x)) : HasStrongDecomp G := by
  classical
  obtain ⟨col, hcol⟩ := hsub
  obtain ⟨a0, ha0, a1, ha1, ha01⟩ := exists_distinct_two (inDeg_ge_of_kArcStrong hT hS hcard x)
  obtain ⟨b0, hb0, b1, hb1, hb01⟩ := exists_distinct_two (outDeg_ge_of_kArcStrong hT hS hcard x)
  have ha0x : a0 ≠ x := fun h => by subst h; exact hT.1 a0 (mem_inNbrs.mp ha0)
  have ha1x : a1 ≠ x := fun h => by subst h; exact hT.1 a1 (mem_inNbrs.mp ha1)
  have hb0x : b0 ≠ x := fun h => by subst h; exact hT.1 b0 (mem_outNbrs.mp hb0)
  have hb1x : b1 ≠ x := fun h => by subst h; exact hT.1 b1 (mem_outNbrs.mp hb1)
  let P0 : V → V → Prop := fun u v =>
    (∃ hu : u ≠ x, ∃ hv : v ≠ x, G.Adj u v ∧ col ⟨u, hu⟩ ⟨v, hv⟩ = 0) ∨
    (u = a0 ∧ v = x) ∨ (u = x ∧ v = b0)
  let P1 : V → V → Prop := fun u v =>
    (∃ hu : u ≠ x, ∃ hv : v ≠ x, G.Adj u v ∧ col ⟨u, hu⟩ ⟨v, hv⟩ = 1) ∨
    (u = a1 ∧ v = x) ∨ (u = x ∧ v = b1)
  refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
  · rintro u v (⟨_, _, hadj, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hadj
    · exact mem_inNbrs.mp ha0
    · exact mem_outNbrs.mp hb0
  · rintro u v (⟨_, _, hadj, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hadj
    · exact mem_inNbrs.mp ha1
    · exact mem_outNbrs.mp hb1
  · rintro u v ⟨h0, h1⟩
    rcases h0 with ⟨hu, hv, _, hc0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with ⟨_, _, _, hc1⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rw [hc0] at hc1; exact absurd hc1 (by decide)
      · exact hv rfl
      · exact hu rfl
    · rcases h1 with ⟨_, hv, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hv rfl
      · exact ha01 h
      · exact ha0x h
    · rcases h1 with ⟨hu, _, _, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact hu rfl
      · exact hb0x h
      · exact hb01 h
  · refine isStrong_of_hub x ?_ ?_
    · intro v
      by_cases hv : v = x
      · subst hv; exact .refl
      · have hp := hcol 0 ⟨b0, hb0x⟩ ⟨v, hv⟩
        have hlift : Relation.ReflTransGen P0 b0 v := by
          have : ∀ w : {w : V // w ≠ x},
              Relation.ReflTransGen (fun p q => G.Adj p.1 q.1 ∧ col p q = 0) ⟨b0, hb0x⟩ w →
              Relation.ReflTransGen P0 b0 w.1 := by
            intro w hw
            induction hw with
            | refl => exact .refl
            | tail _ hbc ih => exact ih.tail (Or.inl ⟨_, _, hbc.1, hbc.2⟩)
          exact this ⟨v, hv⟩ hp
        exact rtg_head (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlift
    · intro v
      by_cases hv : v = x
      · subst hv; exact .refl
      · have hp := hcol 0 ⟨v, hv⟩ ⟨a0, ha0x⟩
        have hlift : Relation.ReflTransGen P0 v a0 := by
          have : ∀ w : {w : V // w ≠ x},
              Relation.ReflTransGen (fun p q => G.Adj p.1 q.1 ∧ col p q = 0) ⟨v, hv⟩ w →
              Relation.ReflTransGen P0 v w.1 := by
            intro w hw
            induction hw with
            | refl => exact .refl
            | tail _ hbc ih => exact ih.tail (Or.inl ⟨_, _, hbc.1, hbc.2⟩)
          exact this ⟨a0, ha0x⟩ hp
        exact hlift.tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · refine isStrong_of_hub x ?_ ?_
    · intro v
      by_cases hv : v = x
      · subst hv; exact .refl
      · have hp := hcol 1 ⟨b1, hb1x⟩ ⟨v, hv⟩
        have hlift : Relation.ReflTransGen P1 b1 v := by
          have : ∀ w : {w : V // w ≠ x},
              Relation.ReflTransGen (fun p q => G.Adj p.1 q.1 ∧ col p q = 1) ⟨b1, hb1x⟩ w →
              Relation.ReflTransGen P1 b1 w.1 := by
            intro w hw
            induction hw with
            | refl => exact .refl
            | tail _ hbc ih => exact ih.tail (Or.inl ⟨_, _, hbc.1, hbc.2⟩)
          exact this ⟨v, hv⟩ hp
        exact rtg_head (Or.inr (Or.inr ⟨rfl, rfl⟩)) hlift
    · intro v
      by_cases hv : v = x
      · subst hv; exact .refl
      · have hp := hcol 1 ⟨v, hv⟩ ⟨a1, ha1x⟩
        have hlift : Relation.ReflTransGen P1 v a1 := by
          have : ∀ w : {w : V // w ≠ x},
              Relation.ReflTransGen (fun p q => G.Adj p.1 q.1 ∧ col p q = 1) ⟨v, hv⟩ w →
              Relation.ReflTransGen P1 v w.1 := by
            intro w hw
            induction hw with
            | refl => exact .refl
            | tail _ hbc ih => exact ih.tail (Or.inl ⟨_, _, hbc.1, hbc.2⟩)
          exact this ⟨a1, ha1x⟩ hp
        exact hlift.tail (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-! ## Section 3: Bipartite Split, Step 2 (Cut-Vertex), and Step 3 (Nontrivial 2-Arc-Cut) -/

/-- Split `(B × A) \ {(b1, a1), (b2, a2)}` (`|B| ≥ 3, |A| ≥ 3`) into two disjoint relations `M0, M1`,
each covering every vertex of `B` (out) and every vertex of `A` (in). -/
private lemma bipartite_split_avoid2 {V : Type} [DecidableEq V]
    (B A : Finset V) (b1 b2 b3 a1 a2 a3 : V)
    (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb3 : b3 ∈ B) (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3)
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha3 : a3 ∈ A) (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3) :
    ∃ M0 M1 : V → V → Prop,
      (∀ u v, M0 u v → u ∈ B ∧ v ∈ A ∧ ¬ (u = b1 ∧ v = a1) ∧ ¬ (u = b2 ∧ v = a2)) ∧
      (∀ u v, M1 u v → u ∈ B ∧ v ∈ A ∧ ¬ (u = b1 ∧ v = a1) ∧ ¬ (u = b2 ∧ v = a2)) ∧
      (∀ u v, ¬ (M0 u v ∧ M1 u v)) ∧
      (∀ b ∈ B, (∃ a ∈ A, M0 b a) ∧ (∃ a ∈ A, M1 b a)) ∧
      (∀ a ∈ A, (∃ b ∈ B, M0 b a) ∧ (∃ b ∈ B, M1 b a)) := by
  let M0 : V → V → Prop := fun u v =>
    (u = b1 ∧ v = a2) ∨ (u = b2 ∧ v = a3) ∨ (u = b3 ∧ v = a1) ∨
    (u ∈ B ∧ u ≠ b1 ∧ u ≠ b2 ∧ u ≠ b3 ∧ v = a1) ∨
    (u = b3 ∧ v ∈ A ∧ v ≠ a1 ∧ v ≠ a2 ∧ v ≠ a3)
  let M1 : V → V → Prop := fun u v =>
    (u = b1 ∧ v = a3) ∨ (u = b2 ∧ v = a1) ∨ (u = b3 ∧ v = a2) ∨
    (u ∈ B ∧ u ≠ b1 ∧ u ≠ b2 ∧ u ≠ b3 ∧ v = a2) ∨
    (u = b1 ∧ v ∈ A ∧ v ≠ a1 ∧ v ≠ a2 ∧ v ≠ a3)
  refine ⟨M0, M1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, h1, h2, _, rfl⟩ | ⟨rfl, hv, h1, h2, _⟩)
    · exact ⟨hb1, ha2, fun h => ha12 h.2.symm, fun h => hb12 h.1⟩
    · exact ⟨hb2, ha3, fun h => hb12 h.1.symm, fun h => ha23 h.2.symm⟩
    · exact ⟨hb3, ha1, fun h => hb13 h.1.symm, fun h => hb23 h.1.symm⟩
    · exact ⟨hu, ha1, fun h => h1 h.1, fun h => h2 h.1⟩
    · exact ⟨hb3, hv, fun h => hb13 h.1.symm, fun h => hb23 h.1.symm⟩
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, h1, h2, _, rfl⟩ | ⟨rfl, hv, h1, h2, _⟩)
    · exact ⟨hb1, ha3, fun h => ha13 h.2.symm, fun h => hb12 h.1⟩
    · exact ⟨hb2, ha1, fun h => hb12 h.1.symm, fun h => ha12 h.2⟩
    · exact ⟨hb3, ha2, fun h => hb13 h.1.symm, fun h => hb23 h.1.symm⟩
    · exact ⟨hu, ha2, fun h => h1 h.1, fun h => h2 h.1⟩
    · exact ⟨hb1, hv, fun h => h1 h.2, fun h => hb12 h.1⟩
  · rintro u v ⟨h0, h1⟩
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, h1', h2', h3', rfl⟩ | ⟨rfl, _, ha1', ha2', ha3'⟩ <;>
      rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨_, p1, p2, p3, q⟩ | ⟨p, _, q1, q2, q3⟩ <;>
      first | exact ha12 q | exact ha12 q.symm | exact ha13 q | exact ha13 q.symm
            | exact ha23 q | exact ha23 q.symm | exact hb12 p | exact hb12 p.symm
            | exact hb13 p | exact hb13 p.symm | exact hb23 p | exact hb23 p.symm
            | exact h1' p | exact h2' p | exact h3' p | exact p1 rfl | exact p2 rfl | exact p3 rfl
            | exact ha1' q | exact ha2' q | exact ha3' q | exact q1 rfl | exact q2 rfl
  · intro b hb
    by_cases h1 : b = b1
    · subst h1; exact ⟨⟨a2, ha2, Or.inl ⟨rfl, rfl⟩⟩, ⟨a3, ha3, Or.inl ⟨rfl, rfl⟩⟩⟩
    · by_cases h2 : b = b2
      · subst h2; exact ⟨⟨a3, ha3, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨a1, ha1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      · by_cases h3 : b = b3
        · subst h3
          exact ⟨⟨a1, ha1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
            ⟨a2, ha2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
        · exact ⟨⟨a1, ha1, Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, h1, h2, h3, rfl⟩)))⟩,
            ⟨a2, ha2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, h1, h2, h3, rfl⟩)))⟩⟩
  · intro a ha
    by_cases h1 : a = a1
    · subst h1
      exact ⟨⟨b3, hb3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, ⟨b2, hb2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
    · by_cases h2 : a = a2
      · subst h2
        exact ⟨⟨b1, hb1, Or.inl ⟨rfl, rfl⟩⟩, ⟨b3, hb3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
      · by_cases h3 : a = a3
        · subst h3
          exact ⟨⟨b2, hb2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨b1, hb1, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨⟨b3, hb3, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, h1, h2, h3⟩)))⟩,
            ⟨b1, hb1, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, h1, h2, h3⟩)))⟩⟩

/-- Split `(Y × X) \ {(b0, a0)}` (`|Y| ≥ 3, |X| ≥ 3`) into disjoint `M0, M1` covering every
vertex of `Y` (out) and `X` (in), with `(b_star, a0) ∈ M0` and `(b0, a_star) ∈ M0`. -/
private lemma bipartite_split_caseI {V : Type} [DecidableEq V]
    (Y X : Finset V) (b0 bs b2 a0 as a2 : V)
    (hb0 : b0 ∈ Y) (hbs : bs ∈ Y) (hb2 : b2 ∈ Y) (hb0s : b0 ≠ bs) (hb02 : b0 ≠ b2) (hbs2 : bs ≠ b2)
    (ha0 : a0 ∈ X) (has : as ∈ X) (ha2 : a2 ∈ X) (ha0s : a0 ≠ as) (ha02 : a0 ≠ a2) (has2 : as ≠ a2) :
    ∃ M0 M1 : V → V → Prop,
      (∀ u v, M0 u v → u ∈ Y ∧ v ∈ X ∧ ¬ (u = b0 ∧ v = a0)) ∧
      (∀ u v, M1 u v → u ∈ Y ∧ v ∈ X ∧ ¬ (u = b0 ∧ v = a0)) ∧
      (∀ u v, ¬ (M0 u v ∧ M1 u v)) ∧
      M0 bs a0 ∧ M0 b0 as ∧
      (∀ b ∈ Y, (∃ a ∈ X, M0 b a) ∧ (∃ a ∈ X, M1 b a)) ∧
      (∀ a ∈ X, (∃ b ∈ Y, M0 b a) ∧ (∃ b ∈ Y, M1 b a)) := by
  let M0 : V → V → Prop := fun u v =>
    (u = bs ∧ v = a0) ∨ (u = b0 ∧ v = as) ∨ (u = b2 ∧ v = a2) ∨
    (u ∈ Y ∧ u ≠ b0 ∧ u ≠ bs ∧ u ≠ b2 ∧ v = as) ∨
    (u = bs ∧ v ∈ X ∧ v ≠ a0 ∧ v ≠ as ∧ v ≠ a2)
  let M1 : V → V → Prop := fun u v =>
    (u = b0 ∧ v = a2) ∨ (u = bs ∧ v = as) ∨ (u = b2 ∧ v = a0) ∨
    (u ∈ Y ∧ u ≠ b0 ∧ u ≠ bs ∧ u ≠ b2 ∧ v = a2) ∨
    (u = b2 ∧ v ∈ X ∧ v ≠ a0 ∧ v ≠ as ∧ v ≠ a2)
  refine ⟨M0, M1, ?_, ?_, ?_, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, h1, _, _, rfl⟩ | ⟨rfl, hv, h1, _, _⟩)
    · exact ⟨hbs, ha0, fun h => hb0s h.1.symm⟩
    · exact ⟨hb0, has, fun h => ha0s h.2.symm⟩
    · exact ⟨hb2, ha2, fun h => hb02 h.1.symm⟩
    · exact ⟨hu, has, fun h => h1 h.1⟩
    · exact ⟨hbs, hv, fun h => hb0s h.1.symm⟩
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, h1, _, _, rfl⟩ | ⟨rfl, hv, _, _, _⟩)
    · exact ⟨hb0, ha2, fun h => ha02 h.2.symm⟩
    · exact ⟨hbs, has, fun h => hb0s h.1.symm⟩
    · exact ⟨hb2, ha0, fun h => hb02 h.1.symm⟩
    · exact ⟨hu, ha2, fun h => h1 h.1⟩
    · exact ⟨hb2, hv, fun h => hb02 h.1.symm⟩
  · rintro u v ⟨h0, h1⟩
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, h1', h2', h3', rfl⟩ | ⟨rfl, _, ha1', ha2', ha3'⟩ <;>
      rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨_, p1, p2, p3, q⟩ | ⟨p, _, q1, q2, q3⟩ <;>
      first | exact ha0s q | exact ha0s q.symm | exact ha02 q | exact ha02 q.symm
            | exact has2 q | exact has2 q.symm | exact hb0s p | exact hb0s p.symm
            | exact hb02 p | exact hb02 p.symm | exact hbs2 p | exact hbs2 p.symm
            | exact h1' p | exact h2' p | exact h3' p | exact p1 rfl | exact p2 rfl | exact p3 rfl
            | exact ha1' q | exact ha2' q | exact ha3' q | exact q1 rfl | exact q2 rfl | exact q3 rfl
  · intro b hb
    by_cases h1 : b = b0
    · subst h1; exact ⟨⟨as, has, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨a2, ha2, Or.inl ⟨rfl, rfl⟩⟩⟩
    · by_cases h2 : b = bs
      · subst h2; exact ⟨⟨a0, ha0, Or.inl ⟨rfl, rfl⟩⟩, ⟨as, has, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      · by_cases h3 : b = b2
        · subst h3
          exact ⟨⟨a2, ha2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
            ⟨a0, ha0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
        · exact ⟨⟨as, has, Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, h1, h2, h3, rfl⟩)))⟩,
            ⟨a2, ha2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, h1, h2, h3, rfl⟩)))⟩⟩
  · intro a ha
    by_cases h1 : a = a0
    · subst h1
      exact ⟨⟨bs, hbs, Or.inl ⟨rfl, rfl⟩⟩, ⟨b2, hb2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
    · by_cases h2 : a = as
      · subst h2
        exact ⟨⟨b0, hb0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨bs, hbs, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      · by_cases h3 : a = a2
        · subst h3
          exact ⟨⟨b2, hb2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, ⟨b0, hb0, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨⟨bs, hbs, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, h1, h2, h3⟩)))⟩,
            ⟨b2, hb2, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, h1, h2, h3⟩)))⟩⟩

/-- Step 2 (Cut-vertex): if `G - x` is not strong, `G` decomposes into two spanning strong digraphs. -/
private lemma decomp_of_cut_vertex {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (hcard : 2 ≤ Fintype.card V) (x : V) (hnot : ¬ IsStrong (delVertex G x)) :
    HasStrongDecomp G := by
  classical
  -- Extract partition `V \ {x} = X ⊔ Y` with no arcs from `X` to `Y`
  rw [isStrong_iff_cut] at hnot
  push Not at hnot
  obtain ⟨Ssub, hSne, hCne, hlt1⟩ := hnot
  let X : Finset V := Ssub.image Subtype.val
  let Y : Finset V := (univ \ Ssub).image Subtype.val
  have hxX : x ∉ X := by
    intro h; rcases Finset.mem_image.mp h with ⟨u, _, hux⟩; exact u.2 hux
  have hxY : x ∉ Y := by
    intro h; rcases Finset.mem_image.mp h with ⟨u, _, hux⟩; exact u.2 hux
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    rcases Finset.mem_image.mp hvX with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hvY with ⟨w, hw, hwv⟩
    have : u = w := Subtype.ext hwv.symm
    subst this; exact (Finset.mem_sdiff.mp hw).2 hu
  have hcov : ∀ v : V, v = x ∨ v ∈ X ∨ v ∈ Y := by
    intro v
    by_cases hv : v = x
    · exact Or.inl hv
    · by_cases hm : (⟨v, hv⟩ : {w : V // w ≠ x}) ∈ Ssub
      · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨⟨v, hv⟩, hm, rfl⟩))
      · exact Or.inr (Or.inr (Finset.mem_image.mpr
          ⟨⟨v, hv⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩))
  have hnoXY : ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b := by
    intro a ha b hb hadj
    rcases Finset.mem_image.mp ha with ⟨ua, hua, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨ub, hub, rfl⟩
    have hm : (ua, ub) ∈ cutArcs (delVertex G x) Ssub (univ \ Ssub) :=
      mem_cutArcs.mpr ⟨hua, hub, hadj⟩
    have : 0 < (cutArcs (delVertex G x) Ssub (univ \ Ssub)).card := Finset.card_pos.mpr ⟨_, hm⟩
    omega
  have hallYX : ∀ b ∈ Y, ∀ a ∈ X, G.Adj b a := fun b hb a ha => by
    have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisjXY ha (h ▸ hb)
    exact (tour_adj_or hT hne).resolve_left (hnoXY a ha b hb)
  have hXne : X.Nonempty := hSne.image _
  have hYne : Y.Nonempty := hCne.image _
  -- Show `3 ≤ X.card` and `3 ≤ Y.card`
  have hXge3 : 3 ≤ X.card := by
    by_contra hlt
    have hle : X.card ≤ 2 := by omega
    have hcases : X.card = 1 ∨ X.card = 2 := by
      have := Finset.card_pos.mpr hXne; omega
    rcases hcases with h1 | h2
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hsub : outNbrs G a ⊆ {x} := by
        intro w hw
        have hadj := mem_outNbrs.mp hw
        rcases hcov w with rfl | hwX | hwY
        · exact Finset.mem_singleton_self _
        · rw [ha, Finset.mem_singleton] at hwX; subst hwX; exact absurd hadj (hT.1 w)
        · exact absurd hadj (hnoXY a (ha ▸ Finset.mem_singleton_self a) w hwY)
      have := Finset.card_le_card hsub
      have := outDeg_ge_of_kArcStrong hT hS hcard a
      simp only [Finset.card_singleton] at *; omega
    · obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_distinct_two (by omega : 2 ≤ X.card)
      have hXeq : X = {a1, a2} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset ha1 (Finset.singleton_subset_iff.mpr ha2))
        (by rw [h2, Finset.card_pair ha12])).symm
      have hsink : ∃ a ∈ X, ∀ w ∈ X, ¬ G.Adj a w := by
        rcases tour_adj_or hT ha12 with h | h
        · refine ⟨a2, ha2, fun w hw => ?_⟩
          rw [hXeq] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact tour_not_symm hT h
          · rw [Finset.mem_singleton.mp hw']; exact hT.1 a2
        · refine ⟨a1, ha1, fun w hw => ?_⟩
          rw [hXeq] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hT.1 w
          · rw [Finset.mem_singleton.mp hw']; exact tour_not_symm hT h
      obtain ⟨a, haX, hnoX⟩ := hsink
      have hsub : outNbrs G a ⊆ {x} := by
        intro w hw
        have hadj := mem_outNbrs.mp hw
        rcases hcov w with rfl | hwX | hwY
        · exact Finset.mem_singleton_self _
        · exact absurd hadj (hnoX w hwX)
        · exact absurd hadj (hnoXY a haX w hwY)
      have := Finset.card_le_card hsub
      have := outDeg_ge_of_kArcStrong hT hS hcard a
      simp only [Finset.card_singleton] at *; omega
  have hYge3 : 3 ≤ Y.card := by
    by_contra hlt
    have hcases : Y.card = 1 ∨ Y.card = 2 := by
      have := Finset.card_pos.mpr hYne; omega
    rcases hcases with h1 | h2
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
      have hsub : inNbrs G b ⊆ {x} := by
        intro w hw
        have hadj := mem_inNbrs.mp hw
        rcases hcov w with rfl | hwX | hwY
        · exact Finset.mem_singleton_self _
        · exact absurd hadj (hnoXY w hwX b (hb ▸ Finset.mem_singleton_self b))
        · rw [hb, Finset.mem_singleton] at hwY; subst hwY; exact absurd hadj (hT.1 w)
      have := Finset.card_le_card hsub
      have := inDeg_ge_of_kArcStrong hT hS hcard b
      simp only [Finset.card_singleton] at *; omega
    · obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_distinct_two (by omega : 2 ≤ Y.card)
      have hYeq : Y = {b1, b2} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hb1 (Finset.singleton_subset_iff.mpr hb2))
        (by rw [h2, Finset.card_pair hb12])).symm
      have hsrc : ∃ b ∈ Y, ∀ w ∈ Y, ¬ G.Adj w b := by
        rcases tour_adj_or hT hb12 with h | h
        · refine ⟨b1, hb1, fun w hw => ?_⟩
          rw [hYeq] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hT.1 w
          · rw [Finset.mem_singleton.mp hw']; exact tour_not_symm hT h
        · refine ⟨b2, hb2, fun w hw => ?_⟩
          rw [hYeq] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact tour_not_symm hT h
          · rw [Finset.mem_singleton.mp hw']; exact hT.1 b2
      obtain ⟨b, hbY, hnoY⟩ := hsrc
      have hsub : inNbrs G b ⊆ {x} := by
        intro w hw
        have hadj := mem_inNbrs.mp hw
        rcases hcov w with rfl | hwX | hwY
        · exact Finset.mem_singleton_self _
        · exact absurd hadj (hnoXY w hwX b hbY)
        · exact absurd hadj (hnoY w hwY)
      have := Finset.card_le_card hsub
      have := inDeg_ge_of_kArcStrong hT hS hcard b
      simp only [Finset.card_singleton] at *; omega
  -- Edmonds `k = 2` on `Y ∪ {x}` (out-branchings from `x`)
  obtain ⟨Bp0, Bp1, hBp_disj, hBp0_ok, hBp1_ok, hBp0_reach, hBp1_reach⟩ :=
    edmonds_k2_on_subset (G := G) x Y hxY (by
      intro S hSY hSne
      have hCne' : (univ \ S).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxS => hxY (hSY hxS)⟩⟩
      have hge := isKArcStrong_iff_cut.mp hS (univ \ S) hCne' (by
        obtain ⟨s, hs⟩ := hSne
        exact ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hs⟩⟩)
      have heq : cutArcs G (univ \ S) (univ \ (univ \ S)) = cutArcs G (insert x Y \ S) S := by
        ext p
        simp only [mem_cutArcs, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2, hadj⟩
          rcases hcov p.1 with rfl | hpX | hpY
          · exact ⟨⟨Or.inl rfl, h1⟩, h2, hadj⟩
          · exact absurd hadj (hnoXY p.1 hpX p.2 (hSY h2))
          · exact ⟨⟨Or.inr hpY, h1⟩, h2, hadj⟩
        · rintro ⟨⟨_, h1⟩, h2, hadj⟩
          exact ⟨h1, h2, hadj⟩
      rw [← heq]; exact hge)
  -- Edmonds `k = 2` on `(X ∪ {x})^rev` (in-branchings to `x`)
  obtain ⟨Bm0, Bm1, hBm_disj, hBm0_ok, hBm1_ok, hBm0_reach, hBm1_reach⟩ :=
    edmonds_k2_on_subset (G := rev G) x X hxX (by
      intro S hSX hSne
      have hCne' : (univ \ S).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxS => hxX (hSX hxS)⟩⟩
      have hge := isKArcStrong_iff_cut.mp hS S hSne hCne'
      have hbij : (cutArcs G S (univ \ S)).card = (cutArcs (rev G) (insert x X \ S) S).card := by
        refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
        · intro p hp
          rcases mem_cutArcs.mp hp with ⟨h1, h2, hadj⟩
          have h2nS : p.2 ∉ S := (Finset.mem_sdiff.mp h2).2
          rcases hcov p.2 with h2x | h2X | h2Y
          · exact mem_cutArcs.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr (Or.inl h2x), h2nS⟩, h1, hadj⟩
          · exact mem_cutArcs.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr (Or.inr h2X), h2nS⟩, h1, hadj⟩
          · exact absurd hadj (hnoXY p.1 (hSX h1) p.2 h2Y)
        · intro p1 _ p2 _ heq; exact Prod.swap_injective heq
        · intro q hq
          rcases mem_cutArcs.mp hq with ⟨h1, h2, hadj⟩
          exact ⟨q.swap, mem_cutArcs.mpr ⟨h2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            (Finset.mem_sdiff.mp h1).2⟩, hadj⟩, Prod.swap_swap q⟩
      omega)
  -- Bipartite split on `Y × X`
  obtain ⟨y1, hy1, y2, hy2, y3, hy3, hy12, hy13, hy23⟩ := exists_distinct_three hYge3
  obtain ⟨x1, hx1, x2, hx2, x3, hx3, hx12, hx13, hx23⟩ := exists_distinct_three hXge3
  obtain ⟨M0, M1, hM0_ok, hM1_ok, hM_disj, hM_out, hM_in⟩ :=
    bipartite_split_avoid2 Y X y1 y2 y3 x1 x2 x3 hy1 hy2 hy3 hy12 hy13 hy23 hx1 hx2 hx3 hx12 hx13 hx23
  let P0 : V → V → Prop := fun u v => (u, v) ∈ Bp0 ∨ M0 u v ∨ (v, u) ∈ Bm0
  let P1 : V → V → Prop := fun u v => (u, v) ∈ Bp1 ∨ M1 u v ∨ (v, u) ∈ Bm1
  have hnot_overlap : ∀ (Bp Bm : Finset (V × V)) (M : V → V → Prop),
      (∀ p ∈ Bp, p.1 ∈ insert x Y ∧ p.2 ∈ Y) →
      (∀ p ∈ Bm, p.1 ∈ insert x X ∧ p.2 ∈ X) →
      (∀ u v, M u v → u ∈ Y ∧ v ∈ X) →
      ∀ u v, ¬ ((u, v) ∈ Bp ∧ M u v) ∧ ¬ ((u, v) ∈ Bp ∧ (v, u) ∈ Bm) ∧ ¬ (M u v ∧ (v, u) ∈ Bm) := by
    intro Bp Bm M hBp hBm hM u v
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩; exact Finset.disjoint_left.mp hdisjXY (hM u v h2).2 (hBp _ h1).2
    · rintro ⟨h1, h2⟩
      have h1' := hBp (u, v) h1
      have h2' := hBm (v, u) h2
      rcases Finset.mem_insert.mp h2'.1 with hvx | hvX
      · exact hxY (hvx ▸ h1'.2)
      · exact Finset.disjoint_left.mp hdisjXY hvX h1'.2
    · rintro ⟨h1, h2⟩
      have h1' := hM u v h1
      have h2' := hBm (v, u) h2
      exact Finset.disjoint_left.mp hdisjXY h2'.2 h1'.1
  refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
  · rintro u v (h | h | h)
    · exact (hBp0_ok _ h).2.2
    · exact hallYX u (hM0_ok u v h).1 v (hM0_ok u v h).2.1
    · exact (hBm0_ok _ h).2.2
  · rintro u v (h | h | h)
    · exact (hBp1_ok _ h).2.2
    · exact hallYX u (hM1_ok u v h).1 v (hM1_ok u v h).2.1
    · exact (hBm1_ok _ h).2.2
  · intro u v ⟨h0, h1⟩
    have hc01 := hnot_overlap Bp0 Bm1 M1 (fun p hp => ⟨(hBp0_ok p hp).1, (hBp0_ok p hp).2.1⟩)
      (fun p hp => ⟨(hBm1_ok p hp).1, (hBm1_ok p hp).2.1⟩) (fun a b h => ⟨(hM1_ok a b h).1, (hM1_ok a b h).2.1⟩) u v
    have hc10 := hnot_overlap Bp1 Bm0 M0 (fun p hp => ⟨(hBp1_ok p hp).1, (hBp1_ok p hp).2.1⟩)
      (fun p hp => ⟨(hBm0_ok p hp).1, (hBm0_ok p hp).2.1⟩) (fun a b h => ⟨(hM0_ok a b h).1, (hM0_ok a b h).2.1⟩) u v
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1
    · exact Finset.disjoint_left.mp hBp_disj h0 h1
    · exact hc01.1 ⟨h0, h1⟩
    · exact hc01.2.1 ⟨h0, h1⟩
    · exact hc10.1 ⟨h1, h0⟩
    · exact hM_disj u v ⟨h0, h1⟩
    · exact (hnot_overlap Bp1 Bm1 M0 (fun p hp => ⟨(hBp1_ok p hp).1, (hBp1_ok p hp).2.1⟩)
        (fun p hp => ⟨(hBm1_ok p hp).1, (hBm1_ok p hp).2.1⟩) (fun a b h => ⟨(hM0_ok a b h).1, (hM0_ok a b h).2.1⟩) u v).2.2 ⟨h0, h1⟩
    · exact hc10.2.1 ⟨h1, h0⟩
    · exact (hnot_overlap Bp0 Bm0 M1 (fun p hp => ⟨(hBp0_ok p hp).1, (hBp0_ok p hp).2.1⟩)
        (fun p hp => ⟨(hBm0_ok p hp).1, (hBm0_ok p hp).2.1⟩) (fun a b h => ⟨(hM1_ok a b h).1, (hM1_ok a b h).2.1⟩) u v).2.2 ⟨h1, h0⟩
    · exact Finset.disjoint_left.mp hBm_disj h0 h1
  · refine isStrong_of_hub x ?_ ?_
    · intro v
      rcases hcov v with rfl | hvX | hvY
      · exact .refl
      · obtain ⟨b, hbY, hMb⟩ := (hM_in v hvX).1
        exact (rtg_mono (hBp0_reach b (Finset.mem_insert_of_mem hbY)) fun _ _ h => Or.inl h).tail
          (Or.inr (Or.inl hMb))
      · exact rtg_mono (hBp0_reach v (Finset.mem_insert_of_mem hvY)) fun _ _ h => Or.inl h
    · intro v
      rcases hcov v with rfl | hvX | hvY
      · exact .refl
      · exact rtg_mono (reflTransGen_rev (hBm0_reach v (Finset.mem_insert_of_mem hvX)))
          fun _ _ h => Or.inr (Or.inr h)
      · obtain ⟨a, haX, hMa⟩ := (hM_out v hvY).1
        exact rtg_head (Or.inr (Or.inl hMa)) (rtg_mono (reflTransGen_rev (hBm0_reach a (Finset.mem_insert_of_mem haX)))
            fun _ _ h => Or.inr (Or.inr h))
  · refine isStrong_of_hub x ?_ ?_
    · intro v
      rcases hcov v with rfl | hvX | hvY
      · exact .refl
      · obtain ⟨b, hbY, hMb⟩ := (hM_in v hvX).2
        exact (rtg_mono (hBp1_reach b (Finset.mem_insert_of_mem hbY)) fun _ _ h => Or.inl h).tail
          (Or.inr (Or.inl hMb))
      · exact rtg_mono (hBp1_reach v (Finset.mem_insert_of_mem hvY)) fun _ _ h => Or.inl h
    · intro v
      rcases hcov v with rfl | hvX | hvY
      · exact .refl
      · exact rtg_mono (reflTransGen_rev (hBm1_reach v (Finset.mem_insert_of_mem hvX)))
          fun _ _ h => Or.inr (Or.inr h)
      · obtain ⟨a, haX, hMa⟩ := (hM_out v hvY).2
        exact rtg_head (Or.inr (Or.inl hMa)) (rtg_mono (reflTransGen_rev (hBm1_reach a (Finset.mem_insert_of_mem haX)))
            fun _ _ h => Or.inr (Or.inr h))

/-- Step 3 (Nontrivial 2-arc-cut): assuming no cut-vertex, if `|A| ≥ 2, |B| ≥ 2` and
`|A(A, B)| ≤ 2`, then `G` decomposes into two spanning strong digraphs. -/
private lemma decomp_of_nontrivial_two_cut {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (hcard : 2 ≤ Fintype.card V) (hnoCV : ∀ x : V, IsStrong (delVertex G x))
    (A B : Finset V) (hdisjAB : Disjoint A B) (hAB : A ∪ B = univ)
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card) (hcut2 : (cutArcs G A B).card ≤ 2) :
    HasStrongDecomp G := by
  classical
  have hBA_eq : univ \ A = B := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hnA
      have : v ∈ A ∪ B := hAB ▸ Finset.mem_univ v
      exact (Finset.mem_union.mp this).resolve_left hnA
    · intro hvB hvA; exact Finset.disjoint_left.mp hdisjAB hvA hvB
  have hge2 : 2 ≤ (cutArcs G A B).card := by
    rw [← hBA_eq]
    exact isKArcStrong_iff_cut.mp hS A (Finset.card_pos.mp (by omega))
      (by rw [hBA_eq]; exact Finset.card_pos.mp (by omega))
  have heq2 : (cutArcs G A B).card = 2 := by omega
  obtain ⟨e1, he1, e2, he2, he12⟩ := exists_distinct_two hge2
  have hcut_eq : cutArcs G A B = {e1, e2} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset he1 (Finset.singleton_subset_iff.mpr he2))
    (by rw [heq2, Finset.card_pair he12])).symm
  rcases e1 with ⟨a1, b1⟩
  rcases e2 with ⟨a2, b2⟩
  rcases mem_cutArcs.mp he1 with ⟨ha1A, hb1B, hadj1⟩
  rcases mem_cutArcs.mp he2 with ⟨ha2A, hb2B, hadj2⟩
  -- `a1 ≠ a2` and `b1 ≠ b2` (otherwise deleting the common endpoint disconnects `G`)
  have ha12 : a1 ≠ a2 := by
    intro heq; subst heq
    obtain ⟨u, huA, hua⟩ : ∃ u ∈ A, u ≠ a1 := by
      have : 0 < (A.erase a1).card := by rw [Finset.card_erase_of_mem ha1A]; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp this
      exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
    have hb1ne : b1 ≠ a1 := fun h => Finset.disjoint_left.mp hdisjAB ha1A (h ▸ hb1B)
    have hpath := hnoCV a1 ⟨u, hua⟩ ⟨b1, hb1ne⟩
    have hstay : ∀ w : {v : V // v ≠ a1},
        Relation.ReflTransGen (delVertex G a1).Adj ⟨u, hua⟩ w → w.1 ∈ A := by
      intro w hw
      induction hw with
      | refl => exact huA
      | @tail p q _ hbc ih =>
        by_contra hnq
        have hqB : q.1 ∈ B := (Finset.mem_union.mp (hAB ▸ Finset.mem_univ q.1)).resolve_left hnq
        have hm : (p.1, q.1) ∈ cutArcs G A B := mem_cutArcs.mpr ⟨ih, hqB, hbc⟩
        rw [hcut_eq] at hm
        rcases Finset.mem_insert.mp hm with hm | hm
        · exact p.2 (Prod.mk.inj hm).1
        · exact p.2 (Prod.mk.inj (Finset.mem_singleton.mp hm)).1
    exact Finset.disjoint_left.mp hdisjAB (hstay ⟨b1, hb1ne⟩ hpath) hb1B
  have hb12 : b1 ≠ b2 := by
    intro heq; subst heq
    obtain ⟨w, hwB, hwb⟩ : ∃ w ∈ B, w ≠ b1 := by
      have : 0 < (B.erase b1).card := by rw [Finset.card_erase_of_mem hb1B]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp this
      exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
    have ha1ne : a1 ≠ b1 := fun h => Finset.disjoint_left.mp hdisjAB (h ▸ ha1A) hb1B
    have hpath := hnoCV b1 ⟨a1, ha1ne⟩ ⟨w, hwb⟩
    have hstay : ∀ z : {v : V // v ≠ b1},
        Relation.ReflTransGen (delVertex G b1).Adj ⟨a1, ha1ne⟩ z → z.1 ∈ A := by
      intro z hz
      induction hz with
      | refl => exact ha1A
      | @tail p q _ hbc ih =>
        by_contra hnq
        have hqB : q.1 ∈ B := (Finset.mem_union.mp (hAB ▸ Finset.mem_univ q.1)).resolve_left hnq
        have hm : (p.1, q.1) ∈ cutArcs G A B := mem_cutArcs.mpr ⟨ih, hqB, hbc⟩
        rw [hcut_eq] at hm
        rcases Finset.mem_insert.mp hm with hm | hm
        · exact q.2 (Prod.mk.inj hm).2
        · exact q.2 (Prod.mk.inj (Finset.mem_singleton.mp hm)).2
    exact Finset.disjoint_left.mp hdisjAB (hstay ⟨w, hwb⟩ hpath) hwB
  -- Show `3 ≤ A.card` and `3 ≤ B.card`
  have hA3 : 3 ≤ A.card := by
    by_contra hlt
    have hAeq : A = {a1, a2} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ha1A (Finset.singleton_subset_iff.mpr ha2A))
      (by rw [Finset.card_pair ha12]; omega)).symm
    have hsink : ∃ a ∈ A, (∀ w ∈ A, ¬ G.Adj a w) ∧ (outNbrs G a ∩ B).card ≤ 1 := by
      rcases tour_adj_or hT ha12 with h | h
      · refine ⟨a2, ha2A, ?_, ?_⟩
        · intro w hw; rw [hAeq] at hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact tour_not_symm hT h
          · rw [Finset.mem_singleton.mp hw']; exact hT.1 a2
        · refine (Finset.card_le_card (t := {b2}) ?_).trans (by simp)
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          have hm : (a2, w) ∈ cutArcs G A B := mem_cutArcs.mpr ⟨ha2A, hw2, mem_outNbrs.mp hw1⟩
          rw [hcut_eq] at hm
          rcases Finset.mem_insert.mp hm with hm | hm
          · exact absurd (Prod.mk.inj hm).1 ha12.symm
          · exact Finset.mem_singleton.mpr (Prod.mk.inj (Finset.mem_singleton.mp hm)).2
      · refine ⟨a1, ha1A, ?_, ?_⟩
        · intro w hw; rw [hAeq] at hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hT.1 w
          · rw [Finset.mem_singleton.mp hw']; exact tour_not_symm hT h
        · refine (Finset.card_le_card (t := {b1}) ?_).trans (by simp)
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          have hm : (a1, w) ∈ cutArcs G A B := mem_cutArcs.mpr ⟨ha1A, hw2, mem_outNbrs.mp hw1⟩
          rw [hcut_eq] at hm
          rcases Finset.mem_insert.mp hm with hm | hm
          · exact Finset.mem_singleton.mpr (Prod.mk.inj hm).2
          · exact absurd (Prod.mk.inj (Finset.mem_singleton.mp hm)).1 ha12
    obtain ⟨a, _, hnoA, hB1⟩ := hsink
    have hsub : outNbrs G a ⊆ outNbrs G a ∩ B := by
      intro w hw
      refine Finset.mem_inter.mpr ⟨hw, ?_⟩
      rcases Finset.mem_union.mp (hAB ▸ Finset.mem_univ w) with hwA | hwB
      · exact absurd (mem_outNbrs.mp hw) (hnoA w hwA)
      · exact hwB
    have := Finset.card_le_card hsub
    have := outDeg_ge_of_kArcStrong hT hS hcard a
    omega
  have hB3 : 3 ≤ B.card := by
    by_contra hlt
    have hBeq : B = {b1, b2} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hb1B (Finset.singleton_subset_iff.mpr hb2B))
      (by rw [Finset.card_pair hb12]; omega)).symm
    have hsrc : ∃ b ∈ B, (∀ w ∈ B, ¬ G.Adj w b) ∧ (inNbrs G b ∩ A).card ≤ 1 := by
      rcases tour_adj_or hT hb12 with h | h
      · refine ⟨b1, hb1B, ?_, ?_⟩
        · intro w hw; rw [hBeq] at hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hT.1 w
          · rw [Finset.mem_singleton.mp hw']; exact tour_not_symm hT h
        · refine (Finset.card_le_card (t := {a1}) ?_).trans (by simp)
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          have hm : (w, b1) ∈ cutArcs G A B := mem_cutArcs.mpr ⟨hw2, hb1B, mem_inNbrs.mp hw1⟩
          rw [hcut_eq] at hm
          rcases Finset.mem_insert.mp hm with hm | hm
          · exact Finset.mem_singleton.mpr (Prod.mk.inj hm).1
          · exact absurd (Prod.mk.inj (Finset.mem_singleton.mp hm)).2 hb12
      · refine ⟨b2, hb2B, ?_, ?_⟩
        · intro w hw; rw [hBeq] at hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact tour_not_symm hT h
          · rw [Finset.mem_singleton.mp hw']; exact hT.1 b2
        · refine (Finset.card_le_card (t := {a2}) ?_).trans (by simp)
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          have hm : (w, b2) ∈ cutArcs G A B := mem_cutArcs.mpr ⟨hw2, hb2B, mem_inNbrs.mp hw1⟩
          rw [hcut_eq] at hm
          rcases Finset.mem_insert.mp hm with hm | hm
          · exact absurd (Prod.mk.inj hm).2 hb12.symm
          · exact Finset.mem_singleton.mpr (Prod.mk.inj (Finset.mem_singleton.mp hm)).1
    obtain ⟨b, _, hnoB, hA1⟩ := hsrc
    have hsub : inNbrs G b ⊆ inNbrs G b ∩ A := by
      intro w hw
      refine Finset.mem_inter.mpr ⟨hw, ?_⟩
      rcases Finset.mem_union.mp (hAB ▸ Finset.mem_univ w) with hwA | hwB
      · exact hwA
      · exact absurd (mem_inNbrs.mp hw) (hnoB w hwB)
    have := Finset.card_le_card hsub
    have := inDeg_ge_of_kArcStrong hT hS hcard b
    omega
  -- Edmonds `k = 2` on `B ∪ {a1}` with root `a1` and root-arcs `(a1, b1), (a1, b2)`
  have ha1nB : a1 ∉ B := fun h => Finset.disjoint_left.mp hdisjAB ha1A h
  let M : MultiDigraph V (V × V) := ⟨Prod.fst, Prod.snd⟩
  let AB_arcs : Finset (V × V) := insert (a1, b1) (insert (a1, b2) (cutArcs G B B))
  have hAB_ends : ∀ e ∈ AB_arcs, M.src e ∈ insert a1 B ∧ M.tgt e ∈ insert a1 B := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb1B⟩
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb2B⟩
      · rcases mem_cutArcs.mp he'' with ⟨h1, h2, _⟩
        exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
  have hAB_cut : ∀ S : Finset V, S ⊆ insert a1 B → S.Nonempty → a1 ∉ S →
      2 ≤ (inCut M AB_arcs S).card := by
    intro S hSW hSne ha1S
    have hSB : S ⊆ B := fun v hv => (Finset.mem_insert.mp (hSW hv)).resolve_left (fun h => ha1S (h ▸ hv))
    have hCne : (univ \ S).Nonempty := ⟨a1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha1S⟩⟩
    have hge := isKArcStrong_iff_cut.mp hS (univ \ S) hCne (by
      obtain ⟨s, hs⟩ := hSne
      exact ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hs⟩⟩)
    have hle : (cutArcs G (univ \ S) (univ \ (univ \ S))).card ≤ (inCut M AB_arcs S).card := by
      refine Finset.card_le_card_of_injOn (fun p => if p.1 ∈ A then (a1, p.2) else p) ?_ ?_
      · intro p hp
        rcases mem_cutArcs.mp hp with ⟨h1, h2, hadj⟩
        have h1nS : p.1 ∉ S := (Finset.mem_sdiff.mp h1).2
        have h2S : p.2 ∈ S := by
          have := (Finset.mem_sdiff.mp h2).2; simp [Finset.mem_sdiff] at this; exact this
        by_cases hpA : p.1 ∈ A
        · dsimp only; rw [Finset.mem_coe, if_pos hpA]
          have hm : p ∈ cutArcs G A B := mem_cutArcs.mpr ⟨hpA, hSB h2S, hadj⟩
          rw [hcut_eq] at hm
          rcases Finset.mem_insert.mp hm with hm | hm
          · have : p.2 = b1 := (Prod.mk.inj hm).2
            rw [this]
            exact mem_inCut.mpr ⟨Finset.mem_insert_self _ _, ha1S, this ▸ h2S⟩
          · have : p.2 = b2 := (Prod.mk.inj (Finset.mem_singleton.mp hm)).2
            rw [this]
            exact mem_inCut.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha1S, this ▸ h2S⟩
        · dsimp only; rw [Finset.mem_coe, if_neg hpA]
          have hpB : p.1 ∈ B := (Finset.mem_union.mp (hAB ▸ Finset.mem_univ p.1)).resolve_left hpA
          exact mem_inCut.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (mem_cutArcs.mpr ⟨hpB, hSB h2S, hadj⟩)), h1nS, h2S⟩
      · intro p hp q hq heq
        rcases mem_cutArcs.mp hp with ⟨_, hp2, hadjp⟩
        rcases mem_cutArcs.mp hq with ⟨_, hq2, hadjq⟩
        have hp2S : p.2 ∈ S := by have := (Finset.mem_sdiff.mp hp2).2; simp at this; exact this
        have hq2S : q.2 ∈ S := by have := (Finset.mem_sdiff.mp hq2).2; simp at this; exact this
        by_cases hpA : p.1 ∈ A <;> by_cases hqA : q.1 ∈ A
        · simp only [if_pos hpA, if_pos hqA] at heq
          have h2eq : p.2 = q.2 := (Prod.mk.inj heq).2
          have hmp : p ∈ cutArcs G A B := mem_cutArcs.mpr ⟨hpA, hSB hp2S, hadjp⟩
          have hmq : q ∈ cutArcs G A B := mem_cutArcs.mpr ⟨hqA, hSB hq2S, hadjq⟩
          rw [hcut_eq] at hmp hmq
          rcases Finset.mem_insert.mp hmp with hmp | hmp <;>
            rcases Finset.mem_insert.mp hmq with hmq | hmq
          · rw [hmp, hmq]
          · rw [hmp, Finset.mem_singleton.mp hmq] at h2eq; exact absurd h2eq hb12
          · rw [Finset.mem_singleton.mp hmp, hmq] at h2eq; exact absurd h2eq hb12.symm
          · rw [Finset.mem_singleton.mp hmp, Finset.mem_singleton.mp hmq]
        · simp only [if_pos hpA, if_neg hqA] at heq
          have hqB : q.1 ∈ B := (Finset.mem_union.mp (hAB ▸ Finset.mem_univ q.1)).resolve_left hqA
          exact absurd ((Prod.mk.inj heq).1 ▸ ha1nB) (fun h => h hqB)
        · simp only [if_neg hpA, if_pos hqA] at heq
          have hpB : p.1 ∈ B := (Finset.mem_union.mp (hAB ▸ Finset.mem_univ p.1)).resolve_left hpA
          exact absurd ((Prod.mk.inj heq).1.symm ▸ ha1nB) (fun h => h hpB)
        · simp only [if_neg hpA, if_neg hqA] at heq; exact heq
    omega
  obtain ⟨R0, R1, hR0A, hR1A, hRdisj, hR0, hR1⟩ :=
    edmonds_k2 M a1 (insert a1 B) AB_arcs (Finset.mem_insert_self _ _) hAB_ends hAB_cut
  -- Since only `(a1, b1)` and `(a1, b2)` leave `a1` in `AB_arcs`, each of `R0, R1` takes exactly one!
  have hroot_mem : ∀ R : Finset (V × V), R ⊆ AB_arcs → IsOutBranching M a1 (insert a1 B) R →
      (a1, b1) ∈ R ∨ (a1, b2) ∈ R := by
    intro R hRA hR
    have hpath := hR.reach b1 (Finset.mem_insert_of_mem hb1B)
    have hne : b1 ≠ a1 := fun h => ha1nB (h ▸ hb1B)
    suffices ∀ w, Relation.ReflTransGen (BranchAdj M R) a1 w → w ≠ a1 →
        (a1, b1) ∈ R ∨ (a1, b2) ∈ R from this b1 hpath hne
    intro w hw
    induction hw with
    | refl => intro h; exact absurd rfl h
    | @tail u w _ hstep ih =>
      intro hw'
      rcases hstep with ⟨e, heR, hsu, htw⟩
      by_cases hu : u = a1
      · subst hu
        rcases Finset.mem_insert.mp (hRA heR) with rfl | he'
        · exact Or.inl heR
        · rcases Finset.mem_insert.mp he' with rfl | he''
          · exact Or.inr heR
          · exact absurd (hsu ▸ (mem_cutArcs.mp he'').1) ha1nB
      · exact ih hu
  have hR_pair : ((a1, b1) ∈ R0 ∧ (a1, b2) ∈ R1) ∨ ((a1, b1) ∈ R1 ∧ (a1, b2) ∈ R0) := by
    rcases hroot_mem R0 hR0A hR0 with h0 | h0 <;> rcases hroot_mem R1 hR1A hR1 with h1 | h1
    · exact absurd h1 (Finset.disjoint_left.mp hRdisj h0)
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩
    · exact absurd h1 (Finset.disjoint_left.mp hRdisj h0)
  -- Order `Bp0, Bp1` so `Bp0` is inside `B` reaching from `b1`, `Bp1` inside `B` reaching from `b2`
  have hB_branch : ∃ Bp0 Bp1 : Finset (V × V), Disjoint Bp0 Bp1 ∧
      (∀ p ∈ Bp0, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ Bp1, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2) ∧
      (∀ b ∈ B, Relation.ReflTransGen (fun u v => (u, v) ∈ Bp0) b1 b) ∧
      (∀ b ∈ B, Relation.ReflTransGen (fun u v => (u, v) ∈ Bp1) b2 b) := by
    have extract : ∀ (S0 S1 : Finset (V × V)), S0 ⊆ AB_arcs → S1 ⊆ AB_arcs → Disjoint S0 S1 →
        IsOutBranching M a1 (insert a1 B) S0 → IsOutBranching M a1 (insert a1 B) S1 →
        (a1, b1) ∈ S0 → (a1, b2) ∈ S1 →
        ∃ Bp0 Bp1 : Finset (V × V), Disjoint Bp0 Bp1 ∧
          (∀ p ∈ Bp0, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2) ∧
          (∀ p ∈ Bp1, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2) ∧
          (∀ b ∈ B, Relation.ReflTransGen (fun u v => (u, v) ∈ Bp0) b1 b) ∧
          (∀ b ∈ B, Relation.ReflTransGen (fun u v => (u, v) ∈ Bp1) b2 b) := by
      intro S0 S1 h0A h1A hds hS0 hS1 h01 h12
      let Bp0 := S0.erase (a1, b1)
      let Bp1 := S1.erase (a1, b2)
      have h0not2 : (a1, b2) ∉ S0 := fun h => Finset.disjoint_left.mp hds h h12
      have h1not1 : (a1, b1) ∉ S1 := fun h => Finset.disjoint_left.mp hds h01 h
      have hBp0_ok : ∀ p ∈ Bp0, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
        intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hne, hpS⟩
        rcases Finset.mem_insert.mp (h0A hpS) with rfl | hp'
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp hp' with rfl | hp''
          · exact absurd hpS h0not2
          · exact mem_cutArcs.mp hp''
      have hBp1_ok : ∀ p ∈ Bp1, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
        intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hne, hpS⟩
        rcases Finset.mem_insert.mp (h1A hpS) with rfl | hp'
        · exact absurd hpS h1not1
        · rcases Finset.mem_insert.mp hp' with rfl | hp''
          · exact absurd rfl hne
          · exact mem_cutArcs.mp hp''
      have hreach : ∀ (Bp : Finset (V × V)) (b0 : V) (S : Finset (V × V)),
          Bp = S.erase (a1, b0) → (∀ p ∈ Bp, p.1 ∈ B) → IsOutBranching M a1 (insert a1 B) S →
          ∀ b ∈ B, Relation.ReflTransGen (fun u v => (u, v) ∈ Bp) b0 b := by
        intro Bp b0 S hdef hBpok hS' b hbB
        rcases branching_reach_without_one hS' (a1, b0) (Finset.mem_insert_of_mem hbB) with h | h
        · exfalso
          have hba : b ≠ a1 := fun heq => ha1nB (heq ▸ hbB)
          suffices ∀ w, Relation.ReflTransGen (BranchAdj M (S.erase (a1, b0))) a1 w → w = a1 from
            hba (this b h)
          intro w hw
          induction hw with
          | refl => rfl
          | tail _ hstep ih =>
            rcases hstep with ⟨e, he, hsu, _⟩
            rw [← hdef] at he
            exact absurd (ih ▸ hsu ▸ hBpok e he) ha1nB
        · exact rtg_mono h fun u v ⟨e, he, hs, ht⟩ => by
            have : e = (u, v) := Prod.ext hs ht
            rw [← hdef, this] at he; exact he
      exact ⟨Bp0, Bp1, hds.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
        hBp0_ok, hBp1_ok,
        hreach Bp0 b1 S0 rfl (fun p hp => (hBp0_ok p hp).1) hS0,
        hreach Bp1 b2 S1 rfl (fun p hp => (hBp1_ok p hp).1) hS1⟩
    rcases hR_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact extract R0 R1 hR0A hR1A hRdisj hR0 hR1 h1 h2
    · exact extract R1 R0 hR1A hR0A hRdisj.symm hR1 hR0 h1 h2
  -- Symmetrically, Edmonds `k = 2` on `(A ∪ {b1})^rev` gives in-branchings `Bm0` (to `a1`) and `Bm1` (to `a2`)
  have hb1nA : b1 ∉ A := fun h => Finset.disjoint_left.mp hdisjAB h hb1B
  let BA_arcs : Finset (V × V) := insert (b1, a1) (insert (b1, a2) (cutArcs (rev G) A A))
  have hBA_ends : ∀ e ∈ BA_arcs, M.src e ∈ insert b1 A ∧ M.tgt e ∈ insert b1 A := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha1A⟩
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha2A⟩
      · rcases mem_cutArcs.mp he'' with ⟨h1, h2, _⟩
        exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
  have hBA_cut : ∀ S : Finset V, S ⊆ insert b1 A → S.Nonempty → b1 ∉ S →
      2 ≤ (inCut M BA_arcs S).card := by
    intro S hSW hSne hb1S
    have hSA : S ⊆ A := fun v hv => (Finset.mem_insert.mp (hSW hv)).resolve_left (fun h => hb1S (h ▸ hv))
    have hCne : (univ \ S).Nonempty := ⟨b1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb1S⟩⟩
    have hge := isKArcStrong_iff_cut.mp hS S hSne hCne
    have hle : (cutArcs G S (univ \ S)).card ≤ (inCut M BA_arcs S).card := by
      refine Finset.card_le_card_of_injOn (fun p => if p.2 ∈ B then (b1, p.1) else (p.2, p.1)) ?_ ?_
      · intro p hp
        rcases mem_cutArcs.mp hp with ⟨h1S, h2, hadj⟩
        have h2nS : p.2 ∉ S := (Finset.mem_sdiff.mp h2).2
        by_cases hpB : p.2 ∈ B
        · dsimp only; rw [Finset.mem_coe, if_pos hpB]
          have hm : p ∈ cutArcs G A B := mem_cutArcs.mpr ⟨hSA h1S, hpB, hadj⟩
          rw [hcut_eq] at hm
          rcases Finset.mem_insert.mp hm with hm | hm
          · have : p.1 = a1 := (Prod.mk.inj hm).1
            rw [this]
            exact mem_inCut.mpr ⟨Finset.mem_insert_self _ _, hb1S, this ▸ h1S⟩
          · have : p.1 = a2 := (Prod.mk.inj (Finset.mem_singleton.mp hm)).1
            rw [this]
            exact mem_inCut.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hb1S, this ▸ h1S⟩
        · dsimp only; rw [Finset.mem_coe, if_neg hpB]
          have hpA : p.2 ∈ A := (Finset.mem_union.mp (hAB ▸ Finset.mem_univ p.2)).resolve_right hpB
          exact mem_inCut.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (mem_cutArcs.mpr ⟨hpA, hSA h1S, hadj⟩)), h2nS, h1S⟩
      · intro p hp q hq heq
        rcases mem_cutArcs.mp hp with ⟨hp1S, _, hadjp⟩
        rcases mem_cutArcs.mp hq with ⟨hq1S, _, hadjq⟩
        by_cases hpB : p.2 ∈ B <;> by_cases hqB : q.2 ∈ B
        · simp only [if_pos hpB, if_pos hqB] at heq
          have h1eq : p.1 = q.1 := (Prod.mk.inj heq).2
          have hmp : p ∈ cutArcs G A B := mem_cutArcs.mpr ⟨hSA hp1S, hpB, hadjp⟩
          have hmq : q ∈ cutArcs G A B := mem_cutArcs.mpr ⟨hSA hq1S, hqB, hadjq⟩
          rw [hcut_eq] at hmp hmq
          rcases Finset.mem_insert.mp hmp with hmp | hmp <;>
            rcases Finset.mem_insert.mp hmq with hmq | hmq
          · rw [hmp, hmq]
          · rw [hmp, Finset.mem_singleton.mp hmq] at h1eq; exact absurd h1eq ha12
          · rw [Finset.mem_singleton.mp hmp, hmq] at h1eq; exact absurd h1eq ha12.symm
          · rw [Finset.mem_singleton.mp hmp, Finset.mem_singleton.mp hmq]
        · simp only [if_pos hpB, if_neg hqB] at heq
          have hqA : q.2 ∈ A := (Finset.mem_union.mp (hAB ▸ Finset.mem_univ q.2)).resolve_right hqB
          exact absurd ((Prod.mk.inj heq).1 ▸ hb1nA) (fun h => h hqA)
        · simp only [if_neg hpB, if_pos hqB] at heq
          have hpA : p.2 ∈ A := (Finset.mem_union.mp (hAB ▸ Finset.mem_univ p.2)).resolve_right hpB
          exact absurd ((Prod.mk.inj heq).1.symm ▸ hb1nA) (fun h => h hpA)
        · simp only [if_neg hpB, if_neg hqB] at heq
          exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    omega
  obtain ⟨L0, L1, hL0A, hL1A, hLdisj, hL0, hL1⟩ :=
    edmonds_k2 M b1 (insert b1 A) BA_arcs (Finset.mem_insert_self _ _) hBA_ends hBA_cut
  have hroot_memL : ∀ L : Finset (V × V), L ⊆ BA_arcs → IsOutBranching M b1 (insert b1 A) L →
      (b1, a1) ∈ L ∨ (b1, a2) ∈ L := by
    intro L hLA hL
    have hpath := hL.reach a1 (Finset.mem_insert_of_mem ha1A)
    have hne : a1 ≠ b1 := fun h => hb1nA (h ▸ ha1A)
    suffices ∀ w, Relation.ReflTransGen (BranchAdj M L) b1 w → w ≠ b1 →
        (b1, a1) ∈ L ∨ (b1, a2) ∈ L from this a1 hpath hne
    intro w hw
    induction hw with
    | refl => intro h; exact absurd rfl h
    | @tail u w _ hstep ih =>
      intro hw'
      rcases hstep with ⟨e, heL, hsu, htw⟩
      by_cases hu : u = b1
      · subst hu
        rcases Finset.mem_insert.mp (hLA heL) with rfl | he'
        · exact Or.inl heL
        · rcases Finset.mem_insert.mp he' with rfl | he''
          · exact Or.inr heL
          · exact absurd (hsu ▸ (mem_cutArcs.mp he'').1) hb1nA
      · exact ih hu
  have hL_pair : ((b1, a1) ∈ L0 ∧ (b1, a2) ∈ L1) ∨ ((b1, a1) ∈ L1 ∧ (b1, a2) ∈ L0) := by
    rcases hroot_memL L0 hL0A hL0 with h0 | h0 <;> rcases hroot_memL L1 hL1A hL1 with h1 | h1
    · exact absurd h1 (Finset.disjoint_left.mp hLdisj h0)
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩
    · exact absurd h1 (Finset.disjoint_left.mp hLdisj h0)
  have hA_branch : ∃ Bm0 Bm1 : Finset (V × V), Disjoint Bm0 Bm1 ∧
      (∀ p ∈ Bm0, p.1 ∈ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ Bm1, p.1 ∈ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2) ∧
      (∀ a ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ Bm0) a a1) ∧
      (∀ a ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ Bm1) a a2) := by
    have extractL : ∀ (S0 S1 : Finset (V × V)), S0 ⊆ BA_arcs → S1 ⊆ BA_arcs → Disjoint S0 S1 →
        IsOutBranching M b1 (insert b1 A) S0 → IsOutBranching M b1 (insert b1 A) S1 →
        (b1, a1) ∈ S0 → (b1, a2) ∈ S1 →
        ∃ Bm0 Bm1 : Finset (V × V), Disjoint Bm0 Bm1 ∧
          (∀ p ∈ Bm0, p.1 ∈ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2) ∧
          (∀ p ∈ Bm1, p.1 ∈ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2) ∧
          (∀ a ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ Bm0) a a1) ∧
          (∀ a ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ Bm1) a a2) := by
      intro S0 S1 h0A h1A hds hS0 hS1 h01 h12
      let Bm0 := (S0.erase (b1, a1)).image Prod.swap
      let Bm1 := (S1.erase (b1, a2)).image Prod.swap
      have h0not2 : (b1, a2) ∉ S0 := fun h => Finset.disjoint_left.mp hds h h12
      have h1not1 : (b1, a1) ∉ S1 := fun h => Finset.disjoint_left.mp hds h01 h
      have hBm0_ok : ∀ p ∈ Bm0, p.1 ∈ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2 := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        rcases Finset.mem_erase.mp hq with ⟨hne, hqS⟩
        rcases Finset.mem_insert.mp (h0A hqS) with rfl | hq'
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp hq' with rfl | hq''
          · exact absurd hqS h0not2
          · rcases mem_cutArcs.mp hq'' with ⟨h1, h2, hadj⟩; exact ⟨h2, h1, hadj⟩
      have hBm1_ok : ∀ p ∈ Bm1, p.1 ∈ A ∧ p.2 ∈ A ∧ G.Adj p.1 p.2 := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        rcases Finset.mem_erase.mp hq with ⟨hne, hqS⟩
        rcases Finset.mem_insert.mp (h1A hqS) with rfl | hq'
        · exact absurd hqS h1not1
        · rcases Finset.mem_insert.mp hq' with rfl | hq''
          · exact absurd rfl hne
          · rcases mem_cutArcs.mp hq'' with ⟨h1, h2, hadj⟩; exact ⟨h2, h1, hadj⟩
      have hreachL : ∀ (S : Finset (V × V)) (a0 : V),
          (∀ q ∈ S.erase (b1, a0), q.1 ∈ A) → IsOutBranching M b1 (insert b1 A) S →
          ∀ a ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ (S.erase (b1, a0)).image Prod.swap) a a0 := by
        intro S a0 hSok hS' a haA
        rcases branching_reach_without_one hS' (b1, a0) (Finset.mem_insert_of_mem haA) with h | h
        · exfalso
          have hab : a ≠ b1 := fun heq => hb1nA (heq ▸ haA)
          suffices ∀ w, Relation.ReflTransGen (BranchAdj M (S.erase (b1, a0))) b1 w → w = b1 from
            hab (this a h)
          intro w hw
          induction hw with
          | refl => rfl
          | tail _ hstep ih =>
            rcases hstep with ⟨e, he, hsu, _⟩
            exact absurd (ih ▸ hsu ▸ hSok e he) hb1nA
        · refine rtg_mono (reflTransGen_rev h) fun u v hstep => by
            rcases hstep with ⟨e, he, hs, ht⟩
            have heq : e = (v, u) := Prod.ext hs ht
            exact Finset.mem_image.mpr ⟨(v, u), heq ▸ he, rfl⟩
      refine ⟨Bm0, Bm1, ?_, hBm0_ok, hBm1_ok,
        hreachL S0 a1 (fun q hq => (hBm0_ok q.swap (Finset.mem_image.mpr ⟨q, hq, rfl⟩)).2.1) hS0,
        hreachL S1 a2 (fun q hq => (hBm1_ok q.swap (Finset.mem_image.mpr ⟨q, hq, rfl⟩)).2.1) hS1⟩
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      rcases Finset.mem_image.mp hp0 with ⟨q0, hq0, rfl⟩
      rcases Finset.mem_image.mp hp1 with ⟨q1, hq1, hsw⟩
      have : q0 = q1 := Prod.swap_injective hsw.symm
      subst this
      exact Finset.disjoint_left.mp hds (Finset.mem_of_mem_erase hq0) (Finset.mem_of_mem_erase hq1)
    rcases hL_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact extractL L0 L1 hL0A hL1A hLdisj hL0 hL1 h1 h2
    · exact extractL L1 L0 hL1A hL0A hLdisj.symm hL1 hL0 h1 h2
  obtain ⟨Bp0, Bp1, hBp_disj, hBp0_ok, hBp1_ok, hBp0_reach, hBp1_reach⟩ := hB_branch
  obtain ⟨Bm0, Bm1, hBm_disj, hBm0_ok, hBm1_ok, hBm0_reach, hBm1_reach⟩ := hA_branch
  -- Pick `a3 ∈ A \ {a1, a2}` and `b3 ∈ B \ {b1, b2}`
  obtain ⟨a3, ha3⟩ := Finset.card_pos.mp (by
    have : ((A.erase a1).erase a2).card = A.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, ha2A⟩),
        Finset.card_erase_of_mem ha1A]; omega
    omega : 0 < ((A.erase a1).erase a2).card)
  rcases Finset.mem_erase.mp ha3 with ⟨ha32, ha3'⟩
  rcases Finset.mem_erase.mp ha3' with ⟨ha31, ha3A⟩
  obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (by
    have : ((B.erase b1).erase b2).card = B.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb12.symm, hb2B⟩),
        Finset.card_erase_of_mem hb1B]; omega
    omega : 0 < ((B.erase b1).erase b2).card)
  rcases Finset.mem_erase.mp hb3 with ⟨hb32, hb3'⟩
  rcases Finset.mem_erase.mp hb3' with ⟨hb31, hb3B⟩
  obtain ⟨M0, M1, hM0_ok, hM1_ok, hM_disj, hM_out, hM_in⟩ :=
    bipartite_split_avoid2 B A b1 b2 b3 a1 a2 a3 hb1B hb2B hb3B hb12 hb31.symm hb32.symm
      ha1A ha2A ha3A ha12 ha31.symm ha32.symm
  have hBA_adj : ∀ b ∈ B, ∀ a ∈ A, ¬ (b = b1 ∧ a = a1) → ¬ (b = b2 ∧ a = a2) → G.Adj b a := by
    intro b hb a ha hn1 hn2
    have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisjAB ha (h ▸ hb)
    refine (tour_adj_or hT hne).resolve_left fun hadj => ?_
    have hm : (a, b) ∈ cutArcs G A B := mem_cutArcs.mpr ⟨ha, hb, hadj⟩
    rw [hcut_eq] at hm
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact hn1 ⟨(Prod.mk.inj hm).2, (Prod.mk.inj hm).1⟩
    · have hm' := Finset.mem_singleton.mp hm
      exact hn2 ⟨(Prod.mk.inj hm').2, (Prod.mk.inj hm').1⟩
  let P0 : V → V → Prop := fun u v => (u, v) ∈ Bm0 ∨ (u = a1 ∧ v = b1) ∨ (u, v) ∈ Bp0 ∨ M0 u v
  let P1 : V → V → Prop := fun u v => (u, v) ∈ Bm1 ∨ (u = a2 ∧ v = b2) ∨ (u, v) ∈ Bp1 ∨ M1 u v
  refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
  · rintro u v (h | ⟨hu, hv⟩ | h | h)
    · exact (hBm0_ok _ h).2.2
    · rw [hu, hv]; exact hadj1
    · exact (hBp0_ok _ h).2.2
    · rcases hM0_ok u v h with ⟨hu, hv, hn1, hn2⟩; exact hBA_adj u hu v hv hn1 hn2
  · rintro u v (h | ⟨hu, hv⟩ | h | h)
    · exact (hBm1_ok _ h).2.2
    · rw [hu, hv]; exact hadj2
    · exact (hBp1_ok _ h).2.2
    · rcases hM1_ok u v h with ⟨hu, hv, hn1, hn2⟩; exact hBA_adj u hu v hv hn1 hn2
  · intro u v ⟨h0, h1⟩
    rcases h0 with h0 | ⟨rfl, rfl⟩ | h0 | h0 <;> rcases h1 with h1 | ⟨rfl, rfl⟩ | h1 | h1
    · exact Finset.disjoint_left.mp hBm_disj h0 h1
    · exact Finset.disjoint_left.mp hdisjAB (hBm0_ok _ h0).2.1 hb2B
    · exact Finset.disjoint_left.mp hdisjAB (hBm0_ok _ h0).1 (hBp1_ok _ h1).1
    · exact Finset.disjoint_left.mp hdisjAB (hBm0_ok _ h0).1 (hM1_ok _ _ h1).1
    · exact Finset.disjoint_left.mp hdisjAB (hBm1_ok _ h1).2.1 hb1B
    · exact ha12 rfl
    · exact Finset.disjoint_left.mp hdisjAB ha1A (hBp1_ok _ h1).1
    · exact Finset.disjoint_left.mp hdisjAB ha1A (hM1_ok _ _ h1).1
    · exact Finset.disjoint_left.mp hdisjAB (hBm1_ok _ h1).1 (hBp0_ok _ h0).1
    · exact Finset.disjoint_left.mp hdisjAB ha2A (hBp0_ok _ h0).1
    · exact Finset.disjoint_left.mp hBp_disj h0 h1
    · exact Finset.disjoint_left.mp hdisjAB (hM1_ok _ _ h1).2.1 (hBp0_ok _ h0).2.1
    · exact Finset.disjoint_left.mp hdisjAB (hBm1_ok _ h1).1 (hM0_ok _ _ h0).1
    · exact Finset.disjoint_left.mp hdisjAB ha2A (hM0_ok _ _ h0).1
    · exact Finset.disjoint_left.mp hdisjAB (hM0_ok _ _ h0).2.1 (hBp1_ok _ h1).2.1
    · exact hM_disj u v ⟨h0, h1⟩
  · refine isStrong_of_hub a1 ?_ ?_
    · intro v
      rcases Finset.mem_union.mp (hAB ▸ Finset.mem_univ v) with hvA | hvB
      · obtain ⟨b, hbB, hMb⟩ := (hM_in v hvA).1
        have h1 : Relation.ReflTransGen P0 a1 b :=
          rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) (rtg_mono (hBp0_reach b hbB) fun _ _ h => Or.inr (Or.inr (Or.inl h)))
        exact h1.tail (Or.inr (Or.inr (Or.inr hMb)))
      · exact rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) (rtg_mono (hBp0_reach v hvB) fun _ _ h => Or.inr (Or.inr (Or.inl h)))
    · intro v
      rcases Finset.mem_union.mp (hAB ▸ Finset.mem_univ v) with hvA | hvB
      · exact rtg_mono (hBm0_reach v hvA) fun _ _ h => Or.inl h
      · obtain ⟨a, haA, hMa⟩ := (hM_out v hvB).1
        exact rtg_head (Or.inr (Or.inr (Or.inr hMa)))
          (rtg_mono (hBm0_reach a haA) fun _ _ h => Or.inl h)
  · refine isStrong_of_hub a2 ?_ ?_
    · intro v
      rcases Finset.mem_union.mp (hAB ▸ Finset.mem_univ v) with hvA | hvB
      · obtain ⟨b, hbB, hMb⟩ := (hM_in v hvA).2
        have h1 : Relation.ReflTransGen P1 a2 b :=
          rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) (rtg_mono (hBp1_reach b hbB) fun _ _ h => Or.inr (Or.inr (Or.inl h)))
        exact h1.tail (Or.inr (Or.inr (Or.inr hMb)))
      · exact rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) (rtg_mono (hBp1_reach v hvB) fun _ _ h => Or.inr (Or.inr (Or.inl h)))
    · intro v
      rcases Finset.mem_union.mp (hAB ▸ Finset.mem_univ v) with hvA | hvB
      · exact rtg_mono (hBm1_reach v hvA) fun _ _ h => Or.inl h
      · obtain ⟨a, haA, hMa⟩ := (hM_out v hvB).2
        exact rtg_head (Or.inr (Or.inr (Or.inr hMa)))
          (rtg_mono (hBm1_reach a haA) fun _ _ h => Or.inl h)

/-! ## Section 4: Step 5a (`|U| = 3` and `|U| ≤ 3`) -/

private lemma card_U_le_three_of_no_two_cut {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hcard : 6 ≤ Fintype.card V)
    (hno2 : ∀ A B : Finset V, Disjoint A B → A ∪ B = univ → 2 ≤ A.card → 2 ≤ B.card →
      3 ≤ (cutArcs G A B).card) :
    (univ.filter (fun v => (outNbrs G v).card = 2)).card ≤ 3 := by
  classical
  let U := univ.filter (fun v => (outNbrs G v).card = 2)
  by_contra hgt
  have h4 : 4 ≤ U.card := by change ¬ U.card ≤ 3 at hgt; omega
  obtain ⟨A, hAU, hA4⟩ := Finset.exists_subset_card_eq h4
  let B := univ \ A
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hB2 : 2 ≤ B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA4]; omega
  have hsum : ∑ u ∈ A, (outNbrs G u).card = 8 := by
    calc ∑ u ∈ A, (outNbrs G u).card
        = ∑ _u ∈ A, 2 := Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp (hAU hu)).2
      _ = 8 := by simp [hA4]
  have hint := tournament_arcs_in_subset hT A
  rw [hA4] at hint
  have hadd := cutArcs_subset_add_internal (G := G) A
  have hge3 := hno2 A B hdisj hunion (by omega) hB2
  dsimp only [B] at hge3; omega

/-- Shared Edmonds `k = 2` helper for `|U| = 3`: three (possibly parallel) root-arcs
`inl 0 : r → b1`, `inl 1 : r → b2`, `inl 2 : r → b3` plus internal arcs of `B`. -/
private lemma edmonds_k2_three_root {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hS : IsKArcStrong G 2)
    (U B : Finset V) (u1 b1 b2 b3 : V)
    (hdisjUB : Disjoint U B) (hUB : U ∪ B = univ)
    (hu1U : u1 ∈ U) (hb1B : b1 ∈ B) (hb2B : b2 ∈ B) (hb3B : b3 ∈ B)
    (hcut_eq : ∀ S : Finset V, S ⊆ B → S.Nonempty →
      (cutArcs G U S).card ≤
        (if b1 ∈ S then 1 else 0) + (if b2 ∈ S then 1 else 0) + (if b3 ∈ S then 1 else 0)) :
    let M : MultiDigraph V (Fin 3 ⊕ (V × V)) :=
      ⟨fun e => Sum.elim (fun _ => u1) Prod.fst e,
       fun e => Sum.elim (fun i => if i = 0 then b1 else if i = 1 then b2 else b3) Prod.snd e⟩
    let A : Finset (Fin 3 ⊕ (V × V)) :=
      insert (Sum.inl 0) (insert (Sum.inl 1) (insert (Sum.inl 2) ((cutArcs G B B).image Sum.inr)))
    ∃ T0 T1 : Finset (Fin 3 ⊕ (V × V)), T0 ⊆ A ∧ T1 ⊆ A ∧ Disjoint T0 T1 ∧
      IsOutBranching M u1 (insert u1 B) T0 ∧ IsOutBranching M u1 (insert u1 B) T1 := by
  classical
  intro M A
  have hu1nB : u1 ∉ B := fun h => Finset.disjoint_left.mp hdisjUB hu1U h
  have hA : ∀ e ∈ A, M.src e ∈ insert u1 B ∧ M.tgt e ∈ insert u1 B := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he1
    · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb1B⟩
    · rcases Finset.mem_insert.mp he1 with rfl | he2
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb2B⟩
      · rcases Finset.mem_insert.mp he2 with rfl | he3
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb3B⟩
        · rcases Finset.mem_image.mp he3 with ⟨p, hp, rfl⟩
          rcases mem_cutArcs.mp hp with ⟨h1, h2, _⟩
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
  have hM : ∀ S : Finset V, S ⊆ insert u1 B → S.Nonempty → u1 ∉ S → 2 ≤ (inCut M A S).card := by
    intro S hSW hSne hu1S
    have hSB : S ⊆ B := fun v hv => (Finset.mem_insert.mp (hSW hv)).resolve_left (fun h => hu1S (h ▸ hv))
    have hCne : (univ \ S).Nonempty := ⟨u1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu1S⟩⟩
    have hge := isKArcStrong_iff_cut.mp hS (univ \ S) hCne (by
      obtain ⟨s, hs⟩ := hSne
      exact ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hs⟩⟩)
    -- Split `cutArcs G (univ \ S) S` into `cutArcs G U S` and `cutArcs G (B \ S) S`
    have hUS_disj : Disjoint (cutArcs G U S) (cutArcs G (B \ S) S) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact Finset.disjoint_left.mp hdisjUB (mem_cutArcs.mp h1).1 (Finset.mem_sdiff.mp (mem_cutArcs.mp h2).1).1
    have hsplit : cutArcs G (univ \ S) (univ \ (univ \ S)) = cutArcs G U S ∪ cutArcs G (B \ S) S := by
      ext p
      simp only [Finset.mem_union, mem_cutArcs, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      constructor
      · rintro ⟨h1nS, h2S, hadj⟩
        rcases Finset.mem_union.mp (hUB ▸ Finset.mem_univ p.1) with h1U | h1B
        · exact Or.inl ⟨h1U, h2S, hadj⟩
        · exact Or.inr ⟨⟨h1B, h1nS⟩, h2S, hadj⟩
      · rintro (⟨h1U, h2S, hadj⟩ | ⟨⟨_, h1nS⟩, h2S, hadj⟩)
        · exact ⟨fun h1S => Finset.disjoint_left.mp hdisjUB h1U (hSB h1S), h2S, hadj⟩
        · exact ⟨h1nS, h2S, hadj⟩
    rw [hsplit, Finset.card_union_of_disjoint hUS_disj] at hge
    -- Split `inCut M A S` into root-arcs (`inl`) and internal `B`-arcs (`inr`)
    let L_in := ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ (V × V))).filter
      (fun e => M.src e ∉ S ∧ M.tgt e ∈ S)
    let R_in := ((cutArcs G B B).image Sum.inr).filter (fun e => M.src e ∉ S ∧ M.tgt e ∈ S)
    have hLR_disj : Disjoint L_in R_in := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := (Finset.mem_filter.mp he1).1
      rcases Finset.mem_image.mp (Finset.mem_filter.mp he2).1 with ⟨p, _, rfl⟩
      simp at h1
    have hA_eq : inCut M A S = L_in ∪ R_in := by
      ext e
      simp only [mem_inCut, Finset.mem_union, Finset.mem_filter, A, L_in, R_in,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hR_card : (cutArcs G (B \ S) S).card = R_in.card := by
      refine Finset.card_bij (fun p _ => Sum.inr p) ?_ ?_ ?_
      · intro p hp
        rcases mem_cutArcs.mp hp with ⟨h1, h2S, hadj⟩
        rcases Finset.mem_sdiff.mp h1 with ⟨h1B, h1nS⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨p, mem_cutArcs.mpr ⟨h1B, hSB h2S, hadj⟩, rfl⟩, h1nS, h2S⟩
      · intro p1 _ p2 _ heq; exact Sum.inr.inj heq
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heimg, h1nS, h2S⟩
        rcases Finset.mem_image.mp heimg with ⟨p, hp, rfl⟩
        rcases mem_cutArcs.mp hp with ⟨h1B, _, hadj⟩
        exact ⟨p, mem_cutArcs.mpr ⟨Finset.mem_sdiff.mpr ⟨h1B, h1nS⟩, h2S, hadj⟩, rfl⟩
    have hL_card : L_in.card =
        (if b1 ∈ S then 1 else 0) + (if b2 ∈ S then 1 else 0) + (if b3 ∈ S then 1 else 0) := by
      have h01 : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ (V × V)) ≠ Sum.inl 1 := by simp
      have h02 : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ (V × V)) ≠ Sum.inl 2 := by simp
      have h12 : (Sum.inl (1 : Fin 3) : Fin 3 ⊕ (V × V)) ≠ Sum.inl 2 := by simp
      simp only [L_in, Finset.filter_insert, Finset.filter_singleton, M, Sum.elim_inl, hu1S,
        not_false_eq_true, true_and]
      have h0_not : ∀ (T : Finset (Fin 3 ⊕ (V × V))),
          (∀ e ∈ T, e = Sum.inl 1 ∨ e = Sum.inl 2) → Sum.inl 0 ∉ T := by
        intro T hT hm; rcases hT _ hm with h | h; exact h01 h; exact h02 h
      have h1_not : ∀ (T : Finset (Fin 3 ⊕ (V × V))),
          (∀ e ∈ T, e = Sum.inl 2) → Sum.inl 1 ∉ T := by
        intro T hT hm; exact h12 (hT _ hm)
      by_cases hb1 : b1 ∈ S <;> by_cases hb2 : b2 ∈ S <;> by_cases hb3 : b3 ∈ S <;>
        simp [hb1, hb2, hb3, h01, h02, h12]
    have hU_le := hcut_eq S hSB hSne
    rw [hA_eq, Finset.card_union_of_disjoint hLR_disj, hL_card, ← hR_card]
    omega
  exact edmonds_k2 M u1 (insert u1 B) A (Finset.mem_insert_self _ _) hA hM

/-- Helper for `|U| = 3` (3-cycle ordered so `T0` uses only `e1 = (u1, b1)`). -/
private lemma decomp_U3_cycle_ordered {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (_hT : IsTournament G)
    (U B : Finset V) (u1 u2 u3 b1 b2 b3 : V)
    (hdisjUB : Disjoint U B) (hUB : U ∪ B = univ)
    (hUeq : U = {u1, u2, u3}) (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu23 : u2 ≠ u3)
    (h12 : G.Adj u1 u2) (h23 : G.Adj u2 u3) (h31 : G.Adj u3 u1)
    (hb1B : b1 ∈ B) (hb2B : b2 ∈ B) (hb3B : b3 ∈ B)
    (hu1b1 : G.Adj u1 b1) (hu2b2 : G.Adj u2 b2) (hu3b3 : G.Adj u3 b3)
    (hB_u1 : ∀ b ∈ B, b ≠ b1 → G.Adj b u1)
    (hB_u2 : ∀ b ∈ B, b ≠ b2 → G.Adj b u2)
    (hB_u3 : ∀ b ∈ B, b ≠ b3 → G.Adj b u3)
    (hB3 : 3 ≤ B.card) (hnot_all_eq : ¬ (b1 = b2 ∧ b2 = b3))
    (Bp0 Bp1 : Finset (V × V)) (hBp_disj : Disjoint Bp0 Bp1)
    (hBp0_ok : ∀ p ∈ Bp0, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2)
    (hBp1_ok : ∀ p ∈ Bp1, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2)
    (hBp0_reach : ∀ b ∈ B, Relation.ReflTransGen (fun x y => (x, y) ∈ Bp0) b1 b)
    (hBp0_out : ∃ z0 ∈ B, z0 ≠ b1 ∧ (b1, z0) ∈ Bp0)
    (hBp1_reach : ∀ b ∈ B, Relation.ReflTransGen (fun x y => (x, y) ∈ Bp1) b2 b ∨
      Relation.ReflTransGen (fun x y => (x, y) ∈ Bp1) b3 b) :
    HasStrongDecomp G := by
  classical
  have hu1U : u1 ∈ U := hUeq ▸ Finset.mem_insert_self _ _
  have hu2U : u2 ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hu3U : u3 ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- Define `M0, M1 : V → V → Prop` for `B → U` arcs according to the 4 equality cases on `b1, b2, b3`
  have hBU : ∃ M0 M1 : V → V → Prop,
      (∀ b u, M0 b u → b ∈ B ∧ u ∈ U ∧ G.Adj b u) ∧
      (∀ b u, M1 b u → b ∈ B ∧ u ∈ U ∧ G.Adj b u) ∧
      (∀ b u, ¬ (M0 b u ∧ M1 b u)) ∧
      -- D0 requirements: some `b ∈ B` reaches `u2`, and every `b ∈ B` either has an arc in `M0` or `b = b1` with `z0` having an arc in `M0`
      (∃ b ∈ B, M0 b u2) ∧
      (∀ b ∈ B, (∃ u ∈ U, M0 b u) ∨ (b = b1 ∧ ∀ z ∈ B, z ≠ b1 → ∃ u ∈ U, M0 z u)) ∧
      -- D1 requirements: `b2` reaches `u3` (if `b2 ≠ b3`), `b3` reaches `{u1, u2}` (if `b2 ≠ b3`),
      -- some `b ∈ B` reaches `u1`, and every `b ∈ B` either has an arc in `M1` or (`b2 = b3` and `b = b2` with `z1` having an arc in `M1`)
      (∃ b ∈ B, M1 b u1) ∧
      (∃ b ∈ B, M1 b u3) ∧
      (b2 ≠ b3 → M1 b2 u3 ∧ (M1 b3 u1 ∨ M1 b3 u2)) ∧
      (∀ b ∈ B, (∃ u ∈ U, M1 b u) ∨ (b2 = b3 ∧ b = b2)) := by
    by_cases h23eq : b2 = b3
    · have h12ne : b1 ≠ b2 := fun h => hnot_all_eq ⟨h, h23eq⟩
      let M0 : V → V → Prop := fun b u =>
        (b = b2 ∧ u = u1) ∨ (b = b1 ∧ u = u2) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ b2 ∧ u = u2)
      let M1 : V → V → Prop := fun b u =>
        (b = b1 ∧ u = u3) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ b2 ∧ u = u1)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
        have : ((B.erase b1).erase b2).card = B.card - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12ne.symm, hb2B⟩),
            Finset.card_erase_of_mem hb1B]; omega
        omega : 0 < ((B.erase b1).erase b2).card)
      rcases Finset.mem_erase.mp hy with ⟨hy2, hy'⟩
      rcases Finset.mem_erase.mp hy' with ⟨hy1, hyB⟩
      refine ⟨M0, M1, ?_, ?_, ?_, ⟨b1, hb1B, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ?_,
        ⟨y, hyB, Or.inr ⟨hyB, hy1, hy2, rfl⟩⟩, ⟨b1, hb1B, Or.inl ⟨rfl, rfl⟩⟩,
        fun h => absurd h23eq h, ?_⟩
      · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hb, h1, h2, hv_eq⟩)
        · rw [hu_eq, hv_eq]; exact ⟨hb2B, hu1U, hB_u1 b2 hb2B h12ne.symm⟩
        · rw [hu_eq, hv_eq]; exact ⟨hb1B, hu2U, hB_u2 b1 hb1B h12ne⟩
        · rw [hv_eq]; exact ⟨hb, hu2U, hB_u2 _ hb h2⟩
      · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hb, h1, _, hv_eq⟩)
        · rw [hu_eq, hv_eq]; exact ⟨hb1B, hu3U, hB_u3 b1 hb1B (h23eq ▸ h12ne)⟩
        · rw [hv_eq]; exact ⟨hb, hu1U, hB_u1 _ hb h1⟩
      · rintro _ _ ⟨h0, h1⟩
        rcases h0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨_, hn1, hn2, h0b⟩ <;>
          rcases h1 with ⟨p_eq, q_eq⟩ | ⟨_, p1, p2, q_eq⟩ <;>
          simp_all
      · intro b hb
        by_cases h1 : b = b1
        · subst h1; exact Or.inl ⟨u2, hu2U, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · by_cases h2 : b = b2
          · subst h2; exact Or.inl ⟨u1, hu1U, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨u2, hu2U, Or.inr (Or.inr ⟨hb, h1, h2, rfl⟩)⟩
      · intro b hb
        by_cases h2 : b = b2
        · exact Or.inr ⟨h23eq, h2⟩
        · by_cases h1 : b = b1
          · subst h1; exact Or.inl ⟨u3, hu3U, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨u1, hu1U, Or.inr ⟨hb, h1, h2, rfl⟩⟩
    · by_cases h12eq : b1 = b2
      · have h13ne : b1 ≠ b3 := h12eq ▸ h23eq
        let M0 : V → V → Prop := fun b u =>
          (b = b3 ∧ u = u2) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ b3 ∧ u = u1)
        let M1 : V → V → Prop := fun b u =>
          (b = b1 ∧ u = u3) ∨ (b = b3 ∧ u = u1) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ b3 ∧ u = u2)
        refine ⟨M0, M1, ?_, ?_, ?_, ⟨b3, hb3B, Or.inl ⟨rfl, rfl⟩⟩, ?_,
          ⟨b3, hb3B, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨b1, hb1B, Or.inl ⟨rfl, rfl⟩⟩,
          fun _ => ⟨h12eq ▸ Or.inl ⟨rfl, rfl⟩, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, ?_⟩
        · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hb, h1, _, hv_eq⟩)
          · rw [hu_eq, hv_eq]; exact ⟨hb3B, hu2U, hB_u2 b3 hb3B (Ne.symm h23eq)⟩
          · rw [hv_eq]; exact ⟨hb, hu1U, hB_u1 _ hb h1⟩
        · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hb, h1, _, hv_eq⟩)
          · rw [hu_eq, hv_eq]; exact ⟨hb1B, hu3U, hB_u3 b1 hb1B h13ne⟩
          · rw [hu_eq, hv_eq]; exact ⟨hb3B, hu1U, hB_u1 b3 hb3B h13ne.symm⟩
          · rw [hv_eq]; exact ⟨hb, hu2U, hB_u2 _ hb (h12eq ▸ h1)⟩
        · rintro _ _ ⟨h0, h1⟩
          rcases h0 with ⟨h0a, h0b⟩ | ⟨_, hn1, hn3, h0b⟩ <;>
            rcases h1 with ⟨p_eq, q_eq⟩ | ⟨p_eq, q_eq⟩ | ⟨_, p1, p3, q_eq⟩ <;>
            simp_all
        · intro b hb
          by_cases h1 : b = b1
          · refine Or.inr ⟨h1, fun z hz hzb1 => ?_⟩
            by_cases h3 : z = b3
            · subst h3; exact ⟨u2, hu2U, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨u1, hu1U, Or.inr ⟨hz, hzb1, h3, rfl⟩⟩
          · by_cases h3 : b = b3
            · subst h3; exact Or.inl ⟨u2, hu2U, Or.inl ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨u1, hu1U, Or.inr ⟨hb, h1, h3, rfl⟩⟩
        · intro b hb
          by_cases h1 : b = b1
          · subst h1; exact Or.inl ⟨u3, hu3U, Or.inl ⟨rfl, rfl⟩⟩
          · by_cases h3 : b = b3
            · subst h3; exact Or.inl ⟨u1, hu1U, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
            · exact Or.inl ⟨u2, hu2U, Or.inr (Or.inr ⟨hb, h1, h3, rfl⟩)⟩
      · by_cases h13eq : b1 = b3
        · let M0 : V → V → Prop := fun b u =>
            (b = b2 ∧ u = u1) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ b2 ∧ u = u2)
          let M1 : V → V → Prop := fun b u =>
            (b = b1 ∧ u = u2) ∨ (b = b2 ∧ u = u3) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ b2 ∧ u = u1)
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
            have : ((B.erase b1).erase b2).card = B.card - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h12eq, hb2B⟩),
                Finset.card_erase_of_mem hb1B]; omega
            omega : 0 < ((B.erase b1).erase b2).card)
          rcases Finset.mem_erase.mp hy with ⟨hy2, hy'⟩
          rcases Finset.mem_erase.mp hy' with ⟨hy1, hyB⟩
          refine ⟨M0, M1, ?_, ?_, ?_, ⟨y, hyB, Or.inr ⟨hyB, hy1, hy2, rfl⟩⟩, ?_,
            ⟨y, hyB, Or.inr (Or.inr ⟨hyB, hy1, hy2, rfl⟩)⟩, ⟨b2, hb2B, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
            fun _ => ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (h13eq ▸ Or.inl ⟨rfl, rfl⟩)⟩, ?_⟩
          · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hb, _, h2, hv_eq⟩)
            · rw [hu_eq, hv_eq]; exact ⟨hb2B, hu1U, hB_u1 b2 hb2B (Ne.symm h12eq)⟩
            · rw [hv_eq]; exact ⟨hb, hu2U, hB_u2 _ hb h2⟩
          · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hb, h1, _, hv_eq⟩)
            · rw [hu_eq, hv_eq]; exact ⟨hb1B, hu2U, hB_u2 b1 hb1B h12eq⟩
            · rw [hu_eq, hv_eq]; exact ⟨hb2B, hu3U, hB_u3 b2 hb2B h23eq⟩
            · rw [hv_eq]; exact ⟨hb, hu1U, hB_u1 _ hb h1⟩
          · rintro _ _ ⟨h0, h1⟩
            rcases h0 with ⟨h0a, h0b⟩ | ⟨_, hn1, hn2, h0b⟩ <;>
              rcases h1 with ⟨p_eq, q_eq⟩ | ⟨p_eq, q_eq⟩ | ⟨_, p1, p2, q_eq⟩ <;>
              simp_all
          · intro b hb
            by_cases h1 : b = b1
            · refine Or.inr ⟨h1, fun z hz hzb1 => ?_⟩
              by_cases h2 : z = b2
              · subst h2; exact ⟨u1, hu1U, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨u2, hu2U, Or.inr ⟨hz, hzb1, h2, rfl⟩⟩
            · by_cases h2 : b = b2
              · subst h2; exact Or.inl ⟨u1, hu1U, Or.inl ⟨rfl, rfl⟩⟩
              · exact Or.inl ⟨u2, hu2U, Or.inr ⟨hb, h1, h2, rfl⟩⟩
          · intro b hb
            by_cases h1 : b = b1
            · subst h1; exact Or.inl ⟨u2, hu2U, Or.inl ⟨rfl, rfl⟩⟩
            · by_cases h2 : b = b2
              · subst h2; exact Or.inl ⟨u3, hu3U, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              · exact Or.inl ⟨u1, hu1U, Or.inr (Or.inr ⟨hb, h1, h2, rfl⟩)⟩
        · let M0 : V → V → Prop := fun b u =>
            (b = b2 ∧ u = u1) ∨ (b = b3 ∧ u = u2) ∨ (b = b1 ∧ u = u3) ∨
            (b ∈ B ∧ b ≠ b1 ∧ b ≠ b2 ∧ b ≠ b3 ∧ u = u1)
          let M1 : V → V → Prop := fun b u =>
            (b = b2 ∧ u = u3) ∨ (b = b3 ∧ u = u1) ∨ (b = b1 ∧ u = u2) ∨
            (b ∈ B ∧ b ≠ b1 ∧ b ≠ b2 ∧ b ≠ b3 ∧ u = u2)
          refine ⟨M0, M1, ?_, ?_, ?_, ⟨b3, hb3B, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ?_,
            ⟨b3, hb3B, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨b2, hb2B, Or.inl ⟨rfl, rfl⟩⟩,
            fun _ => ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, ?_⟩
          · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hb, h1, _, _, hv_eq⟩)
            · rw [hu_eq, hv_eq]; exact ⟨hb2B, hu1U, hB_u1 b2 hb2B (Ne.symm h12eq)⟩
            · rw [hu_eq, hv_eq]; exact ⟨hb3B, hu2U, hB_u2 b3 hb3B (Ne.symm h23eq)⟩
            · rw [hu_eq, hv_eq]; exact ⟨hb1B, hu3U, hB_u3 b1 hb1B h13eq⟩
            · rw [hv_eq]; exact ⟨hb, hu1U, hB_u1 _ hb h1⟩
          · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hb, _, h2, _, hv_eq⟩)
            · rw [hu_eq, hv_eq]; exact ⟨hb2B, hu3U, hB_u3 b2 hb2B h23eq⟩
            · rw [hu_eq, hv_eq]; exact ⟨hb3B, hu1U, hB_u1 b3 hb3B (Ne.symm h13eq)⟩
            · rw [hu_eq, hv_eq]; exact ⟨hb1B, hu2U, hB_u2 b1 hb1B h12eq⟩
            · rw [hv_eq]; exact ⟨hb, hu2U, hB_u2 _ hb h2⟩
          · rintro _ _ ⟨h0, h1⟩
            rcases h0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨_, hn1, hn2, hn3, h0b⟩ <;>
              rcases h1 with ⟨p_eq, q_eq⟩ | ⟨p_eq, q_eq⟩ | ⟨p_eq, q_eq⟩ | ⟨_, p1, p2, p3, q_eq⟩ <;>
              simp_all
          · intro b hb
            by_cases h1 : b = b1
            · subst h1; exact Or.inl ⟨u3, hu3U, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
            · by_cases h2 : b = b2
              · subst h2; exact Or.inl ⟨u1, hu1U, Or.inl ⟨rfl, rfl⟩⟩
              · by_cases h3 : b = b3
                · subst h3; exact Or.inl ⟨u2, hu2U, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
                · exact Or.inl ⟨u1, hu1U, Or.inr (Or.inr (Or.inr ⟨hb, h1, h2, h3, rfl⟩))⟩
          · intro b hb
            by_cases h1 : b = b1
            · subst h1; exact Or.inl ⟨u2, hu2U, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
            · by_cases h2 : b = b2
              · subst h2; exact Or.inl ⟨u3, hu3U, Or.inl ⟨rfl, rfl⟩⟩
              · by_cases h3 : b = b3
                · subst h3; exact Or.inl ⟨u1, hu1U, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
                · exact Or.inl ⟨u2, hu2U, Or.inr (Or.inr (Or.inr ⟨hb, h1, h2, h3, rfl⟩))⟩
  obtain ⟨M0, M1, hM0_ok, hM1_ok, hM_disj, hM0_u2, hM0_cov, hM1_u1, hM1_u3, hM1_conn, hM1_cov⟩ := hBU
  let P0 : V → V → Prop := fun x y =>
    (x, y) ∈ Bp0 ∨ (x = u1 ∧ y = b1) ∨ (x = u2 ∧ y = u3) ∨ (x = u3 ∧ y = u1) ∨ M0 x y
  let P1 : V → V → Prop := fun x y =>
    (x, y) ∈ Bp1 ∨ (x = u2 ∧ y = b2) ∨ (x = u3 ∧ y = b3) ∨ (x = u1 ∧ y = u2) ∨ M1 x y
  refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
  · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | h)
    · exact (hBp0_ok _ h).2.2
    · rw [hu_eq, hv_eq]; exact hu1b1
    · rw [hu_eq, hv_eq]; exact h23
    · rw [hu_eq, hv_eq]; exact h31
    · exact (hM0_ok _ _ h).2.2
  · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | h)
    · exact (hBp1_ok _ h).2.2
    · rw [hu_eq, hv_eq]; exact hu2b2
    · rw [hu_eq, hv_eq]; exact hu3b3
    · rw [hu_eq, hv_eq]; exact h12
    · exact (hM1_ok _ _ h).2.2
  · rintro x y ⟨h0, h1⟩
    rcases h0 with h0 | ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ | h0 <;>
      rcases h1 with h1 | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | h1
    · exact Finset.disjoint_left.mp hBp_disj h0 h1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu2U) (hBp0_ok _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu3U) (hBp0_ok _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu1U) (hBp0_ok _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hM1_ok _ _ h1).2.1 (hBp0_ok _ h0).2.1
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu1U) (hBp1_ok _ h1).1
    · exact hu12 (hx0.symm.trans hx1)
    · exact hu13 (hx0.symm.trans hx1)
    · exact Finset.disjoint_left.mp hdisjUB ((hy0.symm.trans hy1) ▸ hu2U) hb1B
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu1U) (hM1_ok _ _ h1).1
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu2U) (hBp1_ok _ h1).1
    · exact Finset.disjoint_left.mp hdisjUB ((hy0.symm.trans hy1) ▸ hu3U) hb2B
    · exact hu23 (hx0.symm.trans hx1)
    · exact hu12 (hx1.symm.trans hx0)
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu2U) (hM1_ok _ _ h1).1
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu3U) (hBp1_ok _ h1).1
    · exact hu23 (hx1.symm.trans hx0)
    · exact Finset.disjoint_left.mp hdisjUB ((hy0.symm.trans hy1) ▸ hu1U) hb3B
    · exact hu13 (hx1.symm.trans hx0)
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu3U) (hM1_ok _ _ h1).1
    · exact Finset.disjoint_left.mp hdisjUB (hM0_ok _ _ h0).2.1 (hBp1_ok _ h1).2.1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu2U) (hM0_ok _ _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu3U) (hM0_ok _ _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu1U) (hM0_ok _ _ h0).1
    · exact hM_disj x y ⟨h0, h1⟩
  · -- `P0` strong with hub `u1`
    refine isStrong_of_hub u1 ?_ ?_
    · have hreachB : ∀ b ∈ B, Relation.ReflTransGen P0 u1 b := fun b hbB =>
        rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) (rtg_mono (hBp0_reach b hbB) fun _ _ h => Or.inl h)
      obtain ⟨b_u2, hb_u2B, hM_u2⟩ := hM0_u2
      have h_u1_u2 : Relation.ReflTransGen P0 u1 u2 :=
        (hreachB b_u2 hb_u2B).tail (Or.inr (Or.inr (Or.inr (Or.inr hM_u2))))
      intro v
      rcases Finset.mem_union.mp (hUB ▸ Finset.mem_univ v) with hvU | hvB
      · rw [hUeq] at hvU
        rcases Finset.mem_insert.mp hvU with rfl | hvU'
        · exact .refl
        · rcases Finset.mem_insert.mp hvU' with rfl | hvU''
          · exact h_u1_u2
          · rw [Finset.mem_singleton.mp hvU'']
            exact h_u1_u2.tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact hreachB v hvB
    · have hU_to_u1 : ∀ u ∈ U, Relation.ReflTransGen P0 u u1 := by
        intro u hu
        rw [hUeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact .refl
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · exact rtg_head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (rtg1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
          · rw [Finset.mem_singleton.mp hu'']
            exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      intro v
      rcases Finset.mem_union.mp (hUB ▸ Finset.mem_univ v) with hvU | hvB
      · exact hU_to_u1 v hvU
      · rcases hM0_cov v hvB with ⟨u, huU, hM⟩ | ⟨rfl, hallz⟩
        · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr hM)))) (hU_to_u1 u huU)
        · obtain ⟨z0, hz0B, hz0ne, hz0arc⟩ := hBp0_out
          obtain ⟨u, huU, hMz⟩ := hallz z0 hz0B hz0ne
          exact rtg_head (Or.inl hz0arc) (rtg_head (Or.inr (Or.inr (Or.inr (Or.inr hMz)))) (hU_to_u1 u huU))
  · -- `P1` strong with hub `u2`
    have hu2_b2 : Relation.ReflTransGen P1 u2 b2 :=
      Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hu3_b3 : Relation.ReflTransGen P1 u3 b3 :=
      Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hu1_u2 : Relation.ReflTransGen P1 u1 u2 :=
      Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hu2_to_b3 : Relation.ReflTransGen P1 u2 b3 := by
      by_cases h23e : b2 = b3
      · exact h23e ▸ hu2_b2
      · exact (hu2_b2.tail (Or.inr (Or.inr (Or.inr (Or.inr (hM1_conn h23e).1))))).trans hu3_b3
    have hreachB1 : ∀ b ∈ B, Relation.ReflTransGen P1 u2 b := by
      intro b hbB
      rcases hBp1_reach b hbB with h | h
      · exact hu2_b2.trans (rtg_mono h fun _ _ hp => Or.inl hp)
      · exact hu2_to_b3.trans (rtg_mono h fun _ _ hp => Or.inl hp)
    have hu3_to_u2 : Relation.ReflTransGen P1 u3 u2 := by
      by_cases h23e : b2 = b3
      · obtain ⟨b_u1, hb_u1B, hM_u1⟩ := hM1_u1
        have hb2_reach : Relation.ReflTransGen P1 b2 b_u1 := by
          rcases hBp1_reach b_u1 hb_u1B with h | h
          · exact rtg_mono h fun _ _ hp => Or.inl hp
          · exact rtg_mono (h23e ▸ h) fun _ _ hp => Or.inl hp
        exact ((hu3_b3.trans (h23e ▸ hb2_reach)).tail
          (Or.inr (Or.inr (Or.inr (Or.inr hM_u1))))).trans hu1_u2
      · rcases (hM1_conn h23e).2 with h | h
        · exact (hu3_b3.tail (Or.inr (Or.inr (Or.inr (Or.inr h))))).trans hu1_u2
        · exact hu3_b3.tail (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hU_to_u2 : ∀ u ∈ U, Relation.ReflTransGen P1 u u2 := by
      intro u hu
      rw [hUeq] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hu1_u2
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact .refl
        · rw [Finset.mem_singleton.mp hu'']; exact hu3_to_u2
    refine isStrong_of_hub u2 ?_ ?_
    · intro v
      obtain ⟨b_u1, hb_u1B, hM_u1⟩ := hM1_u1
      obtain ⟨b_u3, hb_u3B, hM_u3⟩ := hM1_u3
      rcases Finset.mem_union.mp (hUB ▸ Finset.mem_univ v) with hvU | hvB
      · rw [hUeq] at hvU
        rcases Finset.mem_insert.mp hvU with rfl | hvU'
        · exact (hreachB1 b_u1 hb_u1B).tail (Or.inr (Or.inr (Or.inr (Or.inr hM_u1))))
        · rcases Finset.mem_insert.mp hvU' with rfl | hvU''
          · exact .refl
          · rw [Finset.mem_singleton.mp hvU'']
            exact (hreachB1 b_u3 hb_u3B).tail (Or.inr (Or.inr (Or.inr (Or.inr hM_u3))))
      · exact hreachB1 v hvB
    · intro v
      rcases Finset.mem_union.mp (hUB ▸ Finset.mem_univ v) with hvU | hvB
      · exact hU_to_u2 v hvU
      · rcases hM1_cov v hvB with ⟨u, huU, hM⟩ | ⟨h23e, hv_eq⟩
        · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr hM)))) (hU_to_u2 u huU)
        · subst v
          obtain ⟨b_u1, hb_u1B, hM_u1⟩ := hM1_u1
          have hb2_reach : Relation.ReflTransGen P1 b2 b_u1 := by
            rcases hBp1_reach b_u1 hb_u1B with h | h
            · exact rtg_mono h fun _ _ hp => Or.inl hp
            · exact rtg_mono (h23e ▸ h) fun _ _ hp => Or.inl hp
          exact (hb2_reach.tail (Or.inr (Or.inr (Or.inr (Or.inr hM_u1))))).trans hu1_u2

/-- Helper for `|U| = 3` (transitive `u1 → u2 → u3, u1 → u3`, ordered so `T0` uses only `e2 = (u3, b2)`). -/
private lemma decomp_U3_trans_ordered {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V}
    (U B : Finset V) (u1 u2 u3 b1 b2 b3 : V)
    (hdisjUB : Disjoint U B) (hUB : U ∪ B = univ)
    (hUeq : U = {u1, u2, u3}) (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu23 : u2 ≠ u3)
    (h12 : G.Adj u1 u2) (h13 : G.Adj u1 u3) (h23 : G.Adj u2 u3)
    (hb1B : b1 ∈ B) (hb2B : b2 ∈ B) (hb3B : b3 ∈ B) (hb23 : b2 ≠ b3)
    (hu2b1 : G.Adj u2 b1) (hu3b2 : G.Adj u3 b2) (hu3b3 : G.Adj u3 b3)
    (hB_u1 : ∀ b ∈ B, G.Adj b u1)
    (hB_u2 : ∀ b ∈ B, b ≠ b1 → G.Adj b u2)
    (hB_u3 : ∀ b ∈ B, b ≠ b2 → b ≠ b3 → G.Adj b u3)
    (hB3 : 3 ≤ B.card)
    (Bp0 Bp1 : Finset (V × V)) (hBp_disj : Disjoint Bp0 Bp1)
    (hBp0_ok : ∀ p ∈ Bp0, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2)
    (hBp1_ok : ∀ p ∈ Bp1, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2)
    (hBp0_reach : ∀ b ∈ B, Relation.ReflTransGen (fun x y => (x, y) ∈ Bp0) b2 b)
    (hBp0_out : ∃ z0 ∈ B, z0 ≠ b2 ∧ (b2, z0) ∈ Bp0)
    (hBp1_reach : ∀ b ∈ B, Relation.ReflTransGen (fun x y => (x, y) ∈ Bp1) b1 b ∨
      Relation.ReflTransGen (fun x y => (x, y) ∈ Bp1) b3 b) :
    HasStrongDecomp G := by
  classical
  have hu1U : u1 ∈ U := hUeq ▸ Finset.mem_insert_self _ _
  have hu2U : u2 ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hu3U : u3 ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hBU : ∃ M0 M1 : V → V → Prop,
      (∀ b u, M0 b u → b ∈ B ∧ u ∈ U ∧ G.Adj b u) ∧
      (∀ b u, M1 b u → b ∈ B ∧ u ∈ U ∧ G.Adj b u) ∧
      (∀ b u, ¬ (M0 b u ∧ M1 b u)) ∧
      (∃ b ∈ B, M0 b u1) ∧
      (∀ b ∈ B, (∃ u ∈ U, M0 b u) ∨ (b = b2 ∧ ∀ z ∈ B, z ≠ b2 → ∃ u ∈ U, M0 z u)) ∧
      (∃ b ∈ B, M1 b u1) ∧ (∃ b ∈ B, M1 b u2) ∧
      (b1 ≠ b3 → M1 b1 u1 ∧ M1 b3 u2) ∧
      (∀ b ∈ B, (∃ u ∈ U, M1 b u) ∨ (b1 = b3 ∧ b = b1)) := by
    by_cases h13eq : b1 = b3
    · have h2e : 2 ≤ (B.erase b1).card := by rw [Finset.card_erase_of_mem hb1B]; omega
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := exists_distinct_two h2e
      rcases Finset.mem_erase.mp hy1 with ⟨hy1ne, hy1B⟩
      rcases Finset.mem_erase.mp hy2 with ⟨hy2ne, hy2B⟩
      let M0 : V → V → Prop := fun b u =>
        (b = b1 ∧ u = u1) ∨ (b = y1 ∧ u = u1) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ y1 ∧ u = u2)
      let M1 : V → V → Prop := fun b u =>
        (b = y1 ∧ u = u2) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ y1 ∧ u = u1)
      refine ⟨M0, M1, ?_, ?_, ?_, ⟨b1, hb1B, Or.inl ⟨rfl, rfl⟩⟩, ?_,
        ⟨y2, hy2B, Or.inr ⟨hy2B, hy2ne, hy12.symm, rfl⟩⟩, ⟨y1, hy1B, Or.inl ⟨rfl, rfl⟩⟩,
        fun h => absurd h13eq h, ?_⟩
      · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hb, h1, _, hv_eq⟩)
        · rw [hu_eq, hv_eq]; exact ⟨hb1B, hu1U, hB_u1 b1 hb1B⟩
        · rw [hu_eq, hv_eq]; exact ⟨hy1B, hu1U, hB_u1 y1 hy1B⟩
        · rw [hv_eq]; exact ⟨hb, hu2U, hB_u2 _ hb h1⟩
      · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hb, _, _, hv_eq⟩)
        · rw [hu_eq, hv_eq]; exact ⟨hy1B, hu2U, hB_u2 y1 hy1B hy1ne⟩
        · rw [hv_eq]; exact ⟨hb, hu1U, hB_u1 _ hb⟩
      · rintro _ _ ⟨h0, h1⟩
        rcases h0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨_, hn1, hny, h0b⟩ <;>
          rcases h1 with ⟨p_eq, q_eq⟩ | ⟨_, p1, py, q_eq⟩ <;>
          simp_all
      · intro b hb
        by_cases h1 : b = b1
        · subst h1; exact Or.inl ⟨u1, hu1U, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hy : b = y1
          · subst hy; exact Or.inl ⟨u1, hu1U, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact Or.inl ⟨u2, hu2U, Or.inr (Or.inr ⟨hb, h1, hy, rfl⟩)⟩
      · intro b hb
        by_cases h1 : b = b1
        · exact Or.inr ⟨h13eq, h1⟩
        · by_cases hy : b = y1
          · subst hy; exact Or.inl ⟨u2, hu2U, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨u1, hu1U, Or.inr ⟨hb, h1, hy, rfl⟩⟩
    · -- `b1 ≠ b3`
      let M0 : V → V → Prop := fun b u =>
        (b = b3 ∧ u = u1) ∨ (b = b1 ∧ b1 ≠ b2 ∧ u = u3) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ b3 ∧ u = u2)
      let M1 : V → V → Prop := fun b u =>
        (b = b3 ∧ u = u2) ∨ (b = b1 ∧ u = u1) ∨ (b ∈ B ∧ b ≠ b1 ∧ b ≠ b3 ∧ u = u1)
      refine ⟨M0, M1, ?_, ?_, ?_, ⟨b3, hb3B, Or.inl ⟨rfl, rfl⟩⟩, ?_,
        ⟨b1, hb1B, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨b3, hb3B, Or.inl ⟨rfl, rfl⟩⟩,
        fun _ => ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, h12, hv_eq⟩ | ⟨hb, h1, _, hv_eq⟩)
        · rw [hu_eq, hv_eq]; exact ⟨hb3B, hu1U, hB_u1 b3 hb3B⟩
        · rw [hu_eq, hv_eq]; exact ⟨hb1B, hu3U, hB_u3 b1 hb1B h12 h13eq⟩
        · rw [hv_eq]; exact ⟨hb, hu2U, hB_u2 _ hb h1⟩
      · rintro u_v v_v (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hb, _, _, hv_eq⟩)
        · rw [hu_eq, hv_eq]; exact ⟨hb3B, hu2U, hB_u2 b3 hb3B (Ne.symm h13eq)⟩
        · rw [hu_eq, hv_eq]; exact ⟨hb1B, hu1U, hB_u1 b1 hb1B⟩
        · rw [hv_eq]; exact ⟨hb, hu1U, hB_u1 _ hb⟩
      · rintro _ _ ⟨h0, h1⟩
        rcases h0 with ⟨h0a, h0b⟩ | ⟨rfl, _, h0b⟩ | ⟨_, hn1, hn3, h0b⟩ <;>
          rcases h1 with ⟨p_eq, q_eq⟩ | ⟨p_eq, q_eq⟩ | ⟨_, p1, p3, q_eq⟩ <;>
          simp_all
      · intro b hb
        by_cases h3 : b = b3
        · subst h3; exact Or.inl ⟨u1, hu1U, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases h1 : b = b1
          · subst b
            by_cases h12 : b1 = b2
            · refine Or.inr ⟨h12, fun z hz hzb2 => ?_⟩
              by_cases hz3 : z = b3
              · subst hz3; exact ⟨u1, hu1U, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨u2, hu2U, Or.inr (Or.inr ⟨hz, h12 ▸ hzb2, hz3, rfl⟩)⟩
            · exact Or.inl ⟨u3, hu3U, Or.inr (Or.inl ⟨rfl, h12, rfl⟩)⟩
          · exact Or.inl ⟨u2, hu2U, Or.inr (Or.inr ⟨hb, h1, h3, rfl⟩)⟩
      · intro b hb
        by_cases h3 : b = b3
        · subst h3; exact Or.inl ⟨u2, hu2U, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases h1 : b = b1
          · subst h1; exact Or.inl ⟨u1, hu1U, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact Or.inl ⟨u1, hu1U, Or.inr (Or.inr ⟨hb, h1, h3, rfl⟩)⟩
  obtain ⟨M0, M1, hM0_ok, hM1_ok, hM_disj, hM0_u1, hM0_cov, hM1_u1, hM1_u2, hM1_conn, hM1_cov⟩ := hBU
  let P0 : V → V → Prop := fun x y =>
    (x, y) ∈ Bp0 ∨ (x = u3 ∧ y = b2) ∨ (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u3) ∨ M0 x y
  let P1 : V → V → Prop := fun x y =>
    (x, y) ∈ Bp1 ∨ (x = u2 ∧ y = b1) ∨ (x = u3 ∧ y = b3) ∨ (x = u1 ∧ y = u3) ∨ M1 x y
  refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
  · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | h)
    · exact (hBp0_ok _ h).2.2
    · rw [hu_eq, hv_eq]; exact hu3b2
    · rw [hu_eq, hv_eq]; exact h12
    · rw [hu_eq, hv_eq]; exact h23
    · exact (hM0_ok _ _ h).2.2
  · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | h)
    · exact (hBp1_ok _ h).2.2
    · rw [hu_eq, hv_eq]; exact hu2b1
    · rw [hu_eq, hv_eq]; exact hu3b3
    · rw [hu_eq, hv_eq]; exact h13
    · exact (hM1_ok _ _ h).2.2
  · rintro x y ⟨h0, h1⟩
    rcases h0 with h0 | ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ | h0 <;>
      rcases h1 with h1 | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | h1
    · exact Finset.disjoint_left.mp hBp_disj h0 h1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu2U) (hBp0_ok _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu3U) (hBp0_ok _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu1U) (hBp0_ok _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hM1_ok _ _ h1).2.1 (hBp0_ok _ h0).2.1
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu3U) (hBp1_ok _ h1).1
    · exact hu23.symm (hx0.symm.trans hx1)
    · exact hb23 (hy0.symm.trans hy1)
    · exact hu13.symm (hx0.symm.trans hx1)
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu3U) (hM1_ok _ _ h1).1
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu1U) (hBp1_ok _ h1).1
    · exact hu12 (hx0.symm.trans hx1)
    · exact hu13 (hx0.symm.trans hx1)
    · exact hu23 (hy0.symm.trans hy1)
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu1U) (hM1_ok _ _ h1).1
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu2U) (hBp1_ok _ h1).1
    · exact Finset.disjoint_left.mp hdisjUB ((hy0.symm.trans hy1) ▸ hu3U) hb1B
    · exact hu23 (hx0.symm.trans hx1)
    · exact hu12.symm (hx0.symm.trans hx1)
    · exact Finset.disjoint_left.mp hdisjUB (hx0 ▸ hu2U) (hM1_ok _ _ h1).1
    · exact Finset.disjoint_left.mp hdisjUB (hM0_ok _ _ h0).2.1 (hBp1_ok _ h1).2.1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu2U) (hM0_ok _ _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu3U) (hM0_ok _ _ h0).1
    · exact Finset.disjoint_left.mp hdisjUB (hx1 ▸ hu1U) (hM0_ok _ _ h0).1
    · exact hM_disj x y ⟨h0, h1⟩
  · -- `P0` strong with hub `u3`
    refine isStrong_of_hub u3 ?_ ?_
    · have hreachB : ∀ b ∈ B, Relation.ReflTransGen P0 u3 b := fun b hbB =>
        rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) (rtg_mono (hBp0_reach b hbB) fun _ _ h => Or.inl h)
      obtain ⟨b_u1, hb_u1B, hM_u1⟩ := hM0_u1
      have h_u3_u1 : Relation.ReflTransGen P0 u3 u1 :=
        (hreachB b_u1 hb_u1B).tail (Or.inr (Or.inr (Or.inr (Or.inr hM_u1))))
      intro v
      rcases Finset.mem_union.mp (hUB ▸ Finset.mem_univ v) with hvU | hvB
      · rw [hUeq] at hvU
        rcases Finset.mem_insert.mp hvU with rfl | hvU'
        · exact h_u3_u1
        · rcases Finset.mem_insert.mp hvU' with rfl | hvU''
          · exact h_u3_u1.tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · rw [Finset.mem_singleton.mp hvU'']
      · exact hreachB v hvB
    · have hU_to_u3 : ∀ u ∈ U, Relation.ReflTransGen P0 u u3 := by
        intro u hu
        rw [hUeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact rtg_head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (rtg1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          · rw [Finset.mem_singleton.mp hu'']
      intro v
      rcases Finset.mem_union.mp (hUB ▸ Finset.mem_univ v) with hvU | hvB
      · exact hU_to_u3 v hvU
      · rcases hM0_cov v hvB with ⟨u, huU, hM⟩ | ⟨rfl, hallz⟩
        · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr hM)))) (hU_to_u3 u huU)
        · obtain ⟨z0, hz0B, hz0ne, hz0arc⟩ := hBp0_out
          obtain ⟨u, huU, hMz⟩ := hallz z0 hz0B hz0ne
          exact rtg_head (Or.inl hz0arc) (rtg_head (Or.inr (Or.inr (Or.inr (Or.inr hMz)))) (hU_to_u3 u huU))
  · -- `P1` strong with hub `u3`
    have hu2_b1 : Relation.ReflTransGen P1 u2 b1 :=
      Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hu3_b3 : Relation.ReflTransGen P1 u3 b3 :=
      Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hu1_u3 : Relation.ReflTransGen P1 u1 u3 :=
      Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hu3_to_b1 : Relation.ReflTransGen P1 u3 b1 := by
      by_cases h13e : b1 = b3
      · exact h13e ▸ hu3_b3
      · exact (hu3_b3.tail (Or.inr (Or.inr (Or.inr (Or.inr (hM1_conn h13e).2))))).trans hu2_b1
    have hreachB1 : ∀ b ∈ B, Relation.ReflTransGen P1 u3 b := by
      intro b hbB
      rcases hBp1_reach b hbB with h | h
      · exact hu3_to_b1.trans (rtg_mono h fun _ _ hp => Or.inl hp)
      · exact hu3_b3.trans (rtg_mono h fun _ _ hp => Or.inl hp)
    have hu2_to_u3 : Relation.ReflTransGen P1 u2 u3 := by
      by_cases h13e : b1 = b3
      · obtain ⟨b_u1, hb_u1B, hM_u1⟩ := hM1_u1
        have hb1_reach : Relation.ReflTransGen P1 b1 b_u1 := by
          rcases hBp1_reach b_u1 hb_u1B with h | h
          · exact rtg_mono h fun _ _ hp => Or.inl hp
          · exact rtg_mono (h13e ▸ h) fun _ _ hp => Or.inl hp
        exact ((hu2_b1.trans hb1_reach).tail (Or.inr (Or.inr (Or.inr (Or.inr hM_u1))))).trans hu1_u3
      · exact (hu2_b1.tail (Or.inr (Or.inr (Or.inr (Or.inr (hM1_conn h13e).1))))).trans hu1_u3
    have hU_to_u3 : ∀ u ∈ U, Relation.ReflTransGen P1 u u3 := by
      intro u hu
      rw [hUeq] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hu1_u3
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact hu2_to_u3
        · rw [Finset.mem_singleton.mp hu'']
    refine isStrong_of_hub u3 ?_ ?_
    · intro v
      obtain ⟨b_u1, hb_u1B, hM_u1⟩ := hM1_u1
      obtain ⟨b_u2, hb_u2B, hM_u2⟩ := hM1_u2
      rcases Finset.mem_union.mp (hUB ▸ Finset.mem_univ v) with hvU | hvB
      · rw [hUeq] at hvU
        rcases Finset.mem_insert.mp hvU with rfl | hvU'
        · exact (hreachB1 b_u1 hb_u1B).tail (Or.inr (Or.inr (Or.inr (Or.inr hM_u1))))
        · rcases Finset.mem_insert.mp hvU' with rfl | hvU''
          · exact (hreachB1 b_u2 hb_u2B).tail (Or.inr (Or.inr (Or.inr (Or.inr hM_u2))))
          · rw [Finset.mem_singleton.mp hvU'']
      · exact hreachB1 v hvB
    · intro v
      rcases Finset.mem_union.mp (hUB ▸ Finset.mem_univ v) with hvU | hvB
      · exact hU_to_u3 v hvU
      · rcases hM1_cov v hvB with ⟨u, huU, hM⟩ | ⟨h13e, hv_eq⟩
        · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr hM)))) (hU_to_u3 u huU)
        · subst v
          obtain ⟨b_u1, hb_u1B, hM_u1⟩ := hM1_u1
          have hb1_reach : Relation.ReflTransGen P1 b1 b_u1 := by
            rcases hBp1_reach b_u1 hb_u1B with h | h
            · exact rtg_mono h fun _ _ hp => Or.inl hp
            · exact rtg_mono (h13e ▸ h) fun _ _ hp => Or.inl hp
          exact (hb1_reach.tail (Or.inr (Or.inr (Or.inr (Or.inr hM_u1))))).trans hu1_u3

/-- Step 5a: If `|U| = 3` (where `U = {v | d⁺(v) = 2}`), `n ≥ 6`, and `G` has no cut-vertex,
then `G` decomposes into two spanning strong digraphs. -/
private lemma decomp_of_U_eq_three {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (hcard : 6 ≤ Fintype.card V) (hnoCV : ∀ x : V, IsStrong (delVertex G x))
    (hU3 : (univ.filter (fun v => (outNbrs G v).card = 2)).card = 3) :
    HasStrongDecomp G := by
  classical
  let U := univ.filter (fun v => (outNbrs G v).card = 2)
  let B := univ \ U
  have hdisjUB : Disjoint U B := Finset.disjoint_sdiff
  have hUB : U ∪ B = univ := Finset.union_sdiff_of_subset (Finset.subset_univ U)
  have hB3 : 3 ≤ B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hU3]; omega
  have hU3' : U.card = 3 := hU3
  obtain ⟨ua, hua, ub, hub, uc, huc, hab, hac, hbc⟩ := exists_distinct_three (by omega : 3 ≤ U.card)
  have hUeq0 : U = {ua, ub, uc} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hua (Finset.insert_subset hub (Finset.singleton_subset_iff.mpr huc)))
    (by rw [hU3, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc])).symm
  -- Classify the 3-vertex tournament `G[U]` as either a 3-cycle or transitive!
  have hclassify :
      (∃ u1 u2 u3 : V, U = {u1, u2, u3} ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
        G.Adj u1 u2 ∧ G.Adj u2 u3 ∧ G.Adj u3 u1) ∨
      (∃ u1 u2 u3 : V, U = {u1, u2, u3} ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
        G.Adj u1 u2 ∧ G.Adj u1 u3 ∧ G.Adj u2 u3) := by
    rcases tour_adj_or hT hab with h1 | h1 <;> rcases tour_adj_or hT hac with h2 | h2 <;>
      rcases tour_adj_or hT hbc with h3 | h3
    · exact Or.inr ⟨ua, ub, uc, hUeq0, hab, hac, hbc, h1, h2, h3⟩
    · exact Or.inr ⟨ua, uc, ub, by rw [hUeq0]; ext x; simp; tauto, hac, hab, hbc.symm, h2, h1, h3⟩
    · exact Or.inl ⟨ua, ub, uc, hUeq0, hab, hac, hbc, h1, h3, h2⟩
    · exact Or.inr ⟨uc, ua, ub, by rw [hUeq0]; ext x; simp; tauto, hac.symm, hbc.symm, hab, h2, h3, h1⟩
    · exact Or.inr ⟨ub, ua, uc, by rw [hUeq0]; ext x; simp; tauto, hab.symm, hbc, hac, h1, h3, h2⟩
    · exact Or.inl ⟨ua, uc, ub, by rw [hUeq0]; ext x; simp; tauto, hac, hab, hbc.symm, h2, h3, h1⟩
    · exact Or.inr ⟨ub, uc, ua, by rw [hUeq0]; ext x; simp; tauto, hbc, hab.symm, hac.symm, h3, h1, h2⟩
    · exact Or.inr ⟨uc, ub, ua, by rw [hUeq0]; ext x; simp; tauto, hbc.symm, hac.symm, hab.symm, h3, h2, h1⟩
  -- Helper to extract real internal `B`-arcs from `T ⊆ A`
  have hreal_extract : ∀ (u1 b1 b2 b3 : V) (T : Finset (Fin 3 ⊕ (V × V))),
      let A : Finset (Fin 3 ⊕ (V × V)) :=
        insert (Sum.inl 0) (insert (Sum.inl 1) (insert (Sum.inl 2) ((cutArcs G B B).image Sum.inr)))
      T ⊆ A →
      ∀ p : V × V, p ∈ (cutArcs G B B).filter (fun q => Sum.inr q ∈ T) ↔ Sum.inr p ∈ T := by
    intro u1 b1 b2 b3 T A hTA p
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hp
    rcases Finset.mem_insert.mp (hTA hp) with h | h1
    · cases h
    · rcases Finset.mem_insert.mp h1 with h | h2
      · cases h
      · rcases Finset.mem_insert.mp h2 with h | h3
        · cases h
        · rcases Finset.mem_image.mp h3 with ⟨q, hq, hqp⟩
          cases Sum.inr.inj hqp; exact hq
  -- Helper: any out-branching `T` on `insert u1 B` rooted at `u1` must use at least 1 of `inl 0, inl 1, inl 2`
  have huses_root : ∀ (u1 b1 b2 b3 : V) (hu1U : u1 ∈ U) (T : Finset (Fin 3 ⊕ (V × V))),
      let M : MultiDigraph V (Fin 3 ⊕ (V × V)) :=
        ⟨fun e => Sum.elim (fun _ => u1) Prod.fst e,
         fun e => Sum.elim (fun i => if i = 0 then b1 else if i = 1 then b2 else b3) Prod.snd e⟩
      let A : Finset (Fin 3 ⊕ (V × V)) :=
        insert (Sum.inl 0) (insert (Sum.inl 1) (insert (Sum.inl 2) ((cutArcs G B B).image Sum.inr)))
      T ⊆ A → IsOutBranching M u1 (insert u1 B) T →
      Sum.inl 0 ∈ T ∨ Sum.inl 1 ∈ T ∨ Sum.inl 2 ∈ T := by
    intro u1 b1 b2 b3 hu1U T M A hTA hTB
    have hu1nB : u1 ∉ B := fun h => Finset.disjoint_left.mp hdisjUB hu1U h
    obtain ⟨b0, hb0B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hpath := hTB.reach b0 (Finset.mem_insert_of_mem hb0B)
    have hne : b0 ≠ u1 := fun h => hu1nB (h ▸ hb0B)
    suffices ∀ w, Relation.ReflTransGen (BranchAdj M T) u1 w → w ≠ u1 →
        Sum.inl 0 ∈ T ∨ Sum.inl 1 ∈ T ∨ Sum.inl 2 ∈ T from this b0 hpath hne
    intro w hw
    induction hw with
    | refl => intro h; exact absurd rfl h
    | @tail a c _ hstep ih =>
      intro hc
      rcases hstep with ⟨e, heT, hsa, _⟩
      by_cases ha : a = u1
      · rw [ha] at hsa
        rcases Finset.mem_insert.mp (hTA heT) with rfl | h1
        · exact Or.inl heT
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Or.inr (Or.inl heT)
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact Or.inr (Or.inr heT)
            · rcases Finset.mem_image.mp h3 with ⟨p, hp, rfl⟩
              exact absurd (hsa ▸ (mem_cutArcs.mp hp).1) hu1nB
      · exact ih ha
  -- Helper: if `T` uses only `inl k` (target `bk`), then every `b ∈ B` is `(real T)`-reachable from `bk`,
  -- AND `bk` has an out-arc in `real T` to some `z ∈ B \ {bk}`!
  have hsingle_root_props : ∀ (u1 b1 b2 b3 : V) (hu1U : u1 ∈ U) (k : Fin 3)
      (T : Finset (Fin 3 ⊕ (V × V))),
      let M : MultiDigraph V (Fin 3 ⊕ (V × V)) :=
        ⟨fun e => Sum.elim (fun _ => u1) Prod.fst e,
         fun e => Sum.elim (fun i => if i = 0 then b1 else if i = 1 then b2 else b3) Prod.snd e⟩
      let A : Finset (Fin 3 ⊕ (V × V)) :=
        insert (Sum.inl 0) (insert (Sum.inl 1) (insert (Sum.inl 2) ((cutArcs G B B).image Sum.inr)))
      let bk := M.tgt (Sum.inl k)
      let Bp := (cutArcs G B B).filter (fun q => Sum.inr q ∈ T)
      T ⊆ A → IsOutBranching M u1 (insert u1 B) T →
      (∀ i : Fin 3, Sum.inl i ∈ T → i = k) →
      (∀ b ∈ B, Relation.ReflTransGen (fun x y => (x, y) ∈ Bp) bk b) ∧
      (∃ z ∈ B, z ≠ bk ∧ (bk, z) ∈ Bp) := by
    intro u1 b1 b2 b3 hu1U k T M A bk Bp hTA hTB honly
    have hu1nB : u1 ∉ B := fun h => Finset.disjoint_left.mp hdisjUB hu1U h
    have hsrc_only : ∀ e ∈ T, M.src e = u1 → e = Sum.inl k := by
      intro e heT hs
      cases e with
      | inl i => exact congrArg Sum.inl (honly i heT)
      | inr p =>
        have hp : p ∈ cutArcs G B B := (hreal_extract u1 b1 b2 b3 T hTA p).mpr heT |>
          fun h => (Finset.mem_filter.mp h).1
        exact absurd (hs ▸ (mem_cutArcs.mp hp).1) hu1nB
    constructor
    · intro b hbB
      rcases branching_reach_without_one hTB (Sum.inl k) (Finset.mem_insert_of_mem hbB) with h | h
      · exfalso
        have hne : b ≠ u1 := fun heq => hu1nB (heq ▸ hbB)
        suffices ∀ w, Relation.ReflTransGen (BranchAdj M (T.erase (Sum.inl k))) u1 w → w = u1 from
          hne (this b h)
        intro w hw
        induction hw with
        | refl => rfl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, he, hsu, _⟩
          rcases Finset.mem_erase.mp he with ⟨hne', heT⟩
          exact absurd (hsrc_only e heT (ih ▸ hsu)) hne'
      · refine rtg_mono h fun x y hstep => by
          rcases hstep with ⟨e, he, hs, ht⟩
          rcases Finset.mem_erase.mp he with ⟨hne', heT⟩
          cases e with
          | inl i => exact absurd (congrArg Sum.inl (honly i heT)) hne'
          | inr p =>
            have hp : p = (x, y) := Prod.ext hs ht
            exact (hreal_extract u1 b1 b2 b3 T hTA (x, y)).mpr (hp ▸ heT)
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
        have : (B.erase bk).card ≥ B.card - 1 := Finset.pred_card_le_card_erase
        omega : 0 < (B.erase bk).card)
      rcases Finset.mem_erase.mp hv with ⟨hvbk, hvB⟩
      have hvu1 : v ≠ u1 := fun h => hu1nB (h ▸ hvB)
      obtain ⟨e, heT, hsbk, htw, htu1, htbk⟩ := branching_unique_root_child_has_out hTB
        (fun e heT hs => by rw [hsrc_only e heT hs]) ⟨v, Finset.mem_insert_of_mem hvB, hvu1, hvbk⟩
      cases e with
      | inl i =>
        have hk : M.src (Sum.inl i) = u1 := rfl
        have hu1bk : u1 = bk := hk.symm.trans hsbk
        have hbkB : bk ∈ B := by
          have hends := (hTB.ends_mem (Sum.inl i) heT).2
          have hi : i = k := honly i heT
          subst hi
          exact (Finset.mem_insert.mp hends.1).resolve_left hends.2
        exact absurd (hu1bk ▸ hbkB) hu1nB
      | inr p =>
        have hp : p ∈ Bp := (hreal_extract u1 b1 b2 b3 T hTA p).mpr heT
        have hp2B : p.2 ∈ B := (mem_cutArcs.mp (Finset.mem_filter.mp hp).1).2.1
        exact ⟨p.2, hp2B, htbk, by have : p = (bk, p.2) := Prod.ext hsbk rfl; rwa [← this]⟩
  -- Helper: if `T` uses only root-arcs from `{inl i1, inl i2}`, every `b ∈ B` is `(real T)`-reachable from `M.tgt (inl i1)` or `M.tgt (inl i2)`
  have htwo_root_reach : ∀ (u1 b1 b2 b3 : V) (hu1U : u1 ∈ U) (i1 i2 : Fin 3)
      (T : Finset (Fin 3 ⊕ (V × V))),
      let M : MultiDigraph V (Fin 3 ⊕ (V × V)) :=
        ⟨fun e => Sum.elim (fun _ => u1) Prod.fst e,
         fun e => Sum.elim (fun i => if i = 0 then b1 else if i = 1 then b2 else b3) Prod.snd e⟩
      let A : Finset (Fin 3 ⊕ (V × V)) :=
        insert (Sum.inl 0) (insert (Sum.inl 1) (insert (Sum.inl 2) ((cutArcs G B B).image Sum.inr)))
      let Bp := (cutArcs G B B).filter (fun q => Sum.inr q ∈ T)
      T ⊆ A → IsOutBranching M u1 (insert u1 B) T →
      (∀ i : Fin 3, Sum.inl i ∈ T → i = i1 ∨ i = i2) →
      ∀ b ∈ B, Relation.ReflTransGen (fun x y => (x, y) ∈ Bp) (M.tgt (Sum.inl i1)) b ∨
        Relation.ReflTransGen (fun x y => (x, y) ∈ Bp) (M.tgt (Sum.inl i2)) b := by
    intro u1 b1 b2 b3 hu1U i1 i2 T M A Bp hTA hTB honly b hbB
    have hu1nB : u1 ∉ B := fun h => Finset.disjoint_left.mp hdisjUB hu1U h
    have hpath := hTB.reach b (Finset.mem_insert_of_mem hbB)
    have hne : b ≠ u1 := fun h => hu1nB (h ▸ hbB)
    suffices ∀ w, Relation.ReflTransGen (BranchAdj M T) u1 w → w ≠ u1 →
        Relation.ReflTransGen (fun x y => (x, y) ∈ Bp) (M.tgt (Sum.inl i1)) w ∨
        Relation.ReflTransGen (fun x y => (x, y) ∈ Bp) (M.tgt (Sum.inl i2)) w from this b hpath hne
    intro w hw
    induction hw with
    | refl => intro h; exact absurd rfl h
    | @tail a c _ hstep ih =>
      intro hc
      rcases hstep with ⟨e, heT, hsa, htc⟩
      by_cases ha : a = u1
      · rw [ha] at hsa
        cases e with
        | inl i =>
          rcases honly i heT with rfl | rfl
          · exact Or.inl (htc ▸ .refl)
          · exact Or.inr (htc ▸ .refl)
        | inr p =>
          have hp := (Finset.mem_filter.mp ((hreal_extract u1 b1 b2 b3 T hTA p).mpr heT)).1
          exact absurd (hsa ▸ (mem_cutArcs.mp hp).1) hu1nB
      · cases e with
        | inl i => exact absurd hsa.symm ha
        | inr p =>
          have hp : (a, c) ∈ Bp := by
            have hp : p = (a, c) := Prod.ext hsa htc
            exact (hreal_extract u1 b1 b2 b3 T hTA (a, c)).mpr (hp ▸ heT)
          rcases ih ha with h | h
          · exact Or.inl (h.tail hp)
          · exact Or.inr (h.tail hp)
  rcases hclassify with ⟨u1, u2, u3, hUeq, hu12, hu13, hu23, h12, h23, h31⟩ |
                        ⟨u1, u2, u3, hUeq, hu12, hu13, hu23, h12, h13, h23⟩
  · -- SHAPE 1: 3-cycle `u1 → u2 → u3 → u1`
    have hu1U : u1 ∈ U := hUeq ▸ Finset.mem_insert_self _ _
    have hu2U : u2 ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hu3U : u3 ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have huniq_B : ∀ u v : V, u ∈ U → v ∈ U → G.Adj u v → (∀ w ∈ U, G.Adj u w → w = v) →
        ∃ b ∈ B, G.Adj u b ∧ ∀ w ∈ B, w ≠ b → G.Adj w u := by
      intro u v huU hvU huv honlyU
      have hdeg2 : (outNbrs G u).card = 2 := (Finset.mem_filter.mp huU).2
      have hv_mem : v ∈ outNbrs G u := mem_outNbrs.mpr huv
      have hcard1 : ((outNbrs G u).erase v).card = 1 := by rw [Finset.card_erase_of_mem hv_mem, hdeg2]
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard1
      have hb_er : b ∈ (outNbrs G u).erase v := hb ▸ Finset.mem_singleton_self b
      rcases Finset.mem_erase.mp hb_er with ⟨hbv, hbout⟩
      have hub : G.Adj u b := mem_outNbrs.mp hbout
      have hbB : b ∈ B := by
        refine (Finset.mem_union.mp (hUB ▸ Finset.mem_univ b)).resolve_left fun hbU => ?_
        exact hbv (honlyU b hbU hub)
      refine ⟨b, hbB, hub, fun w hwB hwb => ?_⟩
      have hne : u ≠ w := fun h => Finset.disjoint_left.mp hdisjUB huU (h ▸ hwB)
      refine (tour_adj_or hT hne).resolve_left fun huw => ?_
      have hwv : w ≠ v := fun h => Finset.disjoint_left.mp hdisjUB hvU (h ▸ hwB)
      have hw_er : w ∈ (outNbrs G u).erase v := Finset.mem_erase.mpr ⟨hwv, mem_outNbrs.mpr huw⟩
      rw [hb, Finset.mem_singleton] at hw_er
      exact hwb hw_er
    obtain ⟨b1, hb1B, hu1b1, hB_u1⟩ := huniq_B u1 u2 hu1U hu2U h12 (fun w hw h => by
      rw [hUeq] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact absurd h (hT.1 w)
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · rfl
        · rw [Finset.mem_singleton.mp hw''] at h; exact absurd h (tour_not_symm hT h31))
    obtain ⟨b2, hb2B, hu2b2, hB_u2⟩ := huniq_B u2 u3 hu2U hu3U h23 (fun w hw h => by
      rw [hUeq] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact absurd h (tour_not_symm hT h12)
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact absurd h (hT.1 w)
        · exact Finset.mem_singleton.mp hw'')
    obtain ⟨b3, hb3B, hu3b3, hB_u3⟩ := huniq_B u3 u1 hu3U hu1U h31 (fun w hw h => by
      rw [hUeq] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rfl
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact absurd h (tour_not_symm hT h23)
        · rw [Finset.mem_singleton.mp hw''] at h; exact absurd h (hT.1 u3))
    have hnot_all_eq : ¬ (b1 = b2 ∧ b2 = b3) := by
      rintro ⟨h12b, h23b⟩
      subst h12b; subst h23b
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb1B]; omega : 0 < (B.erase b1).card)
      rcases Finset.mem_erase.mp hw with ⟨hwb1, hwB⟩
      have hu1ne : u1 ≠ b1 := fun h => Finset.disjoint_left.mp hdisjUB hu1U (h ▸ hb1B)
      have hpath := hnoCV b1 ⟨u1, hu1ne⟩ ⟨w, hwb1⟩
      have hstay : ∀ z : {v : V // v ≠ b1},
          Relation.ReflTransGen (delVertex G b1).Adj ⟨u1, hu1ne⟩ z → z.1 ∈ U := by
        intro z hz
        induction hz with
        | refl => exact hu1U
        | @tail p q _ hbc ih =>
          by_contra hnq
          have hqB : q.1 ∈ B := (Finset.mem_union.mp (hUB ▸ Finset.mem_univ q.1)).resolve_left hnq
          rw [hUeq] at ih
          rcases Finset.mem_insert.mp ih with hp1 | ih'
          · exact tour_not_symm hT (hB_u1 q.1 hqB q.2) (hp1 ▸ hbc)
          · rcases Finset.mem_insert.mp ih' with hp2 | ih''
            · exact tour_not_symm hT (hB_u2 q.1 hqB q.2) (hp2 ▸ hbc)
            · exact tour_not_symm hT (hB_u3 q.1 hqB q.2) (Finset.mem_singleton.mp ih'' ▸ hbc)
      exact Finset.disjoint_left.mp hdisjUB (hstay ⟨w, hwb1⟩ hpath) hwB
    have hcut_U : ∀ S : Finset V, S ⊆ B → S.Nonempty →
        (cutArcs G U S).card ≤
          (if b1 ∈ S then 1 else 0) + (if b2 ∈ S then 1 else 0) + (if b3 ∈ S then 1 else 0) := by
      intro S hSB _
      let f1 : Finset (V × V) := if b1 ∈ S then {(u1, b1)} else ∅
      let f2 : Finset (V × V) := if b2 ∈ S then {(u2, b2)} else ∅
      let f3 : Finset (V × V) := if b3 ∈ S then {(u3, b3)} else ∅
      have hsub : cutArcs G U S ⊆ f1 ∪ (f2 ∪ f3) := by
        intro p hp
        rcases mem_cutArcs.mp hp with ⟨hpU, hpS, hadj⟩
        rw [hUeq] at hpU
        rcases Finset.mem_insert.mp hpU with hp1 | hpU'
        · have hp2 : p.2 = b1 := by
            by_contra hne; exact tour_not_symm hT (hB_u1 p.2 (hSB hpS) hne) (hp1 ▸ hadj)
          have hpeq : p = (u1, b1) := Prod.ext hp1 hp2
          exact Finset.mem_union_left _ (by simp [f1, hp2 ▸ hpS, hpeq])
        · rcases Finset.mem_insert.mp hpU' with hp1 | hpU''
          · have hp2 : p.2 = b2 := by
              by_contra hne; exact tour_not_symm hT (hB_u2 p.2 (hSB hpS) hne) (hp1 ▸ hadj)
            have hpeq : p = (u2, b2) := Prod.ext hp1 hp2
            exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [f2, hp2 ▸ hpS, hpeq]))
          · have hp1 := Finset.mem_singleton.mp hpU''
            have hp2 : p.2 = b3 := by
              by_contra hne; exact tour_not_symm hT (hB_u3 p.2 (hSB hpS) hne) (hp1 ▸ hadj)
            have hpeq : p = (u3, b3) := Prod.ext hp1 hp2
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [f3, hp2 ▸ hpS, hpeq]))
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hle2 := Finset.card_union_le f2 f3
      have hc1 : f1.card = if b1 ∈ S then 1 else 0 := by by_cases h : b1 ∈ S <;> simp [f1, h]
      have hc2 : f2.card = if b2 ∈ S then 1 else 0 := by by_cases h : b2 ∈ S <;> simp [f2, h]
      have hc3 : f3.card = if b3 ∈ S then 1 else 0 := by by_cases h : b3 ∈ S <;> simp [f3, h]
      omega
    obtain ⟨T0, T1, hT0A, hT1A, hTdisj, hT0, hT1⟩ :=
      edmonds_k2_three_root hS U B u1 b1 b2 b3 hdisjUB hUB hu1U hb1B hb2B hb3B hcut_U
    let Bp : Finset (Fin 3 ⊕ (V × V)) → Finset (V × V) := fun T =>
      (cutArcs G B B).filter (fun q => Sum.inr q ∈ T)
    have hBp_ok : ∀ T, ∀ p ∈ Bp T, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := fun T p hp =>
      mem_cutArcs.mp (Finset.mem_filter.mp hp).1
    have hBp_disj_fn : ∀ S0 S1, Disjoint S0 S1 → Disjoint (Bp S0) (Bp S1) := by
      intro S0 S1 hd
      rw [Finset.disjoint_left]
      intro p h0 h1
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    -- One of `T0, T1` uses ONLY 1 of `{inl 0, inl 1, inl 2}`!
    let M : MultiDigraph V (Fin 3 ⊕ (V × V)) :=
      ⟨fun e => Sum.elim (fun _ => u1) Prod.fst e,
       fun e => Sum.elim (fun i => if i = 0 then b1 else if i = 1 then b2 else b3) Prod.snd e⟩
    let A : Finset (Fin 3 ⊕ (V × V)) :=
      insert (Sum.inl 0) (insert (Sum.inl 1) (insert (Sum.inl 2) ((cutArcs G B B).image Sum.inr)))
    have hone : ∃ (S0 S1 : Finset (Fin 3 ⊕ (V × V))) (k : Fin 3),
        S0 ⊆ A ∧ S1 ⊆ A ∧ Disjoint S0 S1 ∧
        IsOutBranching M u1 (insert u1 B) S0 ∧ IsOutBranching M u1 (insert u1 B) S1 ∧
        (∀ i : Fin 3, Sum.inl i ∈ S0 → i = k) ∧ (Sum.inl k ∉ S1) := by
      have hu0 := huses_root u1 b1 b2 b3 hu1U T0 hT0A hT0
      have hu1 := huses_root u1 b1 b2 b3 hu1U T1 hT1A hT1
      by_cases h00 : Sum.inl (0 : Fin 3) ∈ T0 <;> by_cases h01 : Sum.inl (1 : Fin 3) ∈ T0 <;>
        by_cases h02 : Sum.inl (2 : Fin 3) ∈ T0
      · exfalso
        rcases hu1 with h | h | h
        · exact Finset.disjoint_left.mp hTdisj h00 h
        · exact Finset.disjoint_left.mp hTdisj h01 h
        · exact Finset.disjoint_left.mp hTdisj h02 h
      · exact ⟨T1, T0, 2, hT1A, hT0A, hTdisj.symm, hT1, hT0, fun i hi => by
          fin_cases i
          · exact absurd hi (Finset.disjoint_left.mp hTdisj h00)
          · exact absurd hi (Finset.disjoint_left.mp hTdisj h01)
          · rfl, h02⟩
      · exact ⟨T1, T0, 1, hT1A, hT0A, hTdisj.symm, hT1, hT0, fun i hi => by
          fin_cases i
          · exact absurd hi (Finset.disjoint_left.mp hTdisj h00)
          · rfl
          · exact absurd hi (Finset.disjoint_left.mp hTdisj h02), h01⟩
      · exact ⟨T0, T1, 0, hT0A, hT1A, hTdisj, hT0, hT1, fun i hi => by
          fin_cases i <;> first | rfl | exact absurd hi h01 | exact absurd hi h02,
          Finset.disjoint_left.mp hTdisj h00⟩
      · exact ⟨T1, T0, 0, hT1A, hT0A, hTdisj.symm, hT1, hT0, fun i hi => by
          fin_cases i
          · rfl
          · exact absurd hi (Finset.disjoint_left.mp hTdisj h01)
          · exact absurd hi (Finset.disjoint_left.mp hTdisj h02), h00⟩
      · exact ⟨T0, T1, 1, hT0A, hT1A, hTdisj, hT0, hT1, fun i hi => by
          fin_cases i <;> first | rfl | exact absurd hi h00 | exact absurd hi h02,
          Finset.disjoint_left.mp hTdisj h01⟩
      · exact ⟨T0, T1, 2, hT0A, hT1A, hTdisj, hT0, hT1, fun i hi => by
          fin_cases i <;> first | rfl | exact absurd hi h00 | exact absurd hi h01,
          Finset.disjoint_left.mp hTdisj h02⟩
      · exfalso; rcases hu0 with h | h | h <;> first | exact h00 h | exact h01 h | exact h02 h
    obtain ⟨S0, S1, k, hS0A, hS1A, hSdisj, hS0, hS1, hS0only, hS1notk⟩ := hone
    fin_cases k
    · obtain ⟨hreach0, hout0⟩ := hsingle_root_props u1 b1 b2 b3 hu1U 0 S0 hS0A hS0 hS0only
      have hreach1 := htwo_root_reach u1 b1 b2 b3 hu1U 1 2 S1 hS1A hS1 (fun i hi => by
        fin_cases i
        · exact absurd hi hS1notk
        · exact Or.inl rfl
        · exact Or.inr rfl)
      exact decomp_U3_cycle_ordered hT U B u1 u2 u3 b1 b2 b3 hdisjUB hUB hUeq hu12 hu13 hu23
        h12 h23 h31 hb1B hb2B hb3B hu1b1 hu2b2 hu3b3 hB_u1 hB_u2 hB_u3 hB3 hnot_all_eq
        (Bp S0) (Bp S1) (hBp_disj_fn S0 S1 hSdisj) (hBp_ok S0) (hBp_ok S1)
        hreach0 hout0 hreach1
    · obtain ⟨hreach0, hout0⟩ := hsingle_root_props u1 b1 b2 b3 hu1U 1 S0 hS0A hS0 hS0only
      have hreach1 := htwo_root_reach u1 b1 b2 b3 hu1U 2 0 S1 hS1A hS1 (fun i hi => by
        fin_cases i
        · exact Or.inr rfl
        · exact absurd hi hS1notk
        · exact Or.inl rfl)
      exact decomp_U3_cycle_ordered hT U B u2 u3 u1 b2 b3 b1 hdisjUB hUB
        (by rw [hUeq]; ext x; simp; tauto) hu23 hu12.symm hu13.symm
        h23 h31 h12 hb2B hb3B hb1B hu2b2 hu3b3 hu1b1 hB_u2 hB_u3 hB_u1 hB3
        (fun ⟨h1, h2⟩ => hnot_all_eq ⟨h2.symm.trans h1.symm, h1⟩)
        (Bp S0) (Bp S1) (hBp_disj_fn S0 S1 hSdisj) (hBp_ok S0) (hBp_ok S1)
        hreach0 hout0 hreach1
    · obtain ⟨hreach0, hout0⟩ := hsingle_root_props u1 b1 b2 b3 hu1U 2 S0 hS0A hS0 hS0only
      have hreach1 := htwo_root_reach u1 b1 b2 b3 hu1U 0 1 S1 hS1A hS1 (fun i hi => by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hi hS1notk)
      exact decomp_U3_cycle_ordered hT U B u3 u1 u2 b3 b1 b2 hdisjUB hUB
        (by rw [hUeq]; ext x; simp; tauto) hu13.symm hu23.symm hu12
        h31 h12 h23 hb3B hb1B hb2B hu3b3 hu1b1 hu2b2 hB_u3 hB_u1 hB_u2 hB3
        (fun ⟨h1, h2⟩ => hnot_all_eq ⟨h2, h2.symm.trans h1.symm⟩)
        (Bp S0) (Bp S1) (hBp_disj_fn S0 S1 hSdisj) (hBp_ok S0) (hBp_ok S1)
        hreach0 hout0 hreach1
  · -- SHAPE 2: transitive `u1 → u2, u1 → u3, u2 → u3`
    have hu1U : u1 ∈ U := hUeq ▸ Finset.mem_insert_self _ _
    have hu2U : u2 ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hu3U : u3 ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hdeg1 : (outNbrs G u1).card = 2 := (Finset.mem_filter.mp hu1U).2
    have hdeg2 : (outNbrs G u2).card = 2 := (Finset.mem_filter.mp hu2U).2
    have hdeg3 : (outNbrs G u3).card = 2 := (Finset.mem_filter.mp hu3U).2
    have hout_u1 : outNbrs G u1 = {u2, u3} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (mem_outNbrs.mpr h12) (Finset.singleton_subset_iff.mpr (mem_outNbrs.mpr h13)))
      (by rw [hdeg1, Finset.card_pair hu23])).symm
    have hB_u1 : ∀ b ∈ B, G.Adj b u1 := fun b hbB => by
      have hne : u1 ≠ b := fun h => Finset.disjoint_left.mp hdisjUB hu1U (h ▸ hbB)
      refine (tour_adj_or hT hne).resolve_left fun h => ?_
      have hm : b ∈ ({u2, u3} : Finset V) := hout_u1 ▸ mem_outNbrs.mpr h
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact Finset.disjoint_left.mp hdisjUB hu2U hbB
      · exact Finset.disjoint_left.mp hdisjUB hu3U (Finset.mem_singleton.mp hm' ▸ hbB)
    have hcard_u2 : ((outNbrs G u2).erase u3).card = 1 := by
      rw [Finset.card_erase_of_mem (mem_outNbrs.mpr h23), hdeg2]
    obtain ⟨b1, hb1eq⟩ := Finset.card_eq_one.mp hcard_u2
    have hb1_er : b1 ∈ (outNbrs G u2).erase u3 := hb1eq ▸ Finset.mem_singleton_self b1
    rcases Finset.mem_erase.mp hb1_er with ⟨hb1u3, hb1out⟩
    have hu2b1 : G.Adj u2 b1 := mem_outNbrs.mp hb1out
    have hb1B : b1 ∈ B := (Finset.mem_union.mp (hUB ▸ Finset.mem_univ b1)).resolve_left fun hb1U => by
      rw [hUeq] at hb1U
      rcases Finset.mem_insert.mp hb1U with rfl | hb1U'
      · exact tour_not_symm hT h12 hu2b1
      · rcases Finset.mem_insert.mp hb1U' with rfl | hb1U''
        · exact hT.1 b1 hu2b1
        · exact hb1u3 (Finset.mem_singleton.mp hb1U'')
    have hB_u2 : ∀ b ∈ B, b ≠ b1 → G.Adj b u2 := fun b hbB hbb1 => by
      have hne : u2 ≠ b := fun h => Finset.disjoint_left.mp hdisjUB hu2U (h ▸ hbB)
      refine (tour_adj_or hT hne).resolve_left fun h => ?_
      have hbu3 : b ≠ u3 := fun heq => Finset.disjoint_left.mp hdisjUB hu3U (heq ▸ hbB)
      have hm : b ∈ (outNbrs G u2).erase u3 := Finset.mem_erase.mpr ⟨hbu3, mem_outNbrs.mpr h⟩
      rw [hb1eq, Finset.mem_singleton] at hm
      exact hbb1 hm
    obtain ⟨b2, hb2out, b3, hb3out, hb23⟩ := exists_distinct_two (by rw [hdeg3])
    have hu3b2 : G.Adj u3 b2 := mem_outNbrs.mp hb2out
    have hu3b3 : G.Adj u3 b3 := mem_outNbrs.mp hb3out
    have hu3_in_B : ∀ b ∈ outNbrs G u3, b ∈ B := fun b hb =>
      (Finset.mem_union.mp (hUB ▸ Finset.mem_univ b)).resolve_left fun hbU => by
        have hadj := mem_outNbrs.mp hb
        rw [hUeq] at hbU
        rcases Finset.mem_insert.mp hbU with rfl | hbU'
        · exact tour_not_symm hT h13 hadj
        · rcases Finset.mem_insert.mp hbU' with rfl | hbU''
          · exact tour_not_symm hT h23 hadj
          · rw [Finset.mem_singleton.mp hbU''] at hadj; exact hT.1 u3 hadj
    have hb2B : b2 ∈ B := hu3_in_B b2 hb2out
    have hb3B : b3 ∈ B := hu3_in_B b3 hb3out
    have hout_u3 : outNbrs G u3 = {b2, b3} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hb2out (Finset.singleton_subset_iff.mpr hb3out))
      (by rw [hdeg3, Finset.card_pair hb23])).symm
    have hB_u3 : ∀ b ∈ B, b ≠ b2 → b ≠ b3 → G.Adj b u3 := fun b hbB hn2 hn3 => by
      have hne : u3 ≠ b := fun h => Finset.disjoint_left.mp hdisjUB hu3U (h ▸ hbB)
      refine (tour_adj_or hT hne).resolve_left fun h => ?_
      have hm : b ∈ ({b2, b3} : Finset V) := hout_u3 ▸ mem_outNbrs.mpr h
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hn2 rfl
      · exact hn3 (Finset.mem_singleton.mp hm')
    have hcut_U : ∀ S : Finset V, S ⊆ B → S.Nonempty →
        (cutArcs G U S).card ≤
          (if b1 ∈ S then 1 else 0) + (if b2 ∈ S then 1 else 0) + (if b3 ∈ S then 1 else 0) := by
      intro S hSB _
      let f1 : Finset (V × V) := if b1 ∈ S then {(u2, b1)} else ∅
      let f2 : Finset (V × V) := if b2 ∈ S then {(u3, b2)} else ∅
      let f3 : Finset (V × V) := if b3 ∈ S then {(u3, b3)} else ∅
      have hsub : cutArcs G U S ⊆ f1 ∪ (f2 ∪ f3) := by
        intro p hp
        rcases mem_cutArcs.mp hp with ⟨hpU, hpS, hadj⟩
        rw [hUeq] at hpU
        rcases Finset.mem_insert.mp hpU with hp1 | hpU'
        · exact absurd (hp1 ▸ hadj) (tour_not_symm hT (hB_u1 p.2 (hSB hpS)))
        · rcases Finset.mem_insert.mp hpU' with hp1 | hpU''
          · have hp2 : p.2 = b1 := by
              by_contra hne; exact tour_not_symm hT (hB_u2 p.2 (hSB hpS) hne) (hp1 ▸ hadj)
            have hpeq : p = (u2, b1) := Prod.ext hp1 hp2; exact Finset.mem_union_left _ (by simp [f1, hp2 ▸ hpS, hpeq])
          · have hp1 := Finset.mem_singleton.mp hpU''
            have hm : p.2 ∈ ({b2, b3} : Finset V) := hout_u3 ▸ mem_outNbrs.mpr (hp1 ▸ hadj)
            rcases Finset.mem_insert.mp hm with hp2 | hm'
            · have hpeq : p = (u3, b2) := Prod.ext hp1 hp2; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [f2, hp2 ▸ hpS, hpeq]))
            · have hp2 := Finset.mem_singleton.mp hm'
              have hpeq : p = (u3, b3) := Prod.ext hp1 hp2; exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [f3, hp2 ▸ hpS, hpeq]))
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hle2 := Finset.card_union_le f2 f3
      have hc1 : f1.card = if b1 ∈ S then 1 else 0 := by by_cases h : b1 ∈ S <;> simp [f1, h]
      have hc2 : f2.card = if b2 ∈ S then 1 else 0 := by by_cases h : b2 ∈ S <;> simp [f2, h]
      have hc3 : f3.card = if b3 ∈ S then 1 else 0 := by by_cases h : b3 ∈ S <;> simp [f3, h]
      omega
    obtain ⟨T0, T1, hT0A, hT1A, hTdisj, hT0, hT1⟩ :=
      edmonds_k2_three_root hS U B u1 b1 b2 b3 hdisjUB hUB hu1U hb1B hb2B hb3B hcut_U
    let M : MultiDigraph V (Fin 3 ⊕ (V × V)) :=
      ⟨fun e => Sum.elim (fun _ => u1) Prod.fst e,
       fun e => Sum.elim (fun i => if i = 0 then b1 else if i = 1 then b2 else b3) Prod.snd e⟩
    let A : Finset (Fin 3 ⊕ (V × V)) :=
      insert (Sum.inl 0) (insert (Sum.inl 1) (insert (Sum.inl 2) ((cutArcs G B B).image Sum.inr)))
    -- Ensure `inl 1` and `inl 2` are NOT in the same branching (via the 4-line swap lemma!)
    have hsep : ∃ S0 S1 : Finset (Fin 3 ⊕ (V × V)), S0 ⊆ A ∧ S1 ⊆ A ∧ Disjoint S0 S1 ∧
        IsOutBranching M u1 (insert u1 B) S0 ∧ IsOutBranching M u1 (insert u1 B) S1 ∧
        ¬ (Sum.inl 1 ∈ S0 ∧ Sum.inl 2 ∈ S0) ∧ ¬ (Sum.inl 1 ∈ S1 ∧ Sum.inl 2 ∈ S1) := by
      have hswap : ∀ (X0 X1 : Finset (Fin 3 ⊕ (V × V))), X0 ⊆ A → X1 ⊆ A → Disjoint X0 X1 →
          IsOutBranching M u1 (insert u1 B) X0 → IsOutBranching M u1 (insert u1 B) X1 →
          Sum.inl 1 ∈ X1 → Sum.inl 2 ∈ X1 →
          ∃ S0 S1 : Finset (Fin 3 ⊕ (V × V)), S0 ⊆ A ∧ S1 ⊆ A ∧ Disjoint S0 S1 ∧
            IsOutBranching M u1 (insert u1 B) S0 ∧ IsOutBranching M u1 (insert u1 B) S1 ∧
            ¬ (Sum.inl 1 ∈ S0 ∧ Sum.inl 2 ∈ S0) ∧ ¬ (Sum.inl 1 ∈ S1 ∧ Sum.inl 2 ∈ S1) := by
        intro X0 X1 h0A h1A hdx hX0 hX1 h1in h2in
        have h1not0 : Sum.inl 1 ∉ X0 := Finset.disjoint_left.mp hdx.symm h1in
        have h2not0 : Sum.inl 2 ∉ X0 := Finset.disjoint_left.mp hdx.symm h2in
        have hpair : ∃ (ip iq : Fin 3) (bp bq : V),
            (ip = 1 ∧ iq = 2 ∧ bp = b2 ∧ bq = b3 ∨ ip = 2 ∧ iq = 1 ∧ bp = b3 ∧ bq = b2) ∧
            G.Adj bp bq := by
          rcases tour_adj_or hT hb23 with h | h
          · exact ⟨1, 2, b2, b3, Or.inl ⟨rfl, rfl, rfl, rfl⟩, h⟩
          · exact ⟨2, 1, b3, b2, Or.inr ⟨rfl, rfl, rfl, rfl⟩, h⟩
        obtain ⟨ip, iq, bp, bq, hcase, hadj_pq⟩ := hpair
        have hbpB : bp ∈ B := by rcases hcase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> assumption
        have hbqB : bq ∈ B := by rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> assumption
        have hne_pq : bp ≠ bq := by
          rcases hcase with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩; exact hb23; exact hb23.symm
        have hipX1 : Sum.inl ip ∈ X1 := by
          rcases hcase with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> assumption
        have hiqX1 : Sum.inl iq ∈ X1 := by
          rcases hcase with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> assumption
        have ht_ip : M.tgt (Sum.inl ip) = bp := by
          rcases hcase with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> rfl
        have ht_iq : M.tgt (Sum.inl iq) = bq := by
          rcases hcase with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ <;> rfl
        let epq : Fin 3 ⊕ (V × V) := Sum.inr (bp, bq)
        have hepqA : epq ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(bp, bq), mem_cutArcs.mpr ⟨hbpB, hbqB, hadj_pq⟩, rfl⟩)))
        let X1' := insert epq (X1.erase (Sum.inl iq))
        have hX1'A : X1' ⊆ A := Finset.insert_subset hepqA ((Finset.erase_subset _ _).trans h1A)
        have hX1' : IsOutBranching M u1 (insert u1 B) X1' :=
          branching_swap_root_child hX1 hipX1 hiqX1 rfl rfl ht_ip.symm ht_iq.symm
            (by rw [ht_ip, ht_iq]; exact hne_pq)
        have hiq_notX1' : Sum.inl iq ∉ X1' := by
          intro hm; rcases Finset.mem_insert.mp hm with h | h
          · dsimp [epq] at h; cases h
          · exact (Finset.mem_erase.mp h).1 rfl
        have hnot12_X1' : ¬ (Sum.inl 1 ∈ X1' ∧ Sum.inl 2 ∈ X1') := by
          rintro ⟨h1, h2⟩
          rcases hcase with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
          · exact hiq_notX1' h2
          · exact hiq_notX1' h1
        by_cases hepqX0 : epq ∈ X0
        · let X0' := insert (Sum.inl iq) (X0.erase epq)
          have hX0'A : X0' ⊆ A := Finset.insert_subset (h1A hiqX1) ((Finset.erase_subset _ _).trans h0A)
          have hX0' : IsOutBranching M u1 (insert u1 B) X0' :=
            branching_replace_with_root_arc hX0 hepqX0 rfl ht_iq
          have hd' : Disjoint X0' X1' := by
            rw [Finset.disjoint_left]
            intro e h0 h1
            rcases Finset.mem_insert.mp h0 with rfl | h0'
            · exact hiq_notX1' h1
            · rcases Finset.mem_insert.mp h1 with rfl | h1'
              · exact (Finset.mem_erase.mp h0').1 rfl
              · exact Finset.disjoint_left.mp hdx (Finset.mem_of_mem_erase h0') (Finset.mem_of_mem_erase h1')
          have hnot12_X0' : ¬ (Sum.inl 1 ∈ X0' ∧ Sum.inl 2 ∈ X0') := by
            rintro ⟨h1, h2⟩
            rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
            · rcases Finset.mem_insert.mp h1 with h | h
              · exact absurd h (by simp)
              · exact h1not0 (Finset.mem_of_mem_erase h)
            · rcases Finset.mem_insert.mp h2 with h | h
              · exact absurd h (by simp)
              · exact h2not0 (Finset.mem_of_mem_erase h)
          exact ⟨X0', X1', hX0'A, hX1'A, hd', hX0', hX1', hnot12_X0', hnot12_X1'⟩
        · have hd' : Disjoint X0 X1' := by
            rw [Finset.disjoint_left]
            intro e h0 h1
            rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact hepqX0 h0
            · exact Finset.disjoint_left.mp hdx h0 (Finset.mem_of_mem_erase h1')
          exact ⟨X0, X1', h0A, hX1'A, hd', hX0, hX1', fun h => h1not0 h.1, hnot12_X1'⟩
      by_cases h0both : Sum.inl 1 ∈ T0 ∧ Sum.inl 2 ∈ T0
      · exact hswap T1 T0 hT1A hT0A hTdisj.symm hT1 hT0 h0both.1 h0both.2
      · by_cases h1both : Sum.inl 1 ∈ T1 ∧ Sum.inl 2 ∈ T1
        · exact hswap T0 T1 hT0A hT1A hTdisj hT0 hT1 h1both.1 h1both.2
        · exact ⟨T0, T1, hT0A, hT1A, hTdisj, hT0, hT1, h0both, h1both⟩
    obtain ⟨S0, S1, hS0A, hS1A, hSdisj, hS0, hS1, hS0notboth, hS1notboth⟩ := hsep
    let Bp : Finset (Fin 3 ⊕ (V × V)) → Finset (V × V) := fun T =>
      (cutArcs G B B).filter (fun q => Sum.inr q ∈ T)
    have hBp_ok : ∀ T, ∀ p ∈ Bp T, p.1 ∈ B ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := fun T p hp =>
      mem_cutArcs.mp (Finset.mem_filter.mp hp).1
    have hBp_disj_fn : ∀ X0 X1, Disjoint X0 X1 → Disjoint (Bp X0) (Bp X1) := by
      intro X0 X1 hd
      rw [Finset.disjoint_left]
      intro p h0 h1
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    -- Since neither `S0` nor `S1` contains both `inl 1` and `inl 2`, and `S0 ∩ S1 = ∅`,
    -- one of `{S0, S1}` contains ONLY `inl 1` (or ONLY `inl 2`)!
    have hu0 := huses_root u1 b1 b2 b3 hu1U S0 hS0A hS0
    have hu1 := huses_root u1 b1 b2 b3 hu1U S1 hS1A hS1
    have hord : ∃ (X0 X1 : Finset (Fin 3 ⊕ (V × V))) (k : Fin 3),
        (k = 1 ∨ k = 2) ∧ X0 ⊆ A ∧ X1 ⊆ A ∧ Disjoint X0 X1 ∧
        IsOutBranching M u1 (insert u1 B) X0 ∧ IsOutBranching M u1 (insert u1 B) X1 ∧
        (∀ i : Fin 3, Sum.inl i ∈ X0 → i = k) ∧ (Sum.inl k ∉ X1) := by
      by_cases h00 : Sum.inl (0 : Fin 3) ∈ S0
      · have h0not1 : Sum.inl (0 : Fin 3) ∉ S1 := Finset.disjoint_left.mp hSdisj h00
        rcases hu1 with h | h | h
        · exact absurd h h0not1
        · exact ⟨S1, S0, 1, Or.inl rfl, hS1A, hS0A, hSdisj.symm, hS1, hS0, fun i hi => by
            fin_cases i
            · exact absurd hi h0not1
            · rfl
            · exact absurd ⟨h, hi⟩ hS1notboth, Finset.disjoint_left.mp hSdisj.symm h⟩
        · exact ⟨S1, S0, 2, Or.inr rfl, hS1A, hS0A, hSdisj.symm, hS1, hS0, fun i hi => by
            fin_cases i
            · exact absurd hi h0not1
            · exact absurd ⟨hi, h⟩ hS1notboth
            · rfl, Finset.disjoint_left.mp hSdisj.symm h⟩
      · rcases hu0 with h | h | h
        · exact absurd h h00
        · exact ⟨S0, S1, 1, Or.inl rfl, hS0A, hS1A, hSdisj, hS0, hS1, fun i hi => by
            fin_cases i
            · exact absurd hi h00
            · rfl
            · exact absurd ⟨h, hi⟩ hS0notboth, Finset.disjoint_left.mp hSdisj h⟩
        · exact ⟨S0, S1, 2, Or.inr rfl, hS0A, hS1A, hSdisj, hS0, hS1, fun i hi => by
            fin_cases i
            · exact absurd hi h00
            · exact absurd ⟨hi, h⟩ hS0notboth
            · rfl, Finset.disjoint_left.mp hSdisj h⟩
    obtain ⟨X0, X1, k, hk12, hX0A, hX1A, hXdisj, hX0, hX1, hX0only, hX1notk⟩ := hord
    rcases hk12 with rfl | rfl
    · obtain ⟨hreach0, hout0⟩ := hsingle_root_props u1 b1 b2 b3 hu1U 1 X0 hX0A hX0 hX0only
      have hreach1 := htwo_root_reach u1 b1 b2 b3 hu1U 0 2 X1 hX1A hX1 (fun i hi => by
        fin_cases i
        · exact Or.inl rfl
        · exact absurd hi hX1notk
        · exact Or.inr rfl)
      exact decomp_U3_trans_ordered U B u1 u2 u3 b1 b2 b3 hdisjUB hUB hUeq hu12 hu13 hu23
        h12 h13 h23 hb1B hb2B hb3B hb23 hu2b1 hu3b2 hu3b3 hB_u1 hB_u2 hB_u3 hB3
        (Bp X0) (Bp X1) (hBp_disj_fn X0 X1 hXdisj) (hBp_ok X0) (hBp_ok X1)
        hreach0 hout0 hreach1
    · obtain ⟨hreach0, hout0⟩ := hsingle_root_props u1 b1 b2 b3 hu1U 2 X0 hX0A hX0 hX0only
      have hreach1 := htwo_root_reach u1 b1 b2 b3 hu1U 0 1 X1 hX1A hX1 (fun i hi => by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hi hX1notk)
      exact decomp_U3_trans_ordered U B u1 u2 u3 b1 b3 b2 hdisjUB hUB hUeq hu12 hu13 hu23
        h12 h13 h23 hb1B hb3B hb2B hb23.symm hu2b1 hu3b3 hu3b2 hB_u1 hB_u2
        (fun b hb h3 h2 => hB_u3 _ hb h2 h3) hB3
        (Bp X0) (Bp X1) (hBp_disj_fn X0 X1 hXdisj) (hBp_ok X0) (hBp_ok X1)
        hreach0 hout0 hreach1

/-! ## Section 5: Step 4 (Case I: `|A(X, Y)| = 1` in `G - x` with `|X| ≥ 2, |Y| ≥ 2`) -/

/-- Subcase 4A: `|X| ≥ 3` and `|Y| ≥ 3`. -/
private lemma decomp_caseI_33 {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (x a0 b0 : V) (X Y : Finset V)
    (hxX : x ∉ X) (hxY : x ∉ Y) (hdisjXY : Disjoint X Y) (hcov : insert x (X ∪ Y) = univ)
    (ha0X : a0 ∈ X) (hb0Y : b0 ∈ Y) (hadj0 : G.Adj a0 b0)
    (hcut_eq : cutArcs G X Y = {(a0, b0)})
    (hX3 : 3 ≤ X.card) (hY3 : 3 ≤ Y.card)
    (hX_to_x : 2 ≤ (X.filter (fun a => G.Adj a x)).card)
    (hx_to_Y : 2 ≤ (Y.filter (fun b => G.Adj x b)).card) :
    HasStrongDecomp G := by
  classical
  have hcov' : ∀ v : V, v = x ∨ v ∈ X ∨ v ∈ Y := fun v => by
    have hv : v ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ v
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Or.inl rfl
    · rcases Finset.mem_union.mp hv' with hvX | hvY
      · exact Or.inr (Or.inl hvX)
      · exact Or.inr (Or.inr hvY)
  have hYX_adj : ∀ b ∈ Y, ∀ a ∈ X, ¬ (b = b0 ∧ a = a0) → G.Adj b a := by
    intro b hb a ha hne
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisjXY ha (h ▸ hb)
    refine (tour_adj_or hT hab).resolve_left fun h => ?_
    have hm : (a, b) ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨ha, hb, h⟩
    rw [hcut_eq, Finset.mem_singleton] at hm
    exact hne ⟨(Prod.mk.inj hm).2, (Prod.mk.inj hm).1⟩
  -- Apply `edmonds_with_virtual_arc` on `(G, x, b0, Y)` and unify both outcomes
  have hY_res : ∃ R0 R1 : Finset (V × V), ∃ bs ∈ Y, bs ≠ b0 ∧ Disjoint R0 R1 ∧
      (∀ p ∈ R0, p.1 ∈ insert x Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ R1, p.1 ∈ insert x Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2) ∧
      Relation.ReflTransGen (fun a b => (a, b) ∈ R0) x bs ∧
      (∀ v ∈ insert x Y, Relation.ReflTransGen (fun a b => (a, b) ∈ R0) x v ∨
        Relation.ReflTransGen (fun a b => (a, b) ∈ R0) b0 v) ∧
      (∀ v ∈ insert x Y, Relation.ReflTransGen (fun a b => (a, b) ∈ R1) x v) := by
    have hY_cut : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
        2 ≤ (cutArcs G (insert x Y \ S) S).card + if b0 ∈ S then 1 else 0 := by
      intro S hSY hSne
      have hCne : (univ \ S).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hxY (hSY h)⟩⟩
      have hge := isKArcStrong_iff_cut.mp hS (univ \ S) hCne (by
        obtain ⟨s, hs⟩ := hSne
        exact ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hs⟩⟩)
      let f0 : Finset (V × V) := if b0 ∈ S then {(a0, b0)} else ∅
      have hsub : cutArcs G (univ \ S) (univ \ (univ \ S)) ⊆ cutArcs G (insert x Y \ S) S ∪ f0 := by
        intro p hp
        rcases mem_cutArcs.mp hp with ⟨h1, h2, hadj⟩
        have h1nS : p.1 ∉ S := (Finset.mem_sdiff.mp h1).2
        have h2S : p.2 ∈ S := by have := (Finset.mem_sdiff.mp h2).2; simp at this; exact this
        rcases hcov' p.1 with h1x | h1X | h1Y
        · exact Finset.mem_union_left _ (mem_cutArcs.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr (Or.inl h1x), h1nS⟩, h2S, hadj⟩)
        · have hm : p ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨h1X, hSY h2S, hadj⟩
          rw [hcut_eq, Finset.mem_singleton] at hm
          have hb0S : b0 ∈ S := (Prod.mk.inj hm).2 ▸ h2S
          exact Finset.mem_union_right _ (by simp [f0, hb0S, hm])
        · exact Finset.mem_union_left _ (mem_cutArcs.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr (Or.inr h1Y), h1nS⟩, h2S, hadj⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hfc : f0.card = if b0 ∈ S then 1 else 0 := by by_cases h : b0 ∈ S <;> simp [f0, h]
      omega
    rcases edmonds_with_virtual_arc hT x b0 Y hxY hb0Y hY_cut hx_to_Y with
        ⟨R0, R1, hd, h0, h1, hr0, hr1⟩ | ⟨R0, R1, bs, hbsY, hbsne, hd, h0, h1, hxbs, hr0, hr1⟩
    · obtain ⟨bs, hbs⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb0Y]; omega : 0 < (Y.erase b0).card)
      rcases Finset.mem_erase.mp hbs with ⟨hbsne, hbsY⟩
      exact ⟨R0, R1, bs, hbsY, hbsne, hd, h0, h1, hr0 bs (Finset.mem_insert_of_mem hbsY),
        fun v hv => Or.inl (hr0 v hv), hr1⟩
    · exact ⟨R0, R1, bs, hbsY, hbsne, hd, h0, h1, .single hxbs, hr0, hr1⟩
  -- Apply `edmonds_with_virtual_arc` on `(rev G, x, a0, X)` and unify both outcomes
  have hX_res : ∃ L0 L1 : Finset (V × V), ∃ as ∈ X, as ≠ a0 ∧ Disjoint L0 L1 ∧
      (∀ p ∈ L0, p.1 ∈ insert x X ∧ p.2 ∈ X ∧ G.Adj p.2 p.1) ∧
      (∀ p ∈ L1, p.1 ∈ insert x X ∧ p.2 ∈ X ∧ G.Adj p.2 p.1) ∧
      Relation.ReflTransGen (fun a b => (b, a) ∈ L0) as x ∧
      (∀ v ∈ insert x X, Relation.ReflTransGen (fun a b => (b, a) ∈ L0) v x ∨
        Relation.ReflTransGen (fun a b => (b, a) ∈ L0) v a0) ∧
      (∀ v ∈ insert x X, Relation.ReflTransGen (fun a b => (b, a) ∈ L1) v x) := by
    have hX_cut : ∀ S : Finset V, S ⊆ X → S.Nonempty →
        2 ≤ (cutArcs (rev G) (insert x X \ S) S).card + if a0 ∈ S then 1 else 0 := by
      intro S hSX hSne
      have hCne : (univ \ S).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hxX (hSX h)⟩⟩
      have hge := isKArcStrong_iff_cut.mp hS S hSne hCne
      let f0 : Finset (V × V) := if a0 ∈ S then {(a0, b0)} else ∅
      have hsub : cutArcs G S (univ \ S) ⊆ (cutArcs (rev G) (insert x X \ S) S).image Prod.swap ∪ f0 := by
        intro p hp
        rcases mem_cutArcs.mp hp with ⟨h1S, h2, hadj⟩
        have h2nS : p.2 ∉ S := (Finset.mem_sdiff.mp h2).2
        rcases hcov' p.2 with h2x | h2X | h2Y
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.swap,
            mem_cutArcs.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr (Or.inl h2x), h2nS⟩, h1S, hadj⟩,
            Prod.swap_swap p⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.swap,
            mem_cutArcs.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr (Or.inr h2X), h2nS⟩, h1S, hadj⟩,
            Prod.swap_swap p⟩)
        · have hm : p ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨hSX h1S, h2Y, hadj⟩
          rw [hcut_eq, Finset.mem_singleton] at hm
          have ha0S : a0 ∈ S := (Prod.mk.inj hm).1 ▸ h1S
          exact Finset.mem_union_right _ (by simp [f0, ha0S, hm])
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have himg := Finset.card_image_le (f := Prod.swap) (s := cutArcs (rev G) (insert x X \ S) S)
      have hfc : f0.card = if a0 ∈ S then 1 else 0 := by by_cases h : a0 ∈ S <;> simp [f0, h]
      omega
    rcases edmonds_with_virtual_arc (isTournament_rev hT) x a0 X hxX ha0X hX_cut hX_to_x with
        ⟨L0, L1, hd, h0, h1, hr0, hr1⟩ | ⟨L0, L1, as, hasX, hasne, hd, h0, h1, hxas, hr0, hr1⟩
    · obtain ⟨as, has⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha0X]; omega : 0 < (X.erase a0).card)
      rcases Finset.mem_erase.mp has with ⟨hasne, hasX⟩
      exact ⟨L0, L1, as, hasX, hasne, hd, h0, h1,
        reflTransGen_rev (hr0 as (Finset.mem_insert_of_mem hasX)),
        fun v hv => Or.inl (reflTransGen_rev (hr0 v hv)),
        fun v hv => reflTransGen_rev (hr1 v hv)⟩
    · exact ⟨L0, L1, as, hasX, hasne, hd, h0, h1, .single hxas,
        fun v hv => (hr0 v hv).imp reflTransGen_rev reflTransGen_rev,
        fun v hv => reflTransGen_rev (hr1 v hv)⟩
  obtain ⟨R0, R1, bs, hbsY, hbsne, hRdisj, hR0ok, hR1ok, hR0_xbs, hR0_reach, hR1_reach⟩ := hY_res
  obtain ⟨L0, L1, as, hasX, hasne, hLdisj, hL0ok, hL1ok, hL0_asx, hL0_reach, hL1_reach⟩ := hX_res
  -- Pick `b2 ∈ Y \ {b0, bs}` and `a2 ∈ X \ {a0, as}`
  obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by
    have : ((Y.erase b0).erase bs).card = Y.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbsne, hbsY⟩),
        Finset.card_erase_of_mem hb0Y]; omega
    omega : 0 < ((Y.erase b0).erase bs).card)
  rcases Finset.mem_erase.mp hb2 with ⟨hb2s, hb2'⟩
  rcases Finset.mem_erase.mp hb2' with ⟨hb20, hb2Y⟩
  obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (by
    have : ((X.erase a0).erase as).card = X.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hasne, hasX⟩),
        Finset.card_erase_of_mem ha0X]; omega
    omega : 0 < ((X.erase a0).erase as).card)
  rcases Finset.mem_erase.mp ha2 with ⟨ha2s, ha2'⟩
  rcases Finset.mem_erase.mp ha2' with ⟨ha20, ha2X⟩
  obtain ⟨M0, M1, hM0ok, hM1ok, hMdisj, hM0_bsa0, hM0_b0as, hM_out, hM_in⟩ :=
    bipartite_split_caseI Y X b0 bs b2 a0 as a2 hb0Y hbsY hb2Y hbsne.symm hb20.symm hb2s.symm
      ha0X hasX ha2X hasne.symm ha20.symm ha2s.symm
  let P0 : V → V → Prop := fun u v => (u, v) ∈ R0 ∨ (v, u) ∈ L0 ∨ (u = a0 ∧ v = b0) ∨ M0 u v
  let P1 : V → V → Prop := fun u v => (u, v) ∈ R1 ∨ (v, u) ∈ L1 ∨ M1 u v
  have hno_RL : ∀ (R L : Finset (V × V)),
      (∀ p ∈ R, p.1 ∈ insert x Y ∧ p.2 ∈ Y) → (∀ p ∈ L, p.1 ∈ insert x X ∧ p.2 ∈ X) →
      ∀ u v, ¬ ((u, v) ∈ R ∧ (v, u) ∈ L) := by
    intro R L hR hL u v ⟨h1, h2⟩
    rcases Finset.mem_insert.mp (hL (v, u) h2).1 with hvx | hvX
    · exact hxY (hvx ▸ (hR (u, v) h1).2)
    · exact Finset.disjoint_left.mp hdisjXY hvX (hR (u, v) h1).2
  refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
  · rintro u v (h | h | ⟨rfl, rfl⟩ | h)
    · exact (hR0ok _ h).2.2
    · exact (hL0ok _ h).2.2
    · exact hadj0
    · rcases hM0ok u v h with ⟨hu, hv, hne⟩; exact hYX_adj _ hu v hv hne
  · rintro u v (h | h | h)
    · exact (hR1ok _ h).2.2
    · exact (hL1ok _ h).2.2
    · rcases hM1ok u v h with ⟨hu, hv, hne⟩; exact hYX_adj _ hu v hv hne
  · intro u v ⟨h0, h1⟩
    rcases h0 with h0 | h0 | ⟨rfl, rfl⟩ | h0 <;> rcases h1 with h1 | h1 | h1
    · exact Finset.disjoint_left.mp hRdisj h0 h1
    · exact hno_RL R0 L1 (fun p hp => ⟨(hR0ok p hp).1, (hR0ok p hp).2.1⟩)
        (fun p hp => ⟨(hL1ok p hp).1, (hL1ok p hp).2.1⟩) u v ⟨h0, h1⟩
    · exact Finset.disjoint_left.mp hdisjXY (hM1ok _ _ h1).2.1 (hR0ok _ h0).2.1
    · exact hno_RL R1 L0 (fun p hp => ⟨(hR1ok p hp).1, (hR1ok p hp).2.1⟩)
        (fun p hp => ⟨(hL0ok p hp).1, (hL0ok p hp).2.1⟩) u v ⟨h1, h0⟩
    · exact Finset.disjoint_left.mp hLdisj h0 h1
    · exact Finset.disjoint_left.mp hdisjXY (hL0ok _ h0).2.1 (hM1ok _ _ h1).1
    · rcases Finset.mem_insert.mp (hR1ok _ h1).1 with hax | haY
      · exact hxX (hax ▸ ha0X)
      · exact Finset.disjoint_left.mp hdisjXY ha0X haY
    · rcases Finset.mem_insert.mp (hL1ok _ h1).1 with hbx | hbX
      · exact hxY (hbx ▸ hb0Y)
      · exact Finset.disjoint_left.mp hdisjXY hbX hb0Y
    · exact Finset.disjoint_left.mp hdisjXY ha0X (hM1ok _ _ h1).1
    · exact Finset.disjoint_left.mp hdisjXY (hM0ok _ _ h0).2.1 (hR1ok _ h1).2.1
    · exact Finset.disjoint_left.mp hdisjXY (hL1ok _ h1).2.1 (hM0ok _ _ h0).1
    · exact hMdisj u v ⟨h0, h1⟩
  · -- `P0` strong with hub `x`
    have hx_b0 : Relation.ReflTransGen P0 x b0 :=
      ((rtg_mono (Q := P0) hR0_xbs fun _ _ h => Or.inl h).tail (Or.inr (Or.inr (Or.inr hM0_bsa0)))).tail
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have ha0_x : Relation.ReflTransGen P0 a0 x :=
      rtg_head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (rtg_head (Or.inr (Or.inr (Or.inr hM0_b0as)))
        (rtg_mono hL0_asx fun _ _ h => Or.inr (Or.inl h)))
    have hx_Y : ∀ y ∈ Y, Relation.ReflTransGen P0 x y := fun y hyY => by
      rcases hR0_reach y (Finset.mem_insert_of_mem hyY) with h | h
      · exact rtg_mono h fun _ _ hp => Or.inl hp
      · exact hx_b0.trans (rtg_mono h fun _ _ hp => Or.inl hp)
    have hX_x : ∀ a ∈ X, Relation.ReflTransGen P0 a x := fun a haX => by
      rcases hL0_reach a (Finset.mem_insert_of_mem haX) with h | h
      · exact rtg_mono h fun _ _ hp => Or.inr (Or.inl hp)
      · exact (rtg_mono h fun _ _ hp => Or.inr (Or.inl hp)).trans ha0_x
    refine isStrong_of_hub x ?_ ?_
    · intro v
      rcases hcov' v with rfl | hvX | hvY
      · exact .refl
      · obtain ⟨b, hbY, hMb⟩ := (hM_in v hvX).1
        exact (hx_Y b hbY).tail (Or.inr (Or.inr (Or.inr hMb)))
      · exact hx_Y v hvY
    · intro v
      rcases hcov' v with rfl | hvX | hvY
      · exact .refl
      · exact hX_x v hvX
      · obtain ⟨a, haX, hMa⟩ := (hM_out v hvY).1
        exact rtg_head (Or.inr (Or.inr (Or.inr hMa))) (hX_x a haX)
  · -- `P1` strong with hub `x`
    refine isStrong_of_hub x ?_ ?_
    · intro v
      rcases hcov' v with rfl | hvX | hvY
      · exact .refl
      · obtain ⟨b, hbY, hMb⟩ := (hM_in v hvX).2
        exact (rtg_mono (hR1_reach b (Finset.mem_insert_of_mem hbY)) fun _ _ hp => Or.inl hp).tail
          (Or.inr (Or.inr hMb))
      · exact rtg_mono (hR1_reach v (Finset.mem_insert_of_mem hvY)) fun _ _ hp => Or.inl hp
    · intro v
      rcases hcov' v with rfl | hvX | hvY
      · exact .refl
      · exact rtg_mono (hL1_reach v (Finset.mem_insert_of_mem hvX)) fun _ _ hp => Or.inr (Or.inl hp)
      · obtain ⟨a, haX, hMa⟩ := (hM_out v hvY).2
        exact rtg_head (Or.inr (Or.inr hMa)) (rtg_mono (hL1_reach a (Finset.mem_insert_of_mem haX)) fun _ _ hp => Or.inr (Or.inl hp))

/-- Subcase 4B: `|X| = 2`, `|Y| ≥ 4`, and `d⁺_G(b0) ≥ 3`. -/
private lemma decomp_caseI_24 {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (hcard : 7 ≤ Fintype.card V)
    (x a0 b0 : V) (X Y : Finset V)
    (hxX : x ∉ X) (hxY : x ∉ Y) (hdisjXY : Disjoint X Y) (hcov : insert x (X ∪ Y) = univ)
    (ha0X : a0 ∈ X) (hb0Y : b0 ∈ Y) (hadj0 : G.Adj a0 b0)
    (hcut_eq : cutArcs G X Y = {(a0, b0)})
    (hX2 : X.card = 2) (hY4 : 4 ≤ Y.card)
    (hX_to_x : 2 ≤ (X.filter (fun a => G.Adj a x)).card)
    (hx_to_Y : 2 ≤ (Y.filter (fun b => G.Adj x b)).card)
    (hb0_deg3 : 3 ≤ (outNbrs G b0).card) :
    HasStrongDecomp G := by
  classical
  have hcov' : ∀ v : V, v = x ∨ v ∈ X ∨ v ∈ Y := fun v => by
    have hv : v ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ v
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Or.inl rfl
    · rcases Finset.mem_union.mp hv' with hvX | hvY
      · exact Or.inr (Or.inl hvX)
      · exact Or.inr (Or.inr hvY)
  have hcard_er : (X.erase a0).card = 1 := by rw [Finset.card_erase_of_mem ha0X, hX2]
  obtain ⟨as, haseq⟩ := Finset.card_eq_one.mp hcard_er
  have has_mem : as ∈ X.erase a0 := haseq ▸ Finset.mem_singleton_self as
  rcases Finset.mem_erase.mp has_mem with ⟨has_ne, hasX⟩
  have hXeq : X = {as, a0} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hasX (Finset.singleton_subset_iff.mpr ha0X))
    (by rw [hX2, Finset.card_pair has_ne])).symm
  have hall_Xx : ∀ a ∈ X, G.Adj a x := by
    have hsub : X.filter (fun a => G.Adj a x) = X := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset _ _) (by omega)
    intro a ha; have ha' : a ∈ X.filter (fun a => G.Adj a x) := hsub.symm ▸ ha; exact (Finset.mem_filter.mp ha').2
  have has_x : G.Adj as x := hall_Xx as hasX
  have ha0_x : G.Adj a0 x := hall_Xx a0 ha0X
  have hYX_adj : ∀ b ∈ Y, ∀ a ∈ X, ¬ (b = b0 ∧ a = a0) → G.Adj b a := by
    intro b hb a ha hne
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisjXY ha (h ▸ hb)
    refine (tour_adj_or hT hab).resolve_left fun h => ?_
    have hm : (a, b) ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨ha, hb, h⟩
    rw [hcut_eq, Finset.mem_singleton] at hm
    exact hne ⟨(Prod.mk.inj hm).2, (Prod.mk.inj hm).1⟩
  have has_a0 : G.Adj as a0 := by
    -- `as` has 0 arcs to `Y` and `d⁺(as) ≥ 2` (since `as → x` is only 1 arc), so `as → a0`!
    have hdeg2 := outDeg_ge_of_kArcStrong hT hS (by omega) as
    refine (tour_adj_or hT has_ne).resolve_right fun h => ?_
    have hsub : outNbrs G as ⊆ {x} := by
      intro w hw
      have hadj := mem_outNbrs.mp hw
      rcases hcov' w with rfl | hwX | hwY
      · exact Finset.mem_singleton_self _
      · rw [hXeq] at hwX
        rcases Finset.mem_insert.mp hwX with rfl | hw'
        · exact absurd hadj (hT.1 w)
        · rw [Finset.mem_singleton.mp hw'] at hadj; exact absurd hadj (tour_not_symm hT h)
      · exact absurd hadj (tour_not_symm hT (hYX_adj w hwY as hasX (fun h' => has_ne h'.2)))
    have := Finset.card_le_card hsub; simp at this; omega
  have hY_cut : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      2 ≤ (cutArcs G (insert x Y \ S) S).card + if b0 ∈ S then 1 else 0 := by
    intro S hSY hSne
    have hCne : (univ \ S).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hxY (hSY h)⟩⟩
    have hge := isKArcStrong_iff_cut.mp hS (univ \ S) hCne (by
      obtain ⟨s, hs⟩ := hSne
      exact ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hs⟩⟩)
    let f0 : Finset (V × V) := if b0 ∈ S then {(a0, b0)} else ∅
    have hsub : cutArcs G (univ \ S) (univ \ (univ \ S)) ⊆ cutArcs G (insert x Y \ S) S ∪ f0 := by
      intro p hp
      rcases mem_cutArcs.mp hp with ⟨h1, h2, hadj⟩
      have h1nS : p.1 ∉ S := (Finset.mem_sdiff.mp h1).2
      have h2S : p.2 ∈ S := by have := (Finset.mem_sdiff.mp h2).2; simp at this; exact this
      rcases hcov' p.1 with h1x | h1X | h1Y
      · exact Finset.mem_union_left _ (mem_cutArcs.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr (Or.inl h1x), h1nS⟩, h2S, hadj⟩)
      · have hm : p ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨h1X, hSY h2S, hadj⟩
        rw [hcut_eq, Finset.mem_singleton] at hm
        have hb0S : b0 ∈ S := (Prod.mk.inj hm).2 ▸ h2S
        exact Finset.mem_union_right _ (by simp [f0, hb0S, hm])
      · exact Finset.mem_union_left _ (mem_cutArcs.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr (Or.inr h1Y), h1nS⟩, h2S, hadj⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hfc : f0.card = if b0 ∈ S then 1 else 0 := by by_cases h : b0 ∈ S <;> simp [f0, h]
    omega
  -- Notice `b0` has at least 2 out-neighbors in `(Y \ {b0}) ∪ {x}` (since in `X`, `b0` only beats `as`)
  have hb0_out_Y : 2 ≤ ((insert x (Y.erase b0)).filter (fun w => G.Adj b0 w)).card := by
    have hsub : outNbrs G b0 ⊆ insert as ((insert x (Y.erase b0)).filter (fun w => G.Adj b0 w)) := by
      intro w hw
      have hadj := mem_outNbrs.mp hw
      rcases hcov' w with rfl | hwX | hwY
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hadj⟩)
      · rw [hXeq] at hwX
        rcases Finset.mem_insert.mp hwX with rfl | hw'
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp hw'] at hadj; exact absurd hadj (tour_not_symm hT hadj0)
      · have hwb0 : w ≠ b0 := fun h => hT.1 b0 (h ▸ hadj)
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwb0, hwY⟩), hadj⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  have has_ne_x : as ≠ x := fun h => hxX (h ▸ hasX)
  have ha0_ne_x : a0 ≠ x := fun h => hxX (h ▸ ha0X)
  rcases edmonds_with_virtual_arc hT x b0 Y hxY hb0Y hY_cut hx_to_Y with
      ⟨R0, R1, hRdisj, hR0ok, hR1ok, hR0_reach, hR1_reach⟩ |
      ⟨R0, R1, bs, hbsY, hbsne, hRdisj, hR0ok, hR1ok, hxbs, hR0_reach, hR1_reach⟩
  · -- Outcome 1: both `R0, R1` are real out-branchings of `insert x Y` from `x`
    by_cases hb0_has_R1 : ∃ z ∈ Y, z ≠ b0 ∧ (b0, z) ∈ R1
    · obtain ⟨z, hzY, hzb0, hb0z⟩ := hb0_has_R1
      -- Pick `y1 ∈ Y \ {b0, z}` (exists since `|Y| ≥ 4`) and `y2 ∈ Y \ {b0, y1}`
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by
        have : ((Y.erase b0).erase z).card = Y.card - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzb0, hzY⟩),
            Finset.card_erase_of_mem hb0Y]; omega
        omega : 0 < ((Y.erase b0).erase z).card)
      rcases Finset.mem_erase.mp hy1 with ⟨hy1z, hy1'⟩
      rcases Finset.mem_erase.mp hy1' with ⟨hy1b0, hy1Y⟩
      let P0 : V → V → Prop := fun u v =>
        (u, v) ∈ R0 ∨ (u = as ∧ v = a0) ∨ (u = a0 ∧ v = x) ∨
        (u = b0 ∧ v = as) ∨ (u = y1 ∧ v = as) ∨ (u ∈ Y ∧ u ≠ b0 ∧ u ≠ y1 ∧ v = a0)
      let P1 : V → V → Prop := fun u v =>
        (u, v) ∈ R1 ∨ (u = as ∧ v = x) ∨ (u = a0 ∧ v = b0) ∨
        (u = y1 ∧ v = a0) ∨ (u ∈ Y ∧ u ≠ b0 ∧ u ≠ y1 ∧ v = as)
      refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
      · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu, hb, _, hv_eq⟩)
        · exact (hR0ok _ h).2.2
        · rw [hu_eq, hv_eq]; exact has_a0
        · rw [hu_eq, hv_eq]; exact ha0_x
        · rw [hu_eq, hv_eq]; exact hYX_adj b0 hb0Y as hasX (fun h => has_ne h.2)
        · rw [hu_eq, hv_eq]; exact hYX_adj y1 hy1Y as hasX (fun h => has_ne h.2)
        · rw [hv_eq]; exact hYX_adj _ hu a0 ha0X (fun h => hb h.1)
      · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu, _, _, hv_eq⟩)
        · exact (hR1ok _ h).2.2
        · rw [hu_eq, hv_eq]; exact has_x
        · rw [hu_eq, hv_eq]; exact hadj0
        · rw [hu_eq, hv_eq]; exact hYX_adj y1 hy1Y a0 ha0X (fun h => hy1b0 h.1)
        · rw [hv_eq]; exact hYX_adj _ hu as hasX (fun h => has_ne h.2)
      · intro u v ⟨h0, h1⟩
        have hnotX : ∀ p ∈ R0, p.1 ∉ X ∧ p.2 ∉ X := fun p hp =>
          ⟨fun h => (Finset.mem_insert.mp (hR0ok p hp).1).elim (fun hx => hxX (hx ▸ h))
            (Finset.disjoint_left.mp hdisjXY h), fun h => Finset.disjoint_left.mp hdisjXY h (hR0ok p hp).2.1⟩
        have hnotX1 : ∀ p ∈ R1, p.1 ∉ X ∧ p.2 ∉ X := fun p hp =>
          ⟨fun h => (Finset.mem_insert.mp (hR1ok p hp).1).elim (fun hx => hxX (hx ▸ h))
            (Finset.disjoint_left.mp hdisjXY h), fun h => Finset.disjoint_left.mp hdisjXY h (hR1ok p hp).2.1⟩
        have hXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisjXY ha (h ▸ hb)
        rcases h0 with h0 | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hb0', hy0', hv0⟩
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨_, _, _, hv1⟩
          · exact Finset.disjoint_left.mp hRdisj h0 h1
          · exact (hnotX _ h0).1 (hu1 ▸ hasX)
          · exact (hnotX _ h0).1 (hu1 ▸ ha0X)
          · exact (hnotX _ h0).2 (hv1 ▸ ha0X)
          · exact (hnotX _ h0).2 (hv1 ▸ hasX)
        · rcases h1 with h1 | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _, _, _⟩
          · exact (hnotX1 _ h1).1 (hu0 ▸ hasX)
          · exact ha0_ne_x (hv0.symm.trans hv1)
          · exact has_ne (hu0.symm.trans hu1)
          · exact hXY as hasX y1 hy1Y (hu0.symm.trans hu1)
          · exact hXY as hasX u hu1 hu0.symm
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _, _, _⟩
          · exact (hnotX1 _ h1).1 (hu0 ▸ ha0X)
          · exact has_ne.symm (hu0.symm.trans hu1)
          · exact hxY ((hv0.symm.trans hv1) ▸ hb0Y)
          · exact hXY a0 ha0X y1 hy1Y (hu0.symm.trans hu1)
          · exact hXY a0 ha0X u hu1 hu0.symm
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hb1', _, _⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ hasX)
          · exact hXY as hasX b0 hb0Y (hu1.symm.trans hu0)
          · exact hXY a0 ha0X b0 hb0Y (hu1.symm.trans hu0)
          · exact hy1b0 (hu1.symm.trans hu0)
          · exact hb1' hu0
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨_, _, hy1', _⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ hasX)
          · exact hXY as hasX y1 hy1Y (hu1.symm.trans hu0)
          · exact hXY a0 ha0X y1 hy1Y (hu1.symm.trans hu0)
          · exact has_ne (hv0.symm.trans hv1)
          · exact hy1' hu0
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, _, _, hv1⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ ha0X)
          · exact hXY as hasX u hu0 hu1.symm
          · exact hXY a0 ha0X u hu0 hu1.symm
          · exact hy0' hu1
          · exact has_ne.symm (hv0.symm.trans hv1)
      · -- `P0` strong with hub `x`
        refine isStrong_of_hub x ?_ ?_
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact (rtg_mono (hR0_reach b0 (Finset.mem_insert_of_mem hb0Y)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            · rw [Finset.mem_singleton.mp hv']
              exact ((rtg_mono (Q := P0) (hR0_reach b0 (Finset.mem_insert_of_mem hb0Y)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))).tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact rtg_mono (hR0_reach v (Finset.mem_insert_of_mem hvY)) fun _ _ h => Or.inl h
        · intro v
          have ha0x' : Relation.ReflTransGen P0 a0 x := .single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          have hasx' : Relation.ReflTransGen P0 as x :=
            rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) ha0x'
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact hasx'
            · rw [Finset.mem_singleton.mp hv']; exact ha0x'
          · by_cases hb : v = b0
            · subst hb; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hasx'
            · by_cases hy : v = y1
              · subst hy; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hasx'
              · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvY, hb, hy, rfl⟩))))) ha0x'
      · -- `P1` strong with hub `x`
        refine isStrong_of_hub x ?_ ?_
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact (rtg_mono (hR1_reach z (Finset.mem_insert_of_mem hzY)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨hzY, hzb0, hy1z.symm, rfl⟩))))
            · rw [Finset.mem_singleton.mp hv']
              exact (rtg_mono (hR1_reach y1 (Finset.mem_insert_of_mem hy1Y)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          · exact rtg_mono (hR1_reach v (Finset.mem_insert_of_mem hvY)) fun _ _ h => Or.inl h
        · have hasx' : Relation.ReflTransGen P1 as x := .single (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have hz_x : Relation.ReflTransGen P1 z x :=
            rtg_head (Or.inr (Or.inr (Or.inr (Or.inr ⟨hzY, hzb0, hy1z.symm, rfl⟩)))) hasx'
          have hb0_x : Relation.ReflTransGen P1 b0 x :=
            rtg_head (Or.inl hb0z) hz_x
          have ha0_x' : Relation.ReflTransGen P1 a0 x :=
            rtg_head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hb0_x
          intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact hasx'
            · rw [Finset.mem_singleton.mp hv']; exact ha0_x'
          · by_cases hb : v = b0
            · subst hb; exact hb0_x
            · by_cases hy : v = y1
              · subst hy; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) ha0_x'
              · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvY, hb, hy, rfl⟩)))) hasx'
    · -- `b0` has NO out-arc in `R1`! Pick any out-neighbor `z1 ∈ (Y \ {b0}) ∪ {x}` of `b0`!
      have hb0_noR1 : ∀ w, (b0, w) ∉ R1 := by
        intro w hm
        have hok := hR1ok (b0, w) hm
        have hne : w ≠ b0 := fun h => hT.1 b0 (h ▸ hok.2.2)
        exact hb0_has_R1 ⟨w, hok.2.1, hne, hm⟩
      obtain ⟨z1, hz1f⟩ := Finset.card_pos.mp (by omega : 0 < ((insert x (Y.erase b0)).filter (fun w => G.Adj b0 w)).card)
      rcases Finset.mem_filter.mp hz1f with ⟨hz1_mem, hadj_b0z1⟩
      have h2er : 2 ≤ (Y.erase b0).card := by rw [Finset.card_erase_of_mem hb0Y]; omega
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := exists_distinct_two h2er
      rcases Finset.mem_erase.mp hy1 with ⟨hy1b0, hy1Y⟩
      rcases Finset.mem_erase.mp hy2 with ⟨hy2b0, hy2Y⟩
      let P0 : V → V → Prop := fun u v =>
        (u, v) ∈ R0 ∨ (u = b0 ∧ v = z1) ∨ (u = as ∧ v = a0) ∨ (u = a0 ∧ v = x) ∨
        (u = y1 ∧ v = as) ∨ (u ∈ Y ∧ u ≠ b0 ∧ u ≠ y1 ∧ v = a0)
      let P1 : V → V → Prop := fun u v =>
        (u, v) ∈ R1 ∨ (u = as ∧ v = x) ∨ (u = a0 ∧ v = b0) ∨
        (u = b0 ∧ v = as) ∨ (u = y1 ∧ v = a0) ∨ (u ∈ Y ∧ u ≠ b0 ∧ u ≠ y1 ∧ v = as)
      refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
      · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu, hb, _, hv_eq⟩)
        · exact (hR0ok _ h).2.2
        · rw [hu_eq, hv_eq]; exact hadj_b0z1
        · rw [hu_eq, hv_eq]; exact has_a0
        · rw [hu_eq, hv_eq]; exact ha0_x
        · rw [hu_eq, hv_eq]; exact hYX_adj y1 hy1Y as hasX (fun h => has_ne h.2)
        · rw [hv_eq]; exact hYX_adj _ hu a0 ha0X (fun h => hb h.1)
      · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu, _, _, hv_eq⟩)
        · exact (hR1ok _ h).2.2
        · rw [hu_eq, hv_eq]; exact has_x
        · rw [hu_eq, hv_eq]; exact hadj0
        · rw [hu_eq, hv_eq]; exact hYX_adj b0 hb0Y as hasX (fun h => has_ne h.2)
        · rw [hu_eq, hv_eq]; exact hYX_adj y1 hy1Y a0 ha0X (fun h => hy1b0 h.1)
        · rw [hv_eq]; exact hYX_adj _ hu as hasX (fun h => has_ne h.2)
      · intro u v ⟨h0, h1⟩
        have hz1_notX : z1 ∉ X := by
          rcases Finset.mem_insert.mp hz1_mem with rfl | hz1'
          · exact hxX
          · exact fun h => Finset.disjoint_left.mp hdisjXY h (Finset.mem_of_mem_erase hz1')
        have hnotX : ∀ p ∈ R0, p.1 ∉ X ∧ p.2 ∉ X := fun p hp =>
          ⟨fun h => (Finset.mem_insert.mp (hR0ok p hp).1).elim (fun hx => hxX (hx ▸ h))
            (Finset.disjoint_left.mp hdisjXY h), fun h => Finset.disjoint_left.mp hdisjXY h (hR0ok p hp).2.1⟩
        have hnotX1 : ∀ p ∈ R1, p.1 ∉ X ∧ p.2 ∉ X := fun p hp =>
          ⟨fun h => (Finset.mem_insert.mp (hR1ok p hp).1).elim (fun hx => hxX (hx ▸ h))
            (Finset.disjoint_left.mp hdisjXY h), fun h => Finset.disjoint_left.mp hdisjXY h (hR1ok p hp).2.1⟩
        have hXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisjXY ha (h ▸ hb)
        rcases h0 with h0 | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hb0', hy0', hv0⟩
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨_, hv1⟩ | ⟨_, _, _, hv1⟩
          · exact Finset.disjoint_left.mp hRdisj h0 h1
          · exact (hnotX _ h0).1 (hu1 ▸ hasX)
          · exact (hnotX _ h0).1 (hu1 ▸ ha0X)
          · exact (hnotX _ h0).2 (hv1 ▸ hasX)
          · exact (hnotX _ h0).2 (hv1 ▸ ha0X)
          · exact (hnotX _ h0).2 (hv1 ▸ hasX)
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨_, hb1', _, _⟩
          · rw [hu0, hv0] at h1; exact hb0_noR1 z1 h1
          · exact hXY as hasX b0 hb0Y (hu1.symm.trans hu0)
          · exact hXY a0 ha0X b0 hb0Y (hu1.symm.trans hu0)
          · exact hz1_notX ((hv0.symm.trans hv1) ▸ hasX)
          · exact hy1b0 (hu1.symm.trans hu0)
          · exact hb1' hu0
        · rcases h1 with h1 | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _, _, _⟩
          · exact (hnotX1 _ h1).1 (hu0 ▸ hasX)
          · exact ha0_ne_x (hv0.symm.trans hv1)
          · exact has_ne (hu0.symm.trans hu1)
          · exact hXY as hasX b0 hb0Y (hu0.symm.trans hu1)
          · exact hXY as hasX y1 hy1Y (hu0.symm.trans hu1)
          · exact hXY as hasX u hu1 hu0.symm
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _, _, _⟩
          · exact (hnotX1 _ h1).1 (hu0 ▸ ha0X)
          · exact has_ne.symm (hu0.symm.trans hu1)
          · exact hxY ((hv0.symm.trans hv1) ▸ hb0Y)
          · exact hXY a0 ha0X b0 hb0Y (hu0.symm.trans hu1)
          · exact hXY a0 ha0X y1 hy1Y (hu0.symm.trans hu1)
          · exact hXY a0 ha0X u hu1 hu0.symm
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨_, _, hy1', _⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ hasX)
          · exact hXY as hasX y1 hy1Y (hu1.symm.trans hu0)
          · exact hXY a0 ha0X y1 hy1Y (hu1.symm.trans hu0)
          · exact hy1b0 (hu0.symm.trans hu1)
          · exact has_ne (hv0.symm.trans hv1)
          · exact hy1' hu0
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, _, _, hv1⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ ha0X)
          · exact hXY as hasX u hu0 hu1.symm
          · exact hXY a0 ha0X u hu0 hu1.symm
          · exact hb0' hu1
          · exact hy0' hu1
          · exact has_ne.symm (hv0.symm.trans hv1)
      · -- `P0` strong with hub `x`
        refine isStrong_of_hub x ?_ ?_
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact (rtg_mono (hR0_reach y1 (Finset.mem_insert_of_mem hy1Y)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
            · rw [Finset.mem_singleton.mp hv']
              exact ((rtg_mono (Q := P0) (hR0_reach y1 (Finset.mem_insert_of_mem hy1Y)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact rtg_mono (hR0_reach v (Finset.mem_insert_of_mem hvY)) fun _ _ h => Or.inl h
        · have ha0x' : Relation.ReflTransGen P0 a0 x := .single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          have hasx' : Relation.ReflTransGen P0 as x :=
            rtg_head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ha0x'
          have hY_ne_b0 : ∀ w ∈ Y, w ≠ b0 → Relation.ReflTransGen P0 w x := fun w hwY hwb0 => by
            by_cases hy : w = y1
            · subst hy; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hasx'
            · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hwY, hwb0, hy, rfl⟩))))) ha0x'
          intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact hasx'
            · rw [Finset.mem_singleton.mp hv']; exact ha0x'
          · by_cases hb : v = b0
            · subst hb
              have hz1_x : Relation.ReflTransGen P0 z1 x := by
                rcases Finset.mem_insert.mp hz1_mem with rfl | hz1'
                · exact .refl
                · rcases Finset.mem_erase.mp hz1' with ⟨hne, hzY⟩
                  exact hY_ne_b0 z1 hzY hne
              exact rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) hz1_x
            · exact hY_ne_b0 v hvY hb
      · -- `P1` strong with hub `x`
        refine isStrong_of_hub x ?_ ?_
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact (rtg_mono (hR1_reach y2 (Finset.mem_insert_of_mem hy2Y)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy2Y, hy2b0, hy12.symm, rfl⟩)))))
            · rw [Finset.mem_singleton.mp hv']
              exact (rtg_mono (hR1_reach y1 (Finset.mem_insert_of_mem hy1Y)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
          · exact rtg_mono (hR1_reach v (Finset.mem_insert_of_mem hvY)) fun _ _ h => Or.inl h
        · have hasx' : Relation.ReflTransGen P1 as x := .single (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have hb0x' : Relation.ReflTransGen P1 b0 x :=
            rtg_head (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hasx'
          have ha0x' : Relation.ReflTransGen P1 a0 x :=
            rtg_head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hb0x'
          intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact hasx'
            · rw [Finset.mem_singleton.mp hv']; exact ha0x'
          · by_cases hb : v = b0
            · subst hb; exact hb0x'
            · by_cases hy : v = y1
              · subst hy; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) ha0x'
              · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvY, hb, hy, rfl⟩))))) hasx'
  · -- Outcome 2: `R1` real, `(x, bs) ∈ R0` (`bs ∈ Y \ {b0}`), every `y ∈ Y` reachable from `x` or `b0` in `R0`
    -- Pick a witness `y2 ∈ Y \ {b0, bs}` (exists since `|Y| ≥ 4`)
    obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by
      have : ((Y.erase b0).erase bs).card = Y.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbsne, hbsY⟩),
          Finset.card_erase_of_mem hb0Y]; omega
      omega : 0 < ((Y.erase b0).erase bs).card)
    rcases Finset.mem_erase.mp hy2 with ⟨hy2bs, hy2'⟩
    rcases Finset.mem_erase.mp hy2' with ⟨hy2b0, hy2Y⟩
    -- Either `b0` has an out-arc `(b0, z) ∈ R1`, OR `b0` has an out-neighbor `z ∈ (Y \ {b0, bs}) ∪ {x}`!
    -- Unify the `b0` handling into one choice: `b0` goes to `as` in `D0` (and uses `R1` or free `(b0, z)` in `D1`),
    -- OR `(b0, z) ∈ R0` (so `b0` goes to `as` in `D1` and uses `(b0, z)` in `D0`)!
    have hb0_choice :
        (∃ z : V, (z = x ∨ (z ∈ Y ∧ z ≠ b0 ∧ z ≠ bs)) ∧ (b0, z) ∈ R0) ∨
        (∃ z : V, (z = x ∨ (z ∈ Y ∧ z ≠ b0)) ∧ G.Adj b0 z ∧ (b0, z) ∉ R0) := by
      by_cases h1 : ∃ z ∈ Y, z ≠ b0 ∧ (b0, z) ∈ R1
      · obtain ⟨z, hzY, hzb0, hzR1⟩ := h1
        exact Or.inr ⟨z, Or.inr ⟨hzY, hzb0⟩, (hR1ok _ hzR1).2.2,
          Finset.disjoint_left.mp hRdisj.symm hzR1⟩
      · -- `b0` has ≥ 2 out-neighbors in `insert x (Y.erase b0)`, so ≥ 1 is `≠ bs`!
        have hpos : 0 < (((insert x (Y.erase b0)).filter (fun w => G.Adj b0 w)).erase bs).card := by
          have := Finset.pred_card_le_card_erase (s := (insert x (Y.erase b0)).filter (fun w => G.Adj b0 w)) (a := bs)
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_erase.mp hz with ⟨hzbs, hzf⟩
        rcases Finset.mem_filter.mp hzf with ⟨hzmem, hadj_b0z⟩
        have hzloc : z = x ∨ (z ∈ Y ∧ z ≠ b0 ∧ z ≠ bs) := by
          rcases Finset.mem_insert.mp hzmem with rfl | hz'
          · exact Or.inl rfl
          · rcases Finset.mem_erase.mp hz' with ⟨hzb0, hzY⟩
            exact Or.inr ⟨hzY, hzb0, hzbs⟩
        by_cases hR0z : (b0, z) ∈ R0
        · exact Or.inl ⟨z, hzloc, hR0z⟩
        · exact Or.inr ⟨z, hzloc.imp id (fun h => ⟨h.1, h.2.1⟩), hadj_b0z, hR0z⟩
    rcases hb0_choice with ⟨z, hzloc, hb0z_R0⟩ | ⟨z, hzloc, hadj_b0z, hb0z_notR0⟩
    · -- Branch 2a: `(b0, z) ∈ R0` with `z ∈ (Y \ {b0, bs}) ∪ {x}` -> put `(b0, as) ∈ P1`!
      let P0 : V → V → Prop := fun u v =>
        (u, v) ∈ R0 ∨ (u = as ∧ v = x) ∨ (u = a0 ∧ v = b0) ∨
        (u = bs ∧ v = a0) ∨ (u ∈ Y ∧ u ≠ b0 ∧ u ≠ bs ∧ v = as)
      let P1 : V → V → Prop := fun u v =>
        (u, v) ∈ R1 ∨ (u = as ∧ v = a0) ∨ (u = a0 ∧ v = x) ∨
        (u = bs ∧ v = as) ∨ (u = b0 ∧ v = as) ∨ (u ∈ Y ∧ u ≠ b0 ∧ u ≠ bs ∧ v = a0)
      refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
      · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu, _, _, hv_eq⟩)
        · exact (hR0ok _ h).2.2
        · rw [hu_eq, hv_eq]; exact has_x
        · rw [hu_eq, hv_eq]; exact hadj0
        · rw [hu_eq, hv_eq]; exact hYX_adj bs hbsY a0 ha0X (fun h => hbsne h.1)
        · rw [hv_eq]; exact hYX_adj _ hu as hasX (fun h => has_ne h.2)
      · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu, hb, _, hv_eq⟩)
        · exact (hR1ok _ h).2.2
        · rw [hu_eq, hv_eq]; exact has_a0
        · rw [hu_eq, hv_eq]; exact ha0_x
        · rw [hu_eq, hv_eq]; exact hYX_adj bs hbsY as hasX (fun h => has_ne h.2)
        · rw [hu_eq, hv_eq]; exact hYX_adj b0 hb0Y as hasX (fun h => has_ne h.2)
        · rw [hv_eq]; exact hYX_adj _ hu a0 ha0X (fun h => hb h.1)
      · intro u v ⟨h0, h1⟩
        have hnotX : ∀ p ∈ R0, p.1 ∉ X ∧ p.2 ∉ X := fun p hp =>
          ⟨fun h => (Finset.mem_insert.mp (hR0ok p hp).1).elim (fun hx => hxX (hx ▸ h))
            (Finset.disjoint_left.mp hdisjXY h), fun h => Finset.disjoint_left.mp hdisjXY h (hR0ok p hp).2.1⟩
        have hnotX1 : ∀ p ∈ R1, p.1 ∉ X ∧ p.2 ∉ X := fun p hp =>
          ⟨fun h => (Finset.mem_insert.mp (hR1ok p hp).1).elim (fun hx => hxX (hx ▸ h))
            (Finset.disjoint_left.mp hdisjXY h), fun h => Finset.disjoint_left.mp hdisjXY h (hR1ok p hp).2.1⟩
        have hXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisjXY ha (h ▸ hb)
        rcases h0 with h0 | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hb0', hbs', hv0⟩
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨_, hv1⟩ | ⟨_, _, _, hv1⟩
          · exact Finset.disjoint_left.mp hRdisj h0 h1
          · exact (hnotX _ h0).1 (hu1 ▸ hasX)
          · exact (hnotX _ h0).1 (hu1 ▸ ha0X)
          · exact (hnotX _ h0).2 (hv1 ▸ hasX)
          · exact (hnotX _ h0).2 (hv1 ▸ hasX)
          · exact (hnotX _ h0).2 (hv1 ▸ ha0X)
        · rcases h1 with h1 | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _, _, _⟩
          · exact (hnotX1 _ h1).1 (hu0 ▸ hasX)
          · exact ha0_ne_x.symm (hv0.symm.trans hv1)
          · exact has_ne (hu0.symm.trans hu1)
          · exact hXY as hasX bs hbsY (hu0.symm.trans hu1)
          · exact hXY as hasX b0 hb0Y (hu0.symm.trans hu1)
          · exact hXY as hasX u hu1 hu0.symm
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _, _, _⟩
          · exact (hnotX1 _ h1).1 (hu0 ▸ ha0X)
          · exact has_ne.symm (hu0.symm.trans hu1)
          · exact hxY ((hv1.symm.trans hv0) ▸ hb0Y)
          · exact hXY a0 ha0X bs hbsY (hu0.symm.trans hu1)
          · exact hXY a0 ha0X b0 hb0Y (hu0.symm.trans hu1)
          · exact hXY a0 ha0X u hu1 hu0.symm
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨_, _, hbs1', _⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ ha0X)
          · exact hXY as hasX bs hbsY (hu1.symm.trans hu0)
          · exact hXY a0 ha0X bs hbsY (hu1.symm.trans hu0)
          · exact has_ne.symm (hv0.symm.trans hv1)
          · exact hbsne (hu0.symm.trans hu1)
          · exact hbs1' hu0
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, _, _, hv1⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ hasX)
          · exact hXY as hasX u hu0 hu1.symm
          · exact hXY a0 ha0X u hu0 hu1.symm
          · exact hbs' hu1
          · exact hb0' hu1
          · exact has_ne (hv0.symm.trans hv1)
      · -- `P0` strong with hub `x`
        have hx_a0 : Relation.ReflTransGen P0 x a0 :=
          rtg_head (Or.inl hxbs) (rtg1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have hx_b0 : Relation.ReflTransGen P0 x b0 := hx_a0.tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hx_Y : ∀ y ∈ Y, Relation.ReflTransGen P0 x y := fun y hyY => by
          rcases hR0_reach y (Finset.mem_insert_of_mem hyY) with h | h
          · exact rtg_mono h fun _ _ hp => Or.inl hp
          · exact hx_b0.trans (rtg_mono h fun _ _ hp => Or.inl hp)
        have hasx' : Relation.ReflTransGen P0 as x := .single (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hY_rest_x : ∀ y ∈ Y, y ≠ b0 → y ≠ bs → Relation.ReflTransGen P0 y x := fun y hy h1 h2 =>
          rtg_head (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy, h1, h2, rfl⟩)))) hasx'
        have hb0_x : Relation.ReflTransGen P0 b0 x := by
          have hz_x : Relation.ReflTransGen P0 z x := by
            rcases hzloc with rfl | ⟨hzY, h1, h2⟩
            · exact .refl
            · exact hY_rest_x z hzY h1 h2
          exact rtg_head (Or.inl hb0z_R0) hz_x
        have ha0_x' : Relation.ReflTransGen P0 a0 x :=
          rtg_head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hb0_x
        refine isStrong_of_hub x ?_ ?_
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact (hx_Y y2 hy2Y).tail (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy2Y, hy2b0, hy2bs, rfl⟩))))
            · rw [Finset.mem_singleton.mp hv']; exact hx_a0
          · exact hx_Y v hvY
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact hasx'
            · rw [Finset.mem_singleton.mp hv']; exact ha0_x'
          · by_cases hb : v = b0
            · subst hb; exact hb0_x
            · by_cases hs : v = bs
              · subst hs; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) ha0_x'
              · exact hY_rest_x v hvY hb hs
      · -- `P1` strong with hub `x`
        refine isStrong_of_hub x ?_ ?_
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact (rtg_mono (hR1_reach bs (Finset.mem_insert_of_mem hbsY)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            · rw [Finset.mem_singleton.mp hv']
              exact (rtg_mono (hR1_reach y2 (Finset.mem_insert_of_mem hy2Y)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy2Y, hy2b0, hy2bs, rfl⟩)))))
          · exact rtg_mono (hR1_reach v (Finset.mem_insert_of_mem hvY)) fun _ _ h => Or.inl h
        · have ha0x' : Relation.ReflTransGen P1 a0 x := .single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          have hasx' : Relation.ReflTransGen P1 as x :=
            rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) ha0x'
          intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact hasx'
            · rw [Finset.mem_singleton.mp hv']; exact ha0x'
          · by_cases hb : v = b0
            · subst hb; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hasx'
            · by_cases hs : v = bs
              · subst hs; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hasx'
              · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvY, hb, hs, rfl⟩))))) ha0x'
    · -- Branch 2b: `(b0, z) ∉ R0` with `z ∈ (Y \ {b0}) ∪ {x}` -> put `(b0, as) ∈ P0` and `(b0, z) ∈ P1`!
      let P0 : V → V → Prop := fun u v =>
        (u, v) ∈ R0 ∨ (u = as ∧ v = x) ∨ (u = a0 ∧ v = b0) ∨
        (u = bs ∧ v = a0) ∨ (u = b0 ∧ v = as) ∨ (u ∈ Y ∧ u ≠ b0 ∧ u ≠ bs ∧ v = as)
      let P1 : V → V → Prop := fun u v =>
        (u, v) ∈ R1 ∨ (u = b0 ∧ v = z) ∨ (u = as ∧ v = a0) ∨ (u = a0 ∧ v = x) ∨
        (u = bs ∧ v = as) ∨ (u ∈ Y ∧ u ≠ b0 ∧ u ≠ bs ∧ v = a0)
      refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
      · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu, _, _, hv_eq⟩)
        · exact (hR0ok _ h).2.2
        · rw [hu_eq, hv_eq]; exact has_x
        · rw [hu_eq, hv_eq]; exact hadj0
        · rw [hu_eq, hv_eq]; exact hYX_adj bs hbsY a0 ha0X (fun h => hbsne h.1)
        · rw [hu_eq, hv_eq]; exact hYX_adj b0 hb0Y as hasX (fun h => has_ne h.2)
        · rw [hv_eq]; exact hYX_adj _ hu as hasX (fun h => has_ne h.2)
      · rintro u_v v_v (h | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu, hb, _, hv_eq⟩)
        · exact (hR1ok _ h).2.2
        · rw [hu_eq, hv_eq]; exact hadj_b0z
        · rw [hu_eq, hv_eq]; exact has_a0
        · rw [hu_eq, hv_eq]; exact ha0_x
        · rw [hu_eq, hv_eq]; exact hYX_adj bs hbsY as hasX (fun h => has_ne h.2)
        · rw [hv_eq]; exact hYX_adj _ hu a0 ha0X (fun h => hb h.1)
      · intro u v ⟨h0, h1⟩
        have hz_notX : z ∉ X := by
          rcases hzloc with rfl | ⟨hzY, _⟩
          · exact hxX
          · exact fun h => Finset.disjoint_left.mp hdisjXY h hzY
        have hnotX : ∀ p ∈ R0, p.1 ∉ X ∧ p.2 ∉ X := fun p hp =>
          ⟨fun h => (Finset.mem_insert.mp (hR0ok p hp).1).elim (fun hx => hxX (hx ▸ h))
            (Finset.disjoint_left.mp hdisjXY h), fun h => Finset.disjoint_left.mp hdisjXY h (hR0ok p hp).2.1⟩
        have hnotX1 : ∀ p ∈ R1, p.1 ∉ X ∧ p.2 ∉ X := fun p hp =>
          ⟨fun h => (Finset.mem_insert.mp (hR1ok p hp).1).elim (fun hx => hxX (hx ▸ h))
            (Finset.disjoint_left.mp hdisjXY h), fun h => Finset.disjoint_left.mp hdisjXY h (hR1ok p hp).2.1⟩
        have hXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisjXY ha (h ▸ hb)
        rcases h0 with h0 | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hb0', hbs', hv0⟩
        · rcases h1 with h1 | ⟨hu1, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨_, _, _, hv1⟩
          · exact Finset.disjoint_left.mp hRdisj h0 h1
          · rw [hu1, hv1] at h0; exact hb0z_notR0 h0
          · exact (hnotX _ h0).1 (hu1 ▸ hasX)
          · exact (hnotX _ h0).1 (hu1 ▸ ha0X)
          · exact (hnotX _ h0).2 (hv1 ▸ hasX)
          · exact (hnotX _ h0).2 (hv1 ▸ ha0X)
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _, _, _⟩
          · exact (hnotX1 _ h1).1 (hu0 ▸ hasX)
          · exact hXY as hasX b0 hb0Y (hu0.symm.trans hu1)
          · exact ha0_ne_x.symm (hv0.symm.trans hv1)
          · exact has_ne (hu0.symm.trans hu1)
          · exact hXY as hasX bs hbsY (hu0.symm.trans hu1)
          · exact hXY as hasX u hu1 hu0.symm
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _, _, _⟩
          · exact (hnotX1 _ h1).1 (hu0 ▸ ha0X)
          · exact hXY a0 ha0X b0 hb0Y (hu0.symm.trans hu1)
          · exact has_ne.symm (hu0.symm.trans hu1)
          · exact hxY ((hv1.symm.trans hv0) ▸ hb0Y)
          · exact hXY a0 ha0X bs hbsY (hu0.symm.trans hu1)
          · exact hXY a0 ha0X u hu1 hu0.symm
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1⟩ | ⟨_, _, hbs1', _⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ ha0X)
          · exact hbsne (hu0.symm.trans hu1)
          · exact hXY as hasX bs hbsY (hu1.symm.trans hu0)
          · exact hXY a0 ha0X bs hbsY (hu1.symm.trans hu0)
          · exact has_ne.symm (hv0.symm.trans hv1)
          · exact hbs1' hu0
        · rcases h1 with h1 | ⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, hb1', _, _⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ hasX)
          · exact hz_notX ((hv1.symm.trans hv0) ▸ hasX)
          · exact hXY as hasX b0 hb0Y (hu1.symm.trans hu0)
          · exact hXY a0 ha0X b0 hb0Y (hu1.symm.trans hu0)
          · exact hbsne.symm (hu0.symm.trans hu1)
          · exact hb1' hu0
        · rcases h1 with h1 | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨hu1, _⟩ | ⟨_, _, _, hv1⟩
          · exact (hnotX1 _ h1).2 (hv0 ▸ hasX)
          · exact hb0' hu1
          · exact hXY as hasX u hu0 hu1.symm
          · exact hXY a0 ha0X u hu0 hu1.symm
          · exact hbs' hu1
          · exact has_ne (hv0.symm.trans hv1)
      · -- `P0` strong with hub `x`
        have hx_a0 : Relation.ReflTransGen P0 x a0 :=
          rtg_head (Or.inl hxbs) (rtg1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have hx_b0 : Relation.ReflTransGen P0 x b0 := hx_a0.tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hx_Y : ∀ y ∈ Y, Relation.ReflTransGen P0 x y := fun y hyY => by
          rcases hR0_reach y (Finset.mem_insert_of_mem hyY) with h | h
          · exact rtg_mono h fun _ _ hp => Or.inl hp
          · exact hx_b0.trans (rtg_mono h fun _ _ hp => Or.inl hp)
        have hasx' : Relation.ReflTransGen P0 as x := .single (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hb0_x : Relation.ReflTransGen P0 b0 x :=
          rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hasx'
        have ha0_x' : Relation.ReflTransGen P0 a0 x :=
          rtg_head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hb0_x
        refine isStrong_of_hub x ?_ ?_
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact hx_b0.tail (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
            · rw [Finset.mem_singleton.mp hv']; exact hx_a0
          · exact hx_Y v hvY
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact hasx'
            · rw [Finset.mem_singleton.mp hv']; exact ha0_x'
          · by_cases hb : v = b0
            · subst hb; exact hb0_x
            · by_cases hs : v = bs
              · subst hs; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) ha0_x'
              · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvY, hb, hs, rfl⟩))))) hasx'
      · -- `P1` strong with hub `x`
        refine isStrong_of_hub x ?_ ?_
        · intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact (rtg_mono (hR1_reach bs (Finset.mem_insert_of_mem hbsY)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
            · rw [Finset.mem_singleton.mp hv']
              exact (rtg_mono (hR1_reach y2 (Finset.mem_insert_of_mem hy2Y)) fun _ _ h => Or.inl h).tail
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy2Y, hy2b0, hy2bs, rfl⟩)))))
          · exact rtg_mono (hR1_reach v (Finset.mem_insert_of_mem hvY)) fun _ _ h => Or.inl h
        · have ha0x' : Relation.ReflTransGen P1 a0 x := .single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          have hasx' : Relation.ReflTransGen P1 as x :=
            rtg_head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ha0x'
          have hY_ne_b0 : ∀ w ∈ Y, w ≠ b0 → Relation.ReflTransGen P1 w x := fun w hwY hwb0 => by
            by_cases hs : w = bs
            · subst hs; exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hasx'
            · exact rtg_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hwY, hwb0, hs, rfl⟩))))) ha0x'
          intro v
          rcases hcov' v with rfl | hvX | hvY
          · exact .refl
          · rw [hXeq] at hvX
            rcases Finset.mem_insert.mp hvX with rfl | hv'
            · exact hasx'
            · rw [Finset.mem_singleton.mp hv']; exact ha0x'
          · by_cases hb : v = b0
            · subst hb
              have hz_x : Relation.ReflTransGen P1 z x := by
                rcases hzloc with rfl | ⟨hzY, hzb0⟩
                · exact .refl
                · exact hY_ne_b0 z hzY hzb0
              exact rtg_head (Or.inr (Or.inl ⟨rfl, rfl⟩)) hz_x
            · exact hY_ne_b0 v hvY hb

/-- Step 4 (Case I combined): handles `|X| ≥ 3, |Y| ≥ 3`, `|X| = 2, |Y| ≥ 4`, and `|Y| = 2, |X| ≥ 4`. -/
private lemma decomp_of_caseI {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (hcard : 7 ≤ Fintype.card V)
    (hno2 : ∀ A B : Finset V, Disjoint A B → A ∪ B = univ → 2 ≤ A.card → 2 ≤ B.card →
      3 ≤ (cutArcs G A B).card)
    (hU2 : (univ.filter (fun v => (outNbrs G v).card = 2)).card ≤ 2)
    (hW2 : (univ.filter (fun v => (inNbrs G v).card = 2)).card ≤ 2)
    (x : V) (X Y : Finset V) (hxX : x ∉ X) (hxY : x ∉ Y) (hdisjXY : Disjoint X Y)
    (hcov : insert x (X ∪ Y) = univ) (hX2 : 2 ≤ X.card) (hY2 : 2 ≤ Y.card)
    (hcut1 : (cutArcs G X Y).card = 1) : HasStrongDecomp G := by
  classical
  obtain ⟨p0, hp0eq⟩ := Finset.card_eq_one.mp hcut1
  rcases p0 with ⟨a0, b0⟩
  have hp0 : (a0, b0) ∈ cutArcs G X Y := hp0eq ▸ Finset.mem_singleton_self _
  rcases mem_cutArcs.mp hp0 with ⟨ha0X, hb0Y, hadj0⟩
  have hXY_card : X.card + Y.card + 1 = Fintype.card V := by
    have h1 : (insert x (X ∪ Y)).card = Fintype.card V := by rw [hcov, Finset.card_univ]
    rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_union.mp h).elim hxX hxY),
      Finset.card_union_of_disjoint hdisjXY] at h1
    omega
  -- `2 ≤ |{a ∈ X | a → x}|` and `2 ≤ |{b ∈ Y | x → b}|` from `hno2`
  have hX_to_x : 2 ≤ (X.filter (fun a => G.Adj a x)).card := by
    have hge3 := hno2 X (univ \ X) Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset (Finset.subset_univ X)) hX2 (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]; omega)
    have hsub : cutArcs G X (univ \ X) ⊆ cutArcs G X Y ∪ (X.filter (fun a => G.Adj a x)).image (fun a => (a, x)) := by
      intro p hp
      rcases mem_cutArcs.mp hp with ⟨h1X, h2, hadj⟩
      have h2nX : p.2 ∉ X := (Finset.mem_sdiff.mp h2).2
      have h2m : p.2 ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ p.2
      rcases Finset.mem_insert.mp h2m with h2x | h2XY
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨p.1, Finset.mem_filter.mpr ⟨h1X, h2x ▸ hadj⟩, Prod.ext rfl h2x.symm⟩)
      · exact Finset.mem_union_left _ (mem_cutArcs.mpr
          ⟨h1X, (Finset.mem_union.mp h2XY).resolve_left h2nX, hadj⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have himg := Finset.card_image_le (f := fun a => (a, x)) (s := X.filter (fun a => G.Adj a x))
    omega
  have hx_to_Y : 2 ≤ (Y.filter (fun b => G.Adj x b)).card := by
    have hge3 := hno2 (univ \ Y) Y Finset.sdiff_disjoint
      (Finset.sdiff_union_of_subset (Finset.subset_univ Y)) (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ]; omega) hY2
    have hsub : cutArcs G (univ \ Y) Y ⊆ cutArcs G X Y ∪ (Y.filter (fun b => G.Adj x b)).image (fun b => (x, b)) := by
      intro p hp
      rcases mem_cutArcs.mp hp with ⟨h1, h2Y, hadj⟩
      have h1nY : p.1 ∉ Y := (Finset.mem_sdiff.mp h1).2
      have h1m : p.1 ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ p.1
      rcases Finset.mem_insert.mp h1m with h1x | h1XY
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨p.2, Finset.mem_filter.mpr ⟨h2Y, h1x ▸ hadj⟩, Prod.ext h1x.symm rfl⟩)
      · exact Finset.mem_union_left _ (mem_cutArcs.mpr
          ⟨(Finset.mem_union.mp h1XY).resolve_right h1nY, h2Y, hadj⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have himg := Finset.card_image_le (f := fun b => (x, b)) (s := Y.filter (fun b => G.Adj x b))
    omega
  by_cases hX3 : 3 ≤ X.card
  · by_cases hY3 : 3 ≤ Y.card
    · exact decomp_caseI_33 hT hS x a0 b0 X Y hxX hxY hdisjXY hcov ha0X hb0Y hadj0 hp0eq
        hX3 hY3 hX_to_x hx_to_Y
    · -- `Y.card = 2`, `4 ≤ X.card` -> apply `decomp_caseI_24` to `rev G`!
      have hYeq2 : Y.card = 2 := by omega
      have hXge4 : 4 ≤ X.card := by omega
      -- Show `a0 ∉ W`, so `3 ≤ (inNbrs G a0).card = (outNbrs (rev G) a0).card`!
      have hYW : Y ⊆ univ.filter (fun v => (inNbrs G v).card = 2) := by
        intro b hbY
        have hge2 := inDeg_ge_of_kArcStrong hT hS (by omega) b
        have hle2 : (inNbrs G b).card ≤ 2 := by
          -- Every in-neighbor of `b` is in `Y` (at most 1), `{x}` (at most 1), or `X` (only `a0` if `b = b0`!)
          have hsub : inNbrs G b ⊆ (Y.erase b) ∪ {x} ∪ (if b = b0 then {a0} else ∅) := by
            intro w hw
            have hadj := mem_inNbrs.mp hw
            have hwm : w ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ w
            rcases Finset.mem_insert.mp hwm with rfl | hwXY
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
            · rcases Finset.mem_union.mp hwXY with hwX | hwY
              · have hm : (w, b) ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨hwX, hbY, hadj⟩
                rw [hp0eq, Finset.mem_singleton] at hm
                rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
                exact Finset.mem_union_right _ (by simp)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_erase.mpr ⟨fun h => hT.1 b (h ▸ hadj), hwY⟩))
          by_cases hbb0 : b = b0
          · subst b
            have hY_no_in : ∀ w ∈ Y, ¬ G.Adj w b0 := by
              intro w hwY hwb0
              have hwne : w ≠ b0 := fun h => hT.1 b0 (h ▸ hwb0)
              have hYeq : Y = {w, b0} := (Finset.eq_of_subset_of_card_le
                (Finset.insert_subset hwY (Finset.singleton_subset_iff.mpr hb0Y))
                (by rw [hYeq2, Finset.card_pair hwne])).symm
              have hsub_w : inNbrs G w ⊆ {x} := by
                intro u hu
                have hadju := mem_inNbrs.mp hu
                have hum : u ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ u
                rcases Finset.mem_insert.mp hum with rfl | huXY
                · exact Finset.mem_singleton_self _
                · rcases Finset.mem_union.mp huXY with huX | huY
                  · have hm : (u, w) ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨huX, hwY, hadju⟩
                    rw [hp0eq, Finset.mem_singleton] at hm
                    exact absurd (Prod.mk.inj hm).2 hwne
                  · rw [hYeq] at huY
                    rcases Finset.mem_insert.mp huY with rfl | hu'
                    · exact absurd hadju (hT.1 u)
                    · rw [Finset.mem_singleton.mp hu'] at hadju; exact absurd hadju (tour_not_symm hT hwb0)
              have := Finset.card_le_card hsub_w
              have := inDeg_ge_of_kArcStrong hT hS (by omega) w
              simp only [Finset.card_singleton] at *; omega
            have hsub0 : inNbrs G b0 ⊆ {x, a0} := by
              intro w hw
              have hadj := mem_inNbrs.mp hw
              have hwm : w ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ w
              rcases Finset.mem_insert.mp hwm with rfl | hwXY
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_union.mp hwXY with hwX | hwY
                · have hm : (w, b0) ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨hwX, hb0Y, hadj⟩
                  rw [hp0eq, Finset.mem_singleton] at hm
                  exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.mk.inj hm).1)
                · exact absurd hadj (hY_no_in w hwY)
            exact (Finset.card_le_card hsub0).trans (Finset.card_le_two)
          · have hsub1 : inNbrs G b ⊆ (Y.erase b) ∪ {x} := by
              intro w hw
              have hm := hsub hw
              simp only [hbb0, ↓reduceIte, Finset.union_empty] at hm; exact hm
            have hle := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
            rw [Finset.card_erase_of_mem hbY, hYeq2, Finset.card_singleton] at hle; exact hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hWeqY : univ.filter (fun v => (inNbrs G v).card = 2) = Y :=
        Finset.eq_of_subset_of_card_le hYW (by omega) |>.symm
      have ha0_deg3 : 3 ≤ (outNbrs (rev G) a0).card := by
        rw [outNbrs_rev]
        have hge2 := inDeg_ge_of_kArcStrong hT hS (by omega) a0
        have hne2 : (inNbrs G a0).card ≠ 2 := fun h =>
          Finset.disjoint_left.mp hdisjXY ha0X (hWeqY ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have hrev_cut : cutArcs (rev G) Y X = {(b0, a0)} := by
        ext p; simp only [mem_cutArcs, Finset.mem_singleton, rev]
        constructor
        · rintro ⟨h1, h2, hadj⟩
          have hm : (p.2, p.1) ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨h2, h1, hadj⟩
          rw [hp0eq, Finset.mem_singleton] at hm
          exact Prod.ext (Prod.mk.inj hm).2 (Prod.mk.inj hm).1
        · rintro rfl; exact ⟨hb0Y, ha0X, hadj0⟩
      exact hasStrongDecomp_of_rev (decomp_caseI_24 (isTournament_rev hT) (isKArcStrong_rev hS)
        hcard x b0 a0 Y X hxY hxX hdisjXY.symm (by rw [Finset.union_comm]; exact hcov)
        hb0Y ha0X hadj0 hrev_cut hYeq2 hXge4 hx_to_Y hX_to_x ha0_deg3)
  · -- `X.card = 2`, `4 ≤ Y.card`
    have hXeq2 : X.card = 2 := by omega
    have hYge4 : 4 ≤ Y.card := by omega
    have hXU : X ⊆ univ.filter (fun v => (outNbrs G v).card = 2) := by
      intro a haX
      have hge2 := outDeg_ge_of_kArcStrong hT hS (by omega) a
      have hle2 : (outNbrs G a).card ≤ 2 := by
        by_cases haa0 : a = a0
        · subst a
          have hX_no_out : ∀ w ∈ X, ¬ G.Adj a0 w := by
            intro w hwX ha0w
            have hwne : w ≠ a0 := fun h => hT.1 a0 (h ▸ ha0w)
            have hXeq : X = {w, a0} := (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hwX (Finset.singleton_subset_iff.mpr ha0X))
              (by rw [hXeq2, Finset.card_pair hwne])).symm
            have hsub_w : outNbrs G w ⊆ {x} := by
              intro u hu
              have hadju := mem_outNbrs.mp hu
              have hum : u ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ u
              rcases Finset.mem_insert.mp hum with rfl | huXY
              · exact Finset.mem_singleton_self _
              · rcases Finset.mem_union.mp huXY with huX | huY
                · rw [hXeq] at huX
                  rcases Finset.mem_insert.mp huX with rfl | hu'
                  · exact absurd hadju (hT.1 u)
                  · rw [Finset.mem_singleton.mp hu'] at hadju; exact absurd hadju (tour_not_symm hT ha0w)
                · have hm : (w, u) ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨hwX, huY, hadju⟩
                  rw [hp0eq, Finset.mem_singleton] at hm
                  exact absurd (Prod.mk.inj hm).1 hwne
            have := Finset.card_le_card hsub_w
            have := outDeg_ge_of_kArcStrong hT hS (by omega) w
            simp only [Finset.card_singleton] at *; omega
          have hsub0 : outNbrs G a0 ⊆ {x, b0} := by
            intro w hw
            have hadj := mem_outNbrs.mp hw
            have hwm : w ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ w
            rcases Finset.mem_insert.mp hwm with rfl | hwXY
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_union.mp hwXY with hwX | hwY
              · exact absurd hadj (hX_no_out w hwX)
              · have hm : (a0, w) ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨ha0X, hwY, hadj⟩
                rw [hp0eq, Finset.mem_singleton] at hm
                exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.mk.inj hm).2)
          exact (Finset.card_le_card hsub0).trans Finset.card_le_two
        · have hsub1 : outNbrs G a ⊆ (X.erase a) ∪ {x} := by
            intro w hw
            have hadj := mem_outNbrs.mp hw
            have hwm : w ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ w
            rcases Finset.mem_insert.mp hwm with rfl | hwXY
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · rcases Finset.mem_union.mp hwXY with hwX | hwY
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hT.1 a (h ▸ hadj), hwX⟩)
              · have hm : (a, w) ∈ cutArcs G X Y := mem_cutArcs.mpr ⟨haX, hwY, hadj⟩
                rw [hp0eq, Finset.mem_singleton] at hm
                exact absurd (Prod.mk.inj hm).1 haa0
          have hle := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
          rw [Finset.card_erase_of_mem haX, hXeq2, Finset.card_singleton] at hle; exact hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hUeqX : univ.filter (fun v => (outNbrs G v).card = 2) = X :=
      (Finset.eq_of_subset_of_card_le hXU (by omega)).symm
    have hb0_deg3 : 3 ≤ (outNbrs G b0).card := by
      have hge2 := outDeg_ge_of_kArcStrong hT hS (by omega) b0
      have hne2 : (outNbrs G b0).card ≠ 2 := fun h =>
        Finset.disjoint_left.mp hdisjXY (hUeqX ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) hb0Y
      omega
    exact decomp_caseI_24 hT hS hcard x a0 b0 X Y hxX hxY hdisjXY hcov ha0X hb0Y hadj0 hp0eq
      hXeq2 hYge4 hX_to_x hx_to_Y hb0_deg3

/-! ## Section 6: Step 5b (Rigid `|U| = |W| = 2, n ∈ {7, 8}`) and Main Induction -/

private lemma decomp_of_rigid_U2_W2 {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (hS : IsKArcStrong G 2)
    (hcard : 6 ≤ Fintype.card V)
    (hno1 : ∀ x : V, ¬ IsKArcStrong (delVertex G x) 2)
    (hno2 : ∀ x : V, IsStrong (delVertex G x))
    (hUle2 : (univ.filter (fun v => (outNbrs G v).card = 2)).card ≤ 2)
    (hWle2 : (univ.filter (fun v => (inNbrs G v).card = 2)).card ≤ 2)
    (hno4 : ∀ x : V, ∀ X Y : Finset V, x ∉ X → x ∉ Y → Disjoint X Y →
      insert x (X ∪ Y) = univ → 2 ≤ X.card → 2 ≤ Y.card → 2 ≤ (cutArcs G X Y).card) :
    HasStrongDecomp G := by
  classical
  let U := univ.filter (fun v => (outNbrs G v).card = 2)
  let W := univ.filter (fun v => (inNbrs G v).card = 2)
  have hUle2' : U.card ≤ 2 := hUle2
  have hWle2' : W.card ≤ 2 := hWle2
  -- First, `7 ≤ Fintype.card V` (if `n = 6`, `∑ outDeg = 15`, impossible with `|U| ≤ 2`!)
  have hcard7 : 7 ≤ Fintype.card V := by
    by_contra hlt
    have hn6 : Fintype.card V = 6 := by omega
    have hsum := two_mul_sum_outDeg_tournament hT
    rw [hn6] at hsum
    have hge : ∑ _v ∈ U, 2 + ∑ _v ∈ univ \ U, 3 ≤ ∑ v : V, (outNbrs G v).card := by
      have h1 : ∑ v ∈ U, 2 ≤ ∑ v ∈ U, (outNbrs G v).card :=
        Finset.sum_le_sum fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
      have h2 : ∑ v ∈ univ \ U, 3 ≤ ∑ v ∈ univ \ U, (outNbrs G v).card :=
        Finset.sum_le_sum fun v hv => by
          have hge2 := outDeg_ge_of_kArcStrong hT hS (by omega) v
          have hne2 : (outNbrs G v).card ≠ 2 := fun h =>
            (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
      have hdisj : Disjoint U (univ \ U) := Finset.disjoint_sdiff
      have : ∑ v ∈ U, (outNbrs G v).card + ∑ v ∈ univ \ U, (outNbrs G v).card =
          ∑ v : V, (outNbrs G v).card := by
        rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
      omega
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ U),
      Finset.card_univ, hn6] at hge
    omega
  -- Every `x : V` lies in `N⁺(U) ∪ N⁻(W)`!
  let NU := U.biUnion (outNbrs G)
  let NW := W.biUnion (inNbrs G)
  have hcov_N : NU ∪ NW = univ := by
    refine Finset.eq_univ_iff_forall.mpr fun x => ?_
    have hnot2 := hno1 x
    rw [isKArcStrong_iff_cut] at hnot2
    push Not at hnot2
    obtain ⟨Ssub, hSne, hCne, hlt2⟩ := hnot2
    let X : Finset V := Ssub.image Subtype.val
    let Y : Finset V := (univ \ Ssub).image Subtype.val
    have hxX : x ∉ X := by intro h; rcases Finset.mem_image.mp h with ⟨u, _, hux⟩; exact u.2 hux
    have hxY : x ∉ Y := by intro h; rcases Finset.mem_image.mp h with ⟨u, _, hux⟩; exact u.2 hux
    have hdisjXY : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro v hX hY
      rcases Finset.mem_image.mp hX with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨w, hw, hwv⟩
      have : u = w := Subtype.ext hwv.symm
      subst this; exact (Finset.mem_sdiff.mp hw).2 hu
    have hcov_x : insert x (X ∪ Y) = univ := by
      ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hv : v = x
      · exact Or.inl hv
      · by_cases hm : (⟨v, hv⟩ : {w : V // w ≠ x}) ∈ Ssub
        · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨⟨v, hv⟩, hm, rfl⟩))
        · exact Or.inr (Or.inr (Finset.mem_image.mpr
            ⟨⟨v, hv⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩))
    have hcut_le1 : (cutArcs G X Y).card ≤ 1 := by
      have heq : (cutArcs G X Y).card = (cutArcs (delVertex G x) Ssub (univ \ Ssub)).card := by
        refine Finset.card_bij (fun p hp =>
          (⟨p.1, fun h => hxX (h ▸ (mem_cutArcs.mp hp).1)⟩,
           ⟨p.2, fun h => hxY (h ▸ (mem_cutArcs.mp hp).2.1)⟩)) ?_ ?_ ?_
        · intro p hp
          rcases mem_cutArcs.mp hp with ⟨h1, h2, hadj⟩
          rcases Finset.mem_image.mp h1 with ⟨u, hu, hu1⟩
          rcases Finset.mem_image.mp h2 with ⟨w, hw, hw2⟩
          refine mem_cutArcs.mpr ⟨?_, ?_, hadj⟩
          · convert hu; exact Subtype.ext hu1.symm
          · convert hw; exact Subtype.ext hw2.symm
        · intro p1 _ p2 _ heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
        · intro q hq
          rcases mem_cutArcs.mp hq with ⟨h1, h2, hadj⟩
          exact ⟨(q.1.1, q.2.1), mem_cutArcs.mpr
            ⟨Finset.mem_image.mpr ⟨q.1, h1, rfl⟩, Finset.mem_image.mpr ⟨q.2, h2, rfl⟩, hadj⟩,
            Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
      omega
    have hX1_or_Y1 : X.card = 1 ∨ Y.card = 1 := by
      have hXpos : 1 ≤ X.card := Finset.card_pos.mpr (hSne.image _)
      have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr (hCne.image _)
      by_contra hboth
      push Not at hboth
      have := hno4 x X Y hxX hxY hdisjXY hcov_x (by omega) (by omega)
      omega
    rcases hX1_or_Y1 with hX1 | hY1
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hX1
      have hsub : outNbrs G u ⊆ (if G.Adj u x then {x} else ∅) ∪ (cutArcs G X Y).image Prod.snd := by
        intro v hv
        have hadj := mem_outNbrs.mp hv
        have hvm : v ∈ insert x (X ∪ Y) := hcov_x ▸ Finset.mem_univ v
        rcases Finset.mem_insert.mp hvm with rfl | hvXY
        · exact Finset.mem_union_left _ (by simp [hadj])
        · rcases Finset.mem_union.mp hvXY with hvX | hvY
          · rw [hu, Finset.mem_singleton] at hvX; subst hvX; exact absurd hadj (hT.1 v)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(u, v), mem_cutArcs.mpr ⟨hu ▸ Finset.mem_singleton_self u, hvY, hadj⟩, rfl⟩)
      have hge2 := outDeg_ge_of_kArcStrong hT hS (by omega) u
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have himg := Finset.card_image_le (f := Prod.snd) (s := cutArcs G X Y)
      have hux : G.Adj u x := by
        by_contra hnot; simp [hnot] at hle; omega
      have hdeg2 : (outNbrs G u).card = 2 := by simp [hux] at hle; omega
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg2⟩, mem_outNbrs.mpr hux⟩)
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hY1
      have hsub : inNbrs G w ⊆ (if G.Adj x w then {x} else ∅) ∪ (cutArcs G X Y).image Prod.fst := by
        intro v hv
        have hadj := mem_inNbrs.mp hv
        have hvm : v ∈ insert x (X ∪ Y) := hcov_x ▸ Finset.mem_univ v
        rcases Finset.mem_insert.mp hvm with rfl | hvXY
        · exact Finset.mem_union_left _ (by simp [hadj])
        · rcases Finset.mem_union.mp hvXY with hvX | hvY
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(v, w), mem_cutArcs.mpr ⟨hvX, hw ▸ Finset.mem_singleton_self w, hadj⟩, rfl⟩)
          · rw [hw, Finset.mem_singleton] at hvY; subst hvY; exact absurd hadj (hT.1 v)
      have hge2 := inDeg_ge_of_kArcStrong hT hS (by omega) w
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have himg := Finset.card_image_le (f := Prod.fst) (s := cutArcs G X Y)
      have hxw : G.Adj x w := by
        by_contra hnot; simp [hnot] at hle; omega
      have hdeg2 : (inNbrs G w).card = 2 := by simp [hxw] at hle; omega
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg2⟩, mem_inNbrs.mpr hxw⟩)
  -- Cardinality squeezing: `|NU| ≤ 2|U| ≤ 4`, `|NW| ≤ 2|W| ≤ 4`, `|NU ∪ NW| = n ≥ 7`!
  have hNU_le : NU.card ≤ 2 * U.card := by
    calc NU.card ≤ ∑ u ∈ U, (outNbrs G u).card := Finset.card_biUnion_le
      _ = ∑ _u ∈ U, 2 := Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
      _ = 2 * U.card := by simp [mul_comm]
  have hNW_le : NW.card ≤ 2 * W.card := by
    calc NW.card ≤ ∑ w ∈ W, (inNbrs G w).card := Finset.card_biUnion_le
      _ = ∑ _w ∈ W, 2 := Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
      _ = 2 * W.card := by simp [mul_comm]
  have hunion_card := Finset.card_union_add_card_inter NU NW
  rw [hcov_N, Finset.card_univ] at hunion_card
  have hU2 : U.card = 2 := by omega
  have hW2 : W.card = 2 := by omega
  have hcard_le8 : Fintype.card V ≤ 8 := by omega
  have hinter_le1 : (NU ∩ NW).card ≤ 1 := by omega
  -- `U` and `W` are disjoint (since `v ∈ U ∩ W` gives `n = 5 < 7`)
  have hdisjUW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro v hvU hvW
    have h1 := (Finset.mem_filter.mp hvU).2
    have h2 := (Finset.mem_filter.mp hvW).2
    have h3 := outDeg_add_inDeg_tournament hT v
    omega
  -- Order `U = {u1, u2}` with `u1 → u2` and `W = {w1, w2}` with `w1 → w2`
  obtain ⟨ua, hua, ub, hub, huab⟩ := exists_distinct_two (by omega : 2 ≤ U.card)
  have hUord : ∃ u1 u2 : V, u1 ∈ U ∧ u2 ∈ U ∧ u1 ≠ u2 ∧ G.Adj u1 u2 := by
    rcases tour_adj_or hT huab with h | h
    · exact ⟨ua, ub, hua, hub, huab, h⟩
    · exact ⟨ub, ua, hub, hua, huab.symm, h⟩
  obtain ⟨u1, u2, hu1U, hu2U, hu12, h_u1u2⟩ := hUord
  have hUeq : U = {u1, u2} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hu1U (Finset.singleton_subset_iff.mpr hu2U))
    (by rw [hU2, Finset.card_pair hu12])).symm
  obtain ⟨wa, hwa, wb, hwb, hwab⟩ := exists_distinct_two (by omega : 2 ≤ W.card)
  have hWord : ∃ w1 w2 : V, w1 ∈ W ∧ w2 ∈ W ∧ w1 ≠ w2 ∧ G.Adj w1 w2 := by
    rcases tour_adj_or hT hwab with h | h
    · exact ⟨wa, wb, hwa, hwb, hwab, h⟩
    · exact ⟨wb, wa, hwb, hwa, hwab.symm, h⟩
  obtain ⟨w1, w2, hw1W, hw2W, hw12, h_w1w2⟩ := hWord
  have hWeq : W = {w1, w2} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hw1W (Finset.singleton_subset_iff.mpr hw2W))
    (by rw [hW2, Finset.card_pair hw12])).symm
  have hu1w1 : u1 ≠ w1 := fun h => Finset.disjoint_left.mp hdisjUW hu1U (h ▸ hw1W)
  have hu1w2 : u1 ≠ w2 := fun h => Finset.disjoint_left.mp hdisjUW hu1U (h ▸ hw2W)
  have hu2w1 : u2 ≠ w1 := fun h => Finset.disjoint_left.mp hdisjUW hu2U (h ▸ hw1W)
  have hu2w2 : u2 ≠ w2 := fun h => Finset.disjoint_left.mp hdisjUW hu2U (h ▸ hw2W)
  -- `u1 ∉ NU` ⇒ `u1 ∈ NW`, and `w2 ∉ NW` ⇒ `w2 ∈ NU`
  have hu1_notNU : u1 ∉ NU := by
    intro hm; rcases Finset.mem_biUnion.mp hm with ⟨u, huU, hadj⟩
    rw [hUeq] at huU; rcases Finset.mem_insert.mp huU with rfl | hu'
    · exact hT.1 u (mem_outNbrs.mp hadj)
    · rw [Finset.mem_singleton.mp hu'] at hadj; exact tour_not_symm hT h_u1u2 (mem_outNbrs.mp hadj)
  have hw2_notNW : w2 ∉ NW := by
    intro hm; rcases Finset.mem_biUnion.mp hm with ⟨w, hwW, hadj⟩
    rw [hWeq] at hwW; rcases Finset.mem_insert.mp hwW with rfl | hw'
    · exact tour_not_symm hT h_w1w2 (mem_inNbrs.mp hadj)
    · rw [Finset.mem_singleton.mp hw'] at hadj; exact hT.1 w2 (mem_inNbrs.mp hadj)
  have hu1_NW : u1 ∈ NW := (Finset.mem_union.mp (hcov_N ▸ Finset.mem_univ u1)).resolve_left hu1_notNU
  have hw2_NU : w2 ∈ NU := (Finset.mem_union.mp (hcov_N ▸ Finset.mem_univ w2)).resolve_right hw2_notNW
  -- Deduce `u1 → w2` (otherwise `u1 → w1` and `u2 → w2`, putting `{u2, w1} ⊆ NU ∩ NW`, card ≥ 2!)
  have h_u1w2 : G.Adj u1 w2 := by
    by_contra hnot
    have h_u1w1 : G.Adj u1 w1 := by
      rcases Finset.mem_biUnion.mp hu1_NW with ⟨w, hwW, hadj⟩
      rw [hWeq] at hwW; rcases Finset.mem_insert.mp hwW with rfl | hw'
      · exact mem_inNbrs.mp hadj
      · rw [Finset.mem_singleton.mp hw'] at hadj; exact absurd (mem_inNbrs.mp hadj) hnot
    have h_u2w2 : G.Adj u2 w2 := by
      rcases Finset.mem_biUnion.mp hw2_NU with ⟨u, huU, hadj⟩
      rw [hUeq] at huU; rcases Finset.mem_insert.mp huU with rfl | hu'
      · exact absurd (mem_outNbrs.mp hadj) hnot
      · rw [Finset.mem_singleton.mp hu'] at hadj; exact mem_outNbrs.mp hadj
    have hu2_inter : u2 ∈ NU ∩ NW := Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨u1, hu1U, mem_outNbrs.mpr h_u1u2⟩,
       Finset.mem_biUnion.mpr ⟨w2, hw2W, mem_inNbrs.mpr h_u2w2⟩⟩
    have hw1_inter : w1 ∈ NU ∩ NW := Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨u1, hu1U, mem_outNbrs.mpr h_u1w1⟩,
       Finset.mem_biUnion.mpr ⟨w2, hw2W, mem_inNbrs.mpr h_w1w2⟩⟩
    have hge2 : 2 ≤ (NU ∩ NW).card := by
      have := Finset.card_le_card (Finset.insert_subset hu2_inter (Finset.singleton_subset_iff.mpr hw1_inter))
      rw [Finset.card_pair hu2w1] at this; exact this
    omega
  -- Thus `outNbrs G u1 = {u2, w2}` and `inNbrs G w2 = {w1, u1}`
  have hout_u1 : outNbrs G u1 = {u2, w2} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (mem_outNbrs.mpr h_u1u2) (Finset.singleton_subset_iff.mpr (mem_outNbrs.mpr h_u1w2)))
    (by rw [(Finset.mem_filter.mp hu1U).2, Finset.card_pair hu2w2])).symm
  have hin_w2 : inNbrs G w2 = {w1, u1} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (mem_inNbrs.mpr h_w1w2) (Finset.singleton_subset_iff.mpr (mem_inNbrs.mpr h_u1w2)))
    (by rw [(Finset.mem_filter.mp hw2W).2, Finset.card_pair hu1w1.symm])).symm
  -- Deduce `w1 → u2` (otherwise `u2 → w1`, again putting `{u2, w1} ⊆ NU ∩ NW`!)
  have h_w1u2 : G.Adj w1 u2 := by
    refine (tour_adj_or hT hu2w1.symm).resolve_right fun h_u2w1 => ?_
    have hu2_inter : u2 ∈ NU ∩ NW := Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨u1, hu1U, mem_outNbrs.mpr h_u1u2⟩,
       Finset.mem_biUnion.mpr ⟨w1, hw1W, mem_inNbrs.mpr h_u2w1⟩⟩
    have hw1_inter : w1 ∈ NU ∩ NW := Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨u2, hu2U, mem_outNbrs.mpr h_u2w1⟩,
       Finset.mem_biUnion.mpr ⟨w2, hw2W, mem_inNbrs.mpr h_w1w2⟩⟩
    have hge2 : 2 ≤ (NU ∩ NW).card := by
      have := Finset.card_le_card (Finset.insert_subset hu2_inter (Finset.singleton_subset_iff.mpr hw1_inter))
      rw [Finset.card_pair hu2w1] at this; exact this
    omega
  -- Define `M = univ \ (U ∪ W)`
  let M := univ \ (U ∪ W)
  have hM_u1 : ∀ m ∈ M, G.Adj m u1 := fun m hm => by
    have hmnU : m ∉ U := fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ h)
    have hmnW : m ∉ W := fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ h)
    have hne : m ≠ u1 := fun h => hmnU (h ▸ hu1U)
    refine (tour_adj_or hT hne).resolve_right fun h => ?_
    have hm' : m ∈ ({u2, w2} : Finset V) := hout_u1 ▸ mem_outNbrs.mpr h
    rcases Finset.mem_insert.mp hm' with rfl | hm''
    · exact hmnU hu2U
    · exact hmnW (Finset.mem_singleton.mp hm'' ▸ hw2W)
  have hw2_M : ∀ m ∈ M, G.Adj w2 m := fun m hm => by
    have hmnU : m ∉ U := fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ h)
    have hmnW : m ∉ W := fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ h)
    have hne : w2 ≠ m := fun h => hmnW (h ▸ hw2W)
    refine (tour_adj_or hT hne).resolve_right fun h => ?_
    have hm' : m ∈ ({w1, u1} : Finset V) := hin_w2 ▸ mem_inNbrs.mpr h
    rcases Finset.mem_insert.mp hm' with rfl | hm''
    · exact hmnW hw1W
    · exact hmnU (Finset.mem_singleton.mp hm'' ▸ hu1U)
  have hout_u2_M : outNbrs G u2 ⊆ M := by
    intro v hv
    have hadj := mem_outNbrs.mp hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hUW => ?_⟩
    rcases Finset.mem_union.mp hUW with hvU | hvW
    · rw [hUeq] at hvU; rcases Finset.mem_insert.mp hvU with rfl | hv'
      · exact tour_not_symm hT h_u1u2 hadj
      · rw [Finset.mem_singleton.mp hv'] at hadj; exact hT.1 u2 hadj
    · rw [hWeq] at hvW; rcases Finset.mem_insert.mp hvW with rfl | hv'
      · exact tour_not_symm hT h_w1u2 hadj
      · rw [Finset.mem_singleton.mp hv'] at hadj
        have hm : u2 ∈ ({w1, u1} : Finset V) := hin_w2 ▸ mem_inNbrs.mpr hadj
        simp [hu2w1, hu12.symm] at hm
  have hin_w1_M : inNbrs G w1 ⊆ M := by
    intro v hv
    have hadj := mem_inNbrs.mp hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hUW => ?_⟩
    rcases Finset.mem_union.mp hUW with hvU | hvW
    · rw [hUeq] at hvU; rcases Finset.mem_insert.mp hvU with rfl | hv'
      · have hm : w1 ∈ ({u2, w2} : Finset V) := hout_u1 ▸ mem_outNbrs.mpr hadj
        simp [hu2w1.symm, hw12] at hm
      · rw [Finset.mem_singleton.mp hv'] at hadj; exact tour_not_symm hT h_w1u2 hadj
    · rw [hWeq] at hvW; rcases Finset.mem_insert.mp hvW with rfl | hv'
      · exact hT.1 v hadj
      · rw [Finset.mem_singleton.mp hv'] at hadj; exact tour_not_symm hT h_w1w2 hadj
  have hM_cov : M = outNbrs G u2 ∪ inNbrs G w1 := by
    refine Finset.Subset.antisymm ?_ (Finset.union_subset hout_u2_M hin_w1_M)
    intro m hm
    have hmnU : m ∉ U := fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ h)
    have hmnW : m ∉ W := fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp (hcov_N ▸ Finset.mem_univ m) with hmNU | hmNW
    · rcases Finset.mem_biUnion.mp hmNU with ⟨u, huU, hadj⟩
      rw [hUeq] at huU; rcases Finset.mem_insert.mp huU with rfl | hu'
      · exact absurd (mem_outNbrs.mp hadj) (tour_not_symm hT (hM_u1 m hm))
      · rw [Finset.mem_singleton.mp hu'] at hadj; exact Finset.mem_union_left _ hadj
    · rcases Finset.mem_biUnion.mp hmNW with ⟨w, hwW, hadj⟩
      rw [hWeq] at hwW; rcases Finset.mem_insert.mp hwW with rfl | hw'
      · exact Finset.mem_union_right _ hadj
      · rw [Finset.mem_singleton.mp hw'] at hadj; exact absurd (mem_inNbrs.mp hadj) (tour_not_symm hT (hw2_M m hm))
  have hM_card : M.card = Fintype.card V - 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hdisjUW, hU2, hW2]
  have hdeg_u2 : (outNbrs G u2).card = 2 := (Finset.mem_filter.mp hu2U).2
  have hdeg_w1 : (inNbrs G w1).card = 2 := (Finset.mem_filter.mp hw1W).2
  have hUW_card : (U ∪ W).card = 4 := by rw [Finset.card_union_of_disjoint hdisjUW, hU2, hW2]
  -- Split into `n = 7` vs `n = 8`!
  have hn78 : Fintype.card V = 7 ∨ Fintype.card V = 8 := by omega
  rcases hn78 with hn7 | hn8
  · -- CASE `n = 7` (`|M| = 3`): `outNbrs G u2 ∩ inNbrs G w1 = {c}`!
    have hinter_card : (outNbrs G u2 ∩ inNbrs G w1).card = 1 := by
      have h := Finset.card_union_add_card_inter (outNbrs G u2) (inNbrs G w1)
      rw [← hM_cov, hM_card, hn7, hdeg_u2, hdeg_w1] at h; omega
    obtain ⟨c, hceq⟩ := Finset.card_eq_one.mp hinter_card
    have hc_in : c ∈ outNbrs G u2 ∩ inNbrs G w1 := hceq ▸ Finset.mem_singleton_self c
    rcases Finset.mem_inter.mp hc_in with ⟨hc_u2, hc_w1⟩
    obtain ⟨b2, hb2eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hc_u2, hdeg_u2])
    have hb2_er : b2 ∈ (outNbrs G u2).erase c := hb2eq ▸ Finset.mem_singleton_self b2
    rcases Finset.mem_erase.mp hb2_er with ⟨hb2c, hb2_u2⟩
    obtain ⟨a1, ha1eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hc_w1, hdeg_w1])
    have ha1_er : a1 ∈ (inNbrs G w1).erase c := ha1eq ▸ Finset.mem_singleton_self a1
    rcases Finset.mem_erase.mp ha1_er with ⟨ha1c, ha1_w1⟩
    have ha1M : a1 ∈ M := hin_w1_M ha1_w1
    have hb2M : b2 ∈ M := hout_u2_M hb2_u2
    have hcM : c ∈ M := hout_u2_M hc_u2
    have ha1b2 : a1 ≠ b2 := fun h => by
      have hm : a1 ∈ outNbrs G u2 ∩ inNbrs G w1 := Finset.mem_inter.mpr ⟨h ▸ hb2_u2, ha1_w1⟩
      rw [hceq, Finset.mem_singleton] at hm; exact ha1c hm
    have hMeq : M = {a1, b2, c} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ha1M (Finset.insert_subset hb2M (Finset.singleton_subset_iff.mpr hcM)))
      (by rw [hM_card, hn7, Finset.card_insert_of_notMem (by simp [ha1b2, ha1c]), Finset.card_pair hb2c])).symm
    have hall7 : ∀ v : V, v = u1 ∨ v = u2 ∨ v = w1 ∨ v = w2 ∨ v = a1 ∨ v = b2 ∨ v = c := fun v => by
      by_cases hv : v ∈ U ∪ W
      · rcases Finset.mem_union.mp hv with hvU | hvW
        · rw [hUeq] at hvU; rcases Finset.mem_insert.mp hvU with rfl | hv'
          · exact Or.inl rfl
          · rw [Finset.mem_singleton.mp hv']; exact Or.inr (Or.inl rfl)
        · rw [hWeq] at hvW; rcases Finset.mem_insert.mp hvW with rfl | hv'
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rw [Finset.mem_singleton.mp hv']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
        rw [hMeq] at hvM
        rcases Finset.mem_insert.mp hvM with rfl | hv'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases Finset.mem_insert.mp hv' with rfl | hv''
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · rw [Finset.mem_singleton.mp hv'']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    -- Forced arc `b2 → a1` (from `a1 ∉ W`, so `inDeg a1 ≥ 3`, and in `U ∪ W` `a1` only loses to `w2`!)
    have h_a1_u2 : G.Adj a1 u2 := by
      have hne : a1 ≠ u2 := fun h => (Finset.mem_sdiff.mp ha1M).2 (Finset.mem_union_left _ (h ▸ hu2U))
      refine (tour_adj_or hT hne).resolve_right fun h => ?_
      have hm : a1 ∈ outNbrs G u2 ∩ inNbrs G w1 := Finset.mem_inter.mpr ⟨mem_outNbrs.mpr h, ha1_w1⟩
      rw [hceq, Finset.mem_singleton] at hm; exact ha1c hm
    have h_b2a1 : G.Adj b2 a1 := by
      have hge3 : 3 ≤ (inNbrs G a1).card := by
        have h2 := inDeg_ge_of_kArcStrong hT hS (by omega) a1
        have hne2 : (inNbrs G a1).card ≠ 2 := fun h =>
          (Finset.mem_sdiff.mp ha1M).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        omega
      refine (tour_adj_or hT ha1b2.symm).resolve_right fun h => ?_
      have hsub : inNbrs G a1 ⊆ {w2, c} := by
        intro v hv
        have hadj := mem_inNbrs.mp hv
        rcases hall7 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj (tour_not_symm hT (hM_u1 a1 ha1M))
        · exact absurd hadj (tour_not_symm hT h_a1_u2)
        · exact absurd hadj (tour_not_symm hT (mem_inNbrs.mp ha1_w1))
        · exact Finset.mem_insert_self _ _
        · exact absurd hadj (hT.1 v)
        · exact absurd hadj (tour_not_symm hT h)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
    -- Distinctness of all 7 vertices
    have hnotUW : ∀ m ∈ M, m ≠ u1 ∧ m ≠ u2 ∧ m ≠ w1 ∧ m ≠ w2 := fun m hm =>
      ⟨fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ (h ▸ hu1U)),
       fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ (h ▸ hu2U)),
       fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ (h ▸ hw1W)),
       fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ (h ▸ hw2W))⟩
    obtain ⟨ha1u1, ha1u2, ha1w1, ha1w2⟩ := hnotUW a1 ha1M
    obtain ⟨hb2u1, hb2u2, hb2w1, hb2w2⟩ := hnotUW b2 hb2M
    obtain ⟨hcu1, hcu2, hcw1, hcw2⟩ := hnotUW c hcM
    -- Explicit 8-arc `P0` and 7-cycle `P1`!
    let P0 : V → V → Prop := fun x y =>
      (x = u1 ∧ y = w2) ∨ (x = w2 ∧ y = a1) ∨ (x = a1 ∧ y = w1) ∨ (x = w1 ∧ y = u2) ∨
      (x = u2 ∧ y = b2) ∨ (x = b2 ∧ y = u1) ∨ (x = w2 ∧ y = c) ∨ (x = c ∧ y = u1)
    let P1 : V → V → Prop := fun x y =>
      (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = c) ∨ (x = c ∧ y = w1) ∨ (x = w1 ∧ y = w2) ∨
      (x = w2 ∧ y = b2) ∨ (x = b2 ∧ y = a1) ∨ (x = a1 ∧ y = u1)
    refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
    · rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
      exacts [h_u1w2, hw2_M a1 ha1M, mem_inNbrs.mp ha1_w1, h_w1u2,
        mem_outNbrs.mp hb2_u2, hM_u1 b2 hb2M, hw2_M c hcM, hM_u1 c hcM]
    · rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
      exacts [h_u1u2, mem_outNbrs.mp hc_u2, mem_inNbrs.mp hc_w1, h_w1w2,
        hw2_M b2 hb2M, h_b2a1, hM_u1 a1 ha1M]
    · rintro x y ⟨h0, h1⟩
      rcases h0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
        rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;>
        (rw [h0a] at p; rw [h0b] at q
         simp only [hu12, hu12.symm, hu1w1, hu1w1.symm, hu1w2, hu1w2.symm, hu2w1, hu2w1.symm,
           hu2w2, hu2w2.symm, hw12, hw12.symm, ha1u1, ha1u1.symm, ha1u2, ha1u2.symm,
           ha1w1, ha1w1.symm, ha1w2, ha1w2.symm, hb2u1, hb2u1.symm, hb2u2, hb2u2.symm,
           hb2w1, hb2w1.symm, hb2w2, hb2w2.symm, hcu1, hcu1.symm, hcu2, hcu2.symm,
           hcw1, hcw1.symm, hcw2, hcw2.symm, ha1b2, ha1b2.symm, ha1c, ha1c.symm,
           hb2c, hb2c.symm] at p q)
    · refine isStrong_of_hub u1 ?_ ?_
      · have e1 : P0 u1 w2 := Or.inl ⟨rfl, rfl⟩
        have e2 : P0 w2 a1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have e3 : P0 a1 w1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have e4 : P0 w1 u2 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have e5 : P0 u2 b2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have e7 : P0 w2 c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        intro v
        rcases hall7 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact (((rtg1 e1).tail e2).tail e3).tail e4
        · exact ((rtg1 e1).tail e2).tail e3
        · exact .single e1
        · exact (rtg1 e1).tail e2
        · exact ((((rtg1 e1).tail e2).tail e3).tail e4).tail e5
        · exact (rtg1 e1).tail e7
      · have e2 : P0 w2 a1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have e3 : P0 a1 w1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have e4 : P0 w1 u2 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have e5 : P0 u2 b2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have e6 : P0 b2 u1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have e8 : P0 c u1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
        intro v
        rcases hall7 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact (rtg1 e5).tail e6
        · exact ((rtg1 e4).tail e5).tail e6
        · exact ((((rtg1 e2).tail e3).tail e4).tail e5).tail e6
        · exact (((rtg1 e3).tail e4).tail e5).tail e6
        · exact .single e6
        · exact .single e8
    · refine isStrong_of_hub u1 ?_ ?_
      · have e1 : P1 u1 u2 := Or.inl ⟨rfl, rfl⟩
        have e2 : P1 u2 c := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have e3 : P1 c w1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have e4 : P1 w1 w2 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have e5 : P1 w2 b2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have e6 : P1 b2 a1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        intro v
        rcases hall7 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact .single e1
        · exact ((rtg1 e1).tail e2).tail e3
        · exact (((rtg1 e1).tail e2).tail e3).tail e4
        · exact (((((rtg1 e1).tail e2).tail e3).tail e4).tail e5).tail e6
        · exact ((((rtg1 e1).tail e2).tail e3).tail e4).tail e5
        · exact (rtg1 e1).tail e2
      · have e2 : P1 u2 c := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have e3 : P1 c w1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have e4 : P1 w1 w2 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have e5 : P1 w2 b2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have e6 : P1 b2 a1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have e7 : P1 a1 u1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
        intro v
        rcases hall7 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact (((((rtg1 e2).tail e3).tail e4).tail e5).tail e6).tail e7
        · exact (((rtg1 e4).tail e5).tail e6).tail e7
        · exact ((rtg1 e5).tail e6).tail e7
        · exact .single e7
        · exact (rtg1 e6).tail e7
        · exact ((((rtg1 e3).tail e4).tail e5).tail e6).tail e7
  · -- CASE `n = 8` (`|M| = 4`): `outNbrs G u2` and `inNbrs G w1` are disjoint 2-sets!
    have hdisj_ab : Disjoint (outNbrs G u2) (inNbrs G w1) := by
      have h := Finset.card_union_add_card_inter (outNbrs G u2) (inNbrs G w1)
      rw [← hM_cov, hM_card, hn8, hdeg_u2, hdeg_w1] at h
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    obtain ⟨aa, haa, ab, hab, haab⟩ := exists_distinct_two (by rw [hdeg_w1])
    have ha_ord : ∃ a1 a2 : V, a1 ∈ inNbrs G w1 ∧ a2 ∈ inNbrs G w1 ∧ a1 ≠ a2 ∧ G.Adj a2 a1 := by
      rcases tour_adj_or hT haab with h | h
      · exact ⟨ab, aa, hab, haa, haab.symm, h⟩
      · exact ⟨aa, ab, haa, hab, haab, h⟩
    obtain ⟨a1, a2, ha1_w1, ha2_w1, ha12, h_a2a1⟩ := ha_ord
    have hAeq : inNbrs G w1 = {a1, a2} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ha1_w1 (Finset.singleton_subset_iff.mpr ha2_w1))
      (by rw [hdeg_w1, Finset.card_pair ha12])).symm
    obtain ⟨ba, hba, bb, hbb, hbab⟩ := exists_distinct_two (by rw [hdeg_u2])
    have hb_ord : ∃ b2 b3 : V, b2 ∈ outNbrs G u2 ∧ b3 ∈ outNbrs G u2 ∧ b2 ≠ b3 ∧ G.Adj b3 b2 := by
      rcases tour_adj_or hT hbab with h | h
      · exact ⟨bb, ba, hbb, hba, hbab.symm, h⟩
      · exact ⟨ba, bb, hba, hbb, hbab, h⟩
    obtain ⟨b2, b3, hb2_u2, hb3_u2, hb23, h_b3b2⟩ := hb_ord
    have hBeq : outNbrs G u2 = {b2, b3} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hb2_u2 (Finset.singleton_subset_iff.mpr hb3_u2))
      (by rw [hdeg_u2, Finset.card_pair hb23])).symm
    have ha1M : a1 ∈ M := hin_w1_M ha1_w1
    have ha2M : a2 ∈ M := hin_w1_M ha2_w1
    have hb2M : b2 ∈ M := hout_u2_M hb2_u2
    have hb3M : b3 ∈ M := hout_u2_M hb3_u2
    have ha1b2 : a1 ≠ b2 := fun h => Finset.disjoint_left.mp hdisj_ab (h ▸ hb2_u2) ha1_w1
    have ha1b3 : a1 ≠ b3 := fun h => Finset.disjoint_left.mp hdisj_ab (h ▸ hb3_u2) ha1_w1
    have ha2b2 : a2 ≠ b2 := fun h => Finset.disjoint_left.mp hdisj_ab (h ▸ hb2_u2) ha2_w1
    have ha2b3 : a2 ≠ b3 := fun h => Finset.disjoint_left.mp hdisj_ab (h ▸ hb3_u2) ha2_w1
    have hall8 : ∀ v : V, v = u1 ∨ v = u2 ∨ v = w1 ∨ v = w2 ∨ v = a1 ∨ v = a2 ∨ v = b2 ∨ v = b3 := fun v => by
      by_cases hv : v ∈ U ∪ W
      · rcases Finset.mem_union.mp hv with hvU | hvW
        · rw [hUeq] at hvU; rcases Finset.mem_insert.mp hvU with rfl | hv'
          · exact Or.inl rfl
          · rw [Finset.mem_singleton.mp hv']; exact Or.inr (Or.inl rfl)
        · rw [hWeq] at hvW; rcases Finset.mem_insert.mp hvW with rfl | hv'
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rw [Finset.mem_singleton.mp hv']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
        rw [hM_cov, hBeq, hAeq] at hvM
        rcases Finset.mem_union.mp hvM with hvB | hvA
        · rcases Finset.mem_insert.mp hvB with rfl | hv'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · rw [Finset.mem_singleton.mp hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · rcases Finset.mem_insert.mp hvA with rfl | hv'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · rw [Finset.mem_singleton.mp hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hnotUW : ∀ m ∈ M, m ≠ u1 ∧ m ≠ u2 ∧ m ≠ w1 ∧ m ≠ w2 := fun m hm =>
      ⟨fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ (h ▸ hu1U)),
       fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ (h ▸ hu2U)),
       fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ (h ▸ hw1W)),
       fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ (h ▸ hw2W))⟩
    obtain ⟨ha1u1, ha1u2, ha1w1, ha1w2⟩ := hnotUW a1 ha1M
    obtain ⟨ha2u1, ha2u2, ha2w1, ha2w2⟩ := hnotUW a2 ha2M
    obtain ⟨hb2u1, hb2u2, hb2w1, hb2w2⟩ := hnotUW b2 hb2M
    obtain ⟨hb3u1, hb3u2, hb3w1, hb3w2⟩ := hnotUW b3 hb3M
    -- Forced arcs `b2 → a2` and `b3 → a2` (from `a2 ∉ W`, `inDeg a2 ≥ 3`, and `a2 → {u1, u2, w1, a1}`!)
    have h_a2_u2 : G.Adj a2 u2 := (tour_adj_or hT ha2u2).resolve_right fun h =>
      Finset.disjoint_left.mp hdisj_ab (mem_outNbrs.mpr h) ha2_w1
    have h_in_a2_sub : inNbrs G a2 ⊆ {w2, b2, b3} := by
      intro v hv
      have hadj := mem_inNbrs.mp hv
      rcases hall8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hadj (tour_not_symm hT (hM_u1 a2 ha2M))
      · exact absurd hadj (tour_not_symm hT h_a2_u2)
      · exact absurd hadj (tour_not_symm hT (mem_inNbrs.mp ha2_w1))
      · exact Finset.mem_insert_self _ _
      · exact absurd hadj (tour_not_symm hT h_a2a1)
      · exact absurd hadj (hT.1 v)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h_a2_in3 : 3 ≤ (inNbrs G a2).card := by
      have h2 := inDeg_ge_of_kArcStrong hT hS (by omega) a2
      have hne2 : (inNbrs G a2).card ≠ 2 := fun h =>
        (Finset.mem_sdiff.mp ha2M).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      omega
    have h_in_a2_eq : inNbrs G a2 = {w2, b2, b3} := Finset.eq_of_subset_of_card_le h_in_a2_sub (by
      rw [Finset.card_insert_of_notMem (by simp [hb2w2.symm, hb3w2.symm]), Finset.card_pair hb23]; omega)
    have h_b2a2 : G.Adj b2 a2 := mem_inNbrs.mp (h_in_a2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have h_b3a2 : G.Adj b3 a2 := mem_inNbrs.mp (h_in_a2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    -- Explicit 8-cycle `P0` and 9-arc `P1` (7-cycle + ear `w2 → b3 → a2`)!
    let P0 : V → V → Prop := fun x y =>
      (x = u1 ∧ y = w2) ∨ (x = w2 ∧ y = a2) ∨ (x = a2 ∧ y = a1) ∨ (x = a1 ∧ y = w1) ∨
      (x = w1 ∧ y = u2) ∨ (x = u2 ∧ y = b3) ∨ (x = b3 ∧ y = b2) ∨ (x = b2 ∧ y = u1)
    let P1 : V → V → Prop := fun x y =>
      (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = b2) ∨ (x = b2 ∧ y = a2) ∨ (x = a2 ∧ y = w1) ∨
      (x = w1 ∧ y = w2) ∨ (x = w2 ∧ y = a1) ∨ (x = a1 ∧ y = u1) ∨
      (x = w2 ∧ y = b3) ∨ (x = b3 ∧ y = a2)
    refine hasStrongDecomp_of_pred P0 P1 ?_ ?_ ?_ ?_ ?_
    · rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
      exacts [h_u1w2, hw2_M a2 ha2M, h_a2a1, mem_inNbrs.mp ha1_w1,
        h_w1u2, mem_outNbrs.mp hb3_u2, h_b3b2, hM_u1 b2 hb2M]
    · rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
      exacts [h_u1u2, mem_outNbrs.mp hb2_u2, h_b2a2, mem_inNbrs.mp ha2_w1,
        h_w1w2, hw2_M a1 ha1M, hM_u1 a1 ha1M, hw2_M b3 hb3M, h_b3a2]
    · rintro x y ⟨h0, h1⟩
      rcases h0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
        rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;>
        (rw [h0a] at p; rw [h0b] at q
         simp only [hu12, hu12.symm, hu1w1, hu1w1.symm, hu1w2, hu1w2.symm, hu2w1, hu2w1.symm,
           hu2w2, hu2w2.symm, hw12, hw12.symm, ha1u1, ha1u1.symm, ha1u2, ha1u2.symm,
           ha1w1, ha1w1.symm, ha1w2, ha1w2.symm, ha2u1, ha2u1.symm, ha2u2, ha2u2.symm,
           ha2w1, ha2w1.symm, ha2w2, ha2w2.symm, hb2u1, hb2u1.symm, hb2u2, hb2u2.symm,
           hb2w1, hb2w1.symm, hb2w2, hb2w2.symm, hb3u1, hb3u1.symm, hb3u2, hb3u2.symm,
           hb3w1, hb3w1.symm, hb3w2, hb3w2.symm, ha12, ha12.symm, hb23, hb23.symm,
           ha1b2, ha1b2.symm, ha1b3, ha1b3.symm, ha2b2, ha2b2.symm, ha2b3, ha2b3.symm] at p q)
    · refine isStrong_of_hub u1 ?_ ?_
      · have e1 : P0 u1 w2 := Or.inl ⟨rfl, rfl⟩
        have e2 : P0 w2 a2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have e3 : P0 a2 a1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have e4 : P0 a1 w1 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have e5 : P0 w1 u2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have e6 : P0 u2 b3 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have e7 : P0 b3 b2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        intro v
        rcases hall8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact ((((rtg1 e1).tail e2).tail e3).tail e4).tail e5
        · exact (((rtg1 e1).tail e2).tail e3).tail e4
        · exact .single e1
        · exact ((rtg1 e1).tail e2).tail e3
        · exact (rtg1 e1).tail e2
        · exact ((((((rtg1 e1).tail e2).tail e3).tail e4).tail e5).tail e6).tail e7
        · exact (((((rtg1 e1).tail e2).tail e3).tail e4).tail e5).tail e6
      · have e2 : P0 w2 a2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have e3 : P0 a2 a1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have e4 : P0 a1 w1 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have e5 : P0 w1 u2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have e6 : P0 u2 b3 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have e7 : P0 b3 b2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        have e8 : P0 b2 u1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
        intro v
        rcases hall8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact ((rtg1 e6).tail e7).tail e8
        · exact (((rtg1 e5).tail e6).tail e7).tail e8
        · exact ((((((rtg1 e2).tail e3).tail e4).tail e5).tail e6).tail e7).tail e8
        · exact ((((rtg1 e4).tail e5).tail e6).tail e7).tail e8
        · exact (((((rtg1 e3).tail e4).tail e5).tail e6).tail e7).tail e8
        · exact .single e8
        · exact (rtg1 e7).tail e8
    · refine isStrong_of_hub u1 ?_ ?_
      · have e1 : P1 u1 u2 := Or.inl ⟨rfl, rfl⟩
        have e2 : P1 u2 b2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have e3 : P1 b2 a2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have e4 : P1 a2 w1 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have e5 : P1 w1 w2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have e6 : P1 w2 a1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have e8 : P1 w2 b3 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
        intro v
        rcases hall8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact .single e1
        · exact (((rtg1 e1).tail e2).tail e3).tail e4
        · exact ((((rtg1 e1).tail e2).tail e3).tail e4).tail e5
        · exact (((((rtg1 e1).tail e2).tail e3).tail e4).tail e5).tail e6
        · exact ((rtg1 e1).tail e2).tail e3
        · exact (rtg1 e1).tail e2
        · exact (((((rtg1 e1).tail e2).tail e3).tail e4).tail e5).tail e8
      · have e2 : P1 u2 b2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have e3 : P1 b2 a2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have e4 : P1 a2 w1 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have e5 : P1 w1 w2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have e6 : P1 w2 a1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have e7 : P1 a1 u1 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        have e9 : P1 b3 a2 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
        intro v
        rcases hall8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact (((((rtg1 e2).tail e3).tail e4).tail e5).tail e6).tail e7
        · exact ((rtg1 e5).tail e6).tail e7
        · exact (rtg1 e6).tail e7
        · exact .single e7
        · exact (((rtg1 e4).tail e5).tail e6).tail e7
        · exact ((((rtg1 e3).tail e4).tail e5).tail e6).tail e7
        · exact ((((rtg1 e9).tail e4).tail e5).tail e6).tail e7

/-- Main theorem proved by strong induction on `Fintype.card V`. -/
private theorem decomp_two_arc_strong :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V), Fintype.card V = n →
      IsTournament G → IsKArcStrong G 2 → HasStrongDecomp G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    intro V _ G hcard hT hS
    by_cases hle1 : n ≤ 1
    · exact decomp_card_le_one (by omega)
    · have hge5 : 5 ≤ n := by
        have := card_ge_five_of_two_arc_strong hT hS (by omega); omega
      by_cases hn5 : n = 5
      · exact decomp_card_five hT hS (by omega)
      · have hge6 : 6 ≤ Fintype.card V := by omega
        -- Step 1: Vertex deletion `G - x` is 2-arc-strong
        by_cases hstep1 : ∃ x : V, IsKArcStrong (delVertex G x) 2
        · obtain ⟨x, hxS⟩ := hstep1
          have hsub_card : Fintype.card {v : V // v ≠ x} = n - 1 := by
            rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
          have hsub := ih (n - 1) (by omega) {v : V // v ≠ x} (delVertex G x) hsub_card
            (isTournament_delVertex hT x) hxS
          exact extend_coloring hT hS (by omega) x hsub
        · push Not at hstep1
          -- Step 2: Cut-vertex `G - x` is not strong
          by_cases hstep2 : ∃ x : V, ¬ IsStrong (delVertex G x)
          · obtain ⟨x, hxnot⟩ := hstep2
            exact decomp_of_cut_vertex hT hS (by omega) x hxnot
          · push Not at hstep2
            -- Step 3: Nontrivial 2-arc-cut `|A| ≥ 2, |B| ≥ 2, |A(A, B)| ≤ 2`
            by_cases hstep3 : ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = univ ∧
                2 ≤ A.card ∧ 2 ≤ B.card ∧ (cutArcs G A B).card ≤ 2
            · obtain ⟨A, B, hd, hu, hA2, hB2, hc2⟩ := hstep3
              exact decomp_of_nontrivial_two_cut hT hS (by omega) hstep2 A B hd hu hA2 hB2 hc2
            · have hno3 : ∀ A B : Finset V, Disjoint A B → A ∪ B = univ →
                  2 ≤ A.card → 2 ≤ B.card → 3 ≤ (cutArcs G A B).card := by
                intro A B hd hu hA2 hB2
                by_contra hlt; exact hstep3 ⟨A, B, hd, hu, hA2, hB2, by omega⟩
              have hUle3 := card_U_le_three_of_no_two_cut hT hge6 hno3
              have hWle3 : (univ.filter (fun v => (inNbrs G v).card = 2)).card ≤ 3 := by
                have hno3_rev : ∀ A B : Finset V, Disjoint A B → A ∪ B = univ →
                    2 ≤ A.card → 2 ≤ B.card → 3 ≤ (cutArcs (rev G) A B).card := by
                  intro A B hd hu hA2 hB2
                  have hge := hno3 B A hd.symm (Finset.union_comm A B ▸ hu) hB2 hA2
                  have hbij : (cutArcs G B A).card = (cutArcs (rev G) A B).card :=
                    Finset.card_bij (fun p _ => p.swap)
                      (fun p hp => by rcases mem_cutArcs.mp hp with ⟨h1, h2, hadj⟩; exact mem_cutArcs.mpr ⟨h2, h1, hadj⟩)
                      (fun _ _ _ _ heq => Prod.swap_injective heq)
                      (fun q hq => by rcases mem_cutArcs.mp hq with ⟨h1, h2, hadj⟩; exact ⟨q.swap, mem_cutArcs.mpr ⟨h2, h1, hadj⟩, Prod.swap_swap q⟩)
                  omega
                have h := card_U_le_three_of_no_two_cut (isTournament_rev hT) hge6 hno3_rev
                simpa [outNbrs_rev] using h
              -- Step 5a: `|U| = 3` or `|W| = 3`
              by_cases hU3 : (univ.filter (fun v => (outNbrs G v).card = 2)).card = 3
              · exact decomp_of_U_eq_three hT hS hge6 hstep2 hU3
              · by_cases hW3 : (univ.filter (fun v => (inNbrs G v).card = 2)).card = 3
                · have hstep2_rev : ∀ x : V, IsStrong (delVertex (rev G) x) := fun x => by
                    have := isStrong_rev (hstep2 x); exact this
                  have hW3' : (univ.filter (fun v => (outNbrs (rev G) v).card = 2)).card = 3 := by
                    simpa [outNbrs_rev] using hW3
                  exact hasStrongDecomp_of_rev (decomp_of_U_eq_three (isTournament_rev hT)
                    (isKArcStrong_rev hS) hge6 hstep2_rev hW3')
                · have hUle2 : (univ.filter (fun v => (outNbrs G v).card = 2)).card ≤ 2 := by omega
                  have hWle2 : (univ.filter (fun v => (inNbrs G v).card = 2)).card ≤ 2 := by omega
                  -- Step 4: Case I (`|A(X, Y)| ≤ 1` in `G - x` with `|X|, |Y| ≥ 2`)
                  by_cases hstep4 : ∃ x : V, ∃ X Y : Finset V, x ∉ X ∧ x ∉ Y ∧ Disjoint X Y ∧
                      insert x (X ∪ Y) = univ ∧ 2 ≤ X.card ∧ 2 ≤ Y.card ∧ (cutArcs G X Y).card ≤ 1
                  · obtain ⟨x, X, Y, hxX, hxY, hdXY, hcov, hX2, hY2, hcutle1⟩ := hstep4
                    -- `n ≥ 7` (since `|U| ≤ 2` rules out `n = 6`!)
                    have hcard7 : 7 ≤ Fintype.card V := by
                      by_contra hlt
                      have hn6 : Fintype.card V = 6 := by omega
                      have hsum := two_mul_sum_outDeg_tournament hT
                      rw [hn6] at hsum
                      let U := univ.filter (fun v => (outNbrs G v).card = 2)
                      have hUle2' : U.card ≤ 2 := hUle2
                      have hge : ∑ _v ∈ U, 2 + ∑ _v ∈ univ \ U, 3 ≤ ∑ v : V, (outNbrs G v).card := by
                        have h1 : ∑ _v ∈ U, 2 ≤ ∑ v ∈ U, (outNbrs G v).card :=
                          Finset.sum_le_sum fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
                        have h2 : ∑ _v ∈ univ \ U, 3 ≤ ∑ v ∈ univ \ U, (outNbrs G v).card :=
                          Finset.sum_le_sum fun v hv => by
                            have hge2 := outDeg_ge_of_kArcStrong hT hS (by omega) v
                            have hne2 : (outNbrs G v).card ≠ 2 := fun h =>
                              (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                            omega
                        have : ∑ v ∈ U, (outNbrs G v).card + ∑ v ∈ univ \ U, (outNbrs G v).card =
                            ∑ v : V, (outNbrs G v).card := by
                          rw [← Finset.sum_union Finset.disjoint_sdiff,
                            Finset.union_sdiff_of_subset (Finset.subset_univ U)]
                        omega
                      simp only [Finset.sum_const, smul_eq_mul,
                        Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hn6] at hge
                      omega
                    -- `(cutArcs G X Y).card = 1` (cannot be 0 since `G - x` is strong!)
                    have hcut1 : (cutArcs G X Y).card = 1 := by
                      have hpos : 1 ≤ (cutArcs G X Y).card := by
                        obtain ⟨a, haX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
                        obtain ⟨b, hbY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
                        have hax : a ≠ x := fun h => hxX (h ▸ haX)
                        have hbx : b ≠ x := fun h => hxY (h ▸ hbY)
                        have hpath := hstep2 x ⟨a, hax⟩ ⟨b, hbx⟩
                        by_contra h0
                        have hstay : ∀ w : {v : V // v ≠ x},
                            Relation.ReflTransGen (delVertex G x).Adj ⟨a, hax⟩ w → w.1 ∈ X := by
                          intro w hw
                          induction hw with
                          | refl => exact haX
                          | @tail p q _ hbc ih =>
                            by_contra hnq
                            have hqm : q.1 ∈ insert x (X ∪ Y) := hcov ▸ Finset.mem_univ q.1
                            have hqY : q.1 ∈ Y := ((Finset.mem_insert.mp hqm).resolve_left q.2 |>
                              Finset.mem_union.mp).resolve_left hnq
                            have : 0 < (cutArcs G X Y).card :=
                              Finset.card_pos.mpr ⟨(p.1, q.1), mem_cutArcs.mpr ⟨ih, hqY, hbc⟩⟩
                            omega
                        exact Finset.disjoint_left.mp hdXY (hstay ⟨b, hbx⟩ hpath) hbY
                      omega
                    exact decomp_of_caseI hT hS hcard7 hno3 hUle2 hWle2 x X Y hxX hxY hdXY hcov
                      hX2 hY2 hcut1
                  · -- Step 5b: Rigid `|U| = |W| = 2, n ∈ {7, 8}`
                    have hno4 : ∀ x : V, ∀ X Y : Finset V, x ∉ X → x ∉ Y → Disjoint X Y →
                        insert x (X ∪ Y) = univ → 2 ≤ X.card → 2 ≤ Y.card →
                        2 ≤ (cutArcs G X Y).card := by
                      intro x X Y hxX hxY hdXY hcov hX2 hY2
                      by_contra hlt; exact hstep4 ⟨x, X, Y, hxX, hxY, hdXY, hcov, hX2, hY2, by omega⟩
                    exact decomp_of_rigid_U2_W2 hT hS hge6 hstep1 hstep2 hUle2 hWle2 hno4

end BJY2

theorem OMA.solution :
    OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1.H1 :=
  fun V _ G hT hS => BJY2.decomp_two_arc_strong (Fintype.card V) V G rfl hT hS

