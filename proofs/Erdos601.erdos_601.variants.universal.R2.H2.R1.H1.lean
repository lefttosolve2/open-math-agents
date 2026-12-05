import OMAReductions.R_Erdos601_erdos_601_variants_universal_R2_H2_R1

/-!
Proof of `Erdos601.erdos_601.variants.universal.R2.H2.R1.H1` (Kőnig's Infinity Lemma).

For a locally finite graph `G` on `α.ToType` and a finite forbidden set `F : Finset α.ToType`,
define `ReachOut G F u` as the set of vertices reachable from `u` by a walk whose tail avoids `F`.
1. **Extension Step**: if `ReachOut G F u` is infinite, then removing `u` leaves an infinite set
   `S`. Converting each walk `u → w` (`w ∈ S`) to a simple path (`Walk.toPath`) yields a first
   neighbor `v` of `u` with `v ∉ F` and a residual walk from `v` to `w` whose tail avoids
   `insert u F`. Because `{v | G.Adj u v}` is finite, the infinite pigeonhole principle produces
   a neighbor `v ∉ F` with `ReachOut G (insert u F) v` infinite.
2. **Recursive Construction**: starting at `(v₀, ∅)` (where `ReachOut G ∅ v₀ = {w | G.Reachable v₀ w}`
   is infinite), iterating the extension step produces a sequence `(u_n, F_n)` with `G.Adj u_n u_{n+1}`,
   `u_i ∈ F_j` for all `i < j`, and `u_j ∉ F_j`, yielding an injective infinite path `n ↦ u_n`.
-/

namespace OMA.P_Erdos601_erdos_601_variants_universal_R2_H2_R1_H1

open SimpleGraph
open scoped Classical

private def ReachOut {V : Type*} (G : SimpleGraph V) (F : Finset V) (u : V) : Set V :=
  {w : V | ∃ p : G.Walk u w, ∀ x ∈ p.support.tail, x ∉ F}

private lemma konig_step {V : Type*} (G : SimpleGraph V)
    (hlf : ∀ v : V, {w : V | G.Adj v w}.Finite)
    (F : Finset V) (u : V) (hinf : (ReachOut G F u).Infinite) :
    ∃ v : V, G.Adj u v ∧ v ∉ F ∧ (ReachOut G (insert u F) v).Infinite := by
  have hS : (ReachOut G F u \ {u}).Infinite := hinf.diff (Set.finite_singleton u)
  let N : Set V := {v : V | G.Adj u v ∧ v ∉ F}
  have hN_fin : N.Finite := (hlf u).subset (fun _ hv => hv.1)
  have hcover : ReachOut G F u \ {u} ⊆ ⋃ v ∈ N, ReachOut G (insert u F) v := by
    rintro w ⟨⟨p, hp⟩, hwu⟩
    have hwu' : u ≠ w := fun h => hwu (Set.mem_singleton_iff.mpr h.symm)
    let q := p.toPath
    have hq_sub : ∀ x ∈ q.1.support, x ∈ p.support := fun x hx =>
      SimpleGraph.Walk.support_toPath_subset p hx
    have hq_nodup : q.1.support.Nodup := q.2.support_nodup
    cases hq_eq : q.1 with
    | nil => exact absurd rfl hwu'
    | @cons _ v _ huv r =>
      rw [hq_eq] at hq_nodup hq_sub
      have hnotu_tail : ∀ x ∈ r.support, x ≠ u := by
        intro x hx hxu
        have hcons := List.nodup_cons.mp hq_nodup
        exact hcons.1 (hxu ▸ hx)
      have htail_avoid : ∀ x ∈ r.support, x ∉ insert u F := by
        intro x hx
        rw [Finset.mem_insert]
        push Not
        refine ⟨hnotu_tail x hx, ?_⟩
        have hxp : x ∈ p.support := hq_sub x (List.mem_cons_of_mem u hx)
        cases hp_eq : p with
        | nil =>
          rw [hp_eq] at hxp
          simp only [Walk.support_nil, List.mem_singleton] at hxp
          exact absurd hxp (hnotu_tail x hx)
        | cons _ p' =>
          rw [hp_eq] at hxp hp
          rcases List.mem_cons.mp hxp with hxu | hxt
          · exact absurd hxu (hnotu_tail x hx)
          · exact hp x hxt
      have hv_mem : v ∈ r.support := Walk.start_mem_support r
      have hv_notF : v ∉ F := fun hvF =>
        (htail_avoid v hv_mem) (Finset.mem_insert_of_mem hvF)
      refine Set.mem_biUnion ⟨huv, hv_notF⟩ ?_
      exact ⟨r, fun x hx => htail_avoid x (List.mem_of_mem_tail hx)⟩
  by_contra hall
  push Not at hall
  have hfin_union : (⋃ v ∈ N, ReachOut G (insert u F) v).Finite :=
    hN_fin.biUnion fun v hv => hall v hv.1 hv.2
  exact hS (hfin_union.subset hcover)

private structure State {V : Type*} (G : SimpleGraph V) where
  cur : V
  prev : Finset V
  not_mem : cur ∉ prev
  inf : (ReachOut G prev cur).Infinite

private noncomputable def nextState {V : Type*} (G : SimpleGraph V)
    (hlf : ∀ v : V, {w : V | G.Adj v w}.Finite) (s : State G) : State G :=
  let h := konig_step G hlf s.prev s.cur s.inf
  { cur := h.choose
    prev := insert s.cur s.prev
    not_mem := by
      rw [Finset.mem_insert]
      push Not
      exact ⟨(G.ne_of_adj h.choose_spec.1).symm, h.choose_spec.2.1⟩
    inf := h.choose_spec.2.2 }

private noncomputable def seqState {V : Type*} (G : SimpleGraph V)
    (hlf : ∀ v : V, {w : V | G.Adj v w}.Finite) (s₀ : State G) : ℕ → State G
  | 0 => s₀
  | n + 1 => nextState G hlf (seqState G hlf s₀ n)

private lemma seqState_adj {V : Type*} (G : SimpleGraph V)
    (hlf : ∀ v : V, {w : V | G.Adj v w}.Finite) (s₀ : State G) (n : ℕ) :
    G.Adj (seqState G hlf s₀ n).cur (seqState G hlf s₀ (n + 1)).cur :=
  (konig_step G hlf (seqState G hlf s₀ n).prev (seqState G hlf s₀ n).cur
    (seqState G hlf s₀ n).inf).choose_spec.1

private lemma seqState_prev_mono {V : Type*} (G : SimpleGraph V)
    (hlf : ∀ v : V, {w : V | G.Adj v w}.Finite) (s₀ : State G) {i j : ℕ} (hij : i < j) :
    (seqState G hlf s₀ i).cur ∈ (seqState G hlf s₀ j).prev := by
  induction j with
  | zero => omega
  | succ k ih =>
    change (seqState G hlf s₀ i).cur ∈ insert (seqState G hlf s₀ k).cur (seqState G hlf s₀ k).prev
    rw [Finset.mem_insert]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact Or.inr (ih hlt)
    · exact Or.inl rfl

end OMA.P_Erdos601_erdos_601_variants_universal_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_universal_R2_H2_R1.H1 := by
  intro α G hlf ⟨v₀, hv₀⟩
  have hinf0 : (OMA.P_Erdos601_erdos_601_variants_universal_R2_H2_R1_H1.ReachOut G ∅ v₀).Infinite := by
    refine hv₀.mono ?_
    rintro w ⟨p⟩
    exact ⟨p, fun _ _ => Finset.notMem_empty _⟩
  let s₀ : OMA.P_Erdos601_erdos_601_variants_universal_R2_H2_R1_H1.State G :=
    ⟨v₀, ∅, Finset.notMem_empty v₀, hinf0⟩
  let seq := OMA.P_Erdos601_erdos_601_variants_universal_R2_H2_R1_H1.seqState G hlf s₀
  refine ⟨fun n => (seq n).cur, ?_, fun n =>
    OMA.P_Erdos601_erdos_601_variants_universal_R2_H2_R1_H1.seqState_adj G hlf s₀ n⟩
  intro i j hEq
  dsimp only [seq] at hEq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hmem := OMA.P_Erdos601_erdos_601_variants_universal_R2_H2_R1_H1.seqState_prev_mono
      G hlf s₀ hij
    rw [hEq] at hmem
    exact absurd hmem (seq j).not_mem
  · rfl
  · have hmem := OMA.P_Erdos601_erdos_601_variants_universal_R2_H2_R1_H1.seqState_prev_mono
      G hlf s₀ hji
    rw [← hEq] at hmem
    exact absurd hmem (seq i).not_mem
