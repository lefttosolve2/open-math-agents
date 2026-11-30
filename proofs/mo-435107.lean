import OMAStatements.S_mo_435107
import Mathlib

namespace H435107

open SimpleGraph OMA.S_mo_435107 OMA.S_mo_435107.TopGraph

lemma acyclic_of_level {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (hne : ∀ x y, G.Adj x y → f x ≠ f y)
    (hpar : ∀ x y z, G.Adj x y → G.Adj x z → f y < f x → f z < f x → y = z) :
    G.IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image c.support.toFinset f
    ⟨v, by simp⟩
  rw [List.mem_toFinset] at hu
  have hc' := (Walk.isCycle_rotate (c := c) hu).mpr hc
  set d := c.rotate u hu with hd
  have hnil : ¬ d.Nil := hc'.not_nil
  have h1 : G.Adj u d.snd := Walk.adj_snd hnil
  have h2 : G.Adj d.penultimate u := Walk.adj_penultimate hnil
  have m1 : d.snd ∈ c.support := by
    rw [← Walk.mem_support_rotate_iff c u hu]
    exact d.getVert_mem_support 1
  have m2 : d.penultimate ∈ c.support := by
    rw [← Walk.mem_support_rotate_iff c u hu]
    exact d.getVert_mem_support _
  have l1 : f d.snd < f u :=
    lt_of_le_of_ne (hmax _ (List.mem_toFinset.mpr m1)) (hne _ _ h1).symm
  have l2 : f d.penultimate < f u :=
    lt_of_le_of_ne (hmax _ (List.mem_toFinset.mpr m2)) (hne _ _ h2.symm).symm
  exact hc'.snd_ne_penultimate (hpar _ _ _ h1 h2.symm l1 l2)

universe u v

abbrev ray : TopGraph.{u, v} where
  Vertex := ULift.{u} ℕ
  Edge := ULift.{v} ℕ
  source e := ⟨e.down⟩
  target e := ⟨e.down + 1⟩

lemma adj_ll (a b : ULift.{u} ℕ) :
    ¬ (ray.{u, v}.incidenceGraph.Adj (Sum.inl a) (Sum.inl b)) := by
  simp [incidenceGraph, incidenceAdj]

lemma adj_rr (a b : ULift.{v} ℕ) :
    ¬ (ray.{u, v}.incidenceGraph.Adj (Sum.inr a) (Sum.inr b)) := by
  simp [incidenceGraph, incidenceAdj]

lemma adj_lr (a : ULift.{u} ℕ) (b : ULift.{v} ℕ) :
    ray.{u, v}.incidenceGraph.Adj (Sum.inl a) (Sum.inr b) ↔
      (a.down = b.down ∨ a.down = b.down + 1) := by
  simp [incidenceGraph, incidenceAdj, ray, ULift.ext_iff]

lemma adj_rl (a : ULift.{u} ℕ) (b : ULift.{v} ℕ) :
    ray.{u, v}.incidenceGraph.Adj (Sum.inr b) (Sum.inl a) ↔
      (a.down = b.down ∨ a.down = b.down + 1) := by
  rw [SimpleGraph.adj_comm]; exact adj_lr a b

def lev : ULift.{u} ℕ ⊕ ULift.{v} ℕ → ℕ :=
  Sum.elim (fun a => 2 * a.down) (fun e => 2 * e.down + 1)

lemma ray_acyclic : ray.{u, v}.incidenceGraph.IsAcyclic := by
  apply acyclic_of_level _ lev
  · rintro (a | a) (b | b) h
    · exact absurd h (adj_ll a b)
    · simp [lev]; omega
    · simp [lev]; omega
    · exact absurd h (adj_rr a b)
  · rintro (a | a) (b | b) (c | c) h1 h2 l1 l2
    · exact absurd h1 (adj_ll a b)
    · exact absurd h1 (adj_ll a b)
    · exact absurd h2 (adj_ll a c)
    · rw [adj_lr] at h1 h2
      simp [lev] at l1 l2
      congr 1
      ext
      omega
    · rw [adj_rl] at h1 h2
      simp [lev] at l1 l2
      congr 1
      ext
      omega
    · exact absurd h2 (adj_rr a c)
    · exact absurd h1 (adj_rr a b)
    · exact absurd h1 (adj_rr a b)

lemma reach_inl (n : ℕ) :
    ray.{u, v}.incidenceGraph.Reachable (Sum.inl ⟨0⟩) (Sum.inl ⟨n⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a1 : ray.{u, v}.incidenceGraph.Adj (Sum.inl ⟨n⟩) (Sum.inr ⟨n⟩) := by
      rw [adj_lr]; left; rfl
    have a2 : ray.{u, v}.incidenceGraph.Adj (Sum.inr ⟨n⟩) (Sum.inl ⟨n + 1⟩) := by
      rw [adj_rl]; right; rfl
    exact ih.trans (a1.reachable.trans a2.reachable)

lemma ray_isTree : ray.{u, v}.IsTree := by
  refine ⟨fun e => ?_, ⟨?_, ray_acyclic⟩⟩
  · show (⟨e.down⟩ : ULift.{u} ℕ) ≠ ⟨e.down + 1⟩
    intro h; have := congrArg ULift.down h; simp at this
  · rw [connected_iff]
    refine ⟨?_, ⟨Sum.inl ⟨0⟩⟩⟩
    have key : ∀ x, ray.{u, v}.incidenceGraph.Reachable (Sum.inl ⟨0⟩) x := by
      rintro (a | a)
      · exact reach_inl a.down
      · exact (reach_inl a.down).trans (Adj.reachable (by rw [adj_lr]; left; rfl))
    intro x y
    exact (key x).symm.trans (key y)

def hgt : ULift.{u} ℕ ⊕ (ULift.{v} ℕ × Interval) → ℝ :=
  Sum.elim (fun a => (a.down : ℝ)) (fun p => (p.1.down : ℝ) + (p.2 : ℝ))

lemma hresp (a b : ray.{u, v}.Vertex ⊕ (ray.{u, v}.Edge × Interval))
    (h : Relation.EqvGen ray.GlueStep a b) : hgt a = hgt b := by
  induction h with
  | rel x y hs =>
    rcases hs with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · simp [hgt, ray, zeroI]
    · simp [hgt, ray, oneI]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

def H (x : ray.{u, v}.Realization) : ℝ := Quotient.lift (s := ray.glueSetoid) hgt (fun a b h => hresp a b h) x

lemma H_cont : Continuous H.{u, v} := by
  letI : TopologicalSpace (ULift.{u} ℕ) := ⊥
  letI : TopologicalSpace (ULift.{v} ℕ) := ⊥
  apply continuous_coinduced_dom.mpr
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_bot
  · change Continuous (fun p : ray.{u, v}.Edge × Interval => (p.1.down : ℝ) + (p.2 : ℝ))
    refine Continuous.add ?_ ?_
    · exact (continuous_bot (f := fun a : ULift.{v} ℕ => (a.down : ℝ))).comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd

end H435107

open H435107 OMA.S_mo_435107 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435107.main) := by
  intro h
  have hinf : ray.HasInfinitePart :=
    Or.inl (Infinite.of_injective (fun n : ℕ => ULift.up n) ULift.up_injective)
  obtain ⟨e, -, r, hre, -⟩ := h.2 ray hinf ray_isTree
  have : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : IsCompact (Set.range (H ∘ r)) := isCompact_range (H_cont.comp r.continuous)
  obtain ⟨M, hM⟩ := hc.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hmem : H (Quotient.mk _ (Sum.inl ⟨n⟩)) ∈ Set.range (H ∘ r) := by
    refine ⟨e (Quotient.mk _ (Sum.inl ⟨n⟩)), ?_⟩
    have := congrArg (fun φ => φ (Quotient.mk ray.glueSetoid (Sum.inl ⟨n⟩))) hre
    exact congrArg H this
  have := hM hmem
  have h2 : H (Quotient.mk ray.glueSetoid (Sum.inl ⟨n⟩)) = n := rfl
  rw [h2] at this
  linarith
