import OMAStatements.S_mo_486735
import Mathlib

/-!
Based rays form a compact space, since every coordinate lies in a finite graph
sphere. A separator of the punctured boundary cannot be crossed by arbitrarily
long bounded-prefix steps in one compact region avoiding the puncture. Otherwise
a limiting crossing step would join two rays representing the same boundary point.
-/

namespace OMA.R_mo_486735_R1

open OMA.S_mo_486735 Set Topology SimpleGraph

private theorem finite_walk_endpoints {V : Type*} {G : SimpleGraph V}
    (hfin : ∀ v, (G.neighborSet v).Finite) (n : ℕ) (o : V) :
    {v : V | ∃ p : G.Walk o v, p.length = n}.Finite := by
  induction n generalizing o with
  | zero =>
    apply (finite_singleton o).subset
    rintro v ⟨p, hp⟩
    cases p with
    | nil => simp
    | cons h p => simp at hp
  | succ n ih =>
    let _ : Finite (G.neighborSet o) := hfin o
    apply (Set.finite_iUnion fun w : G.neighborSet o => ih w.1).subset
    rintro v ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons h p =>
      exact mem_iUnion.mpr ⟨⟨_, h⟩, p, Nat.succ.inj hp⟩

private theorem finite_sphere {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) (n : ℕ) :
    {v : V | G.dist o v = n}.Finite :=
  (finite_walk_endpoints hfin n o).subset fun v hv => by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist o v
    exact ⟨p, hp.trans hv⟩

private theorem countable_vertices {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) : Countable V := by
  have h : (⋃ n : ℕ, {v : V | G.dist o v = n}) = univ :=
    eq_univ_of_forall fun v => mem_iUnion.mpr ⟨G.dist o v, rfl⟩
  exact countable_univ_iff.mp (h ▸ Set.countable_iUnion fun n => (finite_sphere hc hfin o n).countable)

private theorem compact_rays {V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    {G : SimpleGraph V} (hc : G.Connected)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) : CompactSpace (Ray G o) := by
  have hprod : IsCompact {r : ℕ → V | ∀ n, G.dist o (r n) = n} :=
    isCompact_pi_infinite fun n => (finite_sphere hc hfin o n).isCompact
  have hclosed : IsClosed {r : ℕ → V | r 0 = o ∧ ∀ i j, G.dist (r i) (r j) = Nat.dist i j} := by
    rw [show {r : ℕ → V | r 0 = o ∧ ∀ i j, G.dist (r i) (r j) = Nat.dist i j} =
      {r : ℕ → V | r 0 = o} ∩ ⋂ i, ⋂ j, {r : ℕ → V | G.dist (r i) (r j) = Nat.dist i j} by
        ext r
        simp]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter (isClosed_iInter fun i =>
      isClosed_iInter fun j => ?_)
    exact (isClosed_discrete {p : V × V | G.dist p.1 p.2 = Nat.dist i j}).preimage
      ((continuous_apply (A := fun _ : ℕ => V) i).prodMk (continuous_apply j))
  apply isCompact_iff_compactSpace.mp
  refine hprod.of_isClosed_subset hclosed ?_
  intro r hr n
  rw [← hr.1, hr.2, Nat.dist_zero_left]

private theorem iso_dist {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}
    (e : G ≃g J) (hc : G.Connected) (a b : V) : J.dist (e a) (e b) = G.dist a b := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
    have h := J.dist_le (p.map e.toHom)
    change J.dist (e a) (e b) ≤ (p.map e.toHom).length at h
    rwa [Walk.length_map, hp] at h
  · obtain ⟨p, hp⟩ := (e.connected_iff.mp hc).exists_walk_length_eq_dist (e a) (e b)
    have h := G.dist_le (p.map e.symm.toHom)
    change G.dist (e.symm (e a)) (e.symm (e b)) ≤ (p.map e.symm.toHom).length at h
    rwa [RelIso.symm_apply_apply, RelIso.symm_apply_apply, Walk.length_map, hp] at h

private theorem iso_one_ended {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}
    (e : G ≃g J) (he : IsOneEnded G) : IsOneEnded J := by
  intro F hf
  have hpre : (e ⁻¹' F).Finite := hf.preimage e.injective.injOn
  let i : G.induce (e ⁻¹' F)ᶜ ≃g J.induce Fᶜ := e.induce
    ⟨fun _ h => h, e.injective.injOn, fun y hy => ⟨e.symm y, by simpa using hy, by simp⟩⟩
  have hinf (C : (G.induce (e ⁻¹' F)ᶜ).ConnectedComponent) :
      (i.connectedComponentEquiv C).supp.Infinite ↔ C.supp.Infinite := by
    change (C.map i.toHom).supp.Infinite ↔ C.supp.Infinite
    exact not_congr (C.isoEquivSupp i).finite_iff.symm
  obtain ⟨C, hC, hunique⟩ := he (e ⁻¹' F) hpre
  refine ⟨i.connectedComponentEquiv C, (hinf C).mpr hC, ?_⟩
  intro A hA
  obtain ⟨B, rfl⟩ := i.connectedComponentEquiv.surjective A
  exact congrArg i.connectedComponentEquiv (hunique B ((hinf B).mp hA))

private def mapRay {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}
    (e : G ≃g J) (hc : G.Connected) {o : V} (r : Ray G o) : Ray J (e o) :=
  ⟨e ∘ r.1, congrArg e r.2.1, fun i j => (iso_dist e hc _ _).trans (r.2.2 i j)⟩

private theorem mapRay_surjective {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}
    (e : G ≃g J) (hc : G.Connected) (o : V) : Function.Surjective (mapRay e hc (o := o)) := by
  intro r
  have h (i j : ℕ) := iso_dist e hc (e.symm (r.1 i)) (e.symm (r.1 j))
  simp only [RelIso.apply_symm_apply, r.2.2] at h
  refine ⟨⟨e.symm ∘ r.1, ?_, fun i j => (h i j).symm⟩, Subtype.ext (funext fun i => e.apply_symm_apply _)⟩
  exact (congrArg e.symm r.2.1).trans (e.symm_apply_apply o)

private def prefixStep {V : Type*} {G : SimpleGraph V} {o : V}
    (D k n : ℕ) (w r s : Ray G o) : Prop :=
  D < G.dist (r.1 k) (w.1 k) ∧ D < G.dist (s.1 k) (w.1 k) ∧
    ∀ i ≤ n, G.dist (r.1 i) (s.1 i) ≤ D

private theorem compact_chain_argument {V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    {G : SimpleGraph V} (hc : G.Connected) (hfin : ∀ v, (G.neighborSet v).Finite)
    (o : V) (D : ℕ)
    (hbound : ∀ r s : Ray G o, (∃ B : ℕ, ∀ i, G.dist (r.1 i) (s.1 i) ≤ B) ↔
      ∀ i, G.dist (r.1 i) (s.1 i) ≤ D)
    (hchain : ∀ w r s : Ray G o,
      (∃ i, D < G.dist (r.1 i) (w.1 i)) → (∃ i, D < G.dist (s.1 i) (w.1 i)) →
      ∃ k, ∀ n, Relation.ReflTransGen (prefixStep D k n w) r s)
    (ξ : Boundary G hc o) : IsPreconnected ({ξ}ᶜ : Set (Boundary G hc o)) := by
  classical
  let _ := compact_rays hc hfin o
  let q : Ray G o → Boundary G hc o := Quotient.mk _
  have hq : Continuous q := continuous_quotient_mk'
  have hqrel (r s : Ray G o) : q r = q s ↔ ∀ i, G.dist (r.1 i) (s.1 i) ≤ D :=
    ⟨fun h => (hbound r s).mp (Quotient.exact h), fun h => Quotient.sound ((hbound r s).mpr h)⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep ξ
  change IsPreconnected ({q w}ᶜ : Set (Boundary G hc o))
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro U W hU hW hcover hdisj
  by_contra! h
  obtain ⟨x, hx, hxU⟩ := not_subset.mp h.1
  obtain ⟨y, hy, hyW⟩ := not_subset.mp h.2
  obtain ⟨r, rfl⟩ := Quotient.exists_rep y
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  have hr : ∃ i, D < G.dist (r.1 i) (w.1 i) := by
    by_contra! hle
    exact hy ((hqrel r w).mpr hle)
  have hs : ∃ i, D < G.dist (s.1 i) (w.1 i) := by
    by_contra! hle
    exact hx ((hqrel s w).mpr hle)
  obtain ⟨k, hk⟩ := hchain w r s hr hs
  let K : Set (Ray G o) := {a | D < G.dist (a.1 k) (w.1 k)}
  have hK : IsClosed K := (isClosed_discrete {v : V | D < G.dist v (w.1 k)}).preimage
    ((continuous_apply (A := fun _ : ℕ => V) k).comp
      (continuous_subtype_val : Continuous (Subtype.val : Ray G o → ℕ → V)))
  have havoid {a : Ray G o} (ha : a ∈ K) : q a ∈ ({q w}ᶜ : Set _) :=
    fun he => (not_le_of_gt ha) ((hqrel a w).mp he k)
  let A := K \ q ⁻¹' W
  let B := K \ q ⁻¹' U
  have hA : IsClosed A := hK.inter (hW.preimage hq).isClosed_compl
  have hB : IsClosed B := hK.inter (hU.preimage hq).isClosed_compl
  let T (n : ℕ) : Set (Ray G o × Ray G o) :=
    (A ×ˢ B) ∩ {a | ∀ i ≤ n, G.dist (a.1.1 i) (a.2.1 i) ≤ D}
  have hTclosed (n : ℕ) : IsClosed (T n) := by
    change IsClosed ((A ×ˢ B) ∩ _)
    apply (hA.prod hB).inter
    rw [show {a : Ray G o × Ray G o | ∀ i ≤ n, G.dist (a.1.1 i) (a.2.1 i) ≤ D} =
      ⋂ i : ℕ, ⋂ (_ : i ≤ n), {a | G.dist (a.1.1 i) (a.2.1 i) ≤ D} by ext a; simp]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    have he := (continuous_apply (A := fun _ : ℕ => V) i).comp
      (continuous_subtype_val : Continuous (Subtype.val : Ray G o → ℕ → V))
    exact (isClosed_discrete {p : V × V | G.dist p.1 p.2 ≤ D}).preimage
      ((he.comp continuous_fst).prodMk (he.comp continuous_snd))
  have hT (n : ℕ) : (T n).Nonempty := by
    by_contra hempty
    apply hxU
    have hprop {a b : Ray G o} (hab : prefixStep D k n w a b) (ha : q a ∈ U) : q b ∈ U := by
      by_contra hb
      have hnW : q a ∉ W := fun hw =>
        (Set.eq_empty_iff_forall_notMem.mp hdisj (q a)) ⟨havoid hab.1, ha, hw⟩
      exact hempty ⟨(a,b), ⟨⟨hab.1, hnW⟩, ⟨hab.2.1, hb⟩⟩, hab.2.2⟩
    have hwalk {a b : Ray G o} (p : Relation.ReflTransGen (prefixStep D k n w) a b)
        (ha : q a ∈ U) : q b ∈ U := by
      induction p with
      | refl => exact ha
      | tail _ hstep ih => exact hprop hstep ih
    exact hwalk (hk n) ((hcover hy).resolve_right hyW)
  obtain ⟨⟨a,b⟩, hab⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n p hp => ⟨hp.1, fun i hi => hp.2 i (hi.trans (Nat.le_succ n))⟩) hT
    ((hTclosed 0).isCompact) hTclosed
  have hz (n : ℕ) := mem_iInter.mp hab n
  have he : q a = q b := (hqrel a b).mpr fun i => (hz i).2 i le_rfl
  have ha : q a ∈ U := (hcover (havoid (hz 0).1.1.1)).resolve_right (hz 0).1.1.2
  have hb : q b ∈ U := he ▸ ha
  exact (hz 0).1.2.2 hb

/-- Hyperbolicity gives a single bound for all equivalent based rays. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → IsHyperbolic G → ∀ o : V,
    ∃ D : ℕ, ∀ r s : Ray G o, (∃ B : ℕ, ∀ i, G.dist (r.1 i) (s.1 i) ≤ B) ↔
      ∀ i, G.dist (r.1 i) (s.1 i) ≤ D

/-- One-ended transitive hyperbolic graphs admit arbitrarily long bounded-prefix
chains between two rays while their vertices at a fixed depth avoid the third ray. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
    (∀ v w, ∃ e : G ≃g G, e v = w) → IsHyperbolic G → IsOneEnded G →
    ∀ (o : V) (D : ℕ),
      (∀ r s : Ray G o, (∃ B : ℕ, ∀ i, G.dist (r.1 i) (s.1 i) ≤ B) ↔
        ∀ i, G.dist (r.1 i) (s.1 i) ≤ D) →
      ∀ w r s : Ray G o,
        (∃ i, D < G.dist (r.1 i) (w.1 i)) → (∃ i, D < G.dist (s.1 i) (w.1 i)) →
        ∃ k, ∀ n, Relation.ReflTransGen (prefixStep D k n w) r s

theorem main : H1 → H2 → type_of% @OMA.S_mo_486735.main := by
  intro hb ht V G hc hf htr hh he
  let _ : TopologicalSpace V := ⊥
  let _ : DiscreteTopology V := ⟨rfl⟩
  intro o ξ
  let _ := countable_vertices hc hf o
  let vertices : V ≃ Shrink.{0} V := equivShrink.{0} V
  let J : SimpleGraph (Shrink.{0} V) := G.map vertices
  let e : G ≃g J := Iso.map vertices G
  let f := mapRay e hc (o := o)
  have hd (r s : Ray G o) (i : ℕ) : J.dist ((f r).1 i) ((f s).1 i) = G.dist (r.1 i) (s.1 i) :=
    iso_dist e hc _ _
  have hcJ := e.connected_iff.mp hc
  have hfJ (v : Shrink.{0} V) : (J.neighborSet v).Finite := by
    obtain ⟨v, rfl⟩ := e.surjective v
    let _ : Finite (G.neighborSet v) := hf v
    exact Finite.of_equiv _ (e.mapNeighborSet v)
  have htrJ (v w : Shrink.{0} V) : ∃ g : J ≃g J, g v = w := by
    obtain ⟨g, hg⟩ := htr (e.symm v) (e.symm w)
    exact ⟨e.symm.trans (g.trans e), by simpa using congrArg e hg⟩
  have hhJ : IsHyperbolic J := by
    obtain ⟨δ, hδ⟩ := hh
    refine ⟨δ, ?_⟩
    intro a b c d
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨c, rfl⟩ := e.surjective c
    obtain ⟨d, rfl⟩ := e.surjective d
    simpa only [iso_dist e hc] using hδ a b c d
  obtain ⟨D, hD⟩ := hb _ J hcJ hhJ (e o)
  apply compact_chain_argument hc hf o D (fun r s => by simpa only [hd] using hD (f r) (f s)) _ ξ
  intro w r s hr hs
  obtain ⟨k, hk⟩ := ht _ J hcJ hfJ htrJ hhJ (iso_one_ended e he) (e o) D hD (f w) (f r) (f s)
    (by simpa only [hd] using hr) (by simpa only [hd] using hs)
  refine ⟨k, fun n => ?_⟩
  have hf_inj : Function.Injective f := fun a b h =>
    Subtype.ext (funext fun i => e.injective (congrArg (fun p : Ray J (e o) => p.1 i) h))
  have hrel {a b : Ray G o} : prefixStep D k n (f w) (f a) (f b) ↔ prefixStep D k n w a b := by
    simp only [prefixStep, hd]
  have transfer (t : Ray J (e o)) (p : Relation.ReflTransGen (prefixStep D k n (f w)) (f r) t) :
      ∀ b : Ray G o, f b = t → Relation.ReflTransGen (prefixStep D k n w) r b := by
    induction p with
    | refl =>
      intro b h
      rw [hf_inj h]
    | @tail a b _ step ih =>
      intro y hy
      obtain ⟨x, hx⟩ := mapRay_surjective e hc o a
      change f x = a at hx
      have hstep : prefixStep D k n (f w) (f x) (f y) := by
        simpa only [hx, hy] using step
      exact (ih x hx).tail (hrel.mp hstep)
  exact transfer (f s) (hk n) s rfl

end OMA.R_mo_486735_R1
