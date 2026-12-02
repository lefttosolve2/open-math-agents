import OMAStatements.S_mo_440608

/-!
# Reduction R1 for `mo-440608`

The target asks, for every infinite connected locally finite vertex-transitive graph `G`, for three
structures at once: a leafless spanning tree, a partition of `V` into one-way infinite paths of `G`,
and a partition of `V` into two-way infinite paths of `G`.

The reduction uses two implications that hold for arbitrary graphs (neither vertex-transitivity nor
local finiteness is used):

* `H2`: a spanning forest of double rays can be completed to a leafless spanning tree. If
  `e : C x Z ~= V` indexes the forest `F`, every vertex has degree exactly `2` in `F`, so *every*
  spanning tree `T` of `G` with `F <= T <= G` (one exists because `G` is connected) is leafless.
* `H3`: a spanning forest of double rays can be cut into a spanning forest of rays.

Hence the target follows from clause 3 alone, and `H1` - clause 3 for graphs of the statement's
class - is the only open content of the problem.

Because the statement quantifies over `V : Type u` while the hypotheses must be separate `Prop`s,
they are stated here at universe `0`, and `main` transports the problem down to the countable
vertex type of `G` (connected + locally finite implies countable) and the conclusions back.
-/

namespace OMA.R_mo_440608_R1

open SimpleGraph

universe u

/-- A connected locally finite graph has a countable vertex set: the finite layers obtained by
iterating `add all neighbours` from one vertex cover everything, since every walk of length `n`
starting at that vertex stays inside layer `n`. -/
private lemma countable_of_connected_locally_finite
    {V : Type u} (G : SimpleGraph V) (hc : G.Connected)
    (hl : ∀ v, (G.neighborSet v).Finite) (v₀ : V) :
    Countable V := by
  classical
  let L : ℕ → Set V := fun n =>
    Nat.rec {v₀} (fun _ S => S ∪ ⋃ v ∈ S, G.neighborSet v) n
  have hL0 : L 0 = {v₀} := rfl
  have hLsucc : ∀ n, L (n + 1) = L n ∪ ⋃ v ∈ L n, G.neighborSet v := fun n => rfl
  have hLfin : ∀ n, (L n).Finite := by
    intro n
    induction n with
    | zero => rw [hL0]; exact Set.finite_singleton v₀
    | succ n ih =>
      rw [hLsucc]
      exact Set.Finite.union ih (Set.Finite.biUnion ih (fun v _ => hl v))
  have key : ∀ (a b : V) (p : G.Walk a b) (k : ℕ), a ∈ L k → b ∈ L (k + p.length) := by
    intro a b p
    induction p with
    | nil =>
      intro k hk
      simpa using hk
    | @cons a c d hac q ih =>
      intro k hk
      have hc1 : c ∈ L (k + 1) := by
        rw [hLsucc]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, hk, hac⟩)
      have := ih (k + 1) hc1
      rwa [show k + 1 + q.length = k + (q.length + 1) by omega] at this
  have cover : ∀ v : V, ∃ n, v ∈ L n := by
    intro v
    obtain ⟨p⟩ := hc.preconnected v₀ v
    exact ⟨p.length, by simpa using key v₀ v p 0 (by rw [hL0]; simp)⟩
  have hsub : (Set.univ : Set V) ⊆ ⋃ n, L n := by
    intro v _
    obtain ⟨n, hn⟩ := cover v
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hunion : (⋃ n, L n).Countable :=
    Set.countable_iUnion (fun n => (hLfin n).countable)
  exact Set.countable_univ_iff.mp (hunion.mono hsub)

/-- Moving the index type of a path decomposition up from universe `0`. -/
private lemma lift_index
    {A : Type} [Add A] [OfNat A 1] {V : Type u} {G : SimpleGraph V} {W : Type} (eW : W ≃ V)
    {C₀ : Type} {e₀ : C₀ × A ≃ W}
    (h : ∀ (c : C₀) (i : A), G.Adj (eW (e₀ (c, i))) (eW (e₀ (c, i + 1)))) :
    ∃ (C : Type u) (e : C × A ≃ V), ∀ (c : C) (i : A), G.Adj (e (c, i)) (e (c, i + 1)) := by
  have hval : ∀ (c : ULift.{u} C₀) (i : A),
      (((Equiv.ulift.prodCongr (Equiv.refl A)).trans e₀).trans eW) (c, i) = eW (e₀ (c.down, i)) := by
    intro c i
    simp [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.ulift_apply]
  refine ⟨ULift.{u} C₀, ((Equiv.ulift.prodCongr (Equiv.refl A)).trans e₀).trans eW, ?_⟩
  intro c i
  rw [hval, hval]
  exact h c.down i

def H1 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V),
    G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (∀ v w, ∃ f : G ≃g G, f v = w) →
    ∃ (C : Type) (e : C × ℤ ≃ V), ∀ (c : C) (i : ℤ), G.Adj (e (c, i)) (e (c, i + 1))

def H2 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) (C : Type) (e : C × ℤ ≃ V),
    G.Connected →
    (∀ (c : C) (i : ℤ), G.Adj (e (c, i)) (e (c, i + 1))) →
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, ¬ (∃! w, T.Adj v w)

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (C : Type) (e : C × ℤ ≃ V),
    (∀ (c : C) (i : ℤ), G.Adj (e (c, i)) (e (c, i + 1))) →
    ∃ (C' : Type) (e' : C' × ℕ ≃ V), ∀ (c : C') (i : ℕ), G.Adj (e' (c, i)) (e' (c, i + 1))

/-- Transport of the three clauses from the countable core of the graph. -/
lemma transport_all
    {V : Type u} [Infinite V] (G : SimpleGraph V) (hc : G.Connected)
    (hl : ∀ v, (G.neighborSet v).Finite) (hv : ∀ v w, ∃ φ : G ≃g G, φ v = w)
    (h1 : ∀ (W : Type) [Infinite W] (Hgr : SimpleGraph W), Hgr.Connected →
      (∀ w, (Hgr.neighborSet w).Finite) → (∀ w w', ∃ φ : Hgr ≃g Hgr, φ w = w') →
      ∃ (C : Type) (e : C × ℤ ≃ W), ∀ (c : C) (i : ℤ), Hgr.Adj (e (c, i)) (e (c, i + 1)))
    (h2 : ∀ (W : Type) [Infinite W] (Hgr : SimpleGraph W) (C : Type) (e : C × ℤ ≃ W),
      Hgr.Connected → (∀ (c : C) (i : ℤ), Hgr.Adj (e (c, i)) (e (c, i + 1))) →
      ∃ T : SimpleGraph W, T ≤ Hgr ∧ T.IsTree ∧ ∀ w, ¬ (∃! x, T.Adj w x))
    (h3 : ∀ (W : Type) (Hgr : SimpleGraph W) (C : Type) (e : C × ℤ ≃ W),
      (∀ (c : C) (i : ℤ), Hgr.Adj (e (c, i)) (e (c, i + 1))) →
      ∃ (C' : Type) (e' : C' × ℕ ≃ W), ∀ (c : C') (i : ℕ), Hgr.Adj (e' (c, i)) (e' (c, i + 1))) :
    (∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, ¬ (∃! w, T.Adj v w)) ∧
    (∃ (C : Type u) (e : C × ℕ ≃ V), ∀ (c : C) (i : ℕ), G.Adj (e (c, i)) (e (c, i + 1))) ∧
    (∃ (C : Type u) (e : C × ℤ ≃ V), ∀ (c : C) (i : ℤ), G.Adj (e (c, i)) (e (c, i + 1))) := by
  classical
  obtain ⟨v₀⟩ := Infinite.nonempty V
  have hcnt : Countable V := countable_of_connected_locally_finite G hc hl v₀
  obtain ⟨f, hf⟩ := @Countable.exists_injective_nat V hcnt
  let W := ↑(Set.range f)
  let e : W ≃ V := (Equiv.ofInjective f hf).symm
  have hInfW : Infinite W := (Equiv.infinite_iff e).mpr (inferInstance : Infinite V)
  let G' : SimpleGraph W := SimpleGraph.comap (fun w : W => e w) G
  have hadj : ∀ a b : W, G'.Adj a b ↔ G.Adj (e a) (e b) := fun a b => SimpleGraph.comap_adj
  have isoe : G' ≃g G := ⟨e, by intro a b; exact (hadj a b).symm⟩
  have hc' : G'.Connected := (SimpleGraph.Iso.connected_iff isoe).mpr hc
  have hl' : ∀ w : W, (G'.neighborSet w).Finite := by
    intro w
    have hset : G'.neighborSet w = e.symm '' (G.neighborSet (e w)) := by
      ext a
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      constructor
      · intro ha
        exact ⟨e a, (hadj w a).mp ha, e.symm_apply_apply a⟩
      · rintro ⟨b, hb, hba⟩
        rw [← hba, hadj]
        simpa using hb
    rw [hset]
    exact (hl (e w)).image e.symm
  have hv' : ∀ a b : W, ∃ ψ : G' ≃g G', ψ a = b := by
    intro a b
    obtain ⟨φ, hφ⟩ := hv (e a) (e b)
    have hφ' : φ.toEquiv (e a) = e b := hφ
    let ψe : W ≃ W := (e.trans φ.toEquiv).trans e.symm
    have hψval : ∀ x : W, ψe x = e.symm (φ.toEquiv (e x)) := by
      intro x
      simp [ψe, Equiv.trans_apply]
    refine ⟨⟨ψe, ?_⟩, ?_⟩
    · intro x y
      have h1' : G'.Adj (ψe x) (ψe y) ↔ G.Adj (φ.toEquiv (e x)) (φ.toEquiv (e y)) := by
        rw [hψval x, hψval y, hadj]
        simp
      have h2' : G.Adj (φ.toEquiv (e x)) (φ.toEquiv (e y)) ↔ G.Adj (e x) (e y) :=
        φ.map_adj_iff
      exact h1'.trans (h2'.trans (hadj x y).symm)
    · show ψe a = b
      rw [hψval a, hφ', e.symm_apply_apply]
  obtain ⟨C₀, e₀, hadj₀⟩ := h1 W G' hc' hl' hv'
  obtain ⟨C₁, e₁, hadj₁⟩ := h3 W G' C₀ e₀ hadj₀
  obtain ⟨T₀, hT₀le, hT₀tree, hT₀leaf⟩ := h2 W G' C₀ e₀ hc' hadj₀
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨T₀.comap (fun v : V => e.symm v), ?_, ?_, ?_⟩
    · intro x y hxy
      have h1' : G'.Adj (e.symm x) (e.symm y) := hT₀le hxy
      rw [hadj] at h1'
      simpa using h1'
    · have iso2 : T₀.comap (fun v : V => e.symm v) ≃g T₀ :=
        ⟨e.symm, by intro a b; exact Iff.rfl⟩
      exact iso2.isTree_iff.mpr hT₀tree
    · intro v hv1
      obtain ⟨w, hw, huniq⟩ := hv1
      refine hT₀leaf (e.symm v) ⟨e.symm w, hw, ?_⟩
      intro y hy
      have hyv : (T₀.comap (fun z : V => e.symm z)).Adj v (e y) := by
        show T₀.Adj (e.symm v) (e.symm (e y))
        simpa using hy
      have hyw : e y = w := huniq (e y) hyv
      calc y = e.symm (e y) := (e.symm_apply_apply y).symm
        _ = e.symm w := by rw [hyw]
  · exact lift_index e hadj₁
  · exact lift_index e hadj₀

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_440608.main := by
  intro h1 h2 h3 V inst G hc hl hv
  haveI := inst
  exact transport_all G hc hl hv h1 h2 h3

end OMA.R_mo_440608_R1
