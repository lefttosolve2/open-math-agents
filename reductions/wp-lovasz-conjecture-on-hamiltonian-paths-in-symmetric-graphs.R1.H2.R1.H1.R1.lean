import OMAReductions.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1_H2_R1

-- Reduction wp-lovasz-conjecture-on-hamiltonian-paths-in-symmetric-graphs.R1.H2.R1.H1.R1 of step wp-lovasz-conjecture-on-hamiltonian-paths-in-symmetric-graphs.R1.H2.R1.H1
-- Credit: @para1lel

/-!
The regular action identifies the graph with an undirected Cayley graph.
Choose an inclusion-minimal set of steps that still gives a connected spanning
graph. If one step generates the group, its consecutive powers give a
Hamiltonian path. The two remaining cases separate even and odd group orders.
-/

namespace OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1_H2_R1_H1_R1

open SimpleGraph

/-- Enumerating consecutive powers of a single generating step gives a spanning path. -/
private theorem path_of_generator {A : Type} [Group A] [Fintype A] [DecidableEq A]
    {S : Finset A} {s : A} (hs : s ∈ S) (hne : s ≠ 1) (hgen : Subgroup.zpowers s = ⊤) :
    let C := SimpleGraph.fromRel (fun x y : A => x⁻¹ * y ∈ S)
    ∃ a b : A, ∃ p : C.Walk a b, p.IsHamiltonian := by
  let C := SimpleGraph.fromRel (fun x y : A => x⁻¹ * y ∈ S)
  change ∃ a b : A, ∃ p : C.Walk a b, p.IsHamiltonian
  let vertices := (List.range (orderOf s)).map (fun i => s ^ i)
  have nonempty : vertices ≠ [] := by
    intro empty
    have length := congrArg List.length empty
    simp only [vertices, List.length_map, List.length_range, List.length_nil] at length
    exact (orderOf_pos s).ne' length
  have chain : vertices.IsChain C.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have edge : C.Adj (s ^ i) (s ^ (i + 1)) := by
      change s ^ i ≠ s ^ (i + 1) ∧
        ((s ^ i)⁻¹ * s ^ (i + 1) ∈ S ∨ (s ^ (i + 1))⁻¹ * s ^ i ∈ S)
      rw [pow_succ]
      refine ⟨?_, Or.inl (by simpa using hs)⟩
      intro e
      exact hne (mul_left_cancel (by simpa only [mul_one] using e.symm))
    simpa [vertices] using edge
  have distinct : vertices.Nodup := by
    rw [show vertices = (List.range (orderOf s)).map (s ^ ·) from rfl,
      List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj eq
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using (pow_inj_mod.mp eq)
  have spans (a : A) : a ∈ vertices := by
    have ha : a ∈ Subgroup.zpowers s := by rw [hgen]; exact Subgroup.mem_top a
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp ha)
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), eq⟩
  let p := Walk.ofSupport vertices nonempty chain
  have hp : p.IsPath := Walk.IsPath.mk' (by simpa [p, Walk.support_ofSupport] using distinct)
  exact ⟨_, _, p, hp.isHamiltonian_of_mem (fun a => by
    simpa [p, Walk.support_ofSupport] using spans a)⟩

/-- Even composite order, with an irredundant set of Cayley steps and no
single step generating the whole group. -/
def H1 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] [DecidableEq A],
    3 ≤ Fintype.card A → ¬ (Fintype.card A).Prime → Even (Fintype.card A) →
    ∀ S : Finset A, (1 : A) ∉ S →
    let C := fun T : Finset A => SimpleGraph.fromRel (fun x y : A => x⁻¹ * y ∈ T)
    (C S).Preconnected → (∀ T ⊂ S, ¬ (C T).Preconnected) →
    (∀ s ∈ S, Subgroup.zpowers s ≠ ⊤) →
    ∃ a b : A, ∃ p : (C S).Walk a b, p.IsHamiltonian

/-- Odd composite order, with an irredundant set of Cayley steps and no
single step generating the whole group. -/
def H2 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] [DecidableEq A],
    3 ≤ Fintype.card A → ¬ (Fintype.card A).Prime → Odd (Fintype.card A) →
    ∀ S : Finset A, (1 : A) ∉ S →
    let C := fun T : Finset A => SimpleGraph.fromRel (fun x y : A => x⁻¹ * y ∈ T)
    (C S).Preconnected → (∀ T ⊂ S, ¬ (C T).Preconnected) →
    (∀ s ∈ S, Subgroup.zpowers s ≠ ⊤) →
    ∃ a b : A, ∃ p : (C S).Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1_H2_R1.H1 := by
  classical
  intro evenCase oddCase V _ _ G large composite connected _ _ regular
  obtain ⟨A, auto, regular⟩ := regular
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let e : A ≃ V := Equiv.ofBijective (fun a : A => a.val v) (by
    constructor
    · intro a b eq
      obtain ⟨c, _, unique⟩ := regular v (b.val v)
      exact (unique a eq).trans (unique b rfl).symm
    · intro w
      obtain ⟨a, ha, _⟩ := regular v w
      exact ⟨a, ha⟩)
  let : Fintype A := Fintype.ofEquiv V e.symm
  let : DecidableEq A := Classical.decEq A
  have cardEq : Fintype.card A = Fintype.card V := Fintype.card_congr e
  let S := Finset.univ.filter (fun a : A => G.Adj v (e a))
  let C := fun T : Finset A => SimpleGraph.fromRel (fun x y : A => x⁻¹ * y ∈ T)
  have memS (a : A) : a ∈ S ↔ G.Adj v (e a) := by simp [S]
  have eone : e 1 = v := rfl
  have eact (a b : A) : a.val (e b) = e (a * b) := rfl
  have ebase (a : A) : a.val v = e a := by
    simpa only [eone, mul_one] using eact a 1
  have edge (a b : A) : a⁻¹ * b ∈ S ↔ G.Adj (e a) (e b) := by
    rw [memS]
    simpa only [ebase, eact, mul_inv_cancel_left] using (auto a v (e (a⁻¹ * b))).symm
  let iso : C S ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro a b
      change G.Adj (e a) (e b) ↔ a ≠ b ∧ (a⁻¹ * b ∈ S ∨ b⁻¹ * a ∈ S)
      rw [edge, edge]
      exact ⟨fun h => ⟨fun eq => h.ne (congrArg e eq), Or.inl h⟩,
        fun h => h.2.elim id Adj.symm⟩ }
  have connS : (C S).Preconnected := iso.preconnected_iff.mpr connected
  let candidates := S.powerset.filter (fun T => (C T).Preconnected)
  have inCandidates (T : Finset A) : T ∈ candidates ↔ T ⊆ S ∧ (C T).Preconnected := by
    simp [candidates]
  have candidatesNonempty : candidates.Nonempty := ⟨S, (inCandidates S).mpr ⟨le_rfl, connS⟩⟩
  obtain ⟨T, hT, minimalCard⟩ := Finset.exists_min_image candidates Finset.card candidatesNonempty
  obtain ⟨subset, connT⟩ := (inCandidates T).mp hT
  have oneOutside : (1 : A) ∉ T := by
    intro h
    exact G.irrefl (by simpa only [eone] using (memS 1).mp (subset h))
  have minimal (U : Finset A) (hU : U ⊂ T) (connU : (C U).Preconnected) : False :=
    (Nat.not_le_of_lt (Finset.card_lt_card hU))
      (minimalCard U ((inCandidates U).mpr ⟨hU.le.trans subset, connU⟩))
  have path : ∃ a b : A, ∃ p : (C T).Walk a b, p.IsHamiltonian := by
    by_cases h : ∃ s ∈ T, Subgroup.zpowers s = ⊤
    · obtain ⟨s, hs, hgen⟩ := h
      exact path_of_generator hs (fun eq => oneOutside (eq ▸ hs)) hgen
    · have noGenerator : ∀ s ∈ T, Subgroup.zpowers s ≠ ⊤ := fun s hs hg => h ⟨s, hs, hg⟩
      have big : 3 ≤ Fintype.card A := cardEq ▸ large
      have notPrime : ¬ (Fintype.card A).Prime := cardEq ▸ composite
      rcases Nat.even_or_odd (Fintype.card A) with parity | parity
      · exact evenCase A big notPrime parity T oneOutside connT minimal noGenerator
      · exact oddCase A big notPrime parity T oneOutside connT minimal noGenerator
  have subgraph : C T ≤ C S := fun _ _ h =>
    ⟨h.1, h.2.imp (fun hs => subset hs) (fun hs => subset hs)⟩
  let f := iso.toHom.comp (Hom.ofLE subgraph)
  have bijective : Function.Bijective f := e.bijective
  obtain ⟨a, b, p, hp⟩ := path
  exact ⟨f a, f b, p.map f, hp.map f bijective⟩

end OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1_H2_R1_H1_R1
