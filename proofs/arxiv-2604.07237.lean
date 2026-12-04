import OMAStatements.S_arxiv_2604_07237

namespace OMA.S_arxiv_2604_07237

theorem dist_le_stepWalk_length {X : Type*} [MetricSpace X] {R : ℝ} {U : Set X}
    {a b : U} (p : (stepGraph R U).Walk a b) : dist a.val b.val ≤ (p.length : ℝ) * R := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hab' : a ≠ b ∧ dist a.val b.val ≤ R := hab
    calc
      dist a.val c.val ≤ dist a.val b.val + dist b.val c.val := dist_triangle _ _ _
      _ ≤ R + (p.length : ℝ) * R := add_le_add hab'.2 ih
      _ = ((SimpleGraph.Walk.cons hab p).length : ℝ) * R := by
        rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        ring

theorem dist_le_component_bound {X : Type*} [MetricSpace X] {R : ℝ} (hR : 0 ≤ R)
    {U : Set X} (C : (stepGraph R U).ConnectedComponent) {N : ℕ} (hC : C.supp.encard ≤ N)
    {a b : U} (ha : a ∈ C.supp) (hb : b ∈ C.supp) : dist a.val b.val ≤ (N : ℝ) * R := by
  let : Fintype C.supp := (Set.finite_of_encard_le_coe hC).fintype
  have hcard : Fintype.card C.supp ≤ N := by
    rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card] at hC
    exact_mod_cast hC
  obtain ⟨p, hp⟩ := (C.reachable_toSimpleGraph ha hb).exists_isPath
  have hlen : p.length ≤ N := hp.length_lt.le.trans hcard
  calc
    dist a.val b.val ≤ ((p.map C.toSimpleGraph_hom).length : ℝ) * R :=
      dist_le_stepWalk_length (p.map C.toSimpleGraph_hom)
    _ ≤ (N : ℝ) * R := by
      rw [SimpleGraph.Walk.length_map]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hR

end OMA.S_arxiv_2604_07237

open OMA.S_arxiv_2604_07237

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d _ hcomponents r hr
  let R : ℝ := 2 * r
  have hrR : r < R := by dsimp [R]; linarith
  have hR : 0 < R := hr.trans hrR
  obtain ⟨U, N, hcover, hsize⟩ := hcomponents R hR
  let componentSet (i : Fin (d + 1)) (C : (stepGraph R (U i)).ConnectedComponent) : Set X :=
    Subtype.val '' C.supp
  refine ⟨fun i => Set.range (componentSet i), (N : ℝ) * R, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hx⟩ := hcover x
    let a : U i := ⟨x, hx⟩
    let C := (stepGraph R (U i)).connectedComponentMk a
    exact ⟨i, componentSet i C, ⟨C, rfl⟩, ⟨a, rfl, rfl⟩⟩
  · intro i S hS x hx y hy
    obtain ⟨C, rfl⟩ := hS
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact dist_le_component_bound hR.le C (hsize i C) ha hb
  · intro i S T hS hT hST
    obtain ⟨C, rfl⟩ := hS
    obtain ⟨E, rfl⟩ := hT
    refine ⟨R, hrR, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hb
    have hmk : (stepGraph R (U i)).connectedComponentMk a ≠
        (stepGraph R (U i)).connectedComponentMk b := by
      intro h
      exact hST (congrArg (componentSet i) (ha.symm.trans (h.trans hb)))
    by_contra! hdist
    have hadj : (stepGraph R (U i)).Adj a b :=
      ⟨fun h => hmk (congrArg (stepGraph R (U i)).connectedComponentMk h), hdist.le⟩
    exact hmk (SimpleGraph.ConnectedComponent.sound hadj.reachable)
