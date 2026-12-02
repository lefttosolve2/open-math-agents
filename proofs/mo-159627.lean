import OMAStatements.S_mo_159627

-- Problem: genus of a finite simple undirected graph
-- Upstream: formal-conjectures statements/mo-159627.lean:0 (declaration OMA.S_mo_159627.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)

/-!
Counterexample: two copies of K3,3 glued at two vertices on the same side.

`G` has vertices `Fin 10`; copy A is `{0,1,2} x {3,4,5}`, copy B is `{0,1,6} x {7,8,9}`.
The induced subgraphs `HA`, `HB` on `{0,..,5}` and `{0,1,6,..,9}` are edge-disjoint (there is no
edge between 0 and 1) and share exactly the two vertices 0 and 1.

* `genus G ≤ 1`: an explicit rotation system with 8 faces gives `10 - 18 + 8 = 0`.
* `1 ≤ genus HA`, `1 ≤ genus HB`: each is a connected bipartite graph with 6 vertices and 9 edges.
  In a bipartite graph with no vertex of degree one, every face of a rotation system has at least
  four darts, so there are at most 4 faces and `6 - 9 + F = 2` (genus 0) is impossible. The genus
  set is nonempty, since the restricted rotation has 3 faces.

So `genus HA + genus HB ≥ 2 > 1 ≥ genus G`.
-/

namespace MoGenus

open OMA.S_mo_159627 SimpleGraph

/-- A function invariant under `φ` is constant on `φ`-cycles. -/
theorem sameCycle_invariant {α β : Type*} (φ : Equiv.Perm α) (f : α → β)
    (h : ∀ a, f (φ a) = f a) {a b : α} (hab : φ.SameCycle a b) : f a = f b := by
  obtain ⟨i, rfl⟩ := hab
  have hinv : ∀ a, f (φ⁻¹ a) = f a := fun a => by
    have := h (φ⁻¹ a); simp at this; exact this.symm
  induction i using Int.induction_on generalizing a with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ← ih (a := φ a), h]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ← ih (a := φ⁻¹ a), hinv]

/-- Counting the cycles of a permutation with an invariant, surjective, separating labelling. -/
theorem card_cycles_eq {α : Type*} (φ : Equiv.Perm α) (k : ℕ) (idx : α → Fin k)
    (hinv : ∀ a, idx (φ a) = idx a) (hsurj : Function.Surjective idx)
    (hsame : ∀ a b, idx a = idx b → φ.SameCycle a b) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = k := by
  let e : Quotient (Equiv.Perm.SameCycle.setoid φ) ≃ Fin k :=
    { toFun := Quotient.lift idx (fun a b hab => sameCycle_invariant φ idx hinv hab)
      invFun := fun j => Quotient.mk _ (hsurj j).choose
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | h a =>
          apply Quotient.sound
          exact hsame _ _ (by simp [(hsurj (idx a)).choose_spec])
      right_inv := by
        intro j
        simp [(hsurj j).choose_spec] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A rotation system has no fixed dart when every dart shares its tail with another dart. -/
theorem rotation_no_fixed {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm G.Dart)
    (hσ : IsRotation G σ) (hdeg : ∀ d : G.Dart, ∃ d' : G.Dart, d'.fst = d.fst ∧ d' ≠ d)
    (d : G.Dart) : σ d ≠ d := by
  intro hfix
  obtain ⟨d', hfst, hne⟩ := hdeg d
  have hsc : σ.SameCycle d d' := (hσ d d').2 hfst.symm
  obtain ⟨i, hi⟩ := hsc
  have : ∀ i : ℤ, (σ ^ i) d = d := fun i => by
    have h1 : σ⁻¹ d = d := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hfix.symm
    induction i using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
    | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, h1, ih]
  exact hne (hi.symm.trans (this i))

/-- `σ` preserves the tail of a dart. -/
theorem rotation_fst {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm G.Dart)
    (hσ : IsRotation G σ) (d : G.Dart) : (σ d).fst = d.fst :=
  ((hσ d (σ d)).1 ⟨1, by simp⟩).symm

theorem facePerm_apply {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm G.Dart) (d : G.Dart) :
    facePerm G σ d = σ d.symm := rfl

/-- In a bipartite graph whose darts all share a tail with another dart, every face cycle has
at least four darts, so four times the number of faces is at most the number of darts. -/
theorem four_mul_faces_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (side : V → Bool) (hside : ∀ a b, G.Adj a b → side a ≠ side b)
    (σ : Equiv.Perm G.Dart) (hσ : IsRotation G σ)
    (hdeg : ∀ d : G.Dart, ∃ d' : G.Dart, d'.fst = d.fst ∧ d' ≠ d) :
    4 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ))) ≤
      Fintype.card G.Dart := by
  classical
  set φ := facePerm G σ with hφ
  -- the tail of φ d is the head of d
  have hfst : ∀ d : G.Dart, (φ d).fst = d.snd := fun d => by
    rw [hφ, facePerm_apply, rotation_fst G σ hσ]; rfl
  have hflip : ∀ d : G.Dart, side (φ d).fst ≠ side d.fst := fun d => by
    rw [hfst]; exact (hside _ _ d.adj).symm
  -- φ² d has a different tail from d
  have hsnd : ∀ d : G.Dart, (σ d.symm).snd ≠ d.fst := by
    intro d heq
    apply rotation_no_fixed G σ hσ hdeg d.symm
    apply Dart.ext
    apply Prod.ext
    · exact rotation_fst G σ hσ d.symm
    · exact heq
  have h2 : ∀ d : G.Dart, φ (φ d) ≠ d := fun d h => by
    have := congrArg (fun x : G.Dart => x.fst) h
    rw [hfst, hφ, facePerm_apply] at this
    exact hsnd d this
  have hne_side : ∀ a b : G.Dart, side a.fst ≠ side b.fst → a ≠ b := fun a b h hab => h (hab ▸ rfl)
  -- each class contains four distinct darts
  have hfour : ∀ d : G.Dart,
      4 ≤ (Finset.univ.filter (fun x : G.Dart =>
        (Quotient.mk (Equiv.Perm.SameCycle.setoid φ) x) =
          Quotient.mk (Equiv.Perm.SameCycle.setoid φ) d)).card := by
    intro d
    have b0 : side (φ d).fst ≠ side d.fst := hflip d
    have b1 : side (φ (φ d)).fst ≠ side (φ d).fst := hflip (φ d)
    have b2 : side (φ (φ (φ d))).fst ≠ side (φ (φ d)).fst := hflip (φ (φ d))
    have s2 : side (φ (φ d)).fst = side d.fst := by
      revert b0 b1; cases side (φ (φ d)).fst <;> cases side (φ d).fst <;> cases side d.fst <;> simp
    have s3 : side (φ (φ (φ d))).fst = side (φ d).fst := by
      revert b1 b2; cases side (φ (φ (φ d))).fst <;> cases side (φ (φ d)).fst <;>
        cases side (φ d).fst <;> simp
    have n01 : d ≠ φ d := hne_side _ _ (Ne.symm b0)
    have n02 : d ≠ φ (φ d) := (h2 d).symm
    have n03 : d ≠ φ (φ (φ d)) := hne_side _ _ (by rw [s3]; exact Ne.symm b0)
    have n12 : φ d ≠ φ (φ d) := hne_side _ _ (Ne.symm b1)
    have n13 : φ d ≠ φ (φ (φ d)) := fun h => h2 d (φ.injective h).symm
    have n23 : φ (φ d) ≠ φ (φ (φ d)) := hne_side _ _ (Ne.symm b2)
    let S : Finset G.Dart := {d, φ d, φ (φ d), φ (φ (φ d))}
    have hS : S.card = 4 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair n23] <;> simp_all
    have hsub : S ⊆ Finset.univ.filter (fun x : G.Dart =>
        (Quotient.mk (Equiv.Perm.SameCycle.setoid φ) x) =
          Quotient.mk (Equiv.Perm.SameCycle.setoid φ) d) := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Quotient.sound
      have r : φ.SameCycle d d := Equiv.Perm.SameCycle.refl _ _
      rcases hx with rfl | rfl | rfl | rfl
      · exact r
      · exact Equiv.Perm.sameCycle_apply_left.2 r
      · exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.sameCycle_apply_left.2 r)
      · exact Equiv.Perm.sameCycle_apply_left.2
          (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.sameCycle_apply_left.2 r))
    exact hS ▸ Finset.card_le_card hsub
  -- sum over the fibres of the quotient map
  rw [Nat.card_eq_fintype_card]
  have hfib := Finset.card_eq_sum_card_image
    (fun x : G.Dart => Quotient.mk (Equiv.Perm.SameCycle.setoid φ) x) Finset.univ
  have himage : (Finset.univ.image fun x : G.Dart =>
      Quotient.mk (Equiv.Perm.SameCycle.setoid φ) x) = Finset.univ := by
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    induction q using Quotient.inductionOn with
    | h a => exact ⟨a, rfl⟩
  rw [himage] at hfib
  rw [Finset.card_univ] at hfib
  rw [hfib, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro q _
  induction q using Quotient.inductionOn with
  | h a => exact hfour a

end MoGenus

namespace MoGenus
open OMA.S_mo_159627 SimpleGraph

/-! ## General helpers -/

theorem card_components_of_connected {V : Type*} {G : SimpleGraph V} (h : G.Connected) :
    Nat.card G.ConnectedComponent = 1 := by
  haveI : Nonempty V := h.nonempty
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun c c' => ?_⟩, ⟨G.connectedComponentMk (Classical.arbitrary V)⟩⟩
  induction c using ConnectedComponent.ind with
  | h a => induction c' using ConnectedComponent.ind with
    | h b => exact ConnectedComponent.eq.2 (h.preconnected a b)

theorem edgeSet_ncard_of_darts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (h : Fintype.card G.Dart = 2 * k) : G.edgeSet.ncard = k := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have := G.dart_card_eq_twice_card_edges
  omega

/-! ## The counterexample graph: two copies of K3,3 glued at 0 and 1 -/

def edgeList : List (Fin 10 × Fin 10) :=
  [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),
   (0,7),(0,8),(0,9),(1,7),(1,8),(1,9),(6,7),(6,8),(6,9)]

def gAdj (a b : Fin 10) : Prop := (a, b) ∈ edgeList ∨ (b, a) ∈ edgeList

instance : DecidableRel gAdj := fun a b => by unfold gAdj; infer_instance

def G : SimpleGraph (Fin 10) where
  Adj := gAdj
  symm := ⟨fun _ _ (h : gAdj _ _) => Or.symm h⟩
  loopless := ⟨fun a => by revert a; decide⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (gAdj a b))

/-- The rotation at each vertex (cyclic order of neighbours) of a toroidal embedding. -/
def rotL : Fin 10 → List (Fin 10)
  | 0 => [3, 4, 7, 5, 8, 9]
  | 1 => [3, 9, 4, 5, 7, 8]
  | 2 => [3, 5, 4]
  | 3 => [0, 1, 2]
  | 4 => [0, 2, 1]
  | 5 => [0, 1, 2]
  | 6 => [7, 9, 8]
  | 7 => [0, 6, 1]
  | 8 => [0, 1, 6]
  | 9 => [0, 6, 1]

def nxt (v w : Fin 10) : Fin 10 :=
  (rotL v).getD (((rotL v).idxOf w + 1) % (rotL v).length) 0

def prv (v w : Fin 10) : Fin 10 :=
  (rotL v).getD (((rotL v).idxOf w + (rotL v).length - 1) % (rotL v).length) 0

theorem nxt_adj : ∀ v w : Fin 10, G.Adj v w → G.Adj v (nxt v w) := by decide
theorem prv_adj : ∀ v w : Fin 10, G.Adj v w → G.Adj v (prv v w) := by decide
theorem prv_nxt : ∀ v w : Fin 10, G.Adj v w → prv v (nxt v w) = w := by decide
theorem nxt_prv : ∀ v w : Fin 10, G.Adj v w → nxt v (prv v w) = w := by decide

def σG : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, nxt d.fst d.snd), nxt_adj _ _ d.adj⟩
  invFun d := ⟨(d.fst, prv d.fst d.snd), prv_adj _ _ d.adj⟩
  left_inv d := by apply Dart.ext; exact Prod.ext rfl (prv_nxt _ _ d.adj)
  right_inv d := by apply Dart.ext; exact Prod.ext rfl (nxt_prv _ _ d.adj)

theorem σG_pow (n : ℕ) (d : G.Dart) : ((σG ^ n) d).toProd = (d.fst, (nxt d.fst)^[n] d.snd) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have h1 : ((σG ^ k) d).fst = d.fst := by have := congrArg Prod.fst ih; simpa using this
    have h2 : ((σG ^ k) d).snd = (nxt d.fst)^[k] d.snd := by
      have := congrArg Prod.snd ih; simpa using this
    show (((σG ^ k) d).fst, nxt ((σG ^ k) d).fst ((σG ^ k) d).snd) = _
    rw [h1, h2, Function.iterate_succ_apply']

theorem rot_cover : ∀ v w w' : Fin 10, G.Adj v w → G.Adj v w' → ∃ n < 6, (nxt v)^[n] w = w' := by
  decide

theorem σG_rotation : IsRotation G σG := by
  intro d d'
  constructor
  · intro h; exact sameCycle_invariant σG (fun x : G.Dart => x.fst) (fun _ => rfl) h
  · intro h
    obtain ⟨n, -, hn⟩ := rot_cover d.fst d.snd d'.snd d.adj (h ▸ d'.adj)
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    apply Dart.ext
    rw [σG_pow, hn]
    exact Prod.ext h rfl

def faceList : List (Fin 10 × Fin 10 × Fin 8) := [(0, 3, 0), (0, 4, 1), (0, 5, 2), (0, 7, 3), (0, 8, 4), (0, 9, 5), (1, 3, 4), (1, 4, 3), (1, 5, 6), (1, 7, 2), (1, 8, 7), (1, 9, 0), (2, 3, 1), (2, 4, 6), (2, 5, 4), (3, 0, 1), (3, 1, 0), (3, 2, 4), (4, 0, 3), (4, 1, 6), (4, 2, 1), (5, 0, 4), (5, 1, 2), (5, 2, 6), (6, 7, 7), (6, 8, 5), (6, 9, 3), (7, 0, 2), (7, 1, 7), (7, 6, 3), (8, 0, 5), (8, 1, 4), (8, 6, 7), (9, 0, 0), (9, 1, 3), (9, 6, 5)]

def fidx (a b : Fin 10) : Fin 8 :=
  ((faceList.find? (fun t => t.1 = a ∧ t.2.1 = b)).map (fun t => t.2.2)).getD 0

/-- The face permutation on vertex pairs. -/
def fp (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 := (p.2, nxt p.2 p.1)

theorem facePerm_toProd (d : G.Dart) : (facePerm G σG d).toProd = fp d.toProd := rfl

theorem facePerm_pow (n : ℕ) (d : G.Dart) : ((facePerm G σG ^ n) d).toProd = fp^[n] d.toProd := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, facePerm_toProd, ih, Function.iterate_succ_apply']

def faceIdx (d : G.Dart) : Fin 8 := fidx d.fst d.snd

theorem fidx_inv : ∀ a b : Fin 10, G.Adj a b → fidx b (nxt b a) = fidx a b := by decide
theorem fidx_surj : ∀ j : Fin 8, ∃ a b : Fin 10, G.Adj a b ∧ fidx a b = j := by decide
theorem fidx_same : ∀ a b a' b' : Fin 10, G.Adj a b → G.Adj a' b' → fidx a b = fidx a' b' →
    ∃ n < 7, fp^[n] (a, b) = (a', b') := by decide

theorem numFaces_G : numFaces G σG = 8 := by
  unfold numFaces
  have hc := card_cycles_eq (facePerm G σG) 8 faceIdx
    (fun d => fidx_inv d.fst d.snd d.adj)
    (fun j => by
      obtain ⟨a, b, hab, hj⟩ := fidx_surj j
      exact ⟨⟨(a, b), hab⟩, hj⟩)
    (fun d d' h => by
      obtain ⟨n, -, hn⟩ := fidx_same d.fst d.snd d'.fst d'.snd d.adj d'.adj h
      refine ⟨n, ?_⟩
      rw [zpow_natCast]
      apply Dart.ext
      rw [facePerm_pow]
      exact hn)
  have hiso : {v : Fin 10 | ∀ w : Fin 10, ¬ G.Adj v w} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    revert v; decide
  rw [hc, hiso, Set.ncard_empty]

theorem G_connected : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have a03 : G.Adj 0 3 := by decide
  have a04 : G.Adj 0 4 := by decide
  have a05 : G.Adj 0 5 := by decide
  have a07 : G.Adj 0 7 := by decide
  have a08 : G.Adj 0 8 := by decide
  have a09 : G.Adj 0 9 := by decide
  have a31 : G.Adj 3 1 := by decide
  have a32 : G.Adj 3 2 := by decide
  have a76 : G.Adj 7 6 := by decide
  fin_cases v
  · exact Reachable.refl _
  · exact a03.reachable.trans a31.reachable
  · exact a03.reachable.trans a32.reachable
  · exact a03.reachable
  · exact a04.reachable
  · exact a05.reachable
  · exact a07.reachable.trans a76.reachable
  · exact a07.reachable
  · exact a08.reachable
  · exact a09.reachable

theorem darts_G : Fintype.card G.Dart = 2 * 18 := by
  rw [dart_card_eq_sum_degrees]
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  decide

theorem genus_G_le : genus G ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨σG, σG_rotation, ?_⟩
  rw [numFaces_G, card_components_of_connected G_connected, edgeSet_ncard_of_darts G 18 darts_G,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

end MoGenus

namespace MoGenus
open OMA.S_mo_159627 SimpleGraph

/-- A connected bipartite graph with 6 vertices and 9 edges, no isolated vertices and every dart
sharing its tail with another dart, has genus at least 1, provided its genus set is nonempty. -/
theorem one_le_genus {W : Type*} [Fintype W] [DecidableEq W] (K : SimpleGraph W)
    [DecidableRel K.Adj] (side : W → Bool) (hside : ∀ a b, K.Adj a b → side a ≠ side b)
    (hdeg : ∀ d : K.Dart, ∃ d' : K.Dart, d'.fst = d.fst ∧ d' ≠ d)
    (hiso : ∀ v, ∃ w, K.Adj v w)
    (hV : Nat.card W = 6) (hD : Fintype.card K.Dart = 2 * 9) (hconn : K.Connected)
    (σ₀ : Equiv.Perm K.Dart) (hσ₀ : IsRotation K σ₀) (g₀ : ℕ)
    (h₀ : (Nat.card W : ℤ) - (K.edgeSet.ncard : ℤ) + (numFaces K σ₀ : ℤ) =
      2 * (Nat.card K.ConnectedComponent : ℤ) - 2 * (g₀ : ℤ)) :
    1 ≤ genus K := by
  classical
  have hne : Set.Nonempty {g : ℕ | ∃ σ : Equiv.Perm K.Dart, IsRotation K σ ∧
      (Nat.card W : ℤ) - (K.edgeSet.ncard : ℤ) + (numFaces K σ : ℤ) =
        2 * (Nat.card K.ConnectedComponent : ℤ) - 2 * (g : ℤ)} := ⟨g₀, σ₀, hσ₀, h₀⟩
  by_contra hlt
  push_neg at hlt
  have h0 : genus K = 0 := by omega
  have hmem := Nat.sInf_mem hne
  unfold genus at h0
  rw [h0] at hmem
  obtain ⟨σ, hσ, heq⟩ := hmem
  have hfaces := four_mul_faces_le K side hside σ hσ hdeg
  have hisoE : {v : W | ∀ w, ¬ K.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact hiso v
  have hnf : numFaces K σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm K σ))) := by
    unfold numFaces; rw [hisoE, Set.ncard_empty, add_zero]
  rw [hnf, card_components_of_connected hconn, edgeSet_ncard_of_darts K 9 hD, hV] at heq
  rw [hD] at hfaces
  omega

end MoGenus

namespace MoGenus
open OMA.S_mo_159627 SimpleGraph

def TA : Finset (Fin 10) := {0, 1, 2, 3, 4, 5}

def HA : G.Subgraph := (⊤ : G.Subgraph).induce (TA : Set (Fin 10))

theorem coeAdjA (a b : HA.verts) : HA.coe.Adj a b ↔ G.Adj a.1 b.1 := by
  have ha : a.1 ∈ (TA : Set (Fin 10)) := a.2
  have hb : b.1 ∈ (TA : Set (Fin 10)) := b.2
  rw [Subgraph.coe_adj]; unfold HA; rw [Subgraph.induce_adj, Subgraph.top_adj]
  exact ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩

instance : DecidableEq HA.verts := inferInstance
instance : DecidablePred (· ∈ HA.verts) := fun x => inferInstanceAs (Decidable (x ∈ TA))
instance : Fintype HA.verts := Set.fintypeMemFinset TA
instance : DecidableRel HA.coe.Adj := fun a b => decidable_of_iff _ (coeAdjA a b).symm

theorem adjA (x y : Fin 10) (hx : x ∈ TA) (hy : y ∈ TA) (h : G.Adj x y) :
    HA.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := (coeAdjA _ _).2 h

def rotA : Fin 10 → List (Fin 10)
  | 0 => [3, 4, 5]
  | 1 => [3, 4, 5]
  | 2 => [3, 5, 4]
  | 3 => [0, 1, 2]
  | 4 => [0, 2, 1]
  | 5 => [0, 1, 2]
  | _ => []

def nxtA (v w : Fin 10) : Fin 10 :=
  (rotA v).getD (((rotA v).idxOf w + 1) % (rotA v).length) 0
def prvA (v w : Fin 10) : Fin 10 :=
  (rotA v).getD (((rotA v).idxOf w + (rotA v).length - 1) % (rotA v).length) 0

theorem nxtA_ok : ∀ x y : Fin 10, x ∈ TA → y ∈ TA → G.Adj x y →
    nxtA x y ∈ TA ∧ G.Adj x (nxtA x y) := by decide
theorem prvA_ok : ∀ x y : Fin 10, x ∈ TA → y ∈ TA → G.Adj x y →
    prvA x y ∈ TA ∧ G.Adj x (prvA x y) := by decide
theorem prv_nxtA : ∀ x y : Fin 10, x ∈ TA → y ∈ TA → G.Adj x y → prvA x (nxtA x y) = y := by
  decide
theorem nxt_prvA : ∀ x y : Fin 10, x ∈ TA → y ∈ TA → G.Adj x y → nxtA x (prvA x y) = y := by
  decide
theorem nxtA_ne : ∀ x y : Fin 10, x ∈ TA → y ∈ TA → G.Adj x y → nxtA x y ≠ y := by decide
theorem coverA : ∀ x y y' : Fin 10, x ∈ TA → y ∈ TA → y' ∈ TA → G.Adj x y → G.Adj x y' →
    ∃ n < 4, (nxtA x)^[n] y = y' := by decide

def gadjA (d : HA.coe.Dart) : G.Adj d.fst.1 d.snd.1 := (coeAdjA _ _).1 d.adj

def σA : Equiv.Perm HA.coe.Dart where
  toFun d := ⟨(d.fst, ⟨nxtA d.fst.1 d.snd.1, (nxtA_ok _ _ d.fst.2 d.snd.2 (gadjA d)).1⟩),
    (coeAdjA _ _).2 (nxtA_ok _ _ d.fst.2 d.snd.2 (gadjA d)).2⟩
  invFun d := ⟨(d.fst, ⟨prvA d.fst.1 d.snd.1, (prvA_ok _ _ d.fst.2 d.snd.2 (gadjA d)).1⟩),
    (coeAdjA _ _).2 (prvA_ok _ _ d.fst.2 d.snd.2 (gadjA d)).2⟩
  left_inv d := by
    apply Dart.ext
    exact Prod.ext rfl (Subtype.ext (prv_nxtA _ _ d.fst.2 d.snd.2 (gadjA d)))
  right_inv d := by
    apply Dart.ext
    exact Prod.ext rfl (Subtype.ext (nxt_prvA _ _ d.fst.2 d.snd.2 (gadjA d)))

theorem σA_pow (n : ℕ) (d : HA.coe.Dart) :
    ((σA ^ n) d).fst = d.fst ∧ ((σA ^ n) d).snd.1 = (nxtA d.fst.1)^[n] d.snd.1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨ih.1, ?_⟩
    show nxtA ((σA ^ k) d).fst.1 ((σA ^ k) d).snd.1 = _
    rw [ih.1, ih.2, Function.iterate_succ_apply']

theorem σA_rotation : IsRotation HA.coe σA := by
  intro d d'
  constructor
  · intro h; exact sameCycle_invariant σA (fun x : HA.coe.Dart => x.fst) (fun _ => rfl) h
  · intro h
    have hy' : G.Adj d.fst.1 d'.snd.1 := by rw [h]; exact gadjA d'
    obtain ⟨n, -, hn⟩ := coverA d.fst.1 d.snd.1 d'.snd.1 d.fst.2 d.snd.2 d'.snd.2 (gadjA d) hy'
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    apply Dart.ext
    apply Prod.ext ((σA_pow n d).1.trans h)
    apply Subtype.ext
    rw [(σA_pow n d).2, hn]

def faceListA : List (Fin 10 × Fin 10 × Fin 3) := [(0, 3, 0), (0, 4, 1), (0, 5, 0), (1, 3, 0), (1, 4, 0), (1, 5, 2), (2, 3, 1), (2, 4, 2), (2, 5, 0), (3, 0, 1), (3, 1, 0), (3, 2, 0), (4, 0, 0), (4, 1, 2), (4, 2, 1), (5, 0, 0), (5, 1, 0), (5, 2, 2)]
def fidxA (a b : Fin 10) : Fin 3 :=
  ((faceListA.find? (fun t => t.1 = a ∧ t.2.1 = b)).map (fun t => t.2.2)).getD 0
def fpA (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 := (p.2, nxtA p.2 p.1)

theorem facePermA_pow (n : ℕ) (d : HA.coe.Dart) :
    ((((facePerm HA.coe σA) ^ n) d).fst.1, (((facePerm HA.coe σA) ^ n) d).snd.1) =
      fpA^[n] (d.fst.1, d.snd.1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

theorem fidxA_inv : ∀ a b : Fin 10, a ∈ TA → b ∈ TA → G.Adj a b →
    fidxA b (nxtA b a) = fidxA a b := by decide
theorem fidxA_surj : ∀ j : Fin 3, ∃ a b : Fin 10, a ∈ TA ∧ b ∈ TA ∧ G.Adj a b ∧
    fidxA a b = j := by decide
theorem fidxA_same : ∀ a b a' b' : Fin 10, a ∈ TA → b ∈ TA → a' ∈ TA → b' ∈ TA →
    G.Adj a b → G.Adj a' b' → fidxA a b = fidxA a' b' →
    ∃ n < 11, fpA^[n] (a, b) = (a', b') := by decide
theorem noisoA : ∀ x : Fin 10, x ∈ TA → ∃ y : Fin 10, y ∈ TA ∧ G.Adj x y := by decide

theorem hisoA : ∀ v : HA.verts, ∃ w, HA.coe.Adj v w := by
  intro v
  obtain ⟨y, hy, hxy⟩ := noisoA v.1 v.2
  exact ⟨⟨y, hy⟩, (coeAdjA _ _).2 hxy⟩

theorem numFacesA : numFaces HA.coe σA = 3 := by
  unfold numFaces
  have hc := card_cycles_eq (facePerm HA.coe σA) 3 (fun d => fidxA d.fst.1 d.snd.1)
    (fun d => fidxA_inv _ _ d.fst.2 d.snd.2 (gadjA d))
    (fun j => by
      obtain ⟨a, b, ha, hb, hab, hj⟩ := fidxA_surj j
      exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), (coeAdjA _ _).2 hab⟩, hj⟩)
    (fun d d' h => by
      obtain ⟨n, -, hn⟩ := fidxA_same _ _ _ _ d.fst.2 d.snd.2 d'.fst.2 d'.snd.2
        (gadjA d) (gadjA d') h
      refine ⟨n, ?_⟩
      rw [zpow_natCast]
      have key := (facePermA_pow n d).trans hn
      apply Dart.ext
      exact Prod.ext (Subtype.ext (congrArg Prod.fst key)) (Subtype.ext (congrArg Prod.snd key)))
  have hisoE : {v : HA.verts | ∀ w, ¬ HA.coe.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact hisoA v
  rw [hc, hisoE, Set.ncard_empty, add_zero]

theorem cardA : Nat.card HA.verts = 6 := by
  rw [Nat.card_eq_fintype_card]; rfl

def dartEquivA : HA.coe.Dart ≃
    {p : Fin 10 × Fin 10 // p.1 ∈ TA ∧ p.2 ∈ TA ∧ G.Adj p.1 p.2} where
  toFun d := ⟨(d.fst.1, d.snd.1), d.fst.2, d.snd.2, gadjA d⟩
  invFun p := ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩), (coeAdjA _ _).2 p.2.2.2⟩
  left_inv d := rfl
  right_inv p := rfl

theorem dartsA : Fintype.card HA.coe.Dart = 2 * 9 := by
  rw [Fintype.card_congr (dartEquivA), Fintype.card_subtype]
  decide

theorem connA : HA.coe.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by decide⟩, fun v => ?_⟩
  obtain ⟨x, hx⟩ := v
  have hx' : x ∈ TA := hx
  simp only [TA, Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Reachable.refl _
  · exact (adjA 0 3 (by decide) (by decide) (by decide)).reachable |>.trans (adjA 3 1 (by decide) (by decide) (by decide)).reachable
  · exact (adjA 0 3 (by decide) (by decide) (by decide)).reachable |>.trans (adjA 3 2 (by decide) (by decide) (by decide)).reachable
  · exact (adjA 0 3 (by decide) (by decide) (by decide)).reachable
  · exact (adjA 0 4 (by decide) (by decide) (by decide)).reachable
  · exact (adjA 0 5 (by decide) (by decide) (by decide)).reachable

def sideA (v : HA.verts) : Bool := decide (v.1 ∈ ({3, 4, 5, 7, 8, 9} : Finset (Fin 10)))
theorem sideFA : ∀ x y : Fin 10, G.Adj x y →
    decide (x ∈ ({3, 4, 5, 7, 8, 9} : Finset (Fin 10))) ≠
      decide (y ∈ ({3, 4, 5, 7, 8, 9} : Finset (Fin 10))) := by decide

theorem genusA : 1 ≤ genus HA.coe := by
  refine one_le_genus HA.coe sideA (fun a b h => sideFA _ _ ((coeAdjA a b).1 h)) ?_ hisoA
    cardA dartsA connA σA σA_rotation 1 ?_
  · intro d
    refine ⟨σA d, rfl, fun h => ?_⟩
    have := congrArg (fun x : HA.coe.Dart => x.snd.1) h
    exact nxtA_ne _ _ d.fst.2 d.snd.2 (gadjA d) this
  · rw [numFacesA, card_components_of_connected connA,
      edgeSet_ncard_of_darts HA.coe 9 dartsA, cardA]
    norm_num

end MoGenus

namespace MoGenus
open OMA.S_mo_159627 SimpleGraph

def TB : Finset (Fin 10) := {0, 1, 6, 7, 8, 9}

def HB : G.Subgraph := (⊤ : G.Subgraph).induce (TB : Set (Fin 10))

theorem coeAdjB (a b : HB.verts) : HB.coe.Adj a b ↔ G.Adj a.1 b.1 := by
  have ha : a.1 ∈ (TB : Set (Fin 10)) := a.2
  have hb : b.1 ∈ (TB : Set (Fin 10)) := b.2
  rw [Subgraph.coe_adj]; unfold HB; rw [Subgraph.induce_adj, Subgraph.top_adj]
  exact ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩

instance : DecidableEq HB.verts := inferInstance
instance : DecidablePred (· ∈ HB.verts) := fun x => inferInstanceAs (Decidable (x ∈ TB))
instance : Fintype HB.verts := Set.fintypeMemFinset TB
instance : DecidableRel HB.coe.Adj := fun a b => decidable_of_iff _ (coeAdjB a b).symm

theorem adjB (x y : Fin 10) (hx : x ∈ TB) (hy : y ∈ TB) (h : G.Adj x y) :
    HB.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := (coeAdjB _ _).2 h

def rotB : Fin 10 → List (Fin 10)
  | 0 => [7, 8, 9]
  | 1 => [9, 7, 8]
  | 6 => [7, 9, 8]
  | 7 => [0, 6, 1]
  | 8 => [0, 1, 6]
  | 9 => [0, 6, 1]
  | _ => []

def nxtB (v w : Fin 10) : Fin 10 :=
  (rotB v).getD (((rotB v).idxOf w + 1) % (rotB v).length) 0
def prvB (v w : Fin 10) : Fin 10 :=
  (rotB v).getD (((rotB v).idxOf w + (rotB v).length - 1) % (rotB v).length) 0

theorem nxtB_ok : ∀ x y : Fin 10, x ∈ TB → y ∈ TB → G.Adj x y →
    nxtB x y ∈ TB ∧ G.Adj x (nxtB x y) := by decide
theorem prvB_ok : ∀ x y : Fin 10, x ∈ TB → y ∈ TB → G.Adj x y →
    prvB x y ∈ TB ∧ G.Adj x (prvB x y) := by decide
theorem prv_nxtB : ∀ x y : Fin 10, x ∈ TB → y ∈ TB → G.Adj x y → prvB x (nxtB x y) = y := by
  decide
theorem nxt_prvB : ∀ x y : Fin 10, x ∈ TB → y ∈ TB → G.Adj x y → nxtB x (prvB x y) = y := by
  decide
theorem nxtB_ne : ∀ x y : Fin 10, x ∈ TB → y ∈ TB → G.Adj x y → nxtB x y ≠ y := by decide
theorem coverB : ∀ x y y' : Fin 10, x ∈ TB → y ∈ TB → y' ∈ TB → G.Adj x y → G.Adj x y' →
    ∃ n < 4, (nxtB x)^[n] y = y' := by decide

def gadjB (d : HB.coe.Dart) : G.Adj d.fst.1 d.snd.1 := (coeAdjB _ _).1 d.adj

def σB : Equiv.Perm HB.coe.Dart where
  toFun d := ⟨(d.fst, ⟨nxtB d.fst.1 d.snd.1, (nxtB_ok _ _ d.fst.2 d.snd.2 (gadjB d)).1⟩),
    (coeAdjB _ _).2 (nxtB_ok _ _ d.fst.2 d.snd.2 (gadjB d)).2⟩
  invFun d := ⟨(d.fst, ⟨prvB d.fst.1 d.snd.1, (prvB_ok _ _ d.fst.2 d.snd.2 (gadjB d)).1⟩),
    (coeAdjB _ _).2 (prvB_ok _ _ d.fst.2 d.snd.2 (gadjB d)).2⟩
  left_inv d := by
    apply Dart.ext
    exact Prod.ext rfl (Subtype.ext (prv_nxtB _ _ d.fst.2 d.snd.2 (gadjB d)))
  right_inv d := by
    apply Dart.ext
    exact Prod.ext rfl (Subtype.ext (nxt_prvB _ _ d.fst.2 d.snd.2 (gadjB d)))

theorem σB_pow (n : ℕ) (d : HB.coe.Dart) :
    ((σB ^ n) d).fst = d.fst ∧ ((σB ^ n) d).snd.1 = (nxtB d.fst.1)^[n] d.snd.1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨ih.1, ?_⟩
    show nxtB ((σB ^ k) d).fst.1 ((σB ^ k) d).snd.1 = _
    rw [ih.1, ih.2, Function.iterate_succ_apply']

theorem σB_rotation : IsRotation HB.coe σB := by
  intro d d'
  constructor
  · intro h; exact sameCycle_invariant σB (fun x : HB.coe.Dart => x.fst) (fun _ => rfl) h
  · intro h
    have hy' : G.Adj d.fst.1 d'.snd.1 := by rw [h]; exact gadjB d'
    obtain ⟨n, -, hn⟩ := coverB d.fst.1 d.snd.1 d'.snd.1 d.fst.2 d.snd.2 d'.snd.2 (gadjB d) hy'
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    apply Dart.ext
    apply Prod.ext ((σB_pow n d).1.trans h)
    apply Subtype.ext
    rw [(σB_pow n d).2, hn]

def faceListB : List (Fin 10 × Fin 10 × Fin 3) := [(0, 7, 0), (0, 8, 0), (0, 9, 1), (1, 7, 0), (1, 8, 2), (1, 9, 0), (6, 7, 2), (6, 8, 1), (6, 9, 0), (7, 0, 0), (7, 1, 2), (7, 6, 0), (8, 0, 1), (8, 1, 0), (8, 6, 2), (9, 0, 0), (9, 1, 0), (9, 6, 1)]
def fidxB (a b : Fin 10) : Fin 3 :=
  ((faceListB.find? (fun t => t.1 = a ∧ t.2.1 = b)).map (fun t => t.2.2)).getD 0
def fpB (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 := (p.2, nxtB p.2 p.1)

theorem facePermB_pow (n : ℕ) (d : HB.coe.Dart) :
    ((((facePerm HB.coe σB) ^ n) d).fst.1, (((facePerm HB.coe σB) ^ n) d).snd.1) =
      fpB^[n] (d.fst.1, d.snd.1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

theorem fidxB_inv : ∀ a b : Fin 10, a ∈ TB → b ∈ TB → G.Adj a b →
    fidxB b (nxtB b a) = fidxB a b := by decide
theorem fidxB_surj : ∀ j : Fin 3, ∃ a b : Fin 10, a ∈ TB ∧ b ∈ TB ∧ G.Adj a b ∧
    fidxB a b = j := by decide
theorem fidxB_same : ∀ a b a' b' : Fin 10, a ∈ TB → b ∈ TB → a' ∈ TB → b' ∈ TB →
    G.Adj a b → G.Adj a' b' → fidxB a b = fidxB a' b' →
    ∃ n < 11, fpB^[n] (a, b) = (a', b') := by decide
theorem noisoB : ∀ x : Fin 10, x ∈ TB → ∃ y : Fin 10, y ∈ TB ∧ G.Adj x y := by decide

theorem hisoB : ∀ v : HB.verts, ∃ w, HB.coe.Adj v w := by
  intro v
  obtain ⟨y, hy, hxy⟩ := noisoB v.1 v.2
  exact ⟨⟨y, hy⟩, (coeAdjB _ _).2 hxy⟩

theorem numFacesB : numFaces HB.coe σB = 3 := by
  unfold numFaces
  have hc := card_cycles_eq (facePerm HB.coe σB) 3 (fun d => fidxB d.fst.1 d.snd.1)
    (fun d => fidxB_inv _ _ d.fst.2 d.snd.2 (gadjB d))
    (fun j => by
      obtain ⟨a, b, ha, hb, hab, hj⟩ := fidxB_surj j
      exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), (coeAdjB _ _).2 hab⟩, hj⟩)
    (fun d d' h => by
      obtain ⟨n, -, hn⟩ := fidxB_same _ _ _ _ d.fst.2 d.snd.2 d'.fst.2 d'.snd.2
        (gadjB d) (gadjB d') h
      refine ⟨n, ?_⟩
      rw [zpow_natCast]
      have key := (facePermB_pow n d).trans hn
      apply Dart.ext
      exact Prod.ext (Subtype.ext (congrArg Prod.fst key)) (Subtype.ext (congrArg Prod.snd key)))
  have hisoE : {v : HB.verts | ∀ w, ¬ HB.coe.Adj v w} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact hisoB v
  rw [hc, hisoE, Set.ncard_empty, add_zero]

theorem cardB : Nat.card HB.verts = 6 := by
  rw [Nat.card_eq_fintype_card]; rfl

def dartEquivB : HB.coe.Dart ≃
    {p : Fin 10 × Fin 10 // p.1 ∈ TB ∧ p.2 ∈ TB ∧ G.Adj p.1 p.2} where
  toFun d := ⟨(d.fst.1, d.snd.1), d.fst.2, d.snd.2, gadjB d⟩
  invFun p := ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩), (coeAdjB _ _).2 p.2.2.2⟩
  left_inv d := rfl
  right_inv p := rfl

theorem dartsB : Fintype.card HB.coe.Dart = 2 * 9 := by
  rw [Fintype.card_congr (dartEquivB), Fintype.card_subtype]
  decide

theorem connB : HB.coe.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by decide⟩, fun v => ?_⟩
  obtain ⟨x, hx⟩ := v
  have hx' : x ∈ TB := hx
  simp only [TB, Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Reachable.refl _
  · exact (adjB 0 7 (by decide) (by decide) (by decide)).reachable |>.trans (adjB 7 1 (by decide) (by decide) (by decide)).reachable
  · exact (adjB 0 7 (by decide) (by decide) (by decide)).reachable |>.trans (adjB 7 6 (by decide) (by decide) (by decide)).reachable
  · exact (adjB 0 7 (by decide) (by decide) (by decide)).reachable
  · exact (adjB 0 8 (by decide) (by decide) (by decide)).reachable
  · exact (adjB 0 9 (by decide) (by decide) (by decide)).reachable

def sideB (v : HB.verts) : Bool := decide (v.1 ∈ ({3, 4, 5, 7, 8, 9} : Finset (Fin 10)))
theorem sideFB : ∀ x y : Fin 10, G.Adj x y →
    decide (x ∈ ({3, 4, 5, 7, 8, 9} : Finset (Fin 10))) ≠
      decide (y ∈ ({3, 4, 5, 7, 8, 9} : Finset (Fin 10))) := by decide

theorem genusB : 1 ≤ genus HB.coe := by
  refine one_le_genus HB.coe sideB (fun a b h => sideFB _ _ ((coeAdjB a b).1 h)) ?_ hisoB
    cardB dartsB connB σB σB_rotation 1 ?_
  · intro d
    refine ⟨σB d, rfl, fun h => ?_⟩
    have := congrArg (fun x : HB.coe.Dart => x.snd.1) h
    exact nxtB_ne _ _ d.fst.2 d.snd.2 (gadjB d) this
  · rw [numFacesB, card_components_of_connected connB,
      edgeSet_ncard_of_darts HB.coe 9 dartsB, cardB]
    norm_num

end MoGenus

namespace MoGenus
open OMA.S_mo_159627 SimpleGraph

theorem disjoint_AB : Disjoint HA.edgeSet HB.edgeSet := by
  rw [Set.disjoint_left]
  intro e heA heB
  induction e using Sym2.ind with
  | h x y =>
    have hA : HA.Adj x y := heA
    have hB : HB.Adj x y := heB
    simp only [HA, HB, Subgraph.induce_adj, Subgraph.top_adj, Finset.mem_coe] at hA hB
    have key : ∀ x y : Fin 10, x ∈ TA → y ∈ TA → x ∈ TB → y ∈ TB → ¬ G.Adj x y := by decide
    exact key x y hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2

theorem inter_AB : (HA.verts ∩ HB.verts).ncard ≤ 2 := by
  show ((TA : Set (Fin 10)) ∩ (TB : Set (Fin 10))).ncard ≤ 2
  rw [← Finset.coe_inter, Set.ncard_coe_finset]
  decide

theorem disproof_core : ¬ (∀ (V : Type) [Finite V] (G : SimpleGraph V) (n : ℕ) (H : Fin n → G.Subgraph),
    (∀ i j : Fin n, i ≠ j →
      Disjoint (H i).edgeSet (H j).edgeSet ∧ ((H i).verts ∩ (H j).verts).ncard ≤ 2) →
    ∑ i : Fin n, genus (H i).coe ≤ genus G) := by
  intro h
  have hcond : ∀ i j : Fin 2, i ≠ j →
      Disjoint ((![HA, HB] : Fin 2 → G.Subgraph) i).edgeSet (![HA, HB] j).edgeSet ∧
        (((![HA, HB] : Fin 2 → G.Subgraph) i).verts ∩ (![HA, HB] j).verts).ncard ≤ 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨disjoint_AB, inter_AB⟩
    · exact ⟨disjoint_AB.symm, by simpa [Set.inter_comm] using inter_AB⟩
    · exact absurd rfl hij
  have hsum := h (Fin 10) G 2 ![HA, HB] hcond
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  have h1 := genusA
  have h2 := genusB
  have h3 := genus_G_le
  omega

end MoGenus


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := MoGenus.disproof_core
