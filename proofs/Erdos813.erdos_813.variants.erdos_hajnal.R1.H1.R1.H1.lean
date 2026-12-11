import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1
import Mathlib

/-
# Moser spindle in every K_4-free 7-vertex graph with triangle-free complement

Working in the complement graph `G = Hᶜ` on `Fin 7`, `G` is triangle-free and has no
independent set of size 4. The complement of the Moser spindle is `K_{3,3}` with one
edge subdivided. Since `G` cannot be bipartite (by pigeonhole on 7 vertices), its
shortest odd cycle has length 5 or 7.
* If 7, `G` is an induced 7-cycle, which embeds directly into the complement of the
  Moser spindle.
* If 5, the 5-cycle is induced, and the two remaining vertices each attach to an
  independent subset of the 5-cycle. Eliminating triangles and 4-independent sets
  forces their neighborhoods to sit inside those of two adjacent vertices of the
  5-cycle, giving an embedding of `G` into the complement of the Moser spindle.
-/

namespace Erdos813MoserSpindle

open Finset SimpleGraph

private lemma tour_of_walk {V : Type*} (G : SimpleGraph V) {x : V} (w : G.Walk x x) :
    ∃ p : ℕ → V, p w.length = p 0 ∧ ∀ t < w.length, G.Adj (p t) (p (t + 1)) :=
  ⟨w.getVert, w.getVert_length.trans w.getVert_zero.symm, fun _ h => w.adj_getVert_succ h⟩

private lemma split_tour {V : Type*} (G : SimpleGraph V) {n i j : ℕ} {p : ℕ → V}
    (closed : p n = p 0) (adj : ∀ k < n, G.Adj (p k) (p (k + 1)))
    (ij : i < j) (jn : j < n) (rep : p i = p j) :
    (∃ q : ℕ → V, q (j - i) = q 0 ∧ ∀ t < j - i, G.Adj (q t) (q (t + 1))) ∧
    (∃ q : ℕ → V, q (n - (j - i)) = q 0 ∧ ∀ t < n - (j - i), G.Adj (q t) (q (t + 1))) := by
  constructor
  · refine ⟨fun k => p (i + k), ?_, ?_⟩
    · simpa [show i + (j - i) = j by omega] using rep.symm
    · intro k hk
      exact adj (i + k) (by omega)
  · let q (k : ℕ) := if k ≤ i then p k else p (k + (j - i))
    refine ⟨q, ?_, ?_⟩
    · simp [q, show ¬ n - (j - i) ≤ i by omega, show n - (j - i) + (j - i) = n by omega, closed]
    · intro k hk
      rcases lt_trichotomy k i with lt | rfl | gt
      · simpa [q, lt.le, show k + 1 ≤ i by omega] using adj k (by omega)
      · simpa [q, show ¬ k + 1 ≤ k by omega, show k + 1 + (j - k) = j + 1 by omega, rep] using
          adj j jn
      · simpa [q, show ¬ k ≤ i by omega, show ¬ k + 1 ≤ i by omega,
          show k + 1 + (j - i) = k + (j - i) + 1 by omega] using adj (k + (j - i)) (by omega)

private lemma exists_shortest_odd_cycle {V : Type*} (G : SimpleGraph V)
    (any : ∃ n, Odd n ∧ ∃ p : ℕ → V, p n = p 0 ∧ ∀ t < n, G.Adj (p t) (p (t + 1))) :
    ∃ n, Odd n ∧
      (∀ k < n, Odd k → ¬ ∃ q : ℕ → V, q k = q 0 ∧ ∀ t < k, G.Adj (q t) (q (t + 1))) ∧
      ∃ p : ℕ → V, p n = p 0 ∧ (∀ i < n, G.Adj (p i) (p (i + 1))) ∧
        Function.Injective (fun i : Fin n => p i) := by
  classical
  let n := Nat.find any
  obtain ⟨odd, p, close, adj⟩ := Nat.find_spec any
  have hmin : ∀ k < n, Odd k →
      ¬ ∃ q : ℕ → V, q k = q 0 ∧ ∀ t < k, G.Adj (q t) (q (t + 1)) :=
    fun k hk hodd hw => Nat.find_min any hk ⟨hodd, hw⟩
  have hunique : ∀ {i j : ℕ}, i < j → j < n → p i ≠ p j := by
    intro i j ij jn rep
    obtain ⟨u, v⟩ := split_tour G close adj ij jn rep
    by_cases hfirst : Odd (j - i)
    · exact hmin (j - i) (by omega) hfirst u
    · apply hmin (n - (j - i)) (by omega) _ v
      rw [Nat.odd_iff] at odd hfirst ⊢
      omega
  refine ⟨n, odd, hmin, p, close, adj, ?_⟩
  intro i j eq
  rcases lt_trichotomy i.val j.val with lt | e | gt
  · exact False.elim (hunique lt j.isLt eq)
  · exact Fin.ext e
  · exact False.elim (hunique gt i.isLt eq.symm)

private lemma two_color_of_no_odd_cycle {V : Type*} (G : SimpleGraph V)
    (no : ¬ ∃ n, Odd n ∧ ∃ p : ℕ → V, p n = p 0 ∧ ∀ t < n, G.Adj (p t) (p (t + 1))) :
    ∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y := by
  classical
  let root (v : V) := (G.connectedComponentMk v).out
  have reach (v : V) : G.Reachable (root v) v :=
    SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).out_eq
  let c (v : V) : Bool := decide (G.dist (root v) v % 2 = 0)
  refine ⟨c, ?_⟩
  intro x y xy eq
  have same : root x = root y := congrArg (fun C : G.ConnectedComponent => C.out)
    (SimpleGraph.ConnectedComponent.sound xy.reachable)
  obtain ⟨p, hp⟩ := (reach x).exists_walk_length_eq_dist
  have ry : G.Reachable (root x) y := same ▸ reach y
  obtain ⟨q, hq⟩ := ry.exists_walk_length_eq_dist
  let w := p.append (SimpleGraph.Walk.cons xy q.reverse)
  apply no
  refine ⟨w.length, ?_, tour_of_walk G w⟩
  have heq : (G.dist (root x) x % 2 = 0) ↔ (G.dist (root x) y % 2 = 0) := by
    have h1 : decide (G.dist (root x) x % 2 = 0) = decide (G.dist (root y) y % 2 = 0) := eq
    rw [← same] at h1
    exact decide_eq_decide.mp h1
  simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_reverse, hp, hq, Nat.odd_iff]
  omega

private lemma no_four_indep {H : SimpleGraph (Fin 7)} (hH4 : H.CliqueFree 4)
    {a b c d : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : ¬ Hᶜ.Adj a b) (eac : ¬ Hᶜ.Adj a c) (ead : ¬ Hᶜ.Adj a d)
    (ebc : ¬ Hᶜ.Adj b c) (ebd : ¬ Hᶜ.Adj b d) (ecd : ¬ Hᶜ.Adj c d) : False := by
  have adj_of : ∀ {u v : Fin 7}, u ≠ v → ¬ Hᶜ.Adj u v → H.Adj u v := by
    intro u v huv hna
    by_contra h
    exact hna ⟨huv, h⟩
  let s : Finset (Fin 7) := {a, b, c, d}
  have hcard : s.card = 4 := by
    simp [s, hab, hac, had, hbc, hbd, hcd]
  apply hH4 s
  refine ⟨?_, hcard⟩
  intro u hu v hv huv
  simp only [s, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals first
    | exact (huv rfl).elim
    | exact adj_of hab eab
    | exact (adj_of hab eab).symm
    | exact adj_of hac eac
    | exact (adj_of hac eac).symm
    | exact adj_of had ead
    | exact (adj_of had ead).symm
    | exact adj_of hbc ebc
    | exact (adj_of hbc ebc).symm
    | exact adj_of hbd ebd
    | exact (adj_of hbd ebd).symm
    | exact adj_of hcd ecd
    | exact (adj_of hcd ecd).symm

private lemma no_triangle {G : SimpleGraph (Fin 7)} (hG3 : G.CliqueFree 3)
    {a b c : Fin 7} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  have hne_ab : a ≠ b := hab.ne
  have hne_ac : a ≠ c := hac.ne
  have hne_bc : b ≠ c := hbc.ne
  let s : Finset (Fin 7) := {a, b, c}
  have hcard : s.card = 3 := by simp [s, hne_ab, hne_ac, hne_bc]
  apply hG3 s
  refine ⟨?_, hcard⟩
  intro u hu v hv huv
  simp only [s, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first | exact (huv rfl).elim | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm

private lemma exists_odd_cycle_of_cliqueFree {H : SimpleGraph (Fin 7)} (hH4 : H.CliqueFree 4) :
    ∃ n, Odd n ∧ ∃ p : ℕ → Fin 7, p n = p 0 ∧ ∀ t < n, Hᶜ.Adj (p t) (p (t + 1)) := by
  by_contra no
  obtain ⟨c, hc⟩ := two_color_of_no_odd_cycle Hᶜ no
  let A := (Finset.univ : Finset (Fin 7)).filter (fun v => c v = true)
  let B := (Finset.univ : Finset (Fin 7)).filter (fun v => c v = false)
  have hAB : A.card + B.card = 7 := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h1 := (Finset.mem_filter.mp hvA).2
      have h2 := (Finset.mem_filter.mp hvB).2
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hunion : A ∪ B = Finset.univ := by
      ext v
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases c v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hbig : 4 ≤ A.card ∨ 4 ≤ B.card := by omega
  have build_clique : ∀ (S : Finset (Fin 7)), 4 ≤ S.card →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Hᶜ.Adj u v) → False := by
    intro S hS hind
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
    apply hH4 T
    refine ⟨?_, hTcard⟩
    intro u hu v hv huv
    have hna := hind u (hTS hu) v (hTS hv) huv
    by_contra h
    exact hna ⟨huv, h⟩
  rcases hbig with hA | hB
  · exact build_clique A hA fun u hu v hv _ hadj =>
      hc u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · exact build_clique B hB fun u hu v hv _ hadj =>
      hc u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

private lemma hadj_of_not_compl {H : SimpleGraph (Fin 7)} {u v : Fin 7}
    (huv : u ≠ v) (h : ¬ Hᶜ.Adj u v) : H.Adj u v := by
  by_contra hna
  exact h ⟨huv, hna⟩

/-- Embed an induced 7-cycle `c 0 - c 1 - ... - c 6 - c 0` in `Hᶜ` into the Moser complement. -/
private lemma moser_of_induced_c7 {H : SimpleGraph (Fin 7)}
    (c : Fin 7 ≃ Fin 7)
    (hno : ∀ i j : Fin 7, Hᶜ.Adj (c i) (c j) →
      (i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val) :
    ∃ p : Equiv.Perm (Fin 7),
      H.Adj (p 0) (p 1) ∧ H.Adj (p 0) (p 2) ∧ H.Adj (p 1) (p 2) ∧
      H.Adj (p 1) (p 3) ∧ H.Adj (p 2) (p 3) ∧
      H.Adj (p 0) (p 4) ∧ H.Adj (p 0) (p 5) ∧ H.Adj (p 4) (p 5) ∧
      H.Adj (p 4) (p 6) ∧ H.Adj (p 5) (p 6) ∧ H.Adj (p 3) (p 6) := by
  -- Map 0 -> c 0, 1 -> c 3, 2 -> c 5, 3 -> c 1, 4 -> c 2, 5 -> c 4, 6 -> c 6
  let idx : Fin 7 → Fin 7 := ![0, 3, 5, 1, 2, 4, 6]
  let idxInv : Fin 7 → Fin 7 := ![0, 3, 4, 1, 5, 2, 6]
  let q : Equiv.Perm (Fin 7) :=
    { toFun := idx
      invFun := idxInv
      left_inv := by decide
      right_inv := by decide }
  let p : Equiv.Perm (Fin 7) := q.trans c
  have step : ∀ a b : Fin 7, a ≠ b →
      (idx a).val + 1 ≠ (idx b).val → (idx b).val + 1 ≠ (idx a).val →
      ¬ ((idx a).val = 6 ∧ (idx b).val = 0) → ¬ ((idx b).val = 6 ∧ (idx a).val = 0) →
      H.Adj (p a) (p b) := by
    intro a b hab h1 h2 h3 h4
    apply hadj_of_not_compl (p.injective.ne hab)
    intro hadj
    have hc := hno (idx a) (idx b) hadj
    have ha := (idx a).isLt
    have hb := (idx b).isLt
    omega
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact step _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Embed a 5-cycle `c : Fin 5 ↪ Fin 7` in `Hᶜ` plus two outside vertices `x, y` whose
neighborhoods on `c` sit inside `{c 2, c 4}` and `{c 1, c 3}` respectively. -/
private lemma moser_of_c5_adj_clones {H : SimpleGraph (Fin 7)} (hG3 : Hᶜ.CliqueFree 3)
    (c : Fin 5 → Fin 7) (hc_inj : Function.Injective c)
    (hc_edge : ∀ i : Fin 5, Hᶜ.Adj (c i) (c (i + 1)))
    (x y : Fin 7) (hxy : x ≠ y)
    (hx_out : ∀ i : Fin 5, x ≠ c i) (hy_out : ∀ i : Fin 5, y ≠ c i)
    (hx_nb : ∀ i : Fin 5, Hᶜ.Adj x (c i) → i = 2 ∨ i = 4)
    (hy_nb : ∀ i : Fin 5, Hᶜ.Adj y (c i) → i = 1 ∨ i = 3) :
    ∃ p : Equiv.Perm (Fin 7),
      H.Adj (p 0) (p 1) ∧ H.Adj (p 0) (p 2) ∧ H.Adj (p 1) (p 2) ∧
      H.Adj (p 1) (p 3) ∧ H.Adj (p 2) (p 3) ∧
      H.Adj (p 0) (p 4) ∧ H.Adj (p 0) (p 5) ∧ H.Adj (p 4) (p 5) ∧
      H.Adj (p 4) (p 6) ∧ H.Adj (p 5) (p 6) ∧ H.Adj (p 3) (p 6) := by
  -- 0 -> c 0, 1 -> c 3, 2 -> x, 3 -> c 1, 4 -> c 2, 5 -> y, 6 -> c 4
  let f : Fin 7 → Fin 7 := ![c 0, c 3, x, c 1, c 2, y, c 4]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab ⊢
    all_goals first
      | rfl
      | exact False.elim ((by decide : _ ≠ _) (hc_inj hab))
      | exact False.elim (hx_out _ hab)
      | exact False.elim (hx_out _ hab.symm)
      | exact False.elim (hy_out _ hab)
      | exact False.elim (hy_out _ hab.symm)
      | exact False.elim (hxy hab)
      | exact False.elim (hxy hab.symm)
  let p : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have no_chord : ∀ i : Fin 5, ¬ Hᶜ.Adj (c i) (c (i + 2)) := fun i hadj => by
    have h2 : Hᶜ.Adj (c (i + 1)) (c (i + 2)) := by
      convert hc_edge (i + 1) using 2
      fin_cases i <;> decide
    exact no_triangle hG3 (hc_edge i) hadj h2
  have hc_ne : ∀ {i j : Fin 5}, i ≠ j → c i ≠ c j := fun hij => hc_inj.ne hij
  have e03 : H.Adj (c 0) (c 3) :=
    hadj_of_not_compl (hc_ne (by decide)) (fun h => no_chord 3 (by simpa using h.symm))
  have e02 : H.Adj (c 0) (c 2) :=
    hadj_of_not_compl (hc_ne (by decide)) (no_chord 0)
  have e13 : H.Adj (c 1) (c 3) :=
    hadj_of_not_compl (hc_ne (by decide)) (no_chord 1)
  have e24 : H.Adj (c 2) (c 4) :=
    hadj_of_not_compl (hc_ne (by decide)) (no_chord 2)
  have e14 : H.Adj (c 1) (c 4) :=
    hadj_of_not_compl (hc_ne (by decide)) (fun h => no_chord 4 (by simpa using h.symm))
  have ex0 : H.Adj (c 0) x :=
    hadj_of_not_compl (hx_out 0).symm (fun h => by rcases hx_nb 0 h.symm with h0 | h0 <;> exact absurd h0 (by decide))
  have ex3 : H.Adj (c 3) x :=
    hadj_of_not_compl (hx_out 3).symm (fun h => by rcases hx_nb 3 h.symm with h0 | h0 <;> exact absurd h0 (by decide))
  have ex1 : H.Adj x (c 1) :=
    hadj_of_not_compl (hx_out 1) (fun h => by rcases hx_nb 1 h with h0 | h0 <;> exact absurd h0 (by decide))
  have ey0 : H.Adj (c 0) y :=
    hadj_of_not_compl (hy_out 0).symm (fun h => by rcases hy_nb 0 h.symm with h0 | h0 <;> exact absurd h0 (by decide))
  have ey2 : H.Adj (c 2) y :=
    hadj_of_not_compl (hy_out 2).symm (fun h => by rcases hy_nb 2 h.symm with h0 | h0 <;> exact absurd h0 (by decide))
  have ey4 : H.Adj y (c 4) :=
    hadj_of_not_compl (hy_out 4) (fun h => by rcases hy_nb 4 h with h0 | h0 <;> exact absurd h0 (by decide))
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e03
  · exact ex0
  · exact ex3
  · exact e13.symm
  · exact ex1
  · exact e02
  · exact ey0
  · exact ey2
  · exact e24
  · exact ey4
  · exact e14

/-- Every independent subset of a 5-cycle is contained in `{i - 1, i + 1}` for some `i : Fin 5`. -/
private lemma c5_indep_clone {P : Fin 5 → Prop} [DecidablePred P]
    (hind : ∀ i : Fin 5, ¬ (P i ∧ P (i + 1))) :
    ∃ i : Fin 5, ∀ j : Fin 5, P j → j = i - 1 ∨ j = i + 1 := by
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;>
    by_cases h3 : P 3 <;> by_cases h4 : P 4
  all_goals
    first
    | exact False.elim (hind 0 ⟨h0, h1⟩)
    | exact False.elim (hind 1 ⟨h1, h2⟩)
    | exact False.elim (hind 2 ⟨h2, h3⟩)
    | exact False.elim (hind 3 ⟨h3, h4⟩)
    | exact False.elim (hind 4 ⟨h4, h0⟩)
    | (refine ⟨0, fun j hj => ?_⟩; fin_cases j <;> simp_all <;> decide)
    | (refine ⟨1, fun j hj => ?_⟩; fin_cases j <;> simp_all <;> decide)
    | (refine ⟨2, fun j hj => ?_⟩; fin_cases j <;> simp_all <;> decide)
    | (refine ⟨3, fun j hj => ?_⟩; fin_cases j <;> simp_all <;> decide)
    | (refine ⟨4, fun j hj => ?_⟩; fin_cases j <;> simp_all <;> decide)

private lemma moser_of_c5 {H : SimpleGraph (Fin 7)} (hH4 : H.CliqueFree 4) (hG3 : Hᶜ.CliqueFree 3)
    (c : Fin 5 → Fin 7) (hc_inj : Function.Injective c)
    (hc_edge : ∀ i : Fin 5, Hᶜ.Adj (c i) (c (i + 1))) :
    ∃ p : Equiv.Perm (Fin 7),
      H.Adj (p 0) (p 1) ∧ H.Adj (p 0) (p 2) ∧ H.Adj (p 1) (p 2) ∧
      H.Adj (p 1) (p 3) ∧ H.Adj (p 2) (p 3) ∧
      H.Adj (p 0) (p 4) ∧ H.Adj (p 0) (p 5) ∧ H.Adj (p 4) (p 5) ∧
      H.Adj (p 4) (p 6) ∧ H.Adj (p 5) (p 6) ∧ H.Adj (p 3) (p 6) := by
  classical
  let C : Finset (Fin 7) := Finset.univ.image c
  have hCcard : C.card = 5 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hRcard : (Finset.univ \ C).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCcard]
  obtain ⟨x, y, hxy, hR⟩ := Finset.card_eq_two.mp hRcard
  have hx_out : ∀ i : Fin 5, x ≠ c i := by
    intro i h
    have hxmem : x ∈ Finset.univ \ C := by rw [hR]; simp
    exact (Finset.mem_sdiff.mp hxmem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
  have hy_out : ∀ i : Fin 5, y ≠ c i := by
    intro i h
    have hymem : y ∈ Finset.univ \ C := by rw [hR]; simp
    exact (Finset.mem_sdiff.mp hymem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
  have hx_ind : ∀ i : Fin 5, ¬ (Hᶜ.Adj x (c i) ∧ Hᶜ.Adj x (c (i + 1))) :=
    fun i ⟨h1, h2⟩ => no_triangle hG3 h1 h2 (hc_edge i)
  have hy_ind : ∀ i : Fin 5, ¬ (Hᶜ.Adj y (c i) ∧ Hᶜ.Adj y (c (i + 1))) :=
    fun i ⟨h1, h2⟩ => no_triangle hG3 h1 h2 (hc_edge i)
  obtain ⟨ix, hix⟩ := c5_indep_clone hx_ind
  obtain ⟨iy, hiy⟩ := c5_indep_clone hy_ind
  have solve_adj : ∀ (u v : Fin 7) (i j : Fin 5),
      u ≠ v → (∀ k : Fin 5, u ≠ c k) → (∀ k : Fin 5, v ≠ c k) →
      (∀ k : Fin 5, Hᶜ.Adj u (c k) → k = i - 1 ∨ k = i + 1) →
      (∀ k : Fin 5, Hᶜ.Adj v (c k) → k = j - 1 ∨ k = j + 1) →
      i = j + 1 →
      ∃ p : Equiv.Perm (Fin 7),
        H.Adj (p 0) (p 1) ∧ H.Adj (p 0) (p 2) ∧ H.Adj (p 1) (p 2) ∧
        H.Adj (p 1) (p 3) ∧ H.Adj (p 2) (p 3) ∧
        H.Adj (p 0) (p 4) ∧ H.Adj (p 0) (p 5) ∧ H.Adj (p 4) (p 5) ∧
        H.Adj (p 4) (p 6) ∧ H.Adj (p 5) (p 6) ∧ H.Adj (p 3) (p 6) := by
    intro u v i j huv hu hv hiu hjv hij
    let c' : Fin 5 → Fin 7 := fun k => c (k + (j - 2))
    have hc'_inj : Function.Injective c' := fun a b h => by
      have := hc_inj h
      exact add_right_cancel this
    have hc'_edge : ∀ k : Fin 5, Hᶜ.Adj (c' k) (c' (k + 1)) := fun k => by
      dsimp [c']
      rw [show k + 1 + (j - 2) = (k + (j - 2)) + 1 by abel]
      exact hc_edge _
    apply moser_of_c5_adj_clones hG3 c' hc'_inj hc'_edge u v huv
      (fun k => hu _) (fun k => hv _)
    · intro k hk
      rcases hiu (k + (j - 2)) hk with h | h
      · left
        subst hij
        rw [← add_sub_cancel_right k (j - 2), h]
        fin_cases j <;> decide
      · right
        subst hij
        rw [← add_sub_cancel_right k (j - 2), h]
        fin_cases j <;> decide
    · intro k hk
      rcases hjv (k + (j - 2)) hk with h | h
      · left
        rw [← add_sub_cancel_right k (j - 2), h]
        fin_cases j <;> decide
      · right
        rw [← add_sub_cancel_right k (j - 2), h]
        fin_cases j <;> decide
  -- Re-index so ix = 3 (shift by ix - 3), simplifying the 5 cases for iy - ix
  have no_chord : ∀ i : Fin 5, ¬ Hᶜ.Adj (c i) (c (i + 2)) := fun i hadj => by
    have h2 : Hᶜ.Adj (c (i + 1)) (c (i + 2)) := by
      convert hc_edge (i + 1) using 2
      fin_cases i <;> decide
    exact no_triangle hG3 (hc_edge i) hadj h2
  have hd : ix - iy = 0 ∨ ix - iy = 1 ∨ ix - iy = 2 ∨ ix - iy = 3 ∨ ix - iy = 4 := by
    generalize ix - iy = d
    fin_cases d <;> simp
  rcases hd with hd | hd | hd | hd | hd
  · -- ix = iy
    have heq : ix = iy := sub_eq_zero.mp hd
    subst heq
    by_cases hxy_adj : Hᶜ.Adj x y
    · by_cases hx_hi : Hᶜ.Adj x (c (ix + 1))
      · have hy_nhi : ¬ Hᶜ.Adj y (c (ix + 1)) := fun h => no_triangle hG3 hxy_adj hx_hi h
        by_cases hx_lo : Hᶜ.Adj x (c (ix - 1))
        · have hy_nlo : ¬ Hᶜ.Adj y (c (ix - 1)) := fun h => no_triangle hG3 hxy_adj hx_lo h
          exact solve_adj x y ix (ix - 1) hxy hx_out hy_out hix
            (fun k hk => by
              rcases hiy k hk with rfl | rfl
              · exact absurd hk hy_nlo
              · exact absurd hk hy_nhi)
            (by fin_cases ix <;> decide)
        · exact solve_adj y x (ix - 2) (ix + 2) hxy.symm hy_out hx_out
            (fun k hk => by
              rcases hiy k hk with rfl | rfl
              · right; fin_cases ix <;> decide
              · exact absurd hk hy_nhi)
            (fun k hk => by
              rcases hix k hk with rfl | rfl
              · exact absurd hk hx_lo
              · left; fin_cases ix <;> decide)
            (by fin_cases ix <;> decide)
      · by_cases hy_lo : Hᶜ.Adj y (c (ix - 1))
        · have hx_nlo : ¬ Hᶜ.Adj x (c (ix - 1)) := fun h => no_triangle hG3 hxy_adj h hy_lo
          exact solve_adj y x ix (ix - 1) hxy.symm hy_out hx_out hiy
            (fun k hk => by
              rcases hix k hk with rfl | rfl
              · exact absurd hk hx_nlo
              · exact absurd hk hx_hi)
            (by fin_cases ix <;> decide)
        · exact solve_adj x y (ix - 2) (ix + 2) hxy hx_out hy_out
            (fun k hk => by
              rcases hix k hk with rfl | rfl
              · right; fin_cases ix <;> decide
              · exact absurd hk hx_hi)
            (fun k hk => by
              rcases hiy k hk with rfl | rfl
              · exact absurd hk hy_lo
              · left; fin_cases ix <;> decide)
            (by fin_cases ix <;> decide)
    · exfalso
      exact no_four_indep hH4 hxy (hx_out ix) (hx_out (ix + 2)) (hy_out ix) (hy_out (ix + 2))
        (hc_inj.ne (by fin_cases ix <;> decide)) hxy_adj
        (fun h => by rcases hix ix h with h1 | h1 <;> revert h1 <;> fin_cases ix <;> decide)
        (fun h => by rcases hix (ix + 2) h with h1 | h1 <;> revert h1 <;> fin_cases ix <;> decide)
        (fun h => by rcases hiy ix h with h1 | h1 <;> revert h1 <;> fin_cases ix <;> decide)
        (fun h => by rcases hiy (ix + 2) h with h1 | h1 <;> revert h1 <;> fin_cases ix <;> decide)
        (no_chord ix)
  · -- ix - iy = 1
    have h1 : ix = iy + 1 := by rw [← hd]; abel
    exact solve_adj x y ix iy hxy hx_out hy_out hix hiy h1
  · -- ix - iy = 2 (shared potential neighbor is iy + 1)
    have h2 : ix = iy + 2 := by rw [← hd]; abel
    subst h2
    by_cases hxy_adj : Hᶜ.Adj x y
    · by_cases hx_s : Hᶜ.Adj x (c (iy + 1))
      · have hy_ns : ¬ Hᶜ.Adj y (c (iy + 1)) := fun h => no_triangle hG3 hxy_adj hx_s h
        exact solve_adj y x (iy + 3) (iy + 2) hxy.symm hy_out hx_out
          (fun k hk => by
            rcases hiy k hk with rfl | rfl
            · right; fin_cases iy <;> decide
            · exact absurd hk hy_ns)
          hix
          (by fin_cases iy <;> decide)
      · exact solve_adj y x iy (iy - 1) hxy.symm hy_out hx_out hiy
          (fun k hk => by
            rcases hix k hk with rfl | rfl
            · have he : iy + 2 - 1 = iy + 1 := by fin_cases iy <;> decide
              rw [he] at hk
              exact absurd hk hx_s
            · left; fin_cases iy <;> decide)
          (by fin_cases iy <;> decide)
    · exfalso
      exact no_four_indep hH4 hxy (hx_out iy) (hx_out (iy + 2)) (hy_out iy) (hy_out (iy + 2))
        (hc_inj.ne (by fin_cases iy <;> decide)) hxy_adj
        (fun h => by rcases hix iy h with h1 | h1 <;> revert h1 <;> fin_cases iy <;> decide)
        (fun h => by rcases hix (iy + 2) h with h1 | h1 <;> revert h1 <;> fin_cases iy <;> decide)
        (fun h => by rcases hiy iy h with h1 | h1 <;> revert h1 <;> fin_cases iy <;> decide)
        (fun h => by rcases hiy (iy + 2) h with h1 | h1 <;> revert h1 <;> fin_cases iy <;> decide)
        (no_chord iy)
  · -- ix - iy = 3, i.e., iy = ix + 2 (shared potential neighbor is ix + 1)
    have h3 : iy = ix + 2 := by
      calc iy = ix - (ix - iy) := by abel
        _ = ix - 3 := by rw [hd]
        _ = ix + 2 := by fin_cases ix <;> decide
    subst h3
    by_cases hxy_adj : Hᶜ.Adj x y
    · by_cases hy_s : Hᶜ.Adj y (c (ix + 1))
      · have hx_ns : ¬ Hᶜ.Adj x (c (ix + 1)) := fun h => no_triangle hG3 hxy_adj h hy_s
        exact solve_adj x y (ix + 3) (ix + 2) hxy hx_out hy_out
          (fun k hk => by
            rcases hix k hk with rfl | rfl
            · right; fin_cases ix <;> decide
            · exact absurd hk hx_ns)
          hiy
          (by fin_cases ix <;> decide)
      · exact solve_adj x y ix (ix - 1) hxy hx_out hy_out hix
          (fun k hk => by
            rcases hiy k hk with rfl | rfl
            · have he : ix + 2 - 1 = ix + 1 := by fin_cases ix <;> decide
              rw [he] at hk
              exact absurd hk hy_s
            · left; fin_cases ix <;> decide)
          (by fin_cases ix <;> decide)
    · exfalso
      exact no_four_indep hH4 hxy (hx_out ix) (hx_out (ix + 2)) (hy_out ix) (hy_out (ix + 2))
        (hc_inj.ne (by fin_cases ix <;> decide)) hxy_adj
        (fun h => by rcases hix ix h with h1 | h1 <;> revert h1 <;> fin_cases ix <;> decide)
        (fun h => by rcases hix (ix + 2) h with h1 | h1 <;> revert h1 <;> fin_cases ix <;> decide)
        (fun h => by rcases hiy ix h with h1 | h1 <;> revert h1 <;> fin_cases ix <;> decide)
        (fun h => by rcases hiy (ix + 2) h with h1 | h1 <;> revert h1 <;> fin_cases ix <;> decide)
        (no_chord ix)
  · -- ix - iy = 4, i.e., iy = ix + 1
    have h4 : iy = ix + 1 := by
      calc iy = ix - (ix - iy) := by abel
        _ = ix - 4 := by rw [hd]
        _ = ix + 1 := by fin_cases ix <;> decide
    exact solve_adj y x iy ix hxy.symm hy_out hx_out hiy hix h4

end Erdos813MoserSpindle

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1.H1 := by
  intro H hH4 hG3
  obtain ⟨L, hLodd, hLmin, p, hclose, hadj, hinj⟩ :=
    Erdos813MoserSpindle.exists_shortest_odd_cycle Hᶜ
      (Erdos813MoserSpindle.exists_odd_cycle_of_cliqueFree hH4)
  have hLle : L ≤ 7 := by
    have h := Fintype.card_le_of_injective _ hinj
    simpa using h
  have hLne1 : L ≠ 1 := by
    rintro rfl
    exact (hadj 0 (by decide)).ne hclose.symm
  have hLne3 : L ≠ 3 := by
    rintro rfl
    have h01 := hadj 0 (by decide)
    have h12 := hadj 1 (by decide)
    have h20 : Hᶜ.Adj (p 2) (p 0) := by
      have := hadj 2 (by decide)
      rwa [show 2 + 1 = 3 by decide, hclose] at this
    exact Erdos813MoserSpindle.no_triangle hG3 h01 h20.symm h12
  have hLcases : L = 5 ∨ L = 7 := by
    rw [Nat.odd_iff] at hLodd
    omega
  rcases hLcases with rfl | rfl
  · let c : Fin 5 → Fin 7 := fun i => p i.val
    have hc_edge : ∀ i : Fin 5, Hᶜ.Adj (c i) (c (i + 1)) := by
      intro i
      dsimp [c]
      fin_cases i
      · exact hadj 0 (by decide)
      · exact hadj 1 (by decide)
      · exact hadj 2 (by decide)
      · exact hadj 3 (by decide)
      · have := hadj 4 (by decide)
        simpa [hclose] using this
    exact Erdos813MoserSpindle.moser_of_c5 hH4 hG3 c hinj hc_edge
  · let c : Fin 7 ≃ Fin 7 :=
      Equiv.ofBijective (fun i : Fin 7 => p i.val) (Finite.injective_iff_bijective.mp hinj)
    have hstep : ∀ i : Fin 7, Hᶜ.Adj (c i) (c ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) := by
      intro i
      dsimp [c]
      fin_cases i
      · exact hadj 0 (by decide)
      · exact hadj 1 (by decide)
      · exact hadj 2 (by decide)
      · exact hadj 3 (by decide)
      · exact hadj 4 (by decide)
      · exact hadj 5 (by decide)
      · have := hadj 6 (by decide)
        simpa [hclose] using this
    have hno_chord : ∀ i j : Fin 7, Hᶜ.Adj (c i) (c j) →
        (i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val := by
      intro i j hij
      by_contra hbad
      push Not at hbad
      have hne : i ≠ j := fun h => hij.ne (congrArg c h)
      have build3 : ∀ a : Fin 7,
          Hᶜ.Adj (c a) (c ⟨(a.val + 2) % 7, Nat.mod_lt _ (by decide)⟩) → False := by
        intro a ha
        have h1 := hstep a
        have h2 := hstep ⟨(a.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
        have hmod : ((a.val + 1) % 7 + 1) % 7 = (a.val + 2) % 7 := by omega
        have h2' : Hᶜ.Adj (c ⟨(a.val + 1) % 7, Nat.mod_lt _ (by decide)⟩)
            (c ⟨(a.val + 2) % 7, Nat.mod_lt _ (by decide)⟩) := by
          convert h2 using 2
          exact Fin.ext hmod.symm
        exact Erdos813MoserSpindle.no_triangle hG3 h1 ha h2'
      have build5 : ∀ a : Fin 7,
          Hᶜ.Adj (c a) (c ⟨(a.val + 3) % 7, Nat.mod_lt _ (by decide)⟩) → False := by
        intro a ha
        apply hLmin 5 (by decide) (by decide)
        let q : ℕ → Fin 7 := fun t =>
          if t = 0 ∨ t = 5 then c a
          else if t = 1 then c ⟨(a.val + 3) % 7, Nat.mod_lt _ (by decide)⟩
          else if t = 2 then c ⟨(a.val + 4) % 7, Nat.mod_lt _ (by decide)⟩
          else if t = 3 then c ⟨(a.val + 5) % 7, Nat.mod_lt _ (by decide)⟩
          else c ⟨(a.val + 6) % 7, Nat.mod_lt _ (by decide)⟩
        refine ⟨q, by simp [q], ?_⟩
        intro t ht
        interval_cases t <;> dsimp [q]
        · exact ha
        · convert hstep ⟨(a.val + 3) % 7, Nat.mod_lt _ (by decide)⟩ using 2
          exact Fin.ext (by dsimp only; omega)
        · convert hstep ⟨(a.val + 4) % 7, Nat.mod_lt _ (by decide)⟩ using 2
          exact Fin.ext (by dsimp only; omega)
        · convert hstep ⟨(a.val + 5) % 7, Nat.mod_lt _ (by decide)⟩ using 2
          exact Fin.ext (by dsimp only; omega)
        · convert hstep ⟨(a.val + 6) % 7, Nat.mod_lt _ (by decide)⟩ using 2
          exact Fin.ext (by dsimp only; have := a.isLt; omega)
      have hdiff : (j.val + 7 - i.val) % 7 = 2 ∨ (j.val + 7 - i.val) % 7 = 3 ∨
          (j.val + 7 - i.val) % 7 = 4 ∨ (j.val + 7 - i.val) % 7 = 5 := by
        have hi := i.isLt
        have hj := j.isLt
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        omega
      rcases hdiff with h | h | h | h
      · exact build3 i (by convert hij using 2; exact Fin.ext (by dsimp only; have := i.isLt; have := j.isLt; omega))
      · exact build5 i (by convert hij using 2; exact Fin.ext (by dsimp only; have := i.isLt; have := j.isLt; omega))
      · exact build5 j (by convert hij.symm using 2; exact Fin.ext (by dsimp only; have := i.isLt; have := j.isLt; omega))
      · exact build3 j (by convert hij.symm using 2; exact Fin.ext (by dsimp only; have := i.isLt; have := j.isLt; omega))
    exact Erdos813MoserSpindle.moser_of_induced_c7 c hno_chord
