import OMAStatements.S_arxiv_2303_05723
import Mathlib

-- Problem arxiv-2303.05723: every connected split graph is 3-admissible.
-- Credit: @JeremyDevs
--
-- Proof. Let K be the clique and pick a center c in K (any vertex if K is empty, in which case
-- the graph has one vertex). Every other vertex v gets a parent: c if v is in K, otherwise a
-- neighbour of v, which lies in K because the complement of K is independent. The parent edges
-- form a connected graph with one edge per non-center vertex, hence a tree. Every vertex of K is
-- at tree distance at most 1 from c, and every vertex at distance at most 1 from its parent, so
-- an edge of G (which always has an end in K) has ends at tree distance at most 3.

namespace OMA.P2303_05723

lemma dist_le_one {V : Type} (T : SimpleGraph V) (a b : V) (h : a = b ∨ T.Adj a b) :
    T.dist a b ≤ 1 := by
  rcases h with rfl | h
  · simp
  · have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
    simpa using this

end OMA.P2303_05723

open OMA.S_arxiv_2303_05723 OMA.P2303_05723 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  intro V _ G hconn hsplit
  classical
  obtain ⟨K, hK, hI⟩ := hsplit
  have hc : ∃ c : V, K.Nonempty → c ∈ K := by
    by_cases h : K.Nonempty
    · exact ⟨h.some, fun _ => h.some_mem⟩
    · exact ⟨hconn.nonempty.some, fun h' => absurd h' h⟩
  obtain ⟨c, hcK⟩ := hc
  have hnb : ∀ v, v ≠ c → ∃ w, G.Adj v w := by
    intro v hv
    obtain ⟨q⟩ := hconn.preconnected v c
    cases q with
    | nil => exact absurd rfl hv
    | cons h _ => exact ⟨_, h⟩
  let par : V → V := fun v =>
    if v ∈ K then c else (if h : ∃ w, G.Adj v w then h.choose else v)
  have hpar_adj : ∀ v, v ≠ c → G.Adj v (par v) := by
    intro v hv
    by_cases hvK : v ∈ K
    · have hcK' : c ∈ K := hcK ⟨v, hvK⟩
      simp only [par, if_pos hvK]
      exact hK hvK hcK' hv
    · have h := hnb v hv
      simp only [par, if_neg hvK, dif_pos h]
      exact h.choose_spec
  have hpar_K : ∀ v, v ≠ c → par v ∈ K := by
    intro v hv
    by_cases hvK : v ∈ K
    · simp only [par, if_pos hvK]
      exact hcK ⟨v, hvK⟩
    · by_contra hn
      exact hI v hvK (par v) hn (hpar_adj v hv)
  have hpar_c : ∀ v, v ∈ K → par v = c := by
    intro v hv
    simp only [par, if_pos hv]
  let T : SimpleGraph V := SimpleGraph.fromRel (fun x y => x ≠ c ∧ par x = y)
  have hTadj : ∀ v, v ≠ c → T.Adj v (par v) := by
    intro v hv
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨(hpar_adj v hv).ne, Or.inl ⟨hv, rfl⟩⟩
  have hTle : T ≤ G := by
    intro x y hxy
    simp only [T, SimpleGraph.fromRel_adj] at hxy
    rcases hxy with ⟨_, ⟨hx, rfl⟩ | ⟨hy, rfl⟩⟩
    · exact hpar_adj x hx
    · exact (hpar_adj y hy).symm
  -- every vertex of K is within distance one of c
  have hKc : ∀ v, v ∈ K → v = c ∨ T.Adj v c := by
    intro v hv
    by_cases h : v = c
    · exact Or.inl h
    · right
      have := hTadj v h
      rwa [hpar_c v hv] at this
  have hreach : ∀ v, T.Reachable v c := by
    intro v
    by_cases hv : v = c
    · rw [hv]
    · have h1 := hTadj v hv
      rcases hKc (par v) (hpar_K v hv) with h2 | h2
      · rw [← h2]; exact h1.reachable
      · exact h1.reachable.trans h2.reachable
  have hTconn : T.Connected := by
    have : Nonempty V := hconn.nonempty
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  -- edge count
  have hedge : T.edgeFinset = (Finset.univ.erase c).image (fun v => s(v, par v)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, T,
        SimpleGraph.fromRel_adj, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨_, ⟨hx, rfl⟩ | ⟨hy, rfl⟩⟩
        · exact ⟨x, hx, rfl⟩
        · exact ⟨y, hy, Sym2.eq_swap⟩
      · rintro ⟨v, hv, he⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(hpar_adj v hv).ne, Or.inl ⟨hv, rfl⟩⟩
        · exact ⟨(hpar_adj v hv).ne.symm, Or.inr ⟨hv, rfl⟩⟩
  have hinj : Set.InjOn (fun v => s(v, par v)) ((Finset.univ.erase c : Finset V) : Set V) := by
    intro v hv w hw he
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and] at hv hw
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · exfalso
      have : par v = c := hpar_c v (h1 ▸ hpar_K w hw)
      exact hw (h2 ▸ this)
  have hcard : Nat.card T.edgeSet + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge,
      Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, Nat.card_eq_fintype_card]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
    omega
  have hTree : T.IsTree := (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hTconn, hcard⟩
  refine ⟨T, hTle, hTree, ?_⟩
  -- distance bounds
  have hdKc : ∀ v, v ∈ K → T.dist v c ≤ 1 := fun v hv => dist_le_one T v c (hKc v hv)
  have hdKK : ∀ x y, x ∈ K → y ∈ K → T.dist x y ≤ 2 := by
    intro x y hx hy
    have h1 := hdKc x hx
    have h2 := hdKc y hy
    rw [SimpleGraph.dist_comm] at h2
    have := hTconn.dist_triangle (u := x) (v := c) (w := y)
    omega
  have hmix : ∀ x y, x ∉ K → y ∈ K → T.dist x y ≤ 3 := by
    intro x y hx hy
    have hxc : x ≠ c := fun h => hx (h ▸ hcK ⟨y, hy⟩)
    have h1 : T.dist x (par x) ≤ 1 := dist_le_one T x (par x) (Or.inr (hTadj x hxc))
    have h2 := hdKK (par x) y (hpar_K x hxc) hy
    have := hTconn.dist_triangle (u := x) (v := par x) (w := y)
    omega
  intro x y hxy
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
  · have := hdKK x y hx hy
    omega
  · rw [SimpleGraph.dist_comm]
    exact hmix y x hy hx
  · exact hmix x y hx hy
  · exact absurd hxy (hI x hx y hy)
