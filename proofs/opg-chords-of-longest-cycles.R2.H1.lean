import OMAReductions.R_opg_chords_of_longest_cycles_R2

-- Credit: @Oceanswave

/-!
# Chords of longest cycles in 3-connected Hamiltonian graphs

Every longest cycle `c` has length `|V|` (so visits every vertex) and every vertex has degree
at least `3` by 3-connectivity, giving `2 * |E(G)| ≥ 3 * |V| > 2 * |c.edges|` and a chord of `c`.
-/

open scoped Classical

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R2.H1 := by
  intro V _ _ G hconn hHam u c hlong
  obtain ⟨v₀, h, hh⟩ := hHam (by have := hconn.1; omega)
  have hclen : c.length = Fintype.card V := by
    have := hlong.2 v₀ h hh.isCycle; have := hh.length_eq
    have := hlong.1.isPath_tail.length_lt; have := c.length_tail_add_one hlong.1.not_nil; omega
  have hcH : c.IsHamiltonianCycle :=
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr ⟨hlong.1, hclen⟩
  have hdeg : ∀ v : V, 3 ≤ G.degree v := fun v => by
    by_contra hlt3
    let S : Finset V := G.neighborFinset v
    have hScard : S.card < 3 := Nat.lt_of_not_ge hlt3
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := insert v S) (t := Finset.univ)
      (by rw [Finset.card_univ]; have := Finset.card_insert_le v S; have := hconn.1; omega)
    have hv' : v ∈ (↑S : Set V)ᶜ := fun hm => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp ((Finset.mem_coe).mp hm))
    have hw' : w ∈ (↑S : Set V)ᶜ := fun hm => hw (Finset.mem_insert_of_mem ((Finset.mem_coe).mp hm))
    obtain ⟨p⟩ := hconn.2 S hScard ⟨v, hv'⟩ ⟨w, hw'⟩
    have hstep : ∀ {a b : ↥((↑S : Set V)ᶜ)}, (G.induce (↑S : Set V)ᶜ).Walk a b → a ≠ b →
        ∃ y : ↥((↑S : Set V)ᶜ), G.Adj a.1 y.1 := fun q hne => by
      cases q with | nil => exact absurd rfl hne | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨y, hy⟩ := hstep p fun heq => hw (by
      have hvw : v = w := congrArg Subtype.val heq
      rw [← hvw]
      exact Finset.mem_insert_self v S)
    exact y.2 ((Finset.mem_coe).mpr ((G.mem_neighborFinset v y.1).mpr hy))
  have hcard : c.edges.toFinset.card < G.edgeFinset.card := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ => hdeg v
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have := G.sum_degrees_eq_twice_card_edges; have := List.toFinset_card_le c.edges
    have := c.length_edges; have := hconn.1; omega
  obtain ⟨e, heG, hec⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  induction e using Sym2.ind with | _ x y =>
  exact ⟨x, y, G.mem_edgeSet.mp (G.mem_edgeFinset.mp heG), hcH.mem_support x, hcH.mem_support y,
    fun hmem => hec ((List.mem_toFinset).mpr hmem)⟩
