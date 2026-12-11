import OMAStatements.S_opg_unions_of_triangle_free_graphs

/-!
# Saturated witnesses above the continuum

Every graph with at most continuum many vertices is a countable union of
triangle-free graphs. Inject the vertices into Boolean sequences and take
the edges crossing each coordinate cut. Any counterexample also extends to
a maximal K₄-free graph on the same vertices, since a finite clique in a
chain union already occurs in one member of the chain. A triangle-free
cover of the extension would restrict to a cover of the original graph.

Thus in each of the two continuum-hypothesis cases it suffices to construct
a K₄-saturated graph above the continuum in which every countable edge
coloring has a monochromatic triangle.
-/

-- Credit: @para1lel

namespace OMA.R_opg_unions_of_triangle_free_graphs_R2

open SimpleGraph
open scoped Cardinal Sym2

/-- The fact that every graph on at most continuum many vertices has a
countable triangle-free cover does not require a clique bound. -/
theorem cover_of_card_le_continuum {V : Type} (G : SimpleGraph V)
    (hV : Cardinal.mk V ≤ Cardinal.continuum) :
    ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n := by
  classical
  have hcard : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.two_power_aleph0]
  obtain ⟨code⟩ := (Cardinal.le_def V (ℕ → Bool)).mp (by rwa [hcard])
  let H (n : ℕ) : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ code u n ≠ code v n
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro n s hs
    obtain ⟨u, v, w, huv, huw, hvw, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    have noTriangle : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False := by decide
    exact noTriangle _ _ _ huv.2 huw.2 hvw.2
  · ext u v
    rw [SimpleGraph.iSup_adj]
    refine ⟨fun huv => ?_, fun ⟨_, h⟩ => h.1⟩
    have hne : code u ≠ code v := fun h => huv.ne (code.injective h)
    obtain ⟨n, hn⟩ := not_forall.mp (fun hall => hne (funext hall))
    exact ⟨n, huv, hn⟩

private theorem maximal_extension {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 4) :
    ∃ M, G ≤ M ∧ Maximal (fun M : SimpleGraph V => M.CliqueFree 4) M := by
  classical
  apply zorn_le_nonempty₀ {M : SimpleGraph V | M.CliqueFree 4} _ G hG
  intro chain hchain hc start hstart
  refine ⟨sSup chain, ?_, fun _ => le_sSup⟩
  intro s hs
  let P := (s ×ˢ s).filter fun p => p.1 ≠ p.2
  have hw (p : P) : ∃ M ∈ chain, M.Adj p.val.1 p.val.2 := by
    have hp := Finset.mem_filter.mp p.property
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp.1
    exact SimpleGraph.sSup_adj.mp (hs.isClique h1 h2 hp.2)
  choose witness hwMem hwAdj using hw
  let W := Finset.univ.image witness
  obtain ⟨M, hM, hWM⟩ := Finset.sup_le_of_le_directed chain ⟨start, hstart⟩
    hc.directedOn W (by
      intro N hN
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hN
      exact ⟨witness p, hwMem p, le_rfl⟩)
  apply hchain hM s
  refine ⟨?_, hs.card_eq⟩
  intro x hx y hy hxy
  let p : P := ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩
  have hpW : witness p ∈ W := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  exact (Finset.le_sup (f := id) hpW |>.trans hWM) (hwAdj p)

private theorem cover_of_supergraph {V : Type} {G M : SimpleGraph V} (hGM : G ≤ M)
    (H : ℕ → SimpleGraph V) (hH : ∀ n, (H n).CliqueFree 3) (hM : M = ⨆ n, H n) :
    ∃ J : ℕ → SimpleGraph V, (∀ n, (J n).CliqueFree 3) ∧ G = ⨆ n, J n := by
  refine ⟨fun n => G ⊓ H n, fun n => (hH n).anti inf_le_right, ?_⟩
  ext x y
  rw [SimpleGraph.iSup_adj]
  refine ⟨fun hxy => ?_, fun ⟨_, h⟩ => h.1⟩
  have hxyM := hGM hxy
  rw [hM, SimpleGraph.iSup_adj] at hxyM
  obtain ⟨n, hn⟩ := hxyM
  exact ⟨n, hxy, hn⟩

/-- Countable triangle-free covers correspond to edge colorings with no monochromatic triangle. -/
theorem forcesTriangle_iff {V : Type} (G : SimpleGraph V) :
    (∀ c : Sym2 V → ℕ, ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      c s(x, y) = c s(x, z) ∧ c s(x, y) = c s(y, z)) ↔
    ¬ ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n := by
  classical
  constructor
  · rintro h ⟨H, hH, rfl⟩
    let color (e : Sym2 V) := if he : ∃ n, e ∈ (H n).edgeSet then Nat.find he else 0
    have hcolor {a b : V} (hab : (⨆ n, H n).Adj a b) : (H (color s(a, b))).Adj a b := by
      obtain ⟨n, hn⟩ := SimpleGraph.iSup_adj.mp hab
      have he : ∃ n, s(a, b) ∈ (H n).edgeSet := ⟨n, by simpa using hn⟩
      simpa [color, dif_pos he] using Nat.find_spec he
    obtain ⟨x, y, z, hxy, hxz, hyz, h₁, h₂⟩ := h color
    exact hH (color s(x, y)) {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨hcolor hxy, h₁.symm ▸ hcolor hxz, h₂.symm ▸ hcolor hyz⟩)
  · intro h c
    by_contra hmono
    let H (n : ℕ) : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ c s(u, v) = n
        symm := ⟨fun u v h => ⟨h.1.symm, calc
          c s(v, u) = c s(u, v) := congrArg c Sym2.eq_swap
          _ = n := h.2⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    apply h
    refine ⟨H, ?_, ?_⟩
    · intro n s hs
      obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact hmono ⟨x, y, z, hxy.1, hxz.1, hyz.1, hxy.2.trans hxz.2.symm, hxy.2.trans hyz.2.symm⟩
    · ext x y
      rw [SimpleGraph.iSup_adj]
      exact ⟨fun hxy => ⟨c s(x, y), hxy, rfl⟩, fun ⟨_, hxy⟩ => hxy.1⟩

/-- A counterexample can be chosen saturated and must lie above the continuum. -/
theorem saturated_iff : (type_of% @OMA.S_opg_unions_of_triangle_free_graphs.main) ↔
    ∃ (V : Type) (G : SimpleGraph V), Cardinal.continuum < Cardinal.mk V ∧
      Maximal (fun M : SimpleGraph V => M.CliqueFree 4) G ∧
      ∀ c : Sym2 V → ℕ, ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
        c s(x, y) = c s(x, z) ∧ c s(x, y) = c s(y, z) := by
  constructor
  · rintro ⟨V, G, hG, hno⟩
    have hV : Cardinal.continuum < Cardinal.mk V :=
      lt_of_not_ge (fun h => hno (cover_of_card_le_continuum G h))
    obtain ⟨M, hGM, hM⟩ := maximal_extension G hG
    refine ⟨V, M, hV, hM, (forcesTriangle_iff M).mpr ?_⟩
    rintro ⟨H, hH, hcover⟩
    exact hno (cover_of_supergraph hGM H hH hcover)
  · rintro ⟨V, G, _, hG, hcolor⟩
    exact ⟨V, G, hG.1, (forcesTriangle_iff G).mp hcolor⟩

def H1 : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph.{0} 1 →
  ∃ (V : Type) (G : SimpleGraph V), Cardinal.aleph 1 < Cardinal.mk V ∧
    Maximal (fun M : SimpleGraph V => M.CliqueFree 4) G ∧
    ∀ c : Sym2 V → ℕ, ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      c s(x, y) = c s(x, z) ∧ c s(x, y) = c s(y, z)

def H2 : Prop :=
  Cardinal.continuum.{0} ≠ Cardinal.aleph.{0} 1 →
  ∃ (V : Type) (G : SimpleGraph V), Cardinal.continuum < Cardinal.mk V ∧
    Maximal (fun M : SimpleGraph V => M.CliqueFree 4) G ∧
    ∀ c : Sym2 V → ℕ, ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      c s(x, y) = c s(x, z) ∧ c s(x, y) = c s(y, z)

theorem main : H1 → H2 → type_of% @OMA.S_opg_unions_of_triangle_free_graphs.main := by
  intro h1 h2
  apply saturated_iff.mpr
  by_cases hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1
  · simpa only [hCH] using h1 hCH
  · exact h2 hCH

end OMA.R_opg_unions_of_triangle_free_graphs_R2
