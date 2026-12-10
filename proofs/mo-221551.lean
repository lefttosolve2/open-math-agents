import OMAStatements.S_mo_221551
import Mathlib

/-!
The triangle graph: all distances are at most 1, which gives hyperbolicity and acylindricity
(no geodesic of length 2). Walks of a given length in a finite graph form a finite set, the
triangle has 3 edges so it is not a tree, the factor Multiplicative ℤ fixes every vertex, and
Perm (Fin 3) acts doubly transitively, which forces an invariant connected subgraph to be ⊤.
-/

theorem OMA.solution : type_of% @OMA.S_mo_221551.main := by
  have hd : ∀ x y : OMA.S_mo_221551.V, OMA.S_mo_221551.Γ.dist x y ≤ 1 := by
    intro x y
    by_cases h : x = y
    · rw [h, SimpleGraph.dist_self]
      exact Nat.zero_le _
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h).le
  have h3 : ∀ (g : OMA.S_mo_221551.G) (u v : OMA.S_mo_221551.V),
      OMA.S_mo_221551.Γ.Adj (OMA.S_mo_221551.act g u) (OMA.S_mo_221551.act g v) ↔
        OMA.S_mo_221551.Γ.Adj u v := by
    intro g u v
    exact g.2.injective.ne_iff
  have hfine : OMA.S_mo_221551.Fine := by
    intro a b u n _
    exact Set.Finite.subset (Set.toFinite {p : OMA.S_mo_221551.Γ.Walk u u | p.length = n})
      (fun p hp => hp.2.1)
  have hhyp : OMA.S_mo_221551.Hyperbolic := by
    refine ⟨1, fun a b c d => ?_⟩
    have h1 := hd a c
    have h2 := hd b d
    calc _ ≤ 2 := by omega
      _ ≤ _ := Nat.le_add_left _ _
  have hcoc : OMA.S_mo_221551.Cocompact := by
    refine ⟨⟨Finset.univ, fun v => ⟨v, Finset.mem_univ v, 1, rfl⟩⟩,
      ⟨Finset.univ.filter (fun e : OMA.S_mo_221551.V × OMA.S_mo_221551.V =>
        OMA.S_mo_221551.Γ.Adj e.1 e.2), fun e he => (Finset.mem_filter.mp he).2,
        fun u v huv => ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, 1, rfl, rfl⟩⟩⟩
  have hnt : ¬ OMA.S_mo_221551.Γ.IsTree := by
    intro ht
    have h := ht.card_edgeFinset
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h
    exact absurd h (by decide)
  have h9 : ∃ u v, OMA.S_mo_221551.Γ.Adj u v ∧
      Set.Infinite {g : OMA.S_mo_221551.G |
        OMA.S_mo_221551.act g u = u ∧ OMA.S_mo_221551.act g v = v} :=
    ⟨0, 1, by decide, Set.infinite_of_injective_forall_mem
      (f := fun n : ℤ => ((Multiplicative.ofAdd n, 1) : OMA.S_mo_221551.G))
      (fun m n h => Multiplicative.ofAdd.injective (congrArg Prod.fst h))
      (fun _ => ⟨rfl, rfl⟩)⟩
  have hmin : OMA.S_mo_221551.Minimal := by
    intro H hconn hv hadj
    obtain ⟨v₀, hv₀⟩ := hconn.nonempty
    have hall : ∀ w, w ∈ H.verts := by
      intro w
      have hw := hv ((1 : Multiplicative ℤ), Equiv.swap v₀ w) v₀ hv₀
      have e : OMA.S_mo_221551.act ((1 : Multiplicative ℤ), Equiv.swap v₀ w) v₀ = w :=
        Equiv.swap_apply_left v₀ w
      exact e ▸ hw
    have key : ∀ (a b : H.verts), a ≠ b → H.coe.Walk a b → ∃ x y, H.Adj x y := by
      intro a b hab p
      cases p with
      | nil => exact absurd rfl hab
      | cons h _ => exact ⟨_, _, h⟩
    obtain ⟨p⟩ := hconn.coe.preconnected ⟨0, hall 0⟩ ⟨1, hall 1⟩
    obtain ⟨x, y, hxy⟩ := key _ _ (fun h => absurd (congrArg Subtype.val h : (0 : Fin 3) = 1) (by decide)) p
    have hne : x ≠ y := (H.adj_sub hxy).ne
    have htt : ∀ a b : OMA.S_mo_221551.V, a ≠ b →
        ∃ σ : Equiv.Perm OMA.S_mo_221551.V, σ x = a ∧ σ y = b := by
      intro a b hab
      have hne1 : a ≠ Equiv.swap x a y := fun h =>
        hne ((Equiv.swap x a).injective ((Equiv.swap_apply_left x a).trans h))
      refine ⟨Equiv.swap (Equiv.swap x a y) b * Equiv.swap x a, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hne1 hab
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    apply SimpleGraph.Subgraph.ext
    · exact Set.eq_univ_of_forall hall
    · funext a b
      apply propext
      constructor
      · intro h
        exact H.adj_sub h
      · intro h
        have h' : a ≠ b := h
        obtain ⟨σ, hσ1, hσ2⟩ := htt a b h'
        have hh := hadj ((1 : Multiplicative ℤ), σ) x y hxy
        change H.Adj (σ x) (σ y) at hh
        rw [hσ1, hσ2] at hh
        exact hh
  have hacyl : OMA.S_mo_221551.Acylindrical := by
    refine ⟨2, fun u v p h2 hdist => ?_⟩
    have := hd u v
    exfalso
    omega
  exact ⟨fun _ => rfl, fun _ _ _ => rfl, h3, SimpleGraph.connected_top, hfine, hhyp, hcoc, hnt,
    h9, hmin, hacyl⟩
