import OMAStatements.S_mo_301400
import Mathlib

/-!
Proof for mo-301400.
C_5: each edge i ~ i+1 is oriented one way; among the five cyclic edges two consecutive ones point
the same way (5 is odd), giving a directed path i -> i+1 -> i+2 (or back), and i, i+2 are at distance 2.
k < 5 vertices: orient G acyclically along a ranking r (u -> v iff u ~ v and r u < r v). If a -> b -> c
forced a ~ c whenever r a < r b < r c, no endpoints are at distance 2. For k <= 2 the ranking by index
works vacuously; for k = 3, 4 a ranking from a short list works for every graph, checked by `decide`
over the edge bits.
-/

open OMA.S_mo_301400 SimpleGraph

namespace OMA.P301400

/-- The acyclic orientation along `r` refutes `ArrowsI3`. -/
theorem notArrows {k : ℕ} (G : SimpleGraph (Fin k)) (r : Fin k → ℕ)
    (hinj : ∀ u v, G.Adj u v → r u ≠ r v)
    (hgood : ∀ a b c, G.Adj a b → r a < r b → G.Adj b c → r b < r c → G.Adj a c) :
    ¬ ArrowsI3 G := by
  intro h
  obtain ⟨a, b, c, hab, hbc, hd⟩ := h (fun u v => G.Adj u v ∧ r u < r v)
    ⟨fun u v h => h.1, fun u v huv => ⟨fun h1 h2 => absurd (h1.2.trans h2.2) (lt_irrefl _),
      fun h1 => ⟨huv, by
        rcases lt_or_gt_of_ne (hinj u v huv) with h | h
        · exact h
        · exact absurd ⟨huv.symm, h⟩ h1⟩⟩⟩
  have := hgood a b c hab.1 hab.2 hbc.1 hbc.2
  rw [← SimpleGraph.dist_eq_one_iff_adj] at this
  omega

/-- The ranking condition on a Boolean adjacency matrix. -/
def Cond {k : ℕ} (M : Fin k → Fin k → Bool) (r : Fin k → ℕ) : Prop :=
  (∀ u v, M u v = true → r u ≠ r v) ∧
    ∀ a b c, M a b = true → r a < r b → M b c = true → r b < r c → M a c = true

instance {k : ℕ} (M : Fin k → Fin k → Bool) (r : Fin k → ℕ) : Decidable (Cond M r) := by
  unfold Cond; infer_instance

theorem transfer {k : ℕ} (G : SimpleGraph (Fin k)) (M : Fin k → Fin k → Bool)
    (hM : ∀ u v, G.Adj u v ↔ M u v = true) (r : Fin k → ℕ) (h : Cond M r) : ¬ ArrowsI3 G :=
  notArrows G r (fun u v huv => h.1 u v ((hM u v).1 huv))
    (fun a b c h1 h2 h3 h4 => (hM a c).2 (h.2 a b c ((hM a b).1 h1) h2 ((hM b c).1 h3) h4))

/-- The adjacency matrix of a graph on three vertices from its edge bits. -/
def M3 (b01 b02 b12 : Bool) : Fin 3 → Fin 3 → Bool :=
  ![![false, b01, b02], ![b01, false, b12], ![b02, b12, false]]

/-- The adjacency matrix of a graph on four vertices from its edge bits. -/
def M4 (b01 b02 b03 b12 b13 b23 : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false, b01, b02, b03], ![b01, false, b12, b13], ![b02, b12, false, b23],
    ![b03, b13, b23, false]]

theorem key3 : ∀ b01 b02 b12 : Bool,
    ∃ r ∈ [![0, 1, 2], ![0, 2, 1]], Cond (M3 b01 b02 b12) r := by
  decide

theorem key4 : ∀ b01 b02 b03 b12 b13 b23 : Bool,
    ∃ r ∈ [![0, 1, 2, 3], ![1, 3, 0, 2], ![0, 2, 3, 1]], Cond (M4 b01 b02 b03 b12 b13 b23) r := by
  decide

theorem small (k : ℕ) (hk : k ≤ 2) (G : SimpleGraph (Fin k)) : ¬ ArrowsI3 G := by
  refine notArrows G (fun i => i.val) (fun u v h e => G.ne_of_adj h (Fin.ext e)) ?_
  intro a b c _ h1 _ h2
  have := c.isLt
  omega

theorem dist2 (a b c : Fin 5) (hab : (cycleGraph 5).Adj a b) (hbc : (cycleGraph 5).Adj b c)
    (hne : a ≠ c) (hn : ¬ (cycleGraph 5).Adj a c) : (cycleGraph 5).dist a c = 2 := by
  let w : (cycleGraph 5).Walk a c := Walk.cons hab (Walk.cons hbc Walk.nil)
  have h1 : (cycleGraph 5).dist a c ≤ 2 := by
    have := SimpleGraph.dist_le w
    simpa [w] using this
  have h2 := w.reachable.pos_dist_of_ne hne
  have h3 : (cycleGraph 5).dist a c ≠ 1 := fun h => hn (SimpleGraph.dist_eq_one_iff_adj.1 h)
  omega

end OMA.P301400

open OMA.P301400 in
theorem OMA.solution : type_of% @OMA.S_mo_301400.main := by
  refine ⟨?_, ?_⟩
  · intro O hO
    have e : ∀ u v, (cycleGraph 5).Adj u v → O u v ∨ O v u := by
      intro u v huv
      by_cases h : O u v
      · exact Or.inl h
      · exact Or.inr (by
          by_contra h'
          exact h ((hO.2 u v huv).2 h'))
    have P : ∀ a b c, O a b → O b c → a ≠ c → ¬ (cycleGraph 5).Adj a c →
        ∃ a b c, O a b ∧ O b c ∧ (cycleGraph 5).dist a c = 2 :=
      fun a b c h1 h2 hne hn => ⟨a, b, c, h1, h2, dist2 a b c (hO.1 _ _ h1) (hO.1 _ _ h2) hne hn⟩
    rcases e 0 1 (by decide) with h0 | h0 <;> rcases e 1 2 (by decide) with h1 | h1 <;>
      rcases e 2 3 (by decide) with h2 | h2 <;> rcases e 3 4 (by decide) with h3 | h3 <;>
      rcases e 4 0 (by decide) with h4 | h4 <;>
      first
      | exact P 0 1 2 h0 h1 (by decide) (by decide)
      | exact P 1 2 3 h1 h2 (by decide) (by decide)
      | exact P 2 3 4 h2 h3 (by decide) (by decide)
      | exact P 3 4 0 h3 h4 (by decide) (by decide)
      | exact P 4 0 1 h4 h0 (by decide) (by decide)
      | exact P 2 1 0 h1 h0 (by decide) (by decide)
      | exact P 3 2 1 h2 h1 (by decide) (by decide)
      | exact P 4 3 2 h3 h2 (by decide) (by decide)
      | exact P 0 4 3 h4 h3 (by decide) (by decide)
      | exact P 1 0 4 h0 h4 (by decide) (by decide)
  · intro k hk G
    classical
    interval_cases k
    · exact small 0 (by norm_num) G
    · exact small 1 (by norm_num) G
    · exact small 2 (by norm_num) G
    · have hM : ∀ u v, G.Adj u v ↔
          M3 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 1 2)) u v = true := by
        intro u v
        fin_cases u <;> fin_cases v <;> simp [M3, G.adj_comm] <;> exact G.adj_comm _ _
      obtain ⟨r, -, hr⟩ := key3 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 1 2))
      exact transfer G _ hM r hr
    · have hM : ∀ u v, G.Adj u v ↔
          M4 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 1 2))
            (decide (G.Adj 1 3)) (decide (G.Adj 2 3)) u v = true := by
        intro u v
        fin_cases u <;> fin_cases v <;> simp [M4, G.adj_comm] <;> exact G.adj_comm _ _
      obtain ⟨r, -, hr⟩ := key4 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
        (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
      exact transfer G _ hM r hr
