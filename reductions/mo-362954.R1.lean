import OMAStatements.S_mo_362954

/-!
Above girth twice the walk length, a nonbacktracking walk is the unique
shortest walk between its endpoints. Consequently, ordered endpoint
transitivity gives arc transitivity in that range. The length-eight
application uses the obstruction of R. Weiss, *The nonexistence of
8-transitive graphs*, Combinatorica 1 (1981), 309–311.
-/

namespace OMA.R_mo_362954_R1

open SimpleGraph OMA.S_mo_362954

private theorem short_paths_unique {V : Type} {G : SimpleGraph V} {a b : V}
    {p q : G.Walk a b} (hp : p.IsPath) (hq : q.IsPath)
    (noCycle : ∀ v (c : G.Walk v v), c.IsCycle → p.length + q.length < c.length) : p = q := by
  classical
  by_contra h
  obtain ⟨v, _, _, c, hc, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  exact (not_lt_of_ge hlen) (noCycle v c hc)

private theorem short_nonbacktracking_isPath {V : Type} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b)
    (nb : ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2))
    (noCycle : ∀ v (c : G.Walk v v), c.IsCycle → p.length < c.length) : p.IsPath := by
  classical
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons x y z h p ih =>
    have hp : p.IsPath := ih
      (fun i hi => by
        simpa only [Walk.getVert_cons_succ, Nat.add_assoc, Nat.add_comm 1] using
          nb (i + 1) (by simp only [Walk.length_cons]; omega))
      (fun v c hc => by
        have := noCycle v c hc
        simp only [Walk.length_cons] at this
        omega)
    refine (Walk.cons_isPath_iff h p).mpr ⟨hp, ?_⟩
    intro hx
    let q := p.takeUntil x hx
    have qlen : q.length ≤ p.length := p.length_takeUntil_le_length hx
    have neq : h.symm.toWalk ≠ q := by
      intro eq
      have one : q.length = 1 := by rw [← eq, Adj.length_toWalk]
      have step := nb 0 (by simp only [Walk.length_cons]; omega)
      have endq : q.getVert 1 = x := by simpa only [one] using q.getVert_length
      have endp : p.getVert 1 = x :=
        (Walk.getVert_takeUntil hx (show 1 ≤ q.length from one.ge)).symm.trans endq
      exact step (by simpa using endp.symm)
    have eq := short_paths_unique h.symm.isPath_toWalk (hp.takeUntil hx) (fun v c hc => by
      have := noCycle v c hc
      simp only [Walk.length_cons] at this
      change h.symm.toWalk.length + q.length < c.length
      rw [Adj.length_toWalk]
      omega)
    exact neq eq

/-- A short walk with no immediate reversal is the unique geodesic if there is
no cycle of length at most twice its length. -/
theorem short_arc_unique_geodesic {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b)
    (nb : ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2))
    (noCycle : ∀ v (c : G.Walk v v), c.IsCycle → 2 * p.length < c.length) :
    p.length = G.dist a b ∧ ∀ q : G.Walk a b, q.length ≤ p.length → q = p := by
  have hp := short_nonbacktracking_isPath p nb (fun v c hc => by
    have := noCycle v c hc
    omega)
  obtain ⟨r, hr⟩ := p.reachable.exists_walk_length_eq_dist
  have hrp : r = p := short_paths_unique (r.isPath_of_length_eq_dist hr) hp (fun v c hc => by
    have := noCycle v c hc
    have hd := G.dist_le p
    omega)
  have hdist : p.length = G.dist a b := hrp ▸ hr
  refine ⟨hdist, fun q qlen => ?_⟩
  have hq : q.length = G.dist a b := le_antisymm (qlen.trans_eq hdist) (G.dist_le q)
  exact short_paths_unique (q.isPath_of_length_eq_dist hq) hp (fun v c hc => by
    have := noCycle v c hc
    omega)

/-- If no cycle has length at most `2 * k`, automorphisms transitive on pairs
at all distances up to `k` are also transitive on `k`-arcs. -/
theorem arc_transitive_of_high_girth {n k : ℕ} {G : SimpleGraph (Fin n)}
    (distTrans : KDistTrans G k)
    (noCycle : ∀ v (c : G.Walk v v), c.IsCycle → 2 * k < c.length)
    {a b c d : Fin n} (p : G.Walk a b) (q : G.Walk c d)
    (hp : p.length = k) (hq : q.length = k)
    (pn : ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2))
    (qn : ∀ i, i + 2 ≤ q.length → q.getVert i ≠ q.getVert (i + 2)) :
    ∃ f : G ≃g G, p.support.map f = q.support := by
  have pg := short_arc_unique_geodesic p pn (by simpa only [hp] using noCycle)
  have qg := short_arc_unique_geodesic q qn (by simpa only [hq] using noCycle)
  obtain ⟨f, ha, hb⟩ := distTrans a b c d (by rw [← pg.1, hp])
    (by rw [← pg.1, ← qg.1, hp, hq])
  let r := (p.map f.toHom).copy ha hb
  have eq : r = q := qg.2 r (by simp [r, hp, hq])
  have hs := congrArg Walk.support eq
  exact ⟨f, by simpa [r, Walk.support_map] using hs⟩

/-- Classical eight-arc obstruction, in its consequence for graphs with
nontrivial diameter and transitive automorphism action on vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → KDistTrans G 0 → 8 < G.diam →
    (∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      p.length = 8 → q.length = 8 →
      (∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)) →
      (∀ i, i + 2 ≤ q.length → q.getVert i ≠ q.getVert (i + 2)) →
      ∃ f : G ≃g G, p.support.map f = q.support) → DistTrans G

/-- A uniform bound for graphs containing a cycle of length at most sixteen. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    (∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length ≤ 16) → KDistTrans G K → DistTrans G

theorem main : H1 → H2 → type_of% @OMA.S_mo_362954.main := by
  classical
  rintro weiss ⟨K, low⟩
  refine ⟨max 8 K, fun n G conn tr => ?_⟩
  have mono (k : ℕ) (h : k ≤ max 8 K) : KDistTrans G k :=
    fun a b c d hdist eq => tr a b c d (hdist.trans h) eq
  by_cases diam : G.diam ≤ 8
  · let _ : Nonempty (Fin n) := conn.nonempty
    exact fun a b c d eq => mono 8 (le_max_left _ _) a b c d
      ((G.dist_le_diam (G.connected_iff_ediam_ne_top.mp conn)).trans diam) eq
  by_cases small : ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length ≤ 16
  · exact low n G conn small (mono K (le_max_right _ _))
  have large v (c : G.Walk v v) (hc : c.IsCycle) : 2 * 8 < c.length :=
    lt_of_not_ge (fun h => small ⟨v, c, hc, h⟩)
  exact weiss n G conn (mono 0 (Nat.zero_le _)) (lt_of_not_ge diam)
    (fun _ _ _ _ => arc_transitive_of_high_girth (mono 8 (le_max_left _ _)) large)

end OMA.R_mo_362954_R1
