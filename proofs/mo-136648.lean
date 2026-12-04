import OMAStatements.S_mo_136648
import Mathlib

-- Problem: Counting the number of rooted trees given the distance distribution at each level
-- Upstream: formal-conjectures statements/mo-136648.lean:0 (declaration OMA.S_mo_136648.main)
-- Credit: @Value-DD (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_136648



instance permGraphAction {V : Type*} : MulAction (Equiv.Perm V) (SimpleGraph V) where
  smul p G := G.comap (⇑(p⁻¹))
  one_smul G := by ext u v; rfl
  mul_smul p q G := by ext u v; rfl

lemma smul_adj {V : Type*} (p : Equiv.Perm V) (G : SimpleGraph V) (u v : V) :
    (p • G).Adj u v ↔ G.Adj (p⁻¹ u) (p⁻¹ v) := SimpleGraph.comap_adj

/-- the permutation as a graph isomorphism -/
def permIso {V : Type*} (p : Equiv.Perm V) (G : SimpleGraph V) : G ≃g (p • G) where
  toEquiv := p
  map_rel_iff' := by
    intro a b
    show (p • G).Adj (p a) (p b) ↔ G.Adj a b
    rw [smul_adj]
    simp

lemma eq_smul_of_iso {V : Type*} {G J : SimpleGraph V} (e : G ≃g J) :
    J = (e.toEquiv : Equiv.Perm V) • G := by
  ext u v
  rw [smul_adj]
  rw [← e.map_adj_iff]
  have hu : ∀ w : V, e ((e.toEquiv : Equiv.Perm V)⁻¹ w) = w := fun w => e.toEquiv.apply_symm_apply w
  rw [hu, hu]

open Finset in
lemma card_fiber_eq_stab {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω] [DecidableEq Ω]
    (x : Ω) (h : G) :
    (univ.filter fun g : G => g • x = h • x).card = (univ.filter fun g : G => g • (h • x) = h • x).card := by
  refine Finset.card_bij (fun g _ => g * h⁻¹) ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    rw [smul_smul, mul_assoc, inv_mul_cancel, mul_one, hg]
  · intro a _ b _ hab
    simpa using hab
  · intro g hg
    refine ⟨g * h, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    rw [← smul_smul, hg]

open Finset in
theorem orbit_count {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω] [DecidableEq Ω]
    (S T : Finset Ω) (hT : T ⊆ S) (c : Ω → ℚ)
    (hc : ∀ (g : G) x, c (g • x) = c x)
    (hcount : ∀ x ∈ S, ((univ.filter fun g : G => g • x ∈ T).card : ℚ) = c x)
    (hc0 : ∀ x ∈ S, c x ≠ 0) :
    (((S : Set Ω).image (fun x => MulAction.orbit G x)).ncard : ℚ) =
      ∑ y ∈ T, ((univ.filter fun g : G => g • y = y).card : ℚ) / c y := by
  classical
  have himg : ((S : Set Ω).image (fun x => MulAction.orbit G x)) =
      ((S.image (fun x => MulAction.orbit G x) : Finset (Set Ω)) : Set (Set Ω)) := by
    simp
  rw [himg, Set.ncard_coe_finset]
  have hmaps : ∀ y ∈ T, MulAction.orbit G y ∈ S.image (fun x => MulAction.orbit G x) := by
    intro y hy
    exact mem_image.mpr ⟨y, hT hy, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro O hO
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hO
  have hcx := hc0 x hx
  have key : ∀ y ∈ T.filter (fun y => MulAction.orbit G y = MulAction.orbit G x),
      ((univ.filter fun g : G => g • y = y).card : ℚ) / c y =
        ((univ.filter fun g : G => g • x = y).card : ℚ) / c x := by
    intro y hy
    simp only [mem_filter] at hy
    have : y ∈ MulAction.orbit G x := by
      rw [← hy.2]; exact MulAction.mem_orbit_self y
    obtain ⟨h, rfl⟩ := this
    rw [hc, card_fiber_eq_stab x h]
  rw [Finset.sum_congr rfl key, ← Finset.sum_div, ← Nat.cast_sum]
  have hsum : ∑ y ∈ T.filter (fun y => MulAction.orbit G y = MulAction.orbit G x),
      (univ.filter fun g : G => g • x = y).card = (univ.filter fun g : G => g • x ∈ T).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun g : G => g • x)
      (t := T.filter (fun y => MulAction.orbit G y = MulAction.orbit G x))]
    · refine Finset.sum_congr rfl ?_
      intro y hy
      congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨(mem_filter.mp hy).1, rfl⟩
      · exact fun h => h.2
    · intro g hg
      simp only [mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hg ⊢
      exact ⟨hg, MulAction.orbit_smul g x⟩
  rw [hsum, hcount x hx, div_self hcx, Nat.cast_one]

/-- rooted relabelings: permutations fixing the root -/
abbrev RootFix {k : ℕ} (d : Fin k → ℕ) := MulAction.stabilizer (Equiv.Perm (Vertex d)) (root d)

lemma isoClass_true_eq {k : ℕ} (d : Fin k → ℕ) (G : Graph d) :
    isoClass d true G = MulAction.orbit (RootFix d) G := by
  ext J
  simp only [isoClass, Set.mem_setOf_eq, forall_const]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨⟨(e.toEquiv : Equiv.Perm (Vertex d)), ?_⟩, ?_⟩
    · show (e.toEquiv : Equiv.Perm (Vertex d)) (root d) = root d
      exact he
    · exact (eq_smul_of_iso e).symm
  · rintro ⟨g, rfl⟩
    refine ⟨permIso (g : Equiv.Perm (Vertex d)) G, ?_⟩
    exact g.2

lemma isoClass_false_eq {k : ℕ} (d : Fin k → ℕ) (G : Graph d) :
    isoClass d false G = MulAction.orbit (Equiv.Perm (Vertex d)) G := by
  ext J
  simp only [isoClass, Set.mem_setOf_eq, Bool.false_eq_true, false_implies, and_true]
  constructor
  · rintro ⟨e, -⟩
    exact ⟨(e.toEquiv : Equiv.Perm (Vertex d)), (eq_smul_of_iso e).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨permIso g G, by simp⟩

lemma edist_smul_le {V : Type*} (g : Equiv.Perm V) (G : SimpleGraph V) (a b : V) :
    (g • G).edist (g a) (g b) ≤ G.edist a b := by
  calc (g • G).edist (g a) (g b) ≤ ⨅ w : G.Walk a b, (w.length : ℕ∞) := by
        refine le_iInf fun w => ?_
        have h := SimpleGraph.edist_le (w.map (permIso g G).toHom)
        rw [SimpleGraph.Walk.length_map] at h
        exact h
    _ = G.edist a b := rfl

lemma edist_smul {V : Type*} (g : Equiv.Perm V) (G : SimpleGraph V) (a b : V) :
    (g • G).edist (g a) (g b) = G.edist a b := by
  refine le_antisymm (edist_smul_le g G a b) ?_
  have h := edist_smul_le g⁻¹ (g • G) (g a) (g b)
  simpa using h

lemma dist_smul {V : Type*} (g : Equiv.Perm V) (G : SimpleGraph V) (a b : V) :
    (g • G).dist (g a) (g b) = G.dist a b := by
  unfold SimpleGraph.dist; rw [edist_smul]

lemma dist_smul' {V : Type*} (g : Equiv.Perm V) (G : SimpleGraph V) (a v : V) :
    (g • G).dist (g a) v = G.dist a (g⁻¹ v) := by
  rw [← dist_smul g G a (g⁻¹ v)]; simp

lemma profile_smul {k : ℕ} (d : Fin k → ℕ) (g : Equiv.Perm (Vertex d)) (G : Graph d) (r : Vertex d) :
    profile d (g • G) (g r) ↔ profile d G r := by
  have key : ∀ n : ℕ, {v : Vertex d | (g • G).dist (g r) v = n}.ncard =
      {v : Vertex d | G.dist r v = n}.ncard := by
    intro n
    have : {v : Vertex d | (g • G).dist (g r) v = n} = g '' {v : Vertex d | G.dist r v = n} := by
      rw [Equiv.image_eq_preimage_symm]
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_preimage, dist_smul']
      rfl
    rw [this, Set.ncard_image_of_injective _ g.injective]
  unfold profile
  simp only [key]

lemma profCount_smul' {k : ℕ} (d : Fin k → ℕ) (g : Equiv.Perm (Vertex d)) (G : Graph d) :
    {v : Vertex d | profile d (g • G) v} = g '' {v : Vertex d | profile d G v} := by
  rw [Equiv.image_eq_preimage_symm]
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  rw [← profile_smul d g G (g.symm v)]
  simp

lemma level_eq_zero {k : ℕ} {d : Fin k → ℕ} (v : Vertex d) (h : level (d := d) v = 0) :
    v = root d := by
  cases v with
  | inl u => rfl
  | inr p => simp [level] at h

lemma walk_level {k : ℕ} {d : Fin k → ℕ} (G : Graph d)
    (h1 : ∀ u v : Vertex d, G.Adj u v → level (d := d) u ≤ level (d := d) v + 1)
    {a b : Vertex d} (p : G.Walk a b) : level (d := d) b ≤ level (d := d) a + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have := h1 _ _ hadj.symm
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma reach_level {k : ℕ} {d : Fin k → ℕ} (G : Graph d)
    (h2 : ∀ v : Vertex d, v ≠ root d → ∃ u : Vertex d, G.Adj v u ∧ level (d := d) u + 1 = level (d := d) v) :
    ∀ n : ℕ, ∀ v : Vertex d, level (d := d) v = n → ∃ p : G.Walk (root d) v, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    obtain rfl := level_eq_zero v hv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro v hv
    have hne : v ≠ root d := by
      rintro rfl; simp [level, root] at hv
    obtain ⟨u, hvu, hu⟩ := h2 v hne
    obtain ⟨p, hp⟩ := ih u (by omega)
    exact ⟨p.concat hvu.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩

lemma fixedLayers_dist {k : ℕ} (d : Fin k → ℕ) (G : Graph d) (h : fixedLayers d G) (v : Vertex d) :
    G.dist (root d) v = level (d := d) v := by
  obtain ⟨p, hp⟩ := reach_level G h.2 _ v rfl
  refine le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := G) ⟨p⟩
  have := walk_level G h.1 q
  simp only [root, level, zero_add] at this
  rw [← hq]
  exact this

lemma level_set {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    {v : Vertex d | level (d := d) v = i.val + 1}.ncard = d i := by
  have : {v : Vertex d | level (d := d) v = i.val + 1} =
      Set.range (fun j : Fin (d i) => (Sum.inr ⟨i, j⟩ : Vertex d)) := by
    ext v
    cases v with
    | inl u => simp [level]
    | inr p =>
      obtain ⟨i', j⟩ := p
      simp only [level, Set.mem_setOf_eq, Set.mem_range, Sum.inr.injEq]
      constructor
      · intro hi
        obtain rfl : i' = i := Fin.ext (by omega)
        exact ⟨j, rfl⟩
      · rintro ⟨j', hj⟩
        cases hj
        rfl
  rw [this, Set.ncard_range_of_injective]
  · simp
  · intro a b hab
    simpa using hab

lemma fixedLayers_profile' {k : ℕ} (d : Fin k → ℕ) (G : Graph d) (h : fixedLayers d G) :
    profile d G (root d) := by
  intro i
  simp only [fixedLayers_dist d G h]
  exact level_set d i

lemma smul_eq_self_iff {V : Type*} (p : Equiv.Perm V) (y : SimpleGraph V) :
    p • y = y ↔ ∀ u v, y.Adj (p u) (p v) ↔ y.Adj u v := by
  constructor
  · intro h u v
    conv_lhs => rw [← h]
    rw [smul_adj]; simp
  · intro H
    ext a b
    rw [smul_adj, ← H]; simp

lemma aut_true_eq {k : ℕ} (d : Fin k → ℕ) [DecidableEq (Graph d)] (y : Graph d) :
    (automorphisms d true y : ℚ) =
      ((Finset.univ.filter fun g : RootFix d => g • y = y).card : ℚ) := by
  classical
  have hset : {p : Equiv.Perm (Vertex d) | (true = true → p (root d) = root d) ∧
      ∀ u v, y.Adj (p u) (p v) ↔ y.Adj u v} =
      ↑((Finset.univ.filter fun g : RootFix d => g • y = y).map
        (Function.Embedding.subtype _)) := by
    ext p
    simp only [forall_const, Set.mem_setOf_eq, Finset.coe_map, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_image, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨p, h1⟩, by rw [Subgroup.smul_def]; exact (smul_eq_self_iff p y).2 h2, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      rw [Subgroup.smul_def, smul_eq_self_iff] at hg
      exact ⟨g.2, hg⟩
  rw [automorphisms, hset, Set.ncard_coe_finset, Finset.card_map]

lemma aut_false_eq {k : ℕ} (d : Fin k → ℕ) [DecidableEq (Graph d)] (y : Graph d) :
    (automorphisms d false y : ℚ) =
      ((Finset.univ.filter fun g : Equiv.Perm (Vertex d) => g • y = y).card : ℚ) := by
  classical
  have hset : {p : Equiv.Perm (Vertex d) | (false = true → p (root d) = root d) ∧
      ∀ u v, y.Adj (p u) (p v) ↔ y.Adj u v} =
      ↑(Finset.univ.filter fun g : Equiv.Perm (Vertex d) => g • y = y) := by
    ext p
    simp [smul_eq_self_iff]
  rw [automorphisms, hset, Set.ncard_coe_finset]

lemma fixedLayers_profile {k : ℕ} (d : Fin k → ℕ) (G : Graph d) (h : fixedLayers d G) :
    profile d G (root d) := fixedLayers_profile' d G h

/-- The graph conditions are invariant under relabeling. -/
lemma graphConditions_smul {k : ℕ} {d : Fin k → ℕ} (trees : Bool) (cap : Option ℕ)
    (g : Equiv.Perm (Vertex d)) (x : Graph d) :
    graphConditions trees cap (g • x) ↔ graphConditions trees cap x := by
  have e := permIso g x
  have hdiam : (g • x).diam = x.diam := by
    unfold SimpleGraph.diam
    rw [SimpleGraph.ediam_def, SimpleGraph.ediam_def,
      ← Equiv.iSup_comp (g := fun p : Vertex d × Vertex d => (g • x).edist p.1 p.2) (g.prodCongr g)]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, edist_smul]
  have hnb : ∀ v, ((g • x).neighborSet (g v)).ncard = (x.neighborSet v).ncard := by
    intro v
    have : (g • x).neighborSet (g v) = g '' x.neighborSet v := by
      rw [Equiv.image_eq_preimage_symm]
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_preimage, smul_adj]
      simp [Equiv.Perm.inv_def]
    rw [this, Set.ncard_image_of_injective _ g.injective]
  have hdeg : ∀ c, (∀ v, ((g • x).neighborSet v).ncard ≤ c) ↔ (∀ v, (x.neighborSet v).ncard ≤ c) := by
    intro c
    constructor
    · intro h v; rw [← hnb]; exact h _
    · intro h v
      have := hnb (g⁻¹ v)
      rw [show g (g⁻¹ v) = v from g.apply_symm_apply v] at this
      rw [this]; exact h _
  unfold graphConditions
  rw [← e.connected_iff, hdiam, ← e.isTree_iff]
  simp only [hdeg]

/-- For a connected graph and a root-fixing relabeling g, the relabeled graph is
in fixed-layer form iff g sends each vertex to the label layer equal to its root distance. -/
lemma fixedLayers_smul_iff {k : ℕ} (d : Fin k → ℕ) (x : Graph d) (hx : x.Connected)
    (g : Equiv.Perm (Vertex d)) (hg : g (root d) = root d) :
    fixedLayers d (g • x) ↔ ∀ v, level (d := d) (g v) = x.dist (root d) v := by
  constructor
  · intro h v
    have := dist_smul g x (root d) v
    rw [hg] at this
    rw [← fixedLayers_dist d _ h, this]
  · intro H
    have H' : ∀ w, level (d := d) w = x.dist (root d) (g⁻¹ w) := by
      intro w
      have := H (g⁻¹ w)
      rwa [show g (g⁻¹ w) = w from g.apply_symm_apply w] at this
    refine ⟨?_, ?_⟩
    · intro u w huw
      rw [smul_adj] at huw
      rw [H', H']
      have h1 := hx.dist_triangle (u := root d) (v := g⁻¹ w) (w := g⁻¹ u)
      have h2 : x.dist (g⁻¹ w) (g⁻¹ u) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huw.symm
      omega
    · intro w hw
      set b := g⁻¹ w with hb
      have hbr : b ≠ root d := by
        intro hbr
        apply hw
        rw [← hg, ← hbr, hb]
        exact (g.apply_symm_apply w).symm
      obtain ⟨q, hq⟩ := hx.exists_walk_length_eq_dist (root d) b
      obtain ⟨a, hba, p, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hbr q.reverse
      have hlen : q.reverse.length = p.length + 1 := by rw [hp, SimpleGraph.Walk.length_cons]
      rw [SimpleGraph.Walk.length_reverse] at hlen
      have h3 : x.dist (root d) a ≤ p.length := by
        rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le p
      have h1 := hx.dist_triangle (u := root d) (v := a) (w := b)
      have h2 : x.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hba.symm
      refine ⟨g a, ?_, ?_⟩
      · rw [smul_adj]
        simpa [hb] using hba
      · have e1 := H a
        have e2 := H' w
        rw [← hb] at e2
        omega

/-- general root version of (II): for a connected graph and a root-fixing relabeling g, the relabeled graph is
in fixed-layer form iff g sends each vertex to the label layer equal to its root distance. -/
lemma fixedLayers_smul_iff_gen {k : ℕ} (d : Fin k → ℕ) (x : Graph d) (hx : x.Connected)
    (g : Equiv.Perm (Vertex d)) (r : Vertex d) (hg : g r = root d) :
    fixedLayers d (g • x) ↔ ∀ v, level (d := d) (g v) = x.dist r v := by
  constructor
  · intro h v
    have := dist_smul g x r v
    rw [hg] at this
    rw [← fixedLayers_dist d _ h, this]
  · intro H
    have H' : ∀ w, level (d := d) w = x.dist r (g⁻¹ w) := by
      intro w
      have := H (g⁻¹ w)
      rwa [show g (g⁻¹ w) = w from g.apply_symm_apply w] at this
    refine ⟨?_, ?_⟩
    · intro u w huw
      rw [smul_adj] at huw
      rw [H', H']
      have h1 := hx.dist_triangle (u := r) (v := g⁻¹ w) (w := g⁻¹ u)
      have h2 : x.dist (g⁻¹ w) (g⁻¹ u) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huw.symm
      omega
    · intro w hw
      set b := g⁻¹ w with hb
      have hbr : b ≠ r := by
        intro hbr
        apply hw
        rw [← hg, ← hbr, hb]
        exact (g.apply_symm_apply w).symm
      obtain ⟨q, hq⟩ := hx.exists_walk_length_eq_dist r b
      obtain ⟨a, hba, p, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hbr q.reverse
      have hlen : q.reverse.length = p.length + 1 := by rw [hp, SimpleGraph.Walk.length_cons]
      rw [SimpleGraph.Walk.length_reverse] at hlen
      have h3 : x.dist r a ≤ p.length := by
        rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le p
      have h1 := hx.dist_triangle (u := r) (v := a) (w := b)
      have h2 : x.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hba.symm
      refine ⟨g a, ?_, ?_⟩
      · rw [smul_adj]
        simpa [hb] using hba
      · have e1 := H a
        have e2 := H' w
        rw [← hb] at e2
        omega

lemma level_lt {k : ℕ} {d : Fin k → ℕ} (v : Vertex d) : level (d := d) v < k + 1 := by
  cases v with
  | inl _ => simp [level]
  | inr p => simp only [level]; have := p.1.isLt; omega

lemma card_fiber_of {k : ℕ} {d : Fin k → ℕ} (f : Vertex d → ℕ) (n : ℕ) :
    Fintype.card {v : Vertex d // f v = n} = {v : Vertex d | f v = n}.ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]; rfl

lemma level_fiber_ncard' {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    {v : Vertex d | level (d := d) v = i.val + 1}.ncard = d i := by
  have : {v : Vertex d | level (d := d) v = i.val + 1} =
      Set.range (fun j : Fin (d i) => (Sum.inr ⟨i, j⟩ : Vertex d)) := by
    ext v
    cases v with
    | inl u => simp [level]
    | inr p =>
      obtain ⟨i', j⟩ := p
      simp only [level, Set.mem_setOf_eq, Set.mem_range, Sum.inr.injEq]
      constructor
      · intro hi
        obtain rfl : i' = i := Fin.ext (by omega)
        exact ⟨j, rfl⟩
      · rintro ⟨j', hj⟩
        cases hj
        rfl
  rw [this, Set.ncard_range_of_injective]
  · simp
  · intro a b hab
    simpa using hab

lemma zero_fiber_ncard {k : ℕ} (d : Fin k → ℕ) (f : Vertex d → ℕ) (hf0 : ∀ v, f v = 0 ↔ v = root d) :
    {v : Vertex d | f v = 0}.ncard = 1 := by
  have : {v : Vertex d | f v = 0} = {root d} := by ext v; simp [hf0]
  rw [this, Set.ncard_singleton]

lemma count_layers {k : ℕ} (d : Fin k → ℕ) (f : Vertex d → ℕ)
    (hf0 : ∀ v, f v = 0 ↔ v = root d) (hfi : ∀ i : Fin k, {v | f v = i.val + 1}.ncard = d i)
    (hfk : ∀ v, f v ≤ k) :
    (Finset.univ.filter fun g : RootFix d => ∀ v, level (d := d) ((g : Equiv.Perm (Vertex d)) v) = f v).card =
      ∏ i : Fin k, (d i).factorial := by
  classical
  let L : Vertex d → Fin (k + 1) := fun v => ⟨level (d := d) v, level_lt v⟩
  let F : Vertex d → Fin (k + 1) := fun v => ⟨f v, by have := hfk v; omega⟩
  have hl0 : ∀ v, level (d := d) v = 0 ↔ v = root d := by
    intro v; cases v with
    | inl u => simp [level, root]
    | inr p => simp [level, root]
  have cardL : ∀ c : Fin (k + 1), Fintype.card {v // L v = c} =
      Fin.cases 1 (fun i => d i) c := by
    intro c
    refine Fin.cases ?_ (fun i => ?_) c
    · have := card_fiber_of (d := d) (fun v => level (d := d) v) 0
      simp only [Fin.cases_zero]
      refine Eq.trans ?_ (zero_fiber_ncard d _ hl0)
      rw [← this]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => by simp [L, Fin.ext_iff]))
    · have := card_fiber_of (d := d) (fun v => level (d := d) v) (i.val + 1)
      simp only [Fin.cases_succ]
      refine Eq.trans ?_ (level_fiber_ncard' d i)
      rw [← this]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => by simp [L, Fin.ext_iff]))
  have cardF : ∀ c : Fin (k + 1), Fintype.card {v // F v = c} =
      Fin.cases 1 (fun i => d i) c := by
    intro c
    refine Fin.cases ?_ (fun i => ?_) c
    · have := card_fiber_of (d := d) f 0
      simp only [Fin.cases_zero]
      refine Eq.trans ?_ (zero_fiber_ncard d _ hf0)
      rw [← this]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => by simp [F, Fin.ext_iff]))
    · have := card_fiber_of (d := d) f (i.val + 1)
      simp only [Fin.cases_succ]
      refine Eq.trans ?_ (hfi i)
      rw [← this]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => by simp [F, Fin.ext_iff]))
  let g0 : Equiv.Perm (Vertex d) :=
    Equiv.ofFiberEquiv (f := F) (g := L) (fun c => Fintype.equivOfCardEq ((cardF c).trans (cardL c).symm))
  have hg0 : ∀ v, L (g0 v) = F v := fun v => Equiv.ofFiberEquiv_map _ v
  have hfix : ∀ g : Equiv.Perm (Vertex d), (∀ v, L (g v) = F v) → g (root d) = root d := by
    intro g hg
    have := hg (root d)
    have h1 : level (d := d) (g (root d)) = f (root d) := by
      simpa [L, F, Fin.ext_iff] using this
    rw [(hf0 _).2 rfl] at h1
    exact (hl0 _).1 h1
  have hcard : (Finset.univ.filter fun g : RootFix d =>
      ∀ v, level (d := d) ((g : Equiv.Perm (Vertex d)) v) = f v).card =
      Fintype.card {h : Equiv.Perm (Vertex d) // L ∘ h = L} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun g => ⟨(g.1 : Equiv.Perm (Vertex d)) * g0⁻¹, ?_⟩
        invFun := fun h => ⟨⟨h.1 * g0, ?_⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · funext w
      have := (Finset.mem_filter.mp g.2).2 (g0⁻¹ w)
      have h2 := hg0 (g0⁻¹ w)
      rw [show g0 (g0⁻¹ w) = w from g0.apply_symm_apply w] at h2
      apply Fin.ext
      simp only [Function.comp_apply, Equiv.Perm.mul_apply, L]
      rw [this]
      exact (congrArg Fin.val h2).symm
    · show (h.1 * g0) (root d) = root d
      apply hfix
      intro v
      have := congrFun h.2 (g0 v)
      simp only [Function.comp_apply, Equiv.Perm.mul_apply] at this ⊢
      rw [this, hg0]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      have := congrFun h.2 (g0 v)
      have h3 := hg0 v
      simp only [Function.comp_apply, Equiv.Perm.mul_apply, L, F, Fin.ext_iff] at this h3 ⊢
      rw [this, h3]
    · intro g; apply Subtype.ext; apply Subtype.ext; simp
    · intro h; apply Subtype.ext; simp
  rw [hcard, DomMulAct.stabilizer_card, Fin.prod_univ_succ]
  simp only [cardL, Fin.cases_zero, Fin.cases_succ, Nat.factorial_one, one_mul]

/-- Distances from the root are bounded by the diameter. -/
lemma dist_le_k {k : ℕ} (d : Fin k → ℕ) (x : Graph d) (hx : x.Connected) (hd : x.diam = k) (v : Vertex d) :
    x.dist (root d) v ≤ k := by
  calc x.dist (root d) v ≤ x.diam :=
        SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hx)
    _ = k := hd

open Classical in
lemma hcount_true {k : ℕ} (d : Fin k → ℕ) (cap : Option ℕ) (x : Graph d)
    (hx : graphConditions true cap x ∧ profile d x (root d)) :
    ((Finset.univ.filter fun g : RootFix d =>
      graphConditions true cap (g • x) ∧ fixedLayers d (g • x)).card : ℚ) =
      ∏ i : Fin k, ((d i).factorial : ℚ) := by
  have hset : (Finset.univ.filter fun g : RootFix d =>
      graphConditions true cap (g • x) ∧ fixedLayers d (g • x)) =
      Finset.univ.filter fun g : RootFix d =>
        ∀ v, level (d := d) ((g : Equiv.Perm (Vertex d)) v) = x.dist (root d) v := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.smul_def,
      graphConditions_smul, hx.1, true_and]
    exact fixedLayers_smul_iff d x hx.1.1 g g.2
  rw [hset, count_layers d (fun v => x.dist (root d) v)]
  · push_cast; rfl
  · intro v
    exact (SimpleGraph.Reachable.dist_eq_zero_iff (hx.1.1 _ _)).trans eq_comm
  · exact hx.2
  · exact dist_le_k d x hx.1.1 hx.1.2.1

noncomputable def profCount {k : ℕ} (d : Fin k → ℕ) (G : Graph d) : ℚ :=
  ({v : Vertex d | profile d G v}.ncard : ℚ)

lemma profCount_smul {k : ℕ} (d : Fin k → ℕ) (g : Equiv.Perm (Vertex d)) (G : Graph d) :
    profCount d (g • G) = profCount d G := by
  unfold profCount
  rw [profCount_smul', Set.ncard_image_of_injective _ g.injective]

lemma profCount_ne {k : ℕ} (d : Fin k → ℕ) (G : Graph d) (r : Vertex d) (h : profile d G r) :
    profCount d G ≠ 0 := by
  unfold profCount
  have : 0 < {v : Vertex d | profile d G v}.ncard :=
    Set.ncard_pos (Set.toFinite _) |>.2 ⟨r, h⟩
  exact_mod_cast this.ne'

lemma dist_le_k' {k : ℕ} (d : Fin k → ℕ) (x : Graph d) (hx : x.Connected) (hd : x.diam = k) (r v : Vertex d) :
    x.dist r v ≤ k := by
  calc x.dist r v ≤ x.diam :=
        SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hx)
    _ = k := hd

open Classical in
lemma fiber_count {k : ℕ} (d : Fin k → ℕ) (x : Graph d) (hc : x.Connected) (hd : x.diam = k)
    (r : Vertex d) (hr : profile d x r) :
    (Finset.univ.filter fun g : Equiv.Perm (Vertex d) =>
      ∀ v, level (d := d) (g v) = x.dist r v).card = ∏ i : Fin k, (d i).factorial := by
  set σ := Equiv.swap (root d) r with hσ
  have hσσ : ∀ v, σ (σ v) = v := fun v => Equiv.swap_apply_self _ _ _
  have hσr : σ (root d) = r := Equiv.swap_apply_left _ _
  have h0 : ∀ v, x.dist r (σ v) = 0 ↔ v = root d := by
    intro v
    rw [(SimpleGraph.Reachable.dist_eq_zero_iff (hc.preconnected _ _))]
    constructor
    · intro h; rw [← hσσ v, ← h, ← hσr, hσσ]
    · rintro rfl; exact hσr.symm
  have hi : ∀ i : Fin k, {v | x.dist r (σ v) = i.val + 1}.ncard = d i := by
    intro i
    have : {v | x.dist r (σ v) = i.val + 1} = σ '' {w | x.dist r w = i.val + 1} := by
      rw [Equiv.image_eq_preimage_symm, hσ, Equiv.symm_swap]
      rfl
    rw [this, Set.ncard_image_of_injective _ σ.injective]
    exact hr i
  have hcl := count_layers d (fun v => x.dist r (σ v)) h0 hi (fun v => dist_le_k' d x hc hd r _)
  rw [← hcl]
  refine Finset.card_bij' (fun g _ => (⟨g * σ, ?_⟩ : RootFix d)) (fun h _ => (h : Equiv.Perm (Vertex d)) * σ)
    ?_ ?_ ?_ ?_
  · rename_i hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    show (g * σ) (root d) = root d
    rw [Equiv.Perm.mul_apply, hσr]
    have := hg r
    rw [SimpleGraph.dist_self] at this
    exact level_eq_zero _ this
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    intro v
    exact hg (σ v)
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    intro v
    have := hh (σ v)
    rw [hσσ] at this
    simpa [Equiv.Perm.mul_apply] using this
  · intro g _
    simp only [mul_assoc]
    rw [show σ * σ = 1 from Equiv.swap_mul_self _ _, mul_one]
  · intro h _
    apply Subtype.ext
    simp only [mul_assoc]
    rw [show σ * σ = 1 from Equiv.swap_mul_self _ _, mul_one]

open Classical in
lemma hcount_false {k : ℕ} (d : Fin k → ℕ) (x : Graph d)
    (hx : graphConditions false none x ∧ ∃ r, profile d x r) :
    ((Finset.univ.filter fun g : Equiv.Perm (Vertex d) =>
      graphConditions false none (g • x) ∧ fixedLayers d (g • x)).card : ℚ) =
      profCount d x * ∏ i : Fin k, ((d i).factorial : ℚ) := by
  have hiff : ∀ g : Equiv.Perm (Vertex d), (graphConditions false none (g • x) ∧ fixedLayers d (g • x)) ↔
      ∀ v, level (d := d) (g v) = x.dist (g⁻¹ (root d)) v := by
    intro g
    rw [graphConditions_smul]
    simp only [hx.1, true_and]
    exact fixedLayers_smul_iff_gen d x hx.1.1 g (g⁻¹ (root d)) (g.apply_symm_apply _)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Equiv.Perm (Vertex d) => g⁻¹ (root d))
    (t := Finset.univ.filter (fun r => profile d x r))]
  · rw [Finset.sum_congr rfl (g := fun _ => ∏ i : Fin k, (d i).factorial)]
    · rw [Finset.sum_const, smul_eq_mul]
      push_cast
      congr 1
      unfold profCount
      rw [← Set.ncard_coe_finset]
      congr 2
      ext v; simp
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [← fiber_count d x hx.1.1 hx.1.2.1 r hr]
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
      constructor
      · rintro ⟨h1, rfl⟩; exact h1
      · intro h1
        have hgr : g r = root d := by
          have := h1 r
          rw [SimpleGraph.dist_self] at this
          exact level_eq_zero _ this
        have : g⁻¹ (root d) = r := by rw [← hgr]; simp
        rw [this]
        exact ⟨h1, rfl⟩
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
    have h2 := hg.2
    have h3 := fixedLayers_profile' d _ h2
    rw [← show g (g⁻¹ (root d)) = root d from g.apply_symm_apply _] at h3
    exact (profile_smul d g x _).1 h3

lemma rooted_case {k : ℕ} (d : Fin k → ℕ) (cap : Option ℕ) :
    (classCount d true true cap : ℚ) = labeledSum d true true cap := by
  classical
  set S := Finset.univ.filter (fun G : Graph d => graphConditions true cap G ∧ profile d G (root d))
  set T := Finset.univ.filter (fun G : Graph d => graphConditions true cap G ∧ fixedLayers d G)
  have hP : ∀ i, ((d i).factorial : ℚ) ≠ 0 := fun i => by positivity
  have hprod : (∏ i : Fin k, ((d i).factorial : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hP i)
  have h := orbit_count (G := RootFix d) S T ?_ (fun _ => ∏ i : Fin k, ((d i).factorial : ℚ))
    (fun _ _ => rfl) ?_ (fun _ _ => hprod)
  · have e1 : (classCount d true true cap : ℚ) =
        (((S : Set (Graph d)).image (fun x => MulAction.orbit (RootFix d) x)).ncard : ℚ) := by
      unfold classCount
      congr 2
      have hS : {G : Graph d | graphConditions true cap G ∧
          ∃ r : Vertex d, (true = true → r = root d) ∧ profile d G r} = (S : Set (Graph d)) := by
        ext G; simp [S]
      rw [hS]
      exact Set.image_congr (fun G _ => isoClass_true_eq d G)
    rw [e1, h, labeledSum, Finset.sum_div]
    simp only [T]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    simp only [if_true]
    split_ifs
    · rw [aut_true_eq, div_one]
    · simp
  · intro G hG
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
    exact ⟨hG.1, fixedLayers_profile d G hG.2⟩
  · intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    convert hcount_true d cap x hx using 3
    ext g; simp [T]

lemma unrooted_case {k : ℕ} (d : Fin k → ℕ) :
    (classCount d false false none : ℚ) = labeledSum d false false none := by
  classical
  set S := Finset.univ.filter (fun G : Graph d => graphConditions false none G ∧ ∃ r, profile d G r)
  set T := Finset.univ.filter (fun G : Graph d => graphConditions false none G ∧ fixedLayers d G)
  have hP : ∀ i, ((d i).factorial : ℚ) ≠ 0 := fun i => by positivity
  have hprod : (∏ i : Fin k, ((d i).factorial : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hP i)
  have h := orbit_count (G := Equiv.Perm (Vertex d)) S T ?_
    (fun x => profCount d x * ∏ i : Fin k, ((d i).factorial : ℚ))
    (fun g x => by simp only [profCount_smul]) ?_ ?_
  · have e1 : (classCount d false false none : ℚ) =
        (((S : Set (Graph d)).image (fun x => MulAction.orbit (Equiv.Perm (Vertex d)) x)).ncard : ℚ) := by
      unfold classCount
      congr 2
      have hS : {G : Graph d | graphConditions false none G ∧
          ∃ r : Vertex d, (false = true → r = root d) ∧ profile d G r} = (S : Set (Graph d)) := by
        ext G; simp [S]
      rw [hS]
      exact Set.image_congr (fun G _ => isoClass_false_eq d G)
    rw [e1, h, labeledSum, Finset.sum_div]
    simp only [T]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    simp only [Bool.false_eq_true, if_false]
    split_ifs
    · rw [aut_false_eq, div_div]; rfl
    · simp
  · intro G hG
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
    exact ⟨hG.1, root d, fixedLayers_profile d G hG.2⟩
  · intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    convert hcount_false d x hx using 3
    ext g; simp [T]
  · intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨r, hr⟩ := hx.2
    exact mul_ne_zero (profCount_ne d x r hr) hprod

theorem main_proof : ∀ (k : ℕ) (d : Fin k → ℕ) (c : ℕ),
    (classCount d true true none : ℚ) = labeledSum d true true none ∧
    (classCount d true true (some c) : ℚ) = labeledSum d true true (some c) ∧
    (classCount d false false none : ℚ) = labeledSum d false false none := by
  intro k d c
  exact ⟨rooted_case d none, rooted_case d (some c), unrooted_case d⟩


end OMA.S_mo_136648

theorem OMA.solution : type_of% @OMA.S_mo_136648.main :=
  OMA.S_mo_136648.main_proof
