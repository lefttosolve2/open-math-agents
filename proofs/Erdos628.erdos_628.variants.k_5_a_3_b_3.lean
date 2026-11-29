import FormalConjectures.ErdosProblems.«628»

/-! # Two disjoint odd circuits (Brown and Jung, 1969)

If no split exists, we extend a three-coloring of a shortest odd cycle or of a
triangular face of a four-clique. Only the second case uses the five-clique exclusion. -/

open SimpleGraph

namespace BrownJung

variable {V : Type*} {G : SimpleGraph V}

private theorem triangleBound {s : Finset V} {t : Set V}
    (h : G.IsNClique 3 s) (hs : ↑s ⊆ t) : ¬ (G.induce t).Colorable 2 := by
  intro hc
  have H := hc.card_le_of_pairwise_adj (Set.inclusion hs)
    (fun x y hxy ↦ h.isClique x.2 y.2 (Subtype.val_injective.ne hxy))
  simp [h.card_eq] at H

/-- Reserve a fourth color for one side of the bipartite complement. On the
other side, each vertex may independently reuse a color missing from its neighbors. -/
private theorem extendThree {s : Set V}
    (c : (G.induce s).Coloring (Fin 3)) (b : (G.induce sᶜ).Coloring (Fin 2)) (t : Fin 2)
    (miss : ∀ x : ↥sᶜ, b x ≠ t → ∃ k : Fin 3, ∀ y : s, G.Adj x.val y.val → c y ≠ k) :
    G.Colorable 4 := by
  classical
  choose k hk using miss
  let outside (x : ↥sᶜ) : Option (Fin 3) := if h : b x = t then none else some (k x h)
  let paint (x : V) : Option (Fin 3) := if h : x ∈ s then some (c ⟨x, h⟩) else outside ⟨x, h⟩
  have cross (x : s) (y : ↥sᶜ) (h : G.Adj x.val y.val) : some (c x) ≠ outside y := by
    unfold outside
    split <;> simp_all [hk y _ x h.symm]
  have proper : G.Coloring (Option (Fin 3)) := Coloring.mk paint <| by
    intro x y h
    unfold paint
    split <;> split
    · exact (Option.some_injective _).ne (c.valid h)
    · exact cross _ _ h
    · exact (cross _ _ h.symm).symm
    · rename_i hx hy
      have ne := b.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) h
      unfold outside
      split <;> split <;> simp_all
      omega
  simpa using proper.colorable

/-- A shortcut across a shortest odd closed walk must be at least as long as
the arc with the same parity. -/
private theorem shortestOddCycle (G : SimpleGraph V) (h : ¬ G.Colorable 2) :
    ∃ (n : ℕ) (v : Fin n → V), Odd n ∧ 3 ≤ n ∧ Function.Injective v ∧
      (∀ i j : Fin n, i < j → (G.Adj (v i) (v j) ↔
        j.val - i.val = 1 ∨ j.val - i.val = n - 1)) ∧
      (∀ (x : V) (i j : Fin n), i < j → G.Adj x (v i) → G.Adj x (v j) →
        j.val - i.val = 2 ∨ j.val - i.val = n - 2) := by
  classical
  rw [two_colorable_iff_forall_loop_even] at h
  push Not at h
  obtain ⟨u, w, hw⟩ := h
  let P (n : ℕ) := n % 2 = 1 ∧ ∃ (u : V) (p : G.Walk u u), p.length = n
  have ex : ∃ n, P n := ⟨_, Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hw), _, w, rfl⟩
  obtain ⟨ho, a, p, hp⟩ := Nat.find_spec ex
  rw [← hp] at ho
  have bound {z} (q : G.Walk z z) : q.length % 2 = 1 → p.length ≤ q.length :=
    fun hq ↦ hp ▸ Nat.find_min' ex ⟨hq, z, q, rfl⟩
  let v (i : Fin p.length) := p.getVert i
  have short (i j : Fin p.length) (hij : i < j) (s : G.Walk (v i) (v j)) :
      let d := j.val - i.val
      (d ≤ s.length ∧ d % 2 = s.length % 2) ∨
        (p.length - d ≤ s.length ∧ (p.length - d) % 2 = s.length % 2) := by
    intro d
    let f : G.Walk (v i) (v j) := ((p.drop i).take d).copy rfl
      (by rw [Walk.drop_getVert, Nat.add_sub_of_le hij.le])
    let b := (p.drop j).append (p.take i)
    have hf : f.length = d := by simp [f, Walk.take_length, Walk.drop_length, d]
    have hb : b.length = p.length - d := by
      simp [b, Walk.take_length, Walk.drop_length, d]
      omega
    have h₁ := bound (f.append s.reverse)
    have h₂ := bound (b.append s)
    simp only [Walk.length_append, Walk.length_reverse, hf, hb] at h₁ h₂
    dsimp [d] at h₁ h₂
    omega
  have h1 : p.length ≠ 1 := fun he ↦ (Walk.adj_of_length_eq_one he).ne rfl
  refine ⟨p.length, v, Nat.odd_iff.mpr ho, by omega, ?_, ?_, ?_⟩
  · apply Function.injective_iff_pairwise_ne.mpr ∘ Pairwise.of_lt
    intro i j hij he
    have hs := short i j hij (Walk.nil.copy rfl he)
    simp only [Walk.length_copy, Walk.length_nil] at hs
    omega
  · intro i j hij
    constructor
    · intro e
      have hs := short i j hij e.toWalk
      simp only [Adj.length_toWalk] at hs
      omega
    · change _ → G.Adj (p.getVert i.val) (p.getVert j.val)
      rintro (h | h)
      · rw [show j.val = i.val + 1 by omega]
        exact p.adj_getVert_succ i.isLt
      · have e := (p.adj_getVert_succ j.isLt).symm
        rw [show i.val = 0 by omega, Walk.getVert_zero]
        rwa [show j.val + 1 = p.length by omega, Walk.getVert_length] at e
  · intro x i j hij ei ej
    have hs := short i j hij (Walk.cons ei.symm ej.toWalk)
    simp only [Walk.length_cons, Walk.length_nil] at hs
    omega

variable (split : ∀ s : Set V, ¬ (G.induce s).Colorable 2 → (G.induce sᶜ).Colorable 2)
include split

private theorem noFourClique
    (h4 : G.CliqueFree 4) (h : ¬ G.Colorable 2) : G.Colorable 4 := by
  classical
  obtain ⟨n, v, ho, hn, hv, chord, gap⟩ := shortestOddCycle G h
  have edge (i j : Fin n) (lt : i < j) : G.Adj (v i) (v j) ↔ (cycleGraph n).Adj i j := by
    rw [chord i j lt, cycleGraph_adj', Fin.sub_val_of_le lt.le, Fin.val_sub,
      Nat.mod_eq_of_lt (show n - j.val + i.val < n by omega)]
    omega
  let e : cycleGraph n ≃g G.induce (Set.range v) :=
    ⟨Equiv.ofInjective v hv, fun {i j} ↦ by
      change G.Adj (v i) (v j) ↔ (cycleGraph n).Adj i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact edge i j hij
      · simp
      · simpa only [adj_comm] using edge j i hji⟩
  obtain ⟨b⟩ := split _ fun two ↦ by
    have bad := (two.of_hom e.toHom).chromaticNumber_le
    norm_num [chromaticNumber_cycleGraph_of_odd n (by omega) ho] at bad
  let c := (cycleGraph.tricoloring n (by omega)).comap e.symm.toHom
  apply extendThree c b 0
  intro x _
  by_contra! all
  choose y hy hc using all
  let u (k : Fin 3) : Fin n := e.symm (y k)
  have hit (k : Fin 3) : G.Adj x.val (v (u k)) := by
    change G.Adj _ (e (e.symm (y k))).val
    simpa using hy k
  have inj : Function.Injective u := e.symm.injective.comp
    (show Function.LeftInverse c y from hc).injective
  have ij : u 0 ≠ u 1 := inj.ne (by decide)
  have ik : u 0 ≠ u 2 := inj.ne (by decide)
  have jk : u 1 ≠ u 2 := inj.ne (by decide)
  -- On an odd cycle, three pairwise two-step gaps force the cycle to be a triangle.
  have d (i j : Fin 3) (lt : u i < u j) := gap x.val _ _ lt (hit i) (hit j)
  have short : n = 3 := by
    have arcs (i j : Fin 3) := And.intro (d i j) (d j i)
    have := arcs 0 1
    have := arcs 1 2
    have := arcs 2 0
    obtain ⟨m, hm⟩ := ho
    omega
  subst n
  have tri (i j : Fin 3) (ne : u i ≠ u j) : G.Adj (v (u i)) (v (u j)) :=
    e.map_rel_iff.mpr (by simpa [cycleGraph_three_eq_top] using ne)
  have clique := is3Clique_triple_iff.mpr ⟨tri 0 1 ij, tri 0 2 ik, tri 1 2 jk⟩
  apply (clique.insert (a := x.val) ?_).not_cliqueFree h4
  simpa using And.intro (hit 0) ⟨hit 1, hit 2⟩

/-- Two faces with extra common neighbors would give a five-clique if the
neighbors coincide, and two disjoint triangles if they differ. -/
private theorem exposedFace {Q : Finset V} [DecidableEq V]
    (hq : G.IsNClique 4 Q) (h5 : G.CliqueFree 5) :
    ∃ r ∈ Q, ∀ x, (∀ y ∈ Q.erase r, G.Adj x y) → x = r := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hq.card_eq
  by_contra! bad
  obtain ⟨x, hx, hxd⟩ := bad d (by simp)
  obtain ⟨y, hy, hya⟩ := bad a (by simp)
  simp [Finset.erase_insert_of_ne, had, hbd, hcd] at hx
  simp [hab, hac, had] at hy
  obtain ⟨hxa, hxb, hxc⟩ := hx
  obtain ⟨hyb, hyc, hyd⟩ := hy
  have hxy : x ≠ y := by
    rintro rfl
    apply h5 _ (hq.insert (a := x) ?_)
    simpa using And.intro hxa ⟨hxb, hxc, hyd⟩
  have h₁ : G.IsNClique 3 {x, a, b} := is3Clique_triple_iff.mpr
    ⟨hxa, hxb, hq.isClique (by simp) (by simp) hab⟩
  have h₂ : G.IsNClique 3 {y, c, d} := is3Clique_triple_iff.mpr
    ⟨hyc, hyd, hq.isClique (by simp) (by simp) hcd⟩
  apply triangleBound h₂ _ (split _ (triangleBound h₁ (Set.Subset.refl _)))
  simp [Set.subset_def]
  grind [Adj.ne]

private theorem fourClique
    (h5 : G.CliqueFree 5) (h4 : ¬ G.CliqueFree 4) : G.Colorable 4 := by
  classical
  obtain ⟨Q, hQ⟩ := not_forall_not.mp h4
  obtain ⟨r, hr, face⟩ := exposedFace split hQ h5
  let T := Q.erase r
  have hT : G.IsNClique 3 T := hQ.erase_of_mem hr
  let e := T.equivFinOfCardEq hT.card_eq
  let c : (G.induce (T : Set V)).Coloring (Fin 3) :=
    Coloring.mk e (fun {_ _} h ↦ e.injective.ne h.ne)
  obtain ⟨b⟩ := split _ (triangleBound hT (Set.Subset.refl _))
  let z : ↥(T : Set V)ᶜ := ⟨r, Finset.notMem_erase _ _⟩
  apply extendThree c b (b z)
  intro x hx
  obtain ⟨y, hy⟩ : ∃ y : T, ¬ G.Adj x.val y.val := by
    by_contra! hall
    exact hx (congrArg b (Subtype.ext (face x.val fun y hy ↦ hall ⟨y, hy⟩)))
  exact ⟨e y, fun w hw he ↦ hy (e.injective he ▸ hw)⟩

end BrownJung

open BrownJung in
theorem OMA.solution :
    type_of% @Erdos628.erdos_628.variants.k_5_a_3_b_3 := by
  classical
  intro V _ G _ hχ h5
  have h4 : ¬ G.Colorable 4 := (chromaticNumber_eq_iff_colorable_not_colorable.mp hχ).2
  have large (s : Set V) : ¬ (G.induce s).Colorable 2 → 3 ≤ (G.induce s).chromaticNumber :=
    fun h ↦ le_of_not_gt fun hlt ↦
      h (chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hlt))
  by_contra noSplit
  have split (s : Set V) (hs : ¬ (G.induce s).Colorable 2) : (G.induce sᶜ).Colorable 2 := by
    by_contra hc
    exact noSplit ⟨s, large s hs, large sᶜ hc⟩
  by_cases h : G.CliqueFree 4
  · exact h4 (noFourClique split h (fun c ↦ h4 (c.mono (by decide))))
  · exact h4 (fourClique split h5 h)
