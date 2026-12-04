import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1

/-!
# A single high-degree vertex in a vertex-critical graph

The greedy colouring and minimal cut-component lemmas are adapted from section 4 of
@carterleffen's `proofs/opg-behzads-conjecture.R2.H1.R1.H2.lean`. The two-connectivity
theorem for vertex-critical graphs is due to @shunendo181-boop in the ancestor reduction.

Delete the unique vertex of degree six. Across an edge from a neighbour of the deleted
vertex to a non-neighbour, that non-neighbour must be a cut vertex: otherwise the non-neighbour and the deleted vertex can
receive the same colour, and a greedy colouring finishes. Thus each minimal end component
consists entirely of neighbours of the deleted vertex. Two disjoint such ends each have
at least four vertices, which exceeds its degree.
-/

namespace OMA.DiracOne
open SimpleGraph

variable {V : Type} [Fintype V]

open Classical in
/-- Degree of a vertex with classical decidability. -/
private noncomputable def dg (H : SimpleGraph V) (z : V) : ℕ :=
  (Finset.univ.filter (H.Adj z)).card

private lemma q2 (S : Finset ℕ) (h : (S.filter (· < 5)).card < 5) :
    ∃ c, c < 5 ∧ c ∉ S := by
  by_contra hc
  push Not at hc
  have : Finset.range 5 ⊆ S.filter (· < 5) := by
    intro c z48
    rw [Finset.mem_range] at z48
    exact Finset.mem_filter.mpr ⟨hc c z48, z48⟩
  have := Finset.card_le_card this
  simp at this
  omega
private lemma q3 {H : SimpleGraph V} (z : V) [DecidablePred (H.Adj z)] :
    dg H z = (Finset.univ.filter (H.Adj z)).card := by
  unfold dg; congr 1; ext; simp

private lemma q4 {W : Type} {H : SimpleGraph W} {P Q : Set W}
    {a b : P} (p : (H.induce P).Walk a b) (hQ : ∀ v ∈ p.support, v.1 ∈ Q) :
    (H.induce Q).Reachable ⟨a.1, hQ a (Walk.start_mem_support p)⟩
      ⟨b.1, hQ b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy z87 ih =>
    have hx : x.1 ∈ Q := hQ x (by simp)
    have hy : y.1 ∈ Q := hQ y (by simp)
    exact Reachable.trans (Adj.reachable (show (H.induce Q).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy))
      (ih fun v hv => hQ v (by simp [hv]))

/-- Reverse-distance greedy `5`-colouring of a connected subset `T` towards root `r ∈ T`,
extending any proper colouring `c₀` on `V \ T` to all of `V \ {r}`. -/
private lemma q5 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    ∀ (n : ℕ) (T : Finset V), T.card = n → ∀ (hr : r ∈ T),
      (∀ v (hv : v ∈ T), (G.induce (T : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩) →
      (∀ v ∈ T, v ≠ r → dg G v ≤ 5) →
      ∀ c₀ : V → ℕ, (∀ u ∉ T, ∀ v ∉ T, G.Adj u v → c₀ u ≠ c₀ v) →
      ∃ c : V → ℕ,
        (∀ v ∉ T, c v = c₀ v) ∧
        (∀ v ∈ T, v ≠ r → c v < 5) ∧
        (∀ u v, G.Adj u v → u ≠ r → v ≠ r → c u ≠ c v) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T z7 hr hreach z51 c₀ z37
  by_cases hall : ∀ w ∈ T, w = r
  · refine ⟨c₀, fun _ _ => rfl, fun v hv z38 => absurd (hall v hv) z38, ?_⟩
    intro u v z0 z104 z58
    have hu : u ∉ T := fun h => z104 (hall u h)
    have hv : v ∉ T := fun h => z58 (hall v h)
    exact z37 u hu v hv z0
  push Not at hall
  obtain ⟨w₀, hw₀T, hw₀ne⟩ := hall
  set GT := G.induce (T : Set V) with hGT
  have z32 : ∀ v (hv : v ∈ T), ∃ k, ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = k := by
    intro v hv
    obtain ⟨p⟩ := hreach v hv
    exact ⟨p.length, p, rfl⟩
  let distT : V → ℕ := fun v => if hv : v ∈ T then Nat.find (z32 v hv) else 0
  have z4 : ∀ v (hv : v ∈ T), ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = distT v := by
    intro v hv; simp only [distT, dif_pos hv]; exact Nat.find_spec (z32 v hv)
  have z9 : ∀ v (hv : v ∈ T) (p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩), distT v ≤ p.length := by
    intro v hv p; simp only [distT, dif_pos hv]; exact Nat.find_min' (z32 v hv) ⟨p, rfl⟩
  have z41 : distT r = 0 :=
    Nat.eq_zero_of_le_zero (z9 r hr Walk.nil)
  have z23 : ∀ v (hv : v ∈ T), v ≠ r → 1 ≤ distT v := by
    intro v hv z38
    obtain ⟨p, hp⟩ := z4 v hv
    cases p with
    | nil => exact absurd rfl z38
    | cons _ _ => simp only [Walk.length_cons] at hp; omega
  obtain ⟨u, huT, humax⟩ := Finset.exists_max_image T distT ⟨r, hr⟩
  have z83 : 1 ≤ distT u := (z23 w₀ hw₀T hw₀ne).trans (humax w₀ hw₀T)
  have z33 : u ≠ r := fun h => by rw [h, z41] at z83; omega
  set T' := T.erase u with hT'
  have hr' : r ∈ T' := Finset.mem_erase.mpr ⟨z33.symm, hr⟩
  have z49 : T'.card < n := by
    rw [← z7, hT', Finset.card_erase_of_mem huT]
    have z86 : 0 < T.card := Finset.card_pos.mpr ⟨u, huT⟩
    omega
  -- `u` has a neighbour in `T'`, obtained from the last step of a shortest walk `r → u`.
  have z70 : ∃ w ∈ T', G.Adj u w := by
    obtain ⟨pu, _⟩ := z4 u huT
    cases pu.reverse with
    | nil => exact absurd rfl z33
    | @cons _ w _ z45 _ =>
      have z107 : w.1 ≠ u := (G.ne_of_adj z45).symm
      exact ⟨w.1, Finset.mem_erase.mpr ⟨z107, w.2⟩, z45⟩
  -- Every `v ∈ T'` remains reachable from `r` inside `G[T']`.
  have z43 : ∀ v (hv : v ∈ T'), (G.induce (T' : Set V)).Reachable ⟨r, hr'⟩ ⟨v, hv⟩ := by
    intro v z10
    have z27 : v ∈ T := Finset.mem_of_mem_erase z10
    have z15 : v ≠ u := (Finset.mem_erase.mp z10).1
    obtain ⟨pv, hpv⟩ := z4 v z27
    have z54 : ⟨u, huT⟩ ∉ pv.support := by
      intro z5
      have z67 := Walk.take_spec pv z5
      have z85 := congrArg Walk.length z67
      rw [Walk.length_append] at z85
      have z74 : 1 ≤ (pv.dropUntil ⟨u, huT⟩ z5).length := by
        cases pv.dropUntil ⟨u, huT⟩ z5 with
        | nil => exact absurd rfl z15
        | cons _ _ => simp
      have z84 : distT u ≤ (pv.takeUntil ⟨u, huT⟩ z5).length :=
        z9 u huT (pv.takeUntil ⟨u, huT⟩ z5)
      have z100 : distT v ≤ distT u := humax v z27
      omega
    have hQ : ∀ x ∈ pv.support, x.1 ∈ (T' : Set V) := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, x.2⟩
      intro z111
      have z110 : x = ⟨u, huT⟩ := Subtype.ext z111
      exact z54 (z110 ▸ hx)
    exact q4 pv hQ
  -- Colour `u` avoiding already-coloured neighbours in `V \ T`.
  obtain ⟨w, hwT', huw⟩ := z70
  have z106 : w ∈ T := Finset.mem_of_mem_erase hwT'
  set Nout := Finset.univ.filter (fun v => G.Adj u v ∧ v ∉ T) with hNout
  have z61 : Nout.card ≤ 4 := by
    have z1 : Nout ⊆ (Finset.univ.filter (G.Adj u)).erase w := by
      intro v hv
      simp only [hNout, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hv.2 (h ▸ z106), hv.1⟩
    have z75 : w ∈ Finset.univ.filter (G.Adj u) := by simp [huw]
    have h1 := Finset.card_le_card z1
    rw [Finset.card_erase_of_mem z75] at h1
    have hd := z51 u huT z33
    rw [q3] at hd
    have z86 : 1 ≤ (Finset.univ.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨w, z75⟩
    omega
  set Forb := Nout.image c₀ with hForb
  have z16 : (Forb.filter (· < 5)).card < 5 := by
    have h1 := (Finset.card_filter_le Forb (· < 5)).trans (Finset.card_image_le (s := Nout) (f := c₀))
    omega
  obtain ⟨z19, hcol5, hcol_not⟩ := q2 Forb z16
  have z2 : ∀ v, v ∉ T → G.Adj u v → z19 ≠ c₀ v := by
    intro v hv z0 h
    exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hNout, z0, hv], h.symm⟩)
  let c₁ : V → ℕ := Function.update c₀ u z19
  have z97 : ∀ a ∉ T', ∀ b ∉ T', G.Adj a b → c₁ a ≠ c₁ b := by
    intro a ha b hb z12
    have z90 : a = u ∨ a ∉ T := by
      by_cases h : a = u
      · exact Or.inl h
      · exact Or.inr (fun hT => ha (Finset.mem_erase.mpr ⟨h, hT⟩))
    have z94 : b = u ∨ b ∉ T := by
      by_cases h : b = u
      · exact Or.inl h
      · exact Or.inr (fun hT => hb (Finset.mem_erase.mpr ⟨h, hT⟩))
    rcases z90 with rfl | haT <;> rcases z94 with rfl | z36
    · exact absurd z12 (G.loopless.irrefl _)
    · have z47 : b ≠ a := fun h => z36 (h ▸ huT)
      simp only [c₁, Function.update_self, Function.update_of_ne z47]
      exact z2 b z36 z12
    · have z46 : a ≠ b := fun h => haT (h ▸ huT)
      simp only [c₁, Function.update_self, Function.update_of_ne z46]
      exact (z2 a haT z12.symm).symm
    · have z46 : a ≠ u := fun h => haT (h ▸ huT)
      have z47 : b ≠ u := fun h => z36 (h ▸ huT)
      simp only [c₁, Function.update_of_ne z46, Function.update_of_ne z47]
      exact z37 a haT b z36 z12
  obtain ⟨c, hc_out, hc_lt, hc_prop⟩ := ih T'.card z49 T' rfl hr' z43
    (fun v hv => z51 v (Finset.mem_of_mem_erase hv)) c₁ z97
  refine ⟨c, ?_, ?_, hc_prop⟩
  · intro v hv
    have z15 : v ≠ u := fun h => hv (h ▸ huT)
    have z10 : v ∉ T' := fun h => hv (Finset.mem_of_mem_erase h)
    rw [hc_out v z10]
    dsimp only [c₁]
    rw [Function.update_of_ne z15]
  · intro v hv z58
    by_cases z15 : v = u
    · subst z15
      have z57 : v ∉ T' := Finset.notMem_erase v T
      rw [hc_out v z57]
      dsimp only [c₁]
      rw [Function.update_self]
      exact hcol5
    · exact hc_lt v (Finset.mem_erase.mpr ⟨z15, hv⟩) z58

/-- A proper cut-component pair `(c, C)` of a graph `H`: `c ∉ C`, `C` is a nonempty proper
union of components of `H - c` (in fact connected), with no edges between `C` and `W \ (C ∪ {c})`. -/
private def IsCutComp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (c : W) (C : Finset W) : Prop :=
  c ∉ C ∧ C.Nonempty ∧ ((Finset.univ.erase c) \ C).Nonempty ∧
  (∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C ∨ v = c)

/-- If `c` is a cut-vertex of `H` and `u₀ ≠ c`, the connected component of `u₀` in `H - c`
forms a cut-component pair `(c, C)` with `u₀ ∈ C`. -/
private lemma q6 {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (c : W) (hcut : ¬ (H.induce {w | w ≠ c}).Connected)
    (u₀ : W) (hu₀ : u₀ ≠ c) :
    ∃ C : Finset W, IsCutComp H c C ∧ u₀ ∈ C ∧
      ∀ v, v ∈ C ↔ ∃ hv : v ≠ c, (H.induce {w | w ≠ c}).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩ := by
  classical
  set Hc := H.induce {w : W | w ≠ c} with hHc
  have z38 : Nonempty {w : W | w ≠ c} := ⟨⟨u₀, hu₀⟩⟩
  have z31 : ∃ w₀ : {w : W | w ≠ c}, ¬ Hc.Reachable ⟨u₀, hu₀⟩ w₀ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).symm.trans (hall b)⟩
  obtain ⟨⟨w₀, hw₀⟩, hw₀_not⟩ := z31
  let C : Finset W := Finset.univ.filter (fun v => ∃ hv : v ≠ c, Hc.Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩)
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
  · exact ⟨u₀, by simp [C, hu₀]⟩
  · refine ⟨w₀, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw₀, Finset.mem_univ _⟩, ?_⟩⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨_, hr⟩; exact hw₀_not hr
  · intro u hu v z0
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨z76, hreach_u⟩ := hu
    by_cases hvc : v = c
    · exact Or.inr hvc
    · refine Or.inl ?_
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hvc, hreach_u.trans (Adj.reachable (show Hc.Adj ⟨u, z76⟩ ⟨v, hvc⟩ from z0))⟩
  · simp [C, hu₀]
  · intro v; simp [C]

/-- Minimal cut-component lemma (Lovász): if `(c, C)` is a cut-component pair of connected `H`
with no cut-component pair `(c', C')` having `C' ⊂ C`, then no vertex of `C` is a cut-vertex of `H`. -/
private lemma q7 {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) {c : W} {C : Finset W}
    (z14 : IsCutComp H c C)
    (hmin : ∀ c' C', IsCutComp H c' C' → ¬ (C' ⊂ C)) :
    ∀ x ∈ C, (H.induce {w | w ≠ x}).Connected := by
  classical
  intro x z3
  by_contra hcut
  have hcx : c ≠ x := fun h => z14.1 (h ▸ z3)
  set Hx := H.induce {w : W | w ≠ x} with hHx
  -- Every vertex `w ∉ C` reaches `c` in `H - x`.
  have z17 : ∀ w (hw : w ∉ C), Hx.Reachable ⟨w, fun h => hw (h ▸ z3)⟩ ⟨c, hcx⟩ := by
    intro w hw
    have z89 : ∀ a d (p : H.Walk a d) (hd : d = c) (ha : a ∉ C),
        Hx.Reachable ⟨a, fun h => ha (h ▸ z3)⟩ ⟨c, hcx⟩ := by
      intro a d p
      induction p with
      | nil =>
        intro hd ha
        subst hd
        exact Reachable.refl _
      | @cons a b d z12 z87 ih =>
        intro hd ha
        by_cases hac : a = c
        · subst hac; exact Reachable.refl _
        · have hb : b ∉ C := by
            intro z95
            rcases z14.2.2.2 b z95 a z12.symm with z91 | rfl
            · exact ha z91
            · exact hac rfl
          have z69 : Hx.Adj ⟨a, fun h => ha (h ▸ z3)⟩ ⟨b, fun h => hb (h ▸ z3)⟩ := z12
          exact (Adj.reachable z69).trans (ih hd hb)
    obtain ⟨p⟩ := hconn w c
    exact z89 w c p rfl hw
  -- Since `H - x` is disconnected, some `u₀ ≠ x` cannot reach `c` in `H - x`.
  have z114 : Nonempty {w : W | w ≠ x} := ⟨⟨c, hcx⟩⟩
  have z31 : ∃ u₀ : {w : W | w ≠ x}, ¬ Hx.Reachable u₀ ⟨c, hcx⟩ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).trans (hall b).symm⟩
  obtain ⟨⟨u₀, hu₀⟩, hu₀_not⟩ := z31
  obtain ⟨C', hC', _, hC'_iff⟩ := q6 x hcut u₀ hu₀
  have z1 : C' ⊆ C := by
    intro w hw
    by_contra hwC
    obtain ⟨z116, hreach_u₀w⟩ := (hC'_iff w).mp hw
    exact hu₀_not (hreach_u₀w.trans (z17 w hwC))
  have z68 : C' ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨z1, fun z98 => hC'.1 (z98 ▸ z3)⟩
  exact hmin x C' hC' z68


/-- Precolour nonadjacent vertices `x,z` alike and finish towards their common neighbour `y`.
Only vertices other than `x` need a degree bound. -/
private lemma q8 [DecidableEq V] (G : SimpleGraph V) (x y z : V)
    (hxz : x ≠ z) (hyx : G.Adj y x) (hyz : G.Adj y z) (hnot_adj : ¬ G.Adj x z)
    (hconn_xz : (G.induce {v | v ≠ x ∧ v ≠ z}).Connected)
    (hmax : ∀ v, v ≠ x → dg G v ≤ 5) : G.Colorable 5 := by
  classical
  set T : Finset V := (Finset.univ.erase x).erase z with hT
  have z34 : y ≠ x := G.ne_of_adj hyx
  have z59 : y ≠ z := G.ne_of_adj hyz
  have hyT : y ∈ T := Finset.mem_erase.mpr ⟨z59, Finset.mem_erase.mpr ⟨z34, Finset.mem_univ _⟩⟩
  have z35 : (T : Set V) = {v : V | v ≠ x ∧ v ≠ z} := by
    ext v; simp [hT]
  have z44 : ∀ v (hv : v ∈ T), (G.induce (T : Set V)).Reachable ⟨y, hyT⟩ ⟨v, hv⟩ := by
    intro v hv
    have z10 : v ≠ x ∧ v ≠ z := by
      have h1 : v ∈ (T : Set V) := hv
      rw [z35] at h1; exact h1
    have z112 : y ≠ x ∧ y ≠ z := ⟨z34, z59⟩
    obtain ⟨p⟩ := hconn_xz ⟨y, z112⟩ ⟨v, z10⟩
    have hQ : ∀ t ∈ p.support, t.1 ∈ (T : Set V) := fun t _ => by
      rw [z35]; exact t.2
    exact q4 p hQ
  have z37 : ∀ u ∉ T, ∀ v ∉ T, G.Adj u v → (0 : ℕ) ≠ 0 := by
    intro u hu v hv z0
    exfalso
    have z57 : u = x ∨ u = z := by
      by_contra h; push Not at h
      exact hu (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
    have z10 : v = x ∨ v = z := by
      by_contra h; push Not at h
      exact hv (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
    rcases z57 with rfl | rfl <;> rcases z10 with rfl | rfl
    · exact G.loopless.irrefl _ z0
    · exact hnot_adj z0
    · exact hnot_adj z0.symm
    · exact G.loopless.irrefl _ z0
  obtain ⟨c, hc_out, hc_lt, hc_prop⟩ := q5 G y T.card T rfl hyT z44
    (fun v hv _ => hmax v (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1) (fun _ => 0) z37
  have z109 : x ∉ T := by simp [hT]
  have z113 : z ∉ T := by simp [hT]
  have hcx : c x = 0 := hc_out x z109
  have z96 : c z = 0 := hc_out z z113
  set Ny := Finset.univ.filter (G.Adj y) with hNy
  have z42 : (Ny.erase z).image c = Ny.image c := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (Finset.erase_subset z Ny)
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
      by_cases hvz : v = z
      · subst hvz
        exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxz, by simp [hNy, hyx]⟩,
          hcx.trans z96.symm⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvz, hv⟩, rfl⟩
  have z65 : ((Ny.image c).filter (· < 5)).card < 5 := by
    have h1 : ((Ny.image c).filter (· < 5)).card ≤ ((Ny.erase z).image c).card := by
      rw [← z42]; exact Finset.card_filter_le _ _
    have h2 := h1.trans (Finset.card_image_le (s := Ny.erase z) (f := c))
    have z101 : z ∈ Ny := by simp [hNy, hyz]
    rw [Finset.card_erase_of_mem z101] at h2
    have h5 := hmax y z34; rw [q3, ← hNy] at h5
    omega
  obtain ⟨z19, hcol5, hcol_not⟩ := q2 (Ny.image c) z65
  have z2 : ∀ v, G.Adj y v → z19 ≠ c v := by
    intro v hv h
    exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hNy, hv], h.symm⟩)
  let f := Function.update c y z19
  suffices hh : (∀ v, f v < 5) ∧ (∀ u v, G.Adj u v → f u ≠ f v) by
    exact ⟨Coloring.mk (fun v => ⟨f v, hh.1 v⟩) (fun h eq => hh.2 _ _ h (congrArg Fin.val eq))⟩
  dsimp only [f]
  constructor
  · intro v
    by_cases hvy : v = y
    · subst hvy; simp [hcol5]
    · simp only [Function.update_of_ne hvy]
      by_cases z27 : v ∈ T
      · exact hc_lt v z27 hvy
      · rw [hc_out v z27]; omega
  · intro u v z0
    by_cases hu : u = y <;> by_cases hv : v = y
    · subst hu; subst hv; exact absurd z0 (G.loopless.irrefl _)
    · subst hu; simp only [Function.update_self, Function.update_of_ne hv]; exact z2 v z0
    · subst hv; simp only [Function.update_self, Function.update_of_ne hu]
      exact (z2 u z0.symm).symm
    · simp only [Function.update_of_ne hu, Function.update_of_ne hv]
      exact hc_prop u v z0 hu hv

/-- A graph with a cut vertex has two disjoint minimal ends. -/
private lemma q9 {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (z6 : H.Connected) (hex_pair : ∃ p : W × Finset W, IsCutComp H p.1 p.2) :
    ∃ c₁ C₁ c₂ C₂, IsCutComp H c₁ C₁ ∧ IsCutComp H c₂ C₂ ∧ Disjoint C₁ C₂ ∧
      (∀ x ∈ C₁, (H.induce {w | w ≠ x}).Connected) ∧
      (∀ x ∈ C₂, (H.induce {w | w ≠ x}).Connected) := by
  classical
  let Pairs1 : Finset (W × Finset W) := Finset.univ.filter (fun p => IsCutComp H p.1 p.2)
  have z62 : Pairs1.Nonempty := by
    obtain ⟨p, hp⟩ := hex_pair
    exact ⟨p, by simp [Pairs1, hp]⟩
  obtain ⟨⟨c₁, C₁⟩, hP1mem, hP1min⟩ := Finset.exists_min_image Pairs1 (fun p => p.2.card) z62
  simp only [Pairs1, Finset.mem_filter, Finset.mem_univ, true_and] at hP1mem
  have z20 : ∀ x ∈ C₁, (H.induce {w | w ≠ x}).Connected :=
    q7 z6 hP1mem fun c' C' z30 z39 => by
      have z5 : (c', C') ∈ Pairs1 := by simp [Pairs1, z30]
      have z53 := hP1min (c', C') z5
      have z99 := Finset.card_lt_card z39
      dsimp only at z53; omega
  -- Pick a second cut-component pair `(c₂, C₂)` disjoint from `C₁` of minimum cardinality.
  have z40 : ¬ (H.induce {w : W | w ≠ c₁}).Connected := by
    intro z50
    obtain ⟨u₁, hu₁⟩ := hP1mem.2.1
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hw₁
    have z72 : u₁ ≠ c₁ := fun h => hP1mem.1 (h ▸ hu₁)
    obtain ⟨p⟩ := z50 ⟨u₁, z72⟩ ⟨w₁, hw₁.1⟩
    have z8 : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
        x.1 ∈ C₁ → y.1 ∈ C₁ := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' y' _ hxy _ ih =>
        intro z3
        rcases hP1mem.2.2.2 x'.1 z3 y'.1 hxy with z28 | z29
        · exact ih z28
        · exact absurd z29 y'.2
    exact hw₁.2 (z8 _ _ p hu₁)
  let Pairs2 : Finset (W × Finset W) :=
    Finset.univ.filter (fun p => IsCutComp H p.1 p.2 ∧ Disjoint p.2 C₁)
  have z63 : Pairs2.Nonempty := by
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hw₁
    obtain ⟨C₀, hC₀, _, hC₀_iff⟩ := q6 c₁ z40 w₁ hw₁.1
    have z64 : Disjoint C₀ C₁ := by
      rw [Finset.disjoint_left]
      intro u z102 z103
      obtain ⟨z76, hreach⟩ := (hC₀_iff u).mp z102
      obtain ⟨p⟩ := hreach.symm
      have z8 : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
          x.1 ∈ C₁ → y.1 ∈ C₁ := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x' y' _ hxy _ ih =>
          intro z3
          rcases hP1mem.2.2.2 x'.1 z3 y'.1 hxy with z28 | z29
          · exact ih z28
          · exact absurd z29 y'.2
      exact hw₁.2 (z8 _ _ p z103)
    exact ⟨(c₁, C₀), by simp [Pairs2, hC₀, z64]⟩
  obtain ⟨⟨c₂, C₂⟩, hP2mem, hP2min⟩ := Finset.exists_min_image Pairs2 (fun p => p.2.card) z63
  simp only [Pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at hP2mem
  obtain ⟨z21, hdisj21⟩ := hP2mem
  have z22 : ∀ z ∈ C₂, (H.induce {w | w ≠ z}).Connected :=
    q7 z6 z21 fun c' C' z30 z39 => by
      have z52 : Disjoint C' C₁ := Finset.disjoint_of_subset_left z39.subset hdisj21
      have z5 : (c', C') ∈ Pairs2 := by simp [Pairs2, z30, z52]
      have z53 := hP2min (c', C') z5
      have z99 := Finset.card_lt_card z39
      dsimp only at z53; omega
  exact ⟨_, _, _, _, hP1mem, z21, hdisj21.symm, z20, z22⟩
private lemma q10 (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = dg G v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, q3]


end OMA.DiracOne


namespace OMA.DiracOne
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma q11 (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (hmax : ∀ v, v ≠ a → G.degree v ≤ 5) (hn : ¬ G.Colorable 5)
    (x y : {w : V // w ≠ a})
    (hx : ((G.induce {v | v ≠ a}).induce {w | w ≠ x}).Connected)
    (hxy : G.Adj x.1 y.1) (hay : G.Adj a y.1) : G.Adj a x.1 := by
  classical
  by_contra hax
  let W := {w : V // w ≠ a}
  let H := G.induce {v : V | v ≠ a}
  let D := {w : W | w ≠ x}
  let T := {v : V | v ≠ a ∧ v ≠ x.1}
  let f : H.induce D →g G.induce T := {
    toFun := fun w => ⟨w.1.1, w.1.2, fun h => w.2 (Subtype.ext h)⟩
    map_rel' := fun h => h }
  have hf : Function.Surjective f := by
    intro w
    exact ⟨⟨⟨w.1, w.2.1⟩, fun h => w.2.2 (congrArg Subtype.val h)⟩, rfl⟩
  apply hn
  apply q8 G a y.1 x.1 x.2.symm hay.symm hxy.symm hax
  · exact hx.map f hf
  · intro v hv
    rw [← q10]
    exact hmax v hv

omit [DecidableEq V] in
/-- Two disjoint minimal ends in the deletion of the exceptional vertex need
at least eight of its neighbours. -/
private lemma q12 (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (ha : G.degree a < 8) (hlow : ∀ v, v ≠ a → G.degree v = 5)
    (z7 : 7 ≤ Fintype.card V) (hn : ¬ G.Colorable 5)
    (h2conn : ∀ v : V, (G.induce {w : V | w ≠ v}).Connected)
    (hapos : 0 < G.degree a) : G.IsUniversal a := by
  classical
  let W := {v : V // v ≠ a}
  let H : SimpleGraph W := G.induce {v | v ≠ a}
  have z6 : H.Connected := h2conn a
  let A (w : W) := G.Adj a w.1
  have z60 (x y : W) (hx : (H.induce {w | w ≠ x}).Connected)
      (hxy : H.Adj x y) (hy : A y) : A x :=
    q11 G a (fun v hv => (hlow v hv).le) hn x y hx hxy hy
  by_cases hall : ∀ x : W, (H.induce {w | w ≠ x}).Connected
  · obtain ⟨r, hr⟩ := Finset.card_pos.mp (hapos : 0 < (G.neighborFinset a).card)
    have z73 : G.Adj a r := by simpa using hr
    let r' : W := ⟨r, z73.ne.symm⟩
    intro v z93
    obtain ⟨p⟩ := z6 r' ⟨v, z93.symm⟩
    have z88 {x y : W} (p : H.Walk x y) : A x → A y := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hx => ih (z60 _ _ (hall _) h.symm hx)
    exact z88 p z73
  · exfalso
    push Not at hall
    obtain ⟨b, hb⟩ := hall
    have z56 : ∃ u : W, u ≠ b := by
      by_contra h
      push Not at h
      have z1 : (Finset.univ : Finset V) ⊆ {a, b.1} := by
        intro v _
        by_cases hv : v = a
        · simp [hv]
        · have e := congrArg Subtype.val (h ⟨v, hv⟩)
          simpa using (show v = a ∨ v = b.1 from Or.inr e)
      have := (Finset.card_le_card z1).trans Finset.card_le_two
      rw [Finset.card_univ] at this
      omega
    obtain ⟨u, hu⟩ := z56
    obtain ⟨C₀, hC₀, _, _⟩ := q6 b hb u hu
    obtain ⟨c₁, C₁, c₂, C₂, h₁, h₂, hd, hn₁, hn₂⟩ :=
      q9 H z6 ⟨(b, C₀), hC₀⟩
    have z24 : ∀ c C, IsCutComp H c C → ∃ u ∈ C, G.Adj a u.1 := by
      intro c C z14
      by_contra hno
      push Not at hno
      obtain ⟨u₀, hu₀⟩ := z14.2.1
      have z71 : u₀.1 ≠ c.1 := fun h => z14.1 (Subtype.ext h ▸ hu₀)
      have z82 : a ≠ c.1 := c.2.symm
      obtain ⟨p⟩ := (h2conn c.1) ⟨u₀.1, z71⟩ ⟨a, z82⟩
      have z8 : ∀ x y : {v : V | v ≠ c.1}, (G.induce {v : V | v ≠ c.1}).Walk x y →
          (∃ hxa : x.1 ≠ a, (⟨x.1, hxa⟩ : W) ∈ C) →
          (∃ hya : y.1 ≠ a, (⟨y.1, hya⟩ : W) ∈ C) := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x' y' _ hxy _ ih =>
          rintro ⟨hxa, z3⟩
          have hya : y'.1 ≠ a := fun h => by
            apply hno ⟨x'.1, hxa⟩ z3
            have hz : G.Adj y'.1 x'.1 := hxy.symm
            simpa only [h] using hz
          have z81 : H.Adj ⟨x'.1, hxa⟩ ⟨y'.1, hya⟩ := hxy
          rcases z14.2.2.2 _ z3 _ z81 with z28 | z29
          · exact ih ⟨hya, z28⟩
          · exact absurd (congrArg Subtype.val z29) y'.2
      obtain ⟨z92, _⟩ := z8 _ _ p ⟨u₀.2, hu₀⟩
      exact z92 rfl
    have z13 {c : W} {C : Finset W} (hC : IsCutComp H c C)
        (hnC : ∀ x ∈ C, (H.induce {w | w ≠ x}).Connected) : ∀ x ∈ C, A x := by
      intro x hx
      by_contra hxA
      let S := C.filter fun w => ¬ A w
      have z108 : x ∈ S := Finset.mem_filter.mpr ⟨hx, hxA⟩
      have z1 : S ⊆ C := Finset.filter_subset _ _
      have hS : IsCutComp H c S := by
        refine ⟨fun h => hC.1 (z1 h), ⟨x, z108⟩, ?_, ?_⟩
        · obtain ⟨w, hw⟩ := hC.2.2.1
          exact ⟨w, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
            fun h => (Finset.mem_sdiff.mp hw).2 (z1 h)⟩⟩
        · intro z hz y z80
          obtain ⟨z79, hzA⟩ := Finset.mem_filter.mp hz
          rcases hC.2.2.2 z z79 y z80 with hy | hy
          · exact Or.inl (Finset.mem_filter.mpr ⟨hy, fun h => hzA (z60 z y (hnC z z79) z80 h)⟩)
          · exact Or.inr hy
      obtain ⟨w, hw, haw⟩ := z24 c S hS
      exact (Finset.mem_filter.mp hw).2 haw
    have z11 {c : W} {C : Finset W} (hC : IsCutComp H c C) : 4 ≤ C.card := by
      obtain ⟨w, hw⟩ := hC.2.1
      let S := insert a (insert c.1 (C.image Subtype.val))
      have z105 : w.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hw))
      have z1 : G.neighborFinset w.1 ⊆ S.erase w.1 := by
        intro z hz
        have z77 := (G.mem_neighborFinset _ _).mp hz
        refine Finset.mem_erase.mpr ⟨z77.ne.symm, ?_⟩
        by_cases hza : z = a
        · exact hza ▸ Finset.mem_insert_self _ _
        · obtain h | h := hC.2.2.2 w hw ⟨z, hza⟩ z77
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
          · exact Finset.mem_insert_of_mem ((congrArg Subtype.val h) ▸ Finset.mem_insert_self _ _)
      have h₁ := Finset.card_le_card z1
      rw [card_neighborFinset_eq_degree, hlow w.1 w.2, Finset.card_erase_of_mem z105] at h₁
      have h₂ := Finset.card_insert_le a (insert c.1 (C.image Subtype.val))
      have h₃ := Finset.card_insert_le c.1 (C.image Subtype.val)
      have h₄ := Finset.card_image_le (s := C) (f := Subtype.val)
      dsimp only [S] at h₁
      omega
    have hs : ((C₁ ∪ C₂).image Subtype.val) ⊆ G.neighborFinset a := by
      rintro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      apply (G.mem_neighborFinset _ _).mpr
      rcases Finset.mem_union.mp hx with hx | hx
      · exact z13 h₁ hn₁ x hx
      · exact z13 h₂ hn₂ x hx
    have z66 := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_union_of_disjoint hd,
      card_neighborFinset_eq_degree] at z66
    have := z11 h₁
    have := z11 h₂
    omega
end OMA.DiracOne


namespace OMA.DiracOne
open SimpleGraph

variable {V : Type} [Fintype V]

/-- On seven vertices the two ends of a missing edge are twins when both
have degree five. Any colouring with one end removed extends to the other. -/
private lemma q13 (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (ha : G.degree a = 6) (hlow : ∀ v, v ≠ a → G.degree v = 5)
    (huniv : G.IsUniversal a) (hn : ¬ G.Colorable 5)
    (hcrit : ∀ v : V, (G.induce {w : V | w ≠ v}).Colorable 5) : False := by
  classical
  have z115 := (G.degree_eq_card_sub_one a).mpr huniv
  have z7 : Fintype.card V = 7 := by omega
  obtain ⟨x, hax⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset a).card by
    rw [card_neighborFinset_eq_degree, ha]; decide)
  have hxa := ((G.mem_neighborFinset _ _).mp hax).ne.symm
  have z55 : ¬ G.IsUniversal x := by
    intro hx
    have := (G.degree_eq_card_sub_one x).mpr hx
    rw [hlow x hxa, z7] at this
    contradiction
  change ¬ (∀ ⦃y : V⦄, x ≠ y → G.Adj x y) at z55
  push Not at z55
  obtain ⟨y, hxy, hmiss⟩ := z55
  have hya : y ≠ a := fun e => hmiss (e ▸ (huniv hxa.symm).symm)
  let S := (Finset.univ.erase x).erase y
  have z1 : G.neighborFinset y ⊆ S := by
    intro w hw
    have z78 := (G.mem_neighborFinset _ _).mp hw
    exact Finset.mem_erase.mpr ⟨z78.ne.symm,
      Finset.mem_erase.mpr ⟨fun e => hmiss (e ▸ z78.symm), Finset.mem_univ _⟩⟩
  have hS : G.neighborFinset y = S := by
    apply Finset.eq_of_subset_of_card_le z1
    have hy : y ∈ (Finset.univ.erase x : Finset V) := by simp [hxy.symm]
    rw [card_neighborFinset_eq_degree, hlow y hya]
    simp [S, Finset.card_erase_of_mem hy, z7]
  have z26 (v : V) (hxv : G.Adj x v) : G.Adj y v := by
    apply (G.mem_neighborFinset _ _).mp
    rw [hS]
    exact Finset.mem_erase.mpr ⟨fun e => hmiss (e ▸ hxv),
      Finset.mem_erase.mpr ⟨hxv.ne.symm, Finset.mem_univ _⟩⟩
  let f (v : V) : {w : V // w ≠ x} := if h : v = x then ⟨y, hxy.symm⟩ else ⟨v, h⟩
  apply hn
  apply Colorable.of_hom (G' := G.induce {w : V | w ≠ x}) (n := 5) ?_ (hcrit x)
  refine ⟨f, ?_⟩
  intro u v z0
  change G.Adj (f u).1 (f v).1
  by_cases hu : u = x <;> by_cases hv : v = x
  · exact (z0.ne (hu.trans hv.symm)).elim
  · subst u; simpa [f, hv] using z26 v z0
  · subst v; simpa [f, hu] using (z26 u z0.symm).symm
  · simpa [f, hu, hv] using z0

private lemma q14 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v, 5 ≤ G.degree v) (hs : ∑ v, (G.degree v - 5) = 1) :
    ∃ a : V, G.degree a = 6 ∧ ∀ v, v ≠ a → G.degree v = 5 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, 0 < G.degree a - 5 := by
    by_contra h
    push Not at h
    have z18 : ∀ v, G.degree v - 5 = 0 := fun v => Nat.eq_zero_of_le_zero (h v)
    simp [z18] at hs
  have z25 := Finset.add_sum_erase (Finset.univ : Finset V)
    (fun v => G.degree v - 5) (Finset.mem_univ a)
  change (G.degree a - 5) + _ = _ at z25
  rw [hs] at z25
  have z18 : ∑ v ∈ Finset.univ.erase a, (G.degree v - 5) = 0 := by omega
  refine ⟨a, by omega, ?_⟩
  intro v hv
  have := Finset.sum_eq_zero_iff.mp z18 v (by simp [hv])
  have := hmin v
  omega
end OMA.DiracOne

open OMA.DiracOne in
theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1.H2 := by
  intro V _ _ G _ z2 hn z0 z4 hs
  obtain ⟨a, ha, hlow⟩ := q14 G z4 hs
  have z1 := OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.two_connected_of_critical
    G (by omega) hn z0
  have z3 := q12 G a (by omega) hlow z2 hn z1 (by omega)
  exact q13 G a ha hlow z3 hn z0
