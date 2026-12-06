import OMAReductions.R_opg_linial_berge_path_partition_duality_R1
import Mathlib

/-!
Gallai–Milgram theorem (1960), following the proof of Theorem 2.5.1 in Diestel's
*Graph Theory*.

A path cover is stored as a multiset of reversed paths `(t, r)`: the list `t :: r` lists the
vertices of a path from its last vertex `t` back to its first one, so consecutive entries
`x, y` satisfy `D.Adj y x`. Let `ter L` be the set of last vertices of the cover `L`.

Claim: if `L` covers a vertex set `U` and no cover of `U` has a set of last vertices strictly
inside `ter L`, then `U` contains an independent set with at least as many vertices as `L` has
paths. Induction on `|U|`. If `ter L` is independent, take it. Otherwise there is an arc
`a → b` between the last vertices of two different paths. The path ending at `b` is not a
single vertex (else append `b` to the path ending at `a`), so let `v` precede `b` on it.
Removing `b` gives a cover of `U \ {b}` that is again minimal: a cover of `U \ {b}` with a
smaller set of last vertices could be extended by `b` (after `v`, after `a`, or as a new
single-vertex path) to a cover of `U` whose set of last vertices lies strictly inside `ter L`.
Apply the induction hypothesis.

A cover with the fewest last vertices exists (start from single vertices). This gives the
theorem. Only looplessness is used among the hypotheses of `H1`.
-/

namespace OMA.P_gallai_milgram

variable {V : Type} [DecidableEq V]

/-- Vertices of a cover. -/
def verts (L : Multiset (V × List V)) : Multiset V :=
  L.bind fun p => ((p.1 :: p.2 : List V) : Multiset V)

/-- Last vertices of the paths of a cover. -/
def ter (L : Multiset (V × List V)) : Finset V := (L.map Prod.fst).toFinset

/-- `L` covers `U` by vertex-disjoint reversed paths of `D`. -/
def IsCover (D : Digraph V) (U : Finset V) (L : Multiset (V × List V)) : Prop :=
  (∀ p ∈ L, List.IsChain (fun x y => D.Adj y x) (p.1 :: p.2)) ∧ (verts L).Nodup ∧
    ∀ v, v ∈ verts L ↔ v ∈ U

/-- Independent set. -/
def Indep (D : Digraph V) (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v

lemma verts_cons (p : V × List V) (L : Multiset (V × List V)) :
    verts (p ::ₘ L) = ((p.1 :: p.2 : List V) : Multiset V) + verts L := by
  simp [verts]

lemma coe_cons_add (b : V) (l : List V) (X : Multiset V) :
    ((b :: l : List V) : Multiset V) + X = b ::ₘ ((l : Multiset V) + X) := by
  rw [← Multiset.cons_coe, Multiset.cons_add]

lemma ter_cons (p : V × List V) (L : Multiset (V × List V)) :
    ter (p ::ₘ L) = insert p.1 (ter L) := by
  simp [ter]

lemma mem_ter {L : Multiset (V × List V)} {t : V} : t ∈ ter L ↔ ∃ p ∈ L, p.1 = t := by
  simp [ter]

lemma fst_mem_verts {L : Multiset (V × List V)} {p : V × List V} (hp : p ∈ L) :
    p.1 ∈ verts L := by
  simp only [verts, Multiset.mem_bind]
  exact ⟨p, hp, by simp⟩

lemma mem_verts_of_mem_ter {L : Multiset (V × List V)} {t : V} (ht : t ∈ ter L) :
    t ∈ verts L := by
  obtain ⟨p, hp, rfl⟩ := mem_ter.1 ht
  exact fst_mem_verts hp

lemma nodup_map_fst {L : Multiset (V × List V)} (h : (verts L).Nodup) :
    (L.map Prod.fst).Nodup := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons p L ih =>
    rw [verts_cons, Multiset.nodup_add] at h
    obtain ⟨-, h2, h3⟩ := h
    rw [Multiset.map_cons, Multiset.nodup_cons]
    refine ⟨fun hm => ?_, ih h2⟩
    obtain ⟨q, hq, hqe⟩ := Multiset.mem_map.1 hm
    have h4 : p.1 ∈ verts L := hqe ▸ fst_mem_verts hq
    exact Multiset.disjoint_left.1 h3 (by simp) h4

lemma card_ter {L : Multiset (V × List V)} (h : (verts L).Nodup) :
    (ter L).card = Multiset.card L := by
  rw [ter, Multiset.toFinset_card_of_nodup (nodup_map_fst h), Multiset.card_map]

lemma not_mem_ter_of_cons {p : V × List V} {K : Multiset (V × List V)}
    (h : (verts (p ::ₘ K)).Nodup) : p.1 ∉ ter K := by
  have h2 := nodup_map_fst h
  rw [Multiset.map_cons, Multiset.nodup_cons] at h2
  simpa [ter] using h2.1

lemma nodup_of_cons {p : V × List V} {K : Multiset (V × List V)}
    (h : (verts (p ::ₘ K)).Nodup) : (verts K).Nodup := by
  rw [verts_cons, Multiset.nodup_add] at h
  exact h.2.1

lemma insert_ssubset_insert' {X T : Finset V} {b : V} (h : X ⊂ T) (hb : b ∉ T) :
    insert b X ⊂ insert b T := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.insert_subset_insert b h.subset, fun heq => ?_⟩
  obtain ⟨t, ht, htX⟩ := Finset.exists_of_ssubset h
  have h2 : t ∈ insert b X := heq ▸ Finset.mem_insert_of_mem ht
  rcases Finset.mem_insert.1 h2 with rfl | h'
  · exact hb ht
  · exact htX h'

lemma ssubset_of_insert {X T : Finset V} {v : V} (h : insert v X ⊂ insert v T) (hX : v ∉ X)
    (hT : v ∉ T) : X ⊂ T := by
  rw [Finset.ssubset_iff_subset_ne] at h ⊢
  refine ⟨fun x hx => ?_, fun heq => h.2 (by rw [heq])⟩
  have h2 := h.1 (Finset.mem_insert_of_mem hx)
  rcases Finset.mem_insert.1 h2 with rfl | h'
  · exact absurd hx hX
  · exact h'

/-- Extending a cover of `U \ {b}` by the vertex `b`. -/
lemma extend_cover {D : Digraph V} {U : Finset V} {b : V} {L'' K : Multiset (V × List V)}
    {rest : List V} (hL'' : IsCover D (U.erase b) L'') (hbU : b ∈ U)
    (hv : verts L'' = (rest : Multiset V) + verts K)
    (hc : List.IsChain (fun x y => D.Adj y x) (b :: rest))
    (hK : ∀ p ∈ K, List.IsChain (fun x y => D.Adj y x) (p.1 :: p.2)) :
    IsCover D U ((b, rest) ::ₘ K) := by
  obtain ⟨-, hnd, hmem⟩ := hL''
  have hvb : verts ((b, rest) ::ₘ K) = b ::ₘ verts L'' := by
    rw [verts_cons, hv, coe_cons_add]
  have hbn : b ∉ verts L'' := fun h => by simpa using (hmem b).1 h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases Multiset.mem_cons.1 hp with rfl | hp
    · exact hc
    · exact hK p hp
  · rw [hvb]
    exact Multiset.nodup_cons.2 ⟨hbn, hnd⟩
  · intro x
    rw [hvb, Multiset.mem_cons, hmem, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨-, hx⟩)
      · exact hbU
      · exact hx
    · intro hx
      by_cases h : x = b
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩

lemma verts_erase {L : Multiset (V × List V)} {q : V × List V} (hq : q ∈ L) :
    verts L = ((q.1 :: q.2 : List V) : Multiset V) + verts (L.erase q) := by
  rw [← verts_cons, Multiset.cons_erase hq]

lemma ter_erase {L : Multiset (V × List V)} {q : V × List V} (hq : q ∈ L) :
    ter L = insert q.1 (ter (L.erase q)) := by
  rw [← ter_cons, Multiset.cons_erase hq]

lemma nodup_erase {L : Multiset (V × List V)} {q : V × List V} (hq : q ∈ L)
    (h : (verts L).Nodup) : (verts (q ::ₘ L.erase q)).Nodup := by
  rwa [Multiset.cons_erase hq]

/-- The induction of Diestel's proof. -/
theorem key (D : Digraph V) (hloop : ∀ v, ¬ D.Adj v v) (U : Finset V) :
    ∀ L : Multiset (V × List V), IsCover D U L →
      (∀ L', IsCover D U L' → ¬ ter L' ⊂ ter L) →
      ∃ S ⊆ U, Indep D S ∧ Multiset.card L ≤ S.card := by
  induction U using Finset.strongInduction with
  | H U ih =>
  intro L hL hmin
  have hnd := hL.2.1
  by_cases hI : Indep D (ter L)
  · exact ⟨ter L, fun t ht => (hL.2.2 t).1 (mem_verts_of_mem_ter ht), hI, (card_ter hnd).ge⟩
  simp only [Indep, not_forall, not_not] at hI
  obtain ⟨a0, ha, b0, hb, hab⟩ := hI
  obtain ⟨⟨a, r2⟩, hp2, rfl⟩ := mem_ter.1 ha
  obtain ⟨⟨b, r1⟩, hp1, rfl⟩ := mem_ter.1 hb
  dsimp only at hab
  have hab' : a ≠ b := fun h => hloop a (h ▸ hab)
  have hne : (b, r1) ≠ (a, r2) := fun h => hab' (congrArg Prod.fst h).symm
  have hp2' : (a, r2) ∈ L.erase (b, r1) := (Multiset.mem_erase_of_ne hne.symm).2 hp2
  obtain ⟨M, rfl⟩ : ∃ M, L = (b, r1) ::ₘ (a, r2) ::ₘ M :=
    ⟨_, by rw [Multiset.cons_erase hp2', Multiset.cons_erase hp1]⟩
  clear ha hb hp1 hp2 hp2'
  have hbT0 : b ∉ ter ((a, r2) ::ₘ M) := not_mem_ter_of_cons hnd
  have haM : a ∉ ter M := not_mem_ter_of_cons (nodup_of_cons hnd)
  have haT0 : a ∈ ter ((a, r2) ::ₘ M) := by
    rw [ter_cons]
    exact Finset.mem_insert_self _ _
  have hchb : List.IsChain (fun x y => D.Adj y x) (b :: r1) := hL.1 _ (Multiset.mem_cons_self _ _)
  have hcha : List.IsChain (fun x y => D.Adj y x) (a :: r2) :=
    hL.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hchM : ∀ p ∈ M, List.IsChain (fun x y => D.Adj y x) (p.1 :: p.2) := fun p hp =>
    hL.1 p (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hp))
  cases r1 with
  | nil =>
    exfalso
    have hcov : IsCover D U ((b, a :: r2) ::ₘ M) := by
      have hv : verts ((b, a :: r2) ::ₘ M) = verts ((b, []) ::ₘ (a, r2) ::ₘ M) := by
        simp only [verts_cons, coe_cons_add, Multiset.coe_nil, zero_add]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases Multiset.mem_cons.1 hp with rfl | hp
        · exact List.IsChain.cons_cons hab hcha
        · exact hchM p hp
      · rw [hv]
        exact hnd
      · intro x
        rw [hv]
        exact hL.2.2 x
    apply hmin _ hcov
    rw [ter_cons, ter_cons, ter_cons]
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.insert_subset_insert _ (Finset.subset_insert _ _), fun heq => ?_⟩
    have h1 : a ∈ insert b (insert a (ter M)) := by simp
    rw [← heq] at h1
    rcases Finset.mem_insert.1 h1 with h | h
    · exact hab' h
    · exact haM h
  | cons v r =>
    obtain ⟨hvb, hcr⟩ := List.isChain_cons_cons.1 hchb
    have hvL : verts ((b, v :: r) ::ₘ (a, r2) ::ₘ M) =
        b ::ₘ verts ((v, r) ::ₘ (a, r2) ::ₘ M) := by
      simp only [verts_cons, coe_cons_add]
    have hnd2 := hnd
    rw [hvL, Multiset.nodup_cons] at hnd2
    obtain ⟨hbL', hnd'⟩ := hnd2
    have hbU : b ∈ U := (hL.2.2 b).1 (by rw [hvL]; exact Multiset.mem_cons_self _ _)
    have hcov' : IsCover D (U.erase b) ((v, r) ::ₘ (a, r2) ::ₘ M) := by
      refine ⟨?_, hnd', ?_⟩
      · intro p hp
        rcases Multiset.mem_cons.1 hp with rfl | hp
        · exact hcr
        · exact hL.1 p (Multiset.mem_cons_of_mem hp)
      · intro x
        rw [Finset.mem_erase]
        constructor
        · intro hx
          refine ⟨fun h => hbL' (h ▸ hx), (hL.2.2 x).1 ?_⟩
          rw [hvL]
          exact Multiset.mem_cons_of_mem hx
        · rintro ⟨hxb, hxU⟩
          have h1 := (hL.2.2 x).2 hxU
          rw [hvL, Multiset.mem_cons] at h1
          exact h1.resolve_left hxb
    have hvT0 : v ∉ ter ((a, r2) ::ₘ M) := not_mem_ter_of_cons hnd'
    have hmin' : ∀ L'', IsCover D (U.erase b) L'' →
        ¬ ter L'' ⊂ ter ((v, r) ::ₘ (a, r2) ::ₘ M) := by
      intro L'' hL'' hlt
      rw [ter_cons] at hlt
      have hnd'' := hL''.2.1
      have hsubT0 : v ∉ ter L'' → ter L'' ⊆ ter ((a, r2) ::ₘ M) := fun hv x hx => by
        have h1 := hlt.subset hx
        rcases Finset.mem_insert.1 h1 with h | h
        · subst h
          exact absurd hx hv
        · exact h
      have hterL : ter ((b, v :: r) ::ₘ (a, r2) ::ₘ M) = insert b (ter ((a, r2) ::ₘ M)) :=
        ter_cons _ _
      by_cases hv : v ∈ ter L''
      · obtain ⟨q, hq, hqv⟩ := mem_ter.1 hv
        have hcov3 : IsCover D U ((b, v :: q.2) ::ₘ L''.erase q) := by
          refine extend_cover hL'' hbU ?_ (List.IsChain.cons_cons hvb (hqv ▸ hL''.1 q hq))
            (fun p hp => hL''.1 p (Multiset.mem_of_mem_erase hp))
          rw [verts_erase hq, hqv]
        apply hmin _ hcov3
        rw [ter_cons, hterL]
        refine insert_ssubset_insert' ?_ hbT0
        have hX : v ∉ ter (L''.erase q) := hqv ▸ not_mem_ter_of_cons (nodup_erase hq hnd'')
        refine ssubset_of_insert ?_ hX hvT0
        rw [ter_erase hq, hqv] at hlt
        exact hlt
      · by_cases ha'' : a ∈ ter L''
        · obtain ⟨q, hq, hqa⟩ := mem_ter.1 ha''
          have hcov3 : IsCover D U ((b, a :: q.2) ::ₘ L''.erase q) := by
            refine extend_cover hL'' hbU ?_ (List.IsChain.cons_cons hab (hqa ▸ hL''.1 q hq))
              (fun p hp => hL''.1 p (Multiset.mem_of_mem_erase hp))
            rw [verts_erase hq, hqa]
          apply hmin _ hcov3
          rw [ter_cons, hterL]
          refine insert_ssubset_insert' ?_ hbT0
          have hX : a ∉ ter (L''.erase q) := hqa ▸ not_mem_ter_of_cons (nodup_erase hq hnd'')
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => hsubT0 hv ?_, fun heq => hX (heq ▸ haT0)⟩
          rw [ter_erase hq]
          exact Finset.mem_insert_of_mem hx
        · have hcov3 : IsCover D U ((b, []) ::ₘ L'') :=
            extend_cover (K := L'') (rest := []) hL'' hbU (by simp) (List.IsChain.singleton b) hL''.1
          apply hmin _ hcov3
          rw [ter_cons, hterL]
          refine insert_ssubset_insert' ?_ hbT0
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨hsubT0 hv, fun heq => ha'' (heq ▸ haT0)⟩
    obtain ⟨S, hSU, hSI, hcard⟩ := ih (U.erase b) (Finset.erase_ssubset hbU) _ hcov' hmin'
    refine ⟨S, hSU.trans (Finset.erase_subset _ _), hSI, ?_⟩
    simpa using hcard

/-- Gallai–Milgram, in the cover form. -/
theorem gallai_milgram [Fintype V] (D : Digraph V) (hloop : ∀ v, ¬ D.Adj v v) :
    ∃ L : Multiset (V × List V), IsCover D Finset.univ L ∧
      ∃ S : Finset V, Indep D S ∧ Multiset.card L ≤ S.card := by
  let L0 : Multiset (V × List V) := (Finset.univ : Finset V).val.map fun v => (v, [])
  have hv0 : verts L0 = (Finset.univ : Finset V).val := by
    simp only [L0, verts, Multiset.bind_map]
    exact (Multiset.bind_singleton (s := (Finset.univ : Finset V).val) id).trans (Multiset.map_id _)
  have h0 : IsCover D Finset.univ L0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hp
      exact List.IsChain.singleton v
    · rw [hv0]
      exact Finset.univ.nodup
    · intro v
      rw [hv0]
      simp
  obtain ⟨L, hL, hLmin⟩ := (measure fun L : Multiset (V × List V) => (ter L).card).wf.has_min
    {L | IsCover D Finset.univ L} ⟨L0, h0⟩
  refine ⟨L, hL, ?_⟩
  obtain ⟨S, -, hS, hcard⟩ := key D hloop Finset.univ L hL
    (fun L' hL' hlt => hLmin L' hL' (Finset.card_lt_card hlt))
  exact ⟨S, hS, hcard⟩

open OMA.S_opg_linial_berge_path_partition_duality in
/-- Conversion of a cover into the indexed form of the statement. -/
theorem to_partition [Fintype V] (D : Digraph V) (L : Multiset (V × List V))
    (hL : IsCover D Finset.univ L) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧ N = Multiset.card L := by
  obtain ⟨hch, hnd, hmem⟩ := hL
  have hLl : L = (L.toList : Multiset (V × List V)) := (Multiset.coe_toList L).symm
  have hnd2 : (L.toList.flatMap fun q => q.1 :: q.2).Nodup := by
    rw [hLl, verts, Multiset.coe_bind, Multiset.coe_nodup] at hnd
    exact hnd
  rw [List.nodup_flatMap] at hnd2
  obtain ⟨hnd_each, hpw⟩ := hnd2
  have hpw' := List.pairwise_iff_get.1 hpw
  set l := L.toList with hl
  have hlen : ∀ j : Fin l.length,
      (((l.get j).1 :: (l.get j).2).reverse).length = (l.get j).2.length + 1 := fun j => by
    simp
  have hfwnd : ∀ j : Fin l.length, (((l.get j).1 :: (l.get j).2).reverse).Nodup := fun j =>
    List.nodup_reverse.2 (hnd_each _ (List.get_mem l j))
  have hfwch : ∀ j : Fin l.length, (((l.get j).1 :: (l.get j).2).reverse).IsChain D.Adj :=
    fun j => List.isChain_reverse.2 (hch _ (Multiset.mem_toList.1 (List.get_mem l j)))
  refine ⟨l.length, fun j => (l.get j).2.length,
    fun j i => (((l.get j).1 :: (l.get j).2).reverse).get (Fin.cast (hlen j).symm i),
    ?_, ?_, Multiset.length_toList L⟩
  · intro j
    refine ⟨(List.nodup_iff_injective_get.1 (hfwnd j)).comp (Fin.cast_injective _), ?_⟩
    intro i
    have h := (hfwch j).getElem i.1 (by rw [hlen j]; exact Nat.add_lt_add_right i.2 1)
    simpa using h
  · intro v
    have hv : v ∈ verts L := (hmem v).2 (Finset.mem_univ v)
    rw [hLl, verts, Multiset.coe_bind, Multiset.mem_coe, List.mem_flatMap] at hv
    obtain ⟨q, hq, hvq⟩ := hv
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hq
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (List.mem_reverse.2 hvq)
    refine ⟨⟨j, Fin.cast (hlen j) i⟩, ?_, ?_⟩
    · simpa using hi
    · rintro ⟨j', i'⟩ hji'
      dsimp only at hji'
      have hv2 : v ∈ (l.get j').1 :: (l.get j').2 :=
        List.mem_reverse.1 (hji' ▸ List.get_mem _ _)
      have hjj : j' = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hpw' j' j h hv2 hvq
        · exact hpw' j j' h hvq hv2
      subst hjj
      have h3 := (List.nodup_iff_injective_get.1 (hfwnd j')) (hji'.trans hi.symm)
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      have h4 := congrArg Fin.val h3
      simpa using h4

end OMA.P_gallai_milgram

theorem OMA.solution : OMA.R_opg_linial_berge_path_partition_duality_R1.H1 := by
  intro V _ D hloop _ _ _
  classical
  obtain ⟨L, hL, S, hS, hcard⟩ := OMA.P_gallai_milgram.gallai_milgram D hloop
  obtain ⟨N, len, p, hp, huniq, hN⟩ := OMA.P_gallai_milgram.to_partition D L hL
  exact ⟨N, len, p, hp, huniq, S, fun u hu v hv => hS u hu v hv, hN ▸ hcard⟩
