import OMAStatements.S_mo_261072
import Mathlib

namespace OMA.P261072

open OMA.S_mo_261072

variable {V : Type}

/-- The cut graph: the edges of `G` with exactly one end in `B`. -/
def cutGraph (G : SimpleGraph V) (B : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ B ↔ y ∉ B)
  symm := ⟨fun x y h => by
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1.symm, by tauto⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

lemma cut_adj (G : SimpleGraph V) (B : Set V) (x y : V) :
    (cutGraph G B).Adj x y ↔ G.Adj x y ∧ (x ∈ B ↔ y ∉ B) := Iff.rfl

lemma cut_le (G : SimpleGraph V) (B : Set V) : cutGraph G B ≤ G :=
  fun x y h => ((cut_adj G B x y).mp h).1

/-- Along a walk in the cut graph the side alternates. -/
lemma parity (G : SimpleGraph V) (B : Set V) :
    ∀ {x y : V} (w : (cutGraph G B).Walk x y), ((x ∈ B ↔ y ∈ B) ↔ Even w.length)
  | _, _, .nil => by simp
  | _, _, .cons h w => by
    have ih := parity G B w
    have h2 := ((cut_adj G B _ _).mp h).2
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    tauto

/-- A cut edge is never monochromatic. -/
lemma not_mono_of_cut (G : SimpleGraph V) (B : Set V) (x y : V) (hxy : x ∈ B ↔ y ∉ B) :
    s(x, y) ∉ mono G B := by
  rintro ⟨-, a, b, hab, hm⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- In a bipartition with the fewest monochromatic edges, the ends of a monochromatic edge
are connected by cut edges. -/
lemma reach_of_min [Fintype V] (G : SimpleGraph V) (B : Set V)
    (hmin : ∀ B' : Set V, (mono G B).ncard ≤ (mono G B').ncard)
    (a b : V) (hab : G.Adj a b) (hm : a ∈ B ↔ b ∈ B) : (cutGraph G B).Reachable a b := by
  classical
  by_contra hnr
  set R : Set V := {x | (cutGraph G B).Reachable a x} with hR
  have cross : ∀ x y, G.Adj x y → x ∈ R → y ∉ R → (x ∈ B ↔ y ∈ B) := by
    intro x y hxy hx hy
    by_contra hc
    have hcut : (cutGraph G B).Adj x y := (cut_adj G B x y).mpr ⟨hxy, by tauto⟩
    exact hy (SimpleGraph.Reachable.trans hx hcut.reachable)
  set B' : Set V := symmDiff B R with hB'
  have memB' : ∀ x, (x ∈ B' ↔ (x ∈ B ↔ x ∉ R)) := by
    intro x
    rw [hB', Set.mem_symmDiff]
    tauto
  have hsub : mono G B' ⊆ mono G B := by
    rintro e ⟨he, x, y, rfl, hxy⟩
    refine ⟨he, x, y, rfl, ?_⟩
    have hadj : G.Adj x y := (SimpleGraph.mem_edgeSet G).mp he
    have hx' := memB' x
    have hy' := memB' y
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · tauto
    · exact cross x y hadj hx hy
    · exact (cross y x hadj.symm hy hx).symm
    · tauto
  have heB : s(a, b) ∈ mono G B := ⟨(SimpleGraph.mem_edgeSet G).mpr hab, a, b, rfl, hm⟩
  have heB' : s(a, b) ∉ mono G B' := by
    rintro ⟨-, a', b', hab', hm'⟩
    have haR : a ∈ R := SimpleGraph.Reachable.refl a
    have hbR : b ∉ R := hnr
    have ha' := memB' a
    have hb' := memB' b
    rcases Sym2.eq_iff.mp hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hlt : (mono G B').ncard < (mono G B).ncard :=
    Set.ncard_lt_ncard ⟨hsub, fun h => heB' (h heB)⟩ (Set.toFinite _)
  exact absurd (hmin B') (by omega)

/-- Each monochromatic edge of a minimal bipartition lies in an odd cycle whose only
monochromatic edge it is. -/
lemma odd_cycle_of_mono [Fintype V] (G : SimpleGraph V) (B : Set V)
    (hmin : ∀ B' : Set V, (mono G B).ncard ≤ (mono G B').ncard) (e : Sym2 V)
    (he : e ∈ mono G B) :
    ∃ S ∈ oddCycles G, e ∈ S ∧ ∀ e' ∈ S, e' ∈ mono G B → e' = e := by
  classical
  obtain ⟨hE, a, b, rfl, hm⟩ := he
  have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp hE
  obtain ⟨w⟩ := reach_of_min G B hmin a b hab hm
  set q := w.bypass with hq
  have hqp : q.IsPath := SimpleGraph.Walk.bypass_isPath w
  have hev : Even q.length := (parity G B q).mp hm
  set p := q.mapLe (cut_le G B) with hp
  have hpp : p.IsPath := hqp.mapLe (cut_le G B)
  have hpe : p.edges = q.edges := SimpleGraph.Walk.edges_mapLe_eq_edges _ _
  have hpl : p.length = q.length := SimpleGraph.Walk.length_mapLe _ _
  have hcutedges : ∀ e' ∈ p.edges, e' ∉ mono G B := by
    intro e' he'
    rw [hpe] at he'
    have hE' := SimpleGraph.Walk.edges_subset_edgeSet q he'
    induction e' using Sym2.ind with
    | h x y =>
      have hxy : (cutGraph G B).Adj x y := (SimpleGraph.mem_edgeSet _).mp hE'
      exact not_mono_of_cut G B x y ((cut_adj G B x y).mp hxy).2
  have hnot : s(b, a) ∉ p.edges := by
    intro h
    apply hcutedges _ h
    rw [Sym2.eq_swap]
    exact ⟨hE, a, b, rfl, hm⟩
  set c := SimpleGraph.Walk.cons hab.symm p with hc
  have hcyc : c.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff p hab.symm).mpr ⟨hpp, hnot⟩
  have hodd : Odd c.length := by
    rw [hc, SimpleGraph.Walk.length_cons, hpl]
    exact hev.add_one
  refine ⟨{e | e ∈ c.edges}, ⟨b, c, hcyc, hodd, rfl⟩, ?_, ?_⟩
  · show s(a, b) ∈ c.edges
    rw [hc, SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
    exact List.mem_cons_self
  · intro e' he' hme'
    have he'' : e' ∈ c.edges := he'
    rw [hc, SimpleGraph.Walk.edges_cons, List.mem_cons] at he''
    rcases he'' with h | h
    · rw [h, Sym2.eq_swap]
    · exact absurd hme' (hcutedges e' h)

end OMA.P261072

open OMA.P261072 OMA.S_mo_261072 in
theorem OMA.solution : type_of% @OMA.S_mo_261072.main := by
  intro V _ G
  classical
  obtain ⟨B, -, hB⟩ := Finset.exists_min_image (Finset.univ : Finset (Set V))
    (fun B => (mono G B).ncard) Finset.univ_nonempty
  have hmin : ∀ B' : Set V, (mono G B).ncard ≤ (mono G B').ncard :=
    fun B' => hB B' (Finset.mem_univ _)
  refine ⟨B, ?_⟩
  have key := fun e (he : e ∈ mono G B) => odd_cycle_of_mono G B hmin e he
  let f : Sym2 V → Set (Sym2 V) := fun e =>
    if he : e ∈ mono G B then Classical.choose (key e he) else ∅
  have hf : ∀ e ∈ mono G B, f e ∈ oddCycles G ∧ e ∈ f e ∧ ∀ e' ∈ f e, e' ∈ mono G B → e' = e := by
    intro e he
    have hs := Classical.choose_spec (key e he)
    simp only [f, dif_pos he]
    exact ⟨hs.1, hs.2.1, hs.2.2⟩
  apply Set.ncard_le_ncard_of_injOn f (fun e he => (hf e he).1) _ (Set.toFinite _)
  intro e1 he1 e2 he2 h12
  have h1 := (hf e1 he1).2.1
  rw [h12] at h1
  exact (hf e2 he2).2.2 e1 h1 he1
