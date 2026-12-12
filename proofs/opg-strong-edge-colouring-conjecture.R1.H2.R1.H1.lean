import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1_H2_R1

-- Step opg-strong-edge-colouring-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction opg-strong-edge-colouring-conjecture.R1.H2.R1
-- Credit: @para1lel
-- H1 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],     4 ≤ G.maxDegree →     (∃ side : V → Bool, (∀ u v : V, G.Adj u v → side u ≠ side v) ∧       ∀ v : V, side v = false → G.degree v ≤ 2) →     ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧       (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧       (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

open SimpleGraph Finset

namespace BipartiteStars

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

private def stars (x : V) := (G.neighborFinset x).biUnion fun y => G.incidenceFinset y

/-- A star at each neighbor costs at most 2Δ in total. Either there are at most two
stars, or each star has at most two edges. -/
private lemma stars_bound (side : V → Bool) (cross : ∀ u v, G.Adj u v → side u ≠ side v)
    (small : ∀ u, side u = false → G.degree u ≤ 2) (x : V) :
    (stars G x).card ≤ 2 * G.maxDegree := by
  unfold stars
  cases h : side x
  · refine (card_biUnion_le_card_mul _ _ G.maxDegree ?_).trans ?_
    · intro y _
      rw [G.card_incidenceFinset_eq_degree]
      exact G.degree_le_maxDegree y
    · rw [G.card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (small x h)
  · refine (card_biUnion_le_card_mul _ _ 2 ?_).trans ?_
    · intro y hy
      rw [G.card_incidenceFinset_eq_degree]
      exact small y (Bool.eq_false_iff.mpr fun he => cross x y
        ((G.mem_neighborFinset x y).mp hy) (h.trans he.symm))
    · rw [G.card_neighborFinset_eq_degree, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (G.degree_le_maxDegree x)

private def separated (e f : Sym2 V) : Prop :=
  ∀ x ∈ e, ∀ y ∈ f, x ≠ y ∧ ¬ G.Adj x y

/-- A shared vertex is also a neighbor of the other endpoint. Thus the same
two families of stars handle both kinds of conflict. -/
private lemma cover (bound : ∀ x : V,
    (stars G x).card ≤ 2 * G.maxDegree)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ C : Finset (Sym2 V), C.card ≤ 4 * G.maxDegree ∧
      ∀ f ∈ G.edgeSet, f ∉ C → separated G e f := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab := G.mem_edgeSet.mp he
    refine ⟨stars G a ∪ stars G b, (card_union_le _ _).trans ?_, ?_⟩
    · have ha := bound a
      have hb := bound b
      omega
    · intro f hf hout x hx y hy
      have avoid (z : V) (hz : z ∈ s(a,b)) : ¬ G.Adj z y := by
        intro hzy
        have mem : f ∈ stars G z := mem_biUnion.mpr
          ⟨y, (G.mem_neighborFinset _ _).mpr hzy, (G.mem_incidenceFinset _ _).mpr ⟨hf,hy⟩⟩
        apply hout
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact mem_union_left _ mem
        · exact mem_union_right _ mem
      refine ⟨?_, avoid x hx⟩
      rintro rfl
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact avoid b (by simp) hab.symm
      · exact avoid a (by simp) hab

private lemma greedy (bound : ∀ x : V,
    (stars G x).card ≤ 2 * G.maxDegree)
    (s : Finset (Sym2 V)) (hs : ∀ e ∈ s, e ∈ G.edgeSet) :
    ∃ c : Sym2 V → Fin (4 * G.maxDegree + 1),
      ∀ e ∈ s, ∀ f ∈ s, e ≠ f → c e = c f → separated G e f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert e s fresh ih =>
    have sub : ∀ f ∈ s, f ∈ G.edgeSet := fun f hf => hs _ (mem_insert_of_mem hf)
    obtain ⟨c, hc⟩ := ih sub
    obtain ⟨C, size, safe⟩ := cover G bound e (hs _ (mem_insert_self _ _))
    have free : ∃ a, a ∉ C.image c := by
      by_contra! h
      have le := (card_le_card (show univ ⊆ C.image c from fun a _ => h a)).trans
        (card_image_le.trans size)
      simp at le
    obtain ⟨a, ha⟩ := free
    have good (f : Sym2 V) (hf : f ∈ s) (eq : a = c f) : separated G e f := by
      apply safe f (sub f hf)
      intro h
      exact ha (eq.symm ▸ mem_image_of_mem c h)
    have ne (f : Sym2 V) (hf : f ∈ s) : f ≠ e := ne_of_mem_of_not_mem hf fresh
    refine ⟨Function.update c e a, ?_⟩
    intro f hf' g hg' hfg eq
    rcases mem_insert.mp hf' with rfl | hf <;> rcases mem_insert.mp hg' with rfl | hg
    · exact (hfg rfl).elim
    · rw [Function.update_self, Function.update_of_ne (ne g hg)] at eq
      exact good g hg eq
    · rw [Function.update_self, Function.update_of_ne (ne f hf)] at eq
      intro x hx y hy
      obtain ⟨h₁,h₂⟩ := good f hf eq.symm y hy x hx
      exact ⟨h₁.symm, fun h => h₂ h.symm⟩
    · rw [Function.update_of_ne (ne f hf), Function.update_of_ne (ne g hg)] at eq
      exact hc f hf g hg hfg eq

end BipartiteStars

open BipartiteStars

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R1.H1 := by
  classical
  rintro V _ G _ hΔ ⟨side,cross,small⟩
  obtain ⟨c, hc⟩ := greedy G (stars_bound G side cross small) G.edgeFinset
    (fun _ h => mem_edgeFinset.mp h)
  refine ⟨4 * G.maxDegree + 1, fun e => c e.val, ?_, ?_, ?_⟩
  · intro e f hne hcol
    exact hc _ (mem_edgeFinset.mpr e.property) _ (mem_edgeFinset.mpr f.property)
      (fun h => hne (Subtype.ext h)) hcol
  · intro _
    nlinarith
  · intro _
    nlinarith

