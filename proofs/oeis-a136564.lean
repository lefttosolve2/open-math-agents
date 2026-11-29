import OMAStatements.S_oeis_a136564

namespace OMA.S_oeis_a136564

open scoped Sym2

private lemma edgeWitness (A : RawComponent) (e : (skeleton A.arc).edgeSet) :
    ∃ i, s((A.arc i).1, (A.arc i).2) = e.val := by
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  intro x y h
  obtain ⟨_, i, hi | hi⟩ := (SimpleGraph.mem_edgeSet (G := skeleton A.arc)).mp h
  · exact ⟨i, by rw [hi]⟩
  · exact ⟨i, by rw [hi]; exact Sym2.eq_swap⟩

private lemma rawVertexBound (A : RawComponent) : A.v ≤ A.m + 1 := by
  classical
  choose f hf using edgeWitness A
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [← hf x, ← hf y, h]
  have h := Nat.card_le_card_of_injective f hinj
  have hc := A.connected.card_vert_le_card_edgeSet_add_one
  simp at h hc
  omega

private def singleArc : Fin 1 → Fin 2 × Fin 2 := fun _ => (0, 1)

private def singleRaw : RawComponent where
  v := 2
  m := 1
  arc := singleArc
  connected := by
    have h : skeleton singleArc = ⊤ := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [skeleton, singleArc]
    rw [h]
    exact SimpleGraph.connected_top
  positive := by decide

private def single : Component := Quotient.mk componentSetoid singleRaw

private lemma eq_single (A : RawComponent) (hv : A.v = 2) (hm : A.m = 1) :
    (Quotient.mk componentSetoid A : Component) = single := by
  let e := finCongr hv
  let f := finCongr hm
  let i := f.symm 0
  have hi (j : Fin A.m) : j = i := by
    apply f.injective
    have h : f j = (0 : Fin 1) := Subsingleton.elim _ _
    simpa [i] using h
  have hne : (A.arc i).1 ≠ (A.arc i).2 := by
    intro he
    have hbot : skeleton A.arc = ⊥ := by
      ext x y
      constructor
      · rintro ⟨hxy, j, h | h⟩ <;>
          have hh : (A.arc j).1 = (A.arc j).2 := hi j ▸ he
        · rw [h] at hh
          exact (hxy hh).elim
        · rw [h] at hh
          exact (hxy hh.symm).elim
      · exact False.elim
    have hc := A.connected
    rw [hbot] at hc
    have hsub := SimpleGraph.preconnected_bot_iff_subsingleton.mp hc.preconnected
    have h01 : e.symm 0 = e.symm 1 := hsub.elim _ _
    exact (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective h01)
  let ev := e.trans (Equiv.swap (e (A.arc i).1) 0)
  have h₀ : ev (A.arc i).1 = 0 := Equiv.swap_apply_left _ _
  have h₁ : ev (A.arc i).2 = 1 := by
    have h : ev (A.arc i).2 ≠ 0 := by
      rw [← h₀]
      exact fun hh => hne (ev.injective hh).symm
    generalize ev (A.arc i).2 = z at *
    fin_cases z <;> first | contradiction | rfl
  apply Quotient.sound
  change Iso A singleRaw
  refine ⟨ev, f, fun j => ?_⟩
  rw [hi j]
  exact Prod.ext h₀ h₁

private lemma otherComponentBound (c : Component) (h : c ≠ single) :
    2 * numVertices c ≤ 3 * numArcs c := by
  induction c using Quotient.inductionOn with
  | _ A =>
    change 2 * A.v ≤ 3 * A.m
    have hv := rawVertexBound A
    have hm := A.positive
    by_contra! hh
    exact h (eq_single A (by omega) (by omega))

private lemma arcsCons (c : Component) (g : Digraph) :
    arcs (c ::ₘ g) = numArcs c + arcs g := by simp [arcs]

private lemma verticesCons (c : Component) (g : Digraph) :
    vertices (c ::ₘ g) = numVertices c + vertices g := by simp [vertices]

private lemma otherGraphBound (g : Digraph) (h : single ∉ g) :
    2 * vertices g ≤ 3 * arcs g := by
  induction g using Multiset.induction_on with
  | empty => simp [vertices, arcs]
  | cons c g ih =>
    rw [Multiset.mem_cons, not_or] at h
    rw [arcsCons, verticesCons]
    have hc := otherComponentBound c (Ne.symm h.1)
    have hg := ih h.2
    omega

private lemma countStep (n k : ℕ) (h : 2 * k ≤ n) :
    graphCount n (2 * n - k) = graphCount (n + 1) (2 * (n + 1) - k) := by
  classical
  have ha : numArcs single = 1 := rfl
  have hv : numVertices single = 2 := rfl
  let f : {g : Digraph // arcs g = n ∧ vertices g = 2*n-k} →
      {g : Digraph // arcs g = n+1 ∧ vertices g = 2*(n+1)-k} :=
    fun g => ⟨single ::ₘ g.val, by
      rw [arcsCons, verticesCons, ha, hv, g.property.1, g.property.2]
      constructor <;> omega⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro a b hab
    apply Subtype.ext
    exact (Multiset.cons_inj_right single).mp (congrArg Subtype.val hab)
  · rintro ⟨g, hg, vg⟩
    have hs : single ∈ g := by
      by_contra hn
      have hb := otherGraphBound g hn
      omega
    obtain ⟨g', rfl⟩ := Multiset.exists_cons_of_mem hs
    rw [arcsCons, ha] at hg
    rw [verticesCons, hv] at vg
    exact ⟨⟨g', by constructor <;> omega⟩, rfl⟩

private lemma zeroCount : graphCount 0 0 = 1 := by
  let e : {g : Digraph // arcs g = 0 ∧ vertices g = 0} ≃ Unit :=
    Equiv.ofBijective (fun _ => ()) ⟨?_, fun _ => ⟨⟨0, rfl, rfl⟩, rfl⟩⟩
  · simpa [graphCount] using Nat.card_congr e
  · suffices H : ∀ g : Digraph, arcs g = 0 → g = 0 by
      intro a b _
      exact Subtype.ext ((H a.val a.property.1).trans (H b.val b.property.1).symm)
    intro g hg
    cases g using Multiset.induction_on with
    | empty => rfl
    | cons c g =>
      rw [arcsCons] at hg
      have hc : 0 < numArcs c := Quotient.inductionOn c fun A => A.positive
      omega

end OMA.S_oeis_a136564

open OMA.S_oeis_a136564 in
theorem OMA.solution : type_of% @OMA.S_oeis_a136564.main := by
  intro n k hpos hn
  clear hpos
  have h : graphCount n (2*n-k) = graphCount (2*k) (2*(2*k)-k) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (countStep n k hn).symm.trans ih
  rw [h, a144047]
  split
  · subst k
    exact zeroCount
  · congr 1
    omega
