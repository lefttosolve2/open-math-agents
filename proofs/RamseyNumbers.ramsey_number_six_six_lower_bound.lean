import FormalConjectures.Wikipedia.RamseyNumbers

/-! Kalbfleisch's 101-vertex Paley graph. Adjacency is stored as a bit mask
of the nonzero quadratic residues. An exhaustive p2 only extends a clique
by larger p4 adjacent to all those already chosen. Credit: @Deldor14. -/
open SimpleGraph Finset
private def p1 (x y : Fin 101) : Bool :=
  Nat.testBit 1550432784880709368503235994226 ((y : ZMod 101) - x).val

private def P : SimpleGraph (Fin 101) where
  Adj x y := p1 x y = true
  symm := by
    have h : ∀ x y : Fin 101, p1 x y = p1 y x := by decide +kernel
    constructor
    intro x y hx; rwa [← h]
  loopless := ⟨by
    intro x
    have h : ∀ y : Fin 101, p1 y y = false := by decide +kernel
    simp [h]⟩

private def p2 {V : Type*} [LinearOrder V] (adj : V → V → Bool) :
    ℕ → List V → Bool
  | 0, _ => true
  | n+1, L => L.any fun u => p2 adj n (L.filter fun v => decide (u < v) && adj u v)

private lemma p3 {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (adj : V → V → Bool) (hadj : ∀ ⦃u v⦄, G.Adj u v → adj u v = true)
    {n : ℕ} {s : Finset V} {L : List V} (hs : G.IsNClique n s) (hL : ∀ x ∈ s, x ∈ L) :
    p2 adj n L = true := by
  induction n generalizing s L with
  | zero => rfl
  | succ n ih =>
    have hne : s.Nonempty := card_pos.mp (hs.card_eq ▸ Nat.succ_pos _)
    let u := s.min' hne
    have hu : u ∈ s := s.min'_mem hne
    apply List.any_eq_true.mpr
    refine ⟨u, hL u hu, ih (s := s.erase u) (by simpa using hs.erase_of_mem hu) ?_⟩
    intro x hx
    obtain ⟨hxne,hxs⟩ := mem_erase.mp hx
    have hux : u < x := lt_of_le_of_ne (s.min'_le x hxs) hxne.symm
    exact List.mem_filter.mpr ⟨hL x hxs, by simp [hux,hadj (hs.isClique hu hxs hxne.symm)]⟩

private def p4 : List (Fin 101) := List.finRange 101

private def p5 (u v : Fin 101) : Bool := decide (u ≠ v) && !(p1 u v)
private def p6 (v : Fin 101) : Fin 101 ↪ Fin 101 :=
  (Equiv.addRight (-(v : ZMod 101))).toEmbedding

private lemma p7 (v : Fin 101) : p6 v v = 0 := by
  change (v : ZMod 101) + -v = 0
  simp

private lemma p8 (a u v : Fin 101) : p1 (p6 a u) (p6 a v) = p1 u v := by
  have hd : (p6 a v : ZMod 101) - p6 a u = (v : ZMod 101) - u := by
    change (v : ZMod 101) + -a - (u + -a) = v - u
    abel
  simp only [p1, hd]

private lemma p9 (G : SimpleGraph (Fin 101)) (adj : Fin 101 → Fin 101 → Bool)
    (hadj : ∀ ⦃u v⦄, G.Adj u v → adj u v = true)
    (hshift : ∀ a u v, G.Adj u v → G.Adj (p6 a u) (p6 a v))
    (test : p2 adj 5 (p4.filter (adj 0)) = false) : G.CliqueFree 6 := by
  intro s hs
  have hne : s.Nonempty := card_pos.mp (hs.card_eq ▸ (by decide : 0 < 6))
  obtain ⟨v,hv⟩ := hne
  let t := s.map (p6 v)
  have ht : G.IsNClique 6 t := by
    refine ⟨?_, (card_map _).trans hs.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact hshift _ _ _ (hs.isClique hi hj (fun h => hxy (congrArg _ h)))
  have hz : (0 : Fin 101) ∈ t := mem_map.mpr ⟨v,hv,p7 v⟩
  have hcheck := p3 G adj hadj (n := 5) (s := t.erase 0)
    (L := p4.filter (adj 0)) (ht.erase_of_mem hz) (by
      intro x hx
      obtain ⟨h0,htx⟩ := mem_erase.mp hx
      exact List.mem_filter.mpr ⟨by simp [p4], hadj (ht.isClique hz htx h0.symm)⟩)
  rw [test] at hcheck
  contradiction

set_option maxRecDepth 4096 in
private lemma p10 : p2 p1 5 (p4.filter (p1 0)) = false := by decide +kernel
set_option maxRecDepth 4096 in
private lemma p11 : p2 p5 5 (p4.filter (p5 0)) = false := by decide +kernel

theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_six_six_lower_bound := by
  refine ⟨P, p9 P p1 (fun {_ _} h => h) ?_ p10,
    p9 Pᶜ p5 ?_ ?_ p11⟩
  · intro a u v h
    change p1 (p6 a u) (p6 a v) = true
    rwa [p8]
  · intro u v h
    have hn : ¬ p1 u v = true := h.2
    simp [p5, h.1, Bool.eq_false_iff.mpr hn]
  · intro a u v h
    refine ⟨fun e => h.1 ((p6 a).injective e),?_⟩
    change ¬ p1 (p6 a u) (p6 a v) = true
    rw [p8]
    exact h.2
