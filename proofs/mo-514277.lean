import OMAStatements.S_mo_514277

open OMA.S_mo_514277
open scoped BigOperators

/-- Two vertices are adjacent exactly when they are distinct and nonconsecutive on the cycle. -/
private def cycleComplement : SimpleGraph (Fin 9) where
  Adj x y := x ≠ y ∧ x + 1 ≠ y ∧ y + 1 ≠ x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel cycleComplement.Adj := fun x y => by
  change Decidable (x ≠ y ∧ x + 1 ≠ y ∧ y + 1 ≠ x)
  infer_instance

private abbrev augmented := cycleComplement ⊔ SimpleGraph.edge (8 : Fin 9) 0

private instance : DecidableRel augmented.Adj := fun x y =>
  decidable_of_iff
    (cycleComplement.Adj x y ∨ (x = 8 ∧ y = 0 ∨ x = 0 ∧ y = 8) ∧ x ≠ y)
    (by rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj])

private theorem cycleRotation (a x y : Fin 9) :
    cycleComplement.Adj (x + a) (y + a) ↔ cycleComplement.Adj x y := by
  change (x + a ≠ y + a ∧ x + a + 1 ≠ y + a ∧ y + a + 1 ≠ x + a) ↔ (x ≠ y ∧ x + 1 ≠ y ∧ y + 1 ≠ x)
  rw [add_right_comm x a 1, add_right_comm y a 1]
  simp

private theorem independentTriple :
    ∀ x y z : Fin 9, x ≠ y → x ≠ z → y ≠ z →
      ¬ cycleComplement.Adj x y → ¬ cycleComplement.Adj x z → cycleComplement.Adj y z := by
  intro x
  fin_cases x <;> decide +kernel

private theorem chromaticLower : (4 : ℕ∞) < cycleComplement.chromaticNumber := by
  apply lt_of_not_ge
  intro h
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp h
  let fiber (j : Fin 4) := Finset.univ.filter fun v : Fin 9 => C v = j
  have hsize (j : Fin 4) : (fiber j).card ≤ 2 := by
    by_contra! h'
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h'
    have hx' : C x = j := (Finset.mem_filter.mp hx).2
    have hy' : C y = j := (Finset.mem_filter.mp hy).2
    have hz' : C z = j := (Finset.mem_filter.mp hz).2
    have hxy' : ¬ cycleComplement.Adj x y := fun e => C.valid e (hx'.trans hy'.symm)
    have hxz' : ¬ cycleComplement.Adj x z := fun e => C.valid e (hx'.trans hz'.symm)
    exact C.valid (independentTriple x y z hxy hxz hyz hxy' hxz') (hy'.trans hz'.symm)
  have hsum : (∑ j : Fin 4, (fiber j).card) = 9 := by
    simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ
      (fun v : Fin 9 => C v)
  have hbound : (∑ j : Fin 4, (fiber j).card) ≤ ∑ _ : Fin 4, 2 :=
    Finset.sum_le_sum fun j _ => hsize j
  simp at hbound
  omega

private def pathColor (u : Fin 9) : Fin 4 :=
  ⟨((u.val - 1) / 2) % 4, Nat.mod_lt _ (by decide)⟩

private theorem pathColorValid :
    ∀ x y : Fin 9, x ≠ 0 → y ≠ 0 → cycleComplement.Adj x y → pathColor x ≠ pathColor y := by
  decide +kernel

private theorem deletionColorable (v : Fin 9) :
    (cycleComplement.induce {u : Fin 9 | u ≠ v}).Colorable 4 := by
  refine ⟨SimpleGraph.Coloring.mk (fun u => pathColor (u.val + -v)) ?_⟩
  intro x y he
  apply pathColorValid
  · intro hx
    exact x.property (by simpa [add_assoc] using congrArg (fun z : Fin 9 => z + v) hx)
  · intro hy
    exact y.property (by simpa [add_assoc] using congrArg (fun z : Fin 9 => z + v) hy)
  · exact (cycleRotation (-v) x.val y.val).2 he

private theorem minorFromCliques {G : SimpleGraph (Fin 9)} {k : ℕ}
    (branch : Fin k → Finset (Fin 9))
    (hn : ∀ i, ∃ x : Fin 9, x ∈ branch i)
    (hc : ∀ i x y, x ∈ branch i → y ∈ branch i → x ≠ y → G.Adj x y)
    (hd : ∀ i j, i ≠ j → ∀ x ∈ branch i, x ∉ branch j)
    (he : ∀ i j, i ≠ j → ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y) :
    k ∈ cliqueMinorOrders G := by
  refine ⟨branch, ?_, fun i j hij => ⟨Finset.disjoint_left.mpr (hd i j hij), he i j hij⟩⟩
  intro i
  obtain ⟨x, hx⟩ := hn i
  refine {preconnected := ?_, nonempty := ⟨⟨x, hx⟩⟩}
  intro u v
  by_cases huv : u = v
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr
      (hc i u.val v.val u.property v.property (fun eq => huv (Subtype.ext eq))))

-- Adding the edge between 8 and 0 lets the same minor include a seventh branch at 0.
private def branchesSix : Fin 6 → Finset (Fin 9) := ![{2}, {4}, {6}, {8}, {1, 5}, {3, 7}]

private def branchesSeven : Fin 7 → Finset (Fin 9) := ![{0}, {2}, {4}, {6}, {8}, {1, 5}, {3, 7}]

set_option maxHeartbeats 1200000 in
private theorem sixMinor : 6 ∈ cliqueMinorOrders cycleComplement :=
  minorFromCliques branchesSix (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1200000 in
private theorem sevenMinor : 7 ∈ cliqueMinorOrders augmented :=
  minorFromCliques branchesSeven (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem mapMinor {G H : SimpleGraph (Fin 9)} {k : ℕ} (r : Fin 9 ↪ Fin 9)
    (hr : ∀ x y, G.Adj x y → H.Adj (r x) (r y)) (hk : k ∈ cliqueMinorOrders G) :
    k ∈ cliqueMinorOrders H := by
  obtain ⟨B, hB, hpair⟩ := hk
  refine ⟨fun i => (B i).map r, ?_, ?_⟩
  · intro i
    let F : G.induce (B i : Set (Fin 9)) →g H.induce ((B i).map r : Set (Fin 9)) :=
      ⟨fun x => ⟨r x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩,
        fun {x y} h => hr x.val y.val h⟩
    apply (hB i).map F
    intro y
    obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · intro i j hij
    obtain ⟨hd, x, hx, y, hy, hxy⟩ := hpair i j hij
    refine ⟨(Finset.disjoint_map r).mpr hd, r x, Finset.mem_map_of_mem r hx,
      r y, Finset.mem_map_of_mem r hy, hr x y hxy⟩

private theorem rotatedSeven (a : Fin 9) :
    7 ∈ cliqueMinorOrders (cycleComplement ⊔ SimpleGraph.edge (8 + a) a) := by
  let r : Fin 9 ↪ Fin 9 := ⟨fun x => x + a, fun _ _ h => add_right_cancel h⟩
  apply mapMinor r _ sevenMinor
  intro x y h
  simp only [augmented, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h ⊢
  change cycleComplement.Adj (x + a) (y + a) ∨
    (x + a = 8 + a ∧ y + a = a ∨ x + a = a ∧ y + a = 8 + a) ∧ x + a ≠ y + a
  rw [cycleRotation]
  rcases h with h | ⟨h | h, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨Or.inl ⟨by rw [h.1], by rw [h.2, zero_add]⟩,
      fun eq => hn (add_right_cancel eq)⟩
  · exact Or.inr ⟨Or.inr ⟨by rw [h.1, zero_add], by rw [h.2]⟩,
      fun eq => hn (add_right_cancel eq)⟩

-- Every cyclic successor of a clique vertex lies outside the clique.
private theorem cliqueBound (S : Finset (Fin 9))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → cycleComplement.Adj x y) : S.card ≤ 4 := by
  have hnext : ∀ x : Fin 9, x ≠ x + 1 := by decide
  have hmap : S.card ≤ Sᶜ.card := by
    refine Finset.card_le_card_of_injOn (fun x => x + 1) ?_ (fun _ _ _ _ h => add_right_cancel h)
    intro x hx
    apply Finset.mem_compl.mpr
    intro hy
    exact (hS x hx (x + 1) hy (hnext x)).2.1 rfl
  have hcard : S.card + Sᶜ.card = 9 := by
    simpa only [Fintype.card_fin] using Finset.card_add_card_compl S
  omega

private theorem minorBound (k : ℕ) (hk : k ∈ cliqueMinorOrders cycleComplement) : k ≤ 6 := by
  classical
  obtain ⟨B, hc, hp⟩ := hk
  have hn (i : Fin k) : (B i).Nonempty := by
    obtain ⟨x⟩ := (hc i).nonempty
    exact ⟨x.val, x.property⟩
  let x (i : Fin k) := (hn i).choose
  have hx (i : Fin k) : x i ∈ B i := (hn i).choose_spec
  have hi : Function.Injective x := by
    intro i j hij
    by_contra h
    exact (Finset.disjoint_left.mp (hp i j h).1) (hx i) (hij ▸ hx j)
  -- The singleton branches form a clique, and all other branches use at least two vertices.
  let S := (Finset.univ : Finset (Fin k)).filter (fun i => (B i).card = 1)
  have hs : S.card ≤ 4 := by
    rw [← Finset.card_image_of_injective S hi]
    apply cliqueBound
    intro a ha b hb hab
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hb
    have hB (l : Fin k) (hl : l ∈ S) : B l = {x l} :=
      Finset.card_eq_one.mp ((Finset.mem_filter.mp hl).2) |>.elim fun w hw => by
        have hmem := hx l
        rw [hw, Finset.mem_singleton] at hmem
        rw [hw, hmem]
    obtain ⟨a, ha, b, hb, hab⟩ := (hp i j (fun e => hab (congrArg x e))).2
    rw [hB i hiS, Finset.mem_singleton] at ha
    rw [hB j hjS, Finset.mem_singleton] at hb
    simpa [ha, hb] using hab
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint B :=
    fun i _ j _ hij => (hp i j hij).1
  have htotal : (∑ i : Fin k, (B i).card) ≤ 9 := by
    rw [← Finset.card_biUnion hdisj]
    simpa using Finset.card_le_univ ((Finset.univ : Finset (Fin k)).biUnion B)
  have hpart : S.card + Sᶜ.card = k := by
    simpa only [Fintype.card_fin] using Finset.card_add_card_compl S
  have hsumS : (∑ i ∈ S, (B i).card) = S.card :=
    (Finset.sum_const_nat fun i hi => (Finset.mem_filter.mp hi).2).trans (Nat.mul_one _)
  have hsumRest : Sᶜ.card * 2 ≤ ∑ i ∈ Sᶜ, (B i).card := by
    calc
      Sᶜ.card * 2 = ∑ _ ∈ Sᶜ, 2 := by simp
      _ ≤ ∑ i ∈ Sᶜ, (B i).card := by
        apply Finset.sum_le_sum
        intro i hi
        have h0 := Finset.card_pos.mpr (hn i)
        have h1 : (B i).card ≠ 1 := by simpa [S] using hi
        omega
  have hsplit :
      (∑ i ∈ S, (B i).card) + (∑ i ∈ Sᶜ, (B i).card) = ∑ i : Fin k, (B i).card :=
    Finset.sum_add_sum_compl S (fun i => (B i).card)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_514277.main := by
  refine ⟨9, 6, cycleComplement, ⟨0, 1, by decide, by decide⟩, ?_,
    ⟨sixMinor, fun k hk => minorBound k hk⟩, ?_⟩
  · intro v
    exact (deletionColorable v).chromaticNumber_le.trans_lt chromaticLower
  · intro u v huv he
    refine ⟨7, ?_, by decide⟩
    change ¬ (u ≠ v ∧ u + 1 ≠ v ∧ v + 1 ≠ u) at he
    by_cases h : u + 1 = v
    · have e : 8 + v = u := by rw [← h, ← add_assoc, add_comm 8 u, add_assoc]; simp
      simpa [e] using rotatedSeven v
    · have h' : v + 1 = u := by by_contra hn; exact he ⟨huv, h, hn⟩
      have e : 8 + u = v := by rw [← h', ← add_assoc, add_comm 8 v, add_assoc]; simp
      rw [SimpleGraph.edge_comm]
      simpa [e] using rotatedSeven u
