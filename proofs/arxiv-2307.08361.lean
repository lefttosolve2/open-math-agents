import OMAStatements.S_arxiv_2307_08361

private theorem small_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (noCycle : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∃ v ∈ s, (s.filter (G.Adj v)).card ≤ n.sqrt + 1 := by
  let near (v : Fin n) := s.filter (G.Adj v)
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image s (fun u => (near u).card) hs
  let δ := (near v).card
  let second (u : Fin n) := (near u).erase v
  have disj : (↑(near v) : Set (Fin n)).PairwiseDisjoint second := by
    intro u hu w hw hne
    apply Finset.disjoint_left.mpr
    intro x hux hwx
    obtain ⟨hxv, hux⟩ := Finset.mem_erase.mp hux
    have hwx := (Finset.mem_erase.mp hwx).2
    have h := noCycle v u x w (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hux).2
      (Finset.mem_filter.mp hwx).2.symm (Finset.mem_filter.mp hw).2.symm
    exact h.elim (fun e => hxv e.symm) hne
  have lower : δ * (δ - 1) ≤ ((near v).biUnion second).card := by
    rw [Finset.card_biUnion disj]
    calc
      δ * (δ - 1) = ∑ _u ∈ near v, (δ - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
      _ ≤ ∑ u ∈ near v, (second u).card := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨hus, huv⟩ := Finset.mem_filter.mp hu
        have hnv : v ∈ near u := Finset.mem_filter.mpr ⟨hv, huv.symm⟩
        rw [show second u = (near u).erase v from rfl, Finset.card_erase_of_mem hnv]
        exact Nat.sub_le_sub_right (hmin u hus) 1
  have upper : ((near v).biUnion second).card ≤ n := by
    simpa using Finset.card_le_card
      (Finset.subset_univ ((near v).biUnion second))
  refine ⟨v, hv, ?_⟩
  change δ ≤ n.sqrt + 1
  by_contra! h
  have hδ : n.sqrt.succ ≤ δ := by omega
  have hδ' : n.sqrt.succ ≤ δ - 1 := by omega
  exact (Nat.lt_succ_sqrt n).not_ge ((Nat.mul_le_mul hδ hδ').trans (lower.trans upper))

private theorem bounded_coloring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (noCycle : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (s : Finset (Fin n)) :
    ∃ color : Fin n → Fin (n.sqrt + 2), ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → color u ≠ color v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨v, hv, degree⟩ := small_degree G noCycle s hn
      obtain ⟨oldColor, proper⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
      let forbidden := (s.filter (G.Adj v)).image oldColor
      have smaller : forbidden.card < n.sqrt + 2 :=
        lt_of_le_of_lt (Finset.card_image_le.trans degree) (by omega)
      have available : ∃ c, c ∉ forbidden := by
        by_contra! h
        have hfull := Finset.eq_univ_of_forall h
        simp [hfull] at smaller
      obtain ⟨fresh, hfresh⟩ := available
      let color (u : Fin n) := if u = v then fresh else oldColor u
      have fresh_for (u : Fin n) (hu : u ∈ s) (ha : G.Adj v u) : fresh ≠ oldColor u := by
        intro he
        exact hfresh (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, ha⟩, he.symm⟩)
      refine ⟨color, ?_⟩
      intro x hx y hy hxy
      by_cases hxv : x = v
      · subst x
        simpa [color, hxy.ne.symm] using fresh_for y hy hxy
      by_cases hyv : y = v
      · subst y
        simpa [color, hxv] using (fresh_for x hx hxy.symm).symm
      simpa [color, hxv, hyv] using
        proper x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => 0, by simp⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_08361.main := by
  intro n G h
  classical
  obtain ⟨color, proper⟩ := bounded_coloring G h Finset.univ
  let fiber (c : Fin (n.sqrt + 2)) := Finset.univ.filter (fun v => color v = c)
  obtain ⟨c, _, best⟩ := Finset.exists_max_image Finset.univ (fun i => (fiber i).card)
    ⟨0, Finset.mem_univ _⟩
  refine ⟨fiber c, ?_, ?_⟩
  · intro u hu v hv adj
    exact proper u (Finset.mem_univ _) v (Finset.mem_univ _) adj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · have sum_fibers : ∑ i, (fiber i).card = n := by
      simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ color
    have upper : n ≤ (n.sqrt + 2) * (fiber c).card := by
      calc
        n = ∑ i, (fiber i).card := sum_fibers.symm
        _ ≤ (n.sqrt + 2) * (fiber c).card := by
          simpa using Finset.sum_le_sum (s := Finset.univ) (fun i hi => best i hi)
    have up : (n : ℝ) ≤ ((n.sqrt : ℝ) + 2) * ((fiber c).card : ℝ) := by
      exact_mod_cast upper
    have hbound : (n.sqrt : ℝ) + 2 ≤ 3 + √(n : ℝ) := by
      linarith [Real.nat_sqrt_le_real_sqrt (a := n)]
    apply (div_le_iff₀ (by positivity : 0 < 3 + √(n : ℝ))).mpr
    rw [mul_comm]
    exact up.trans (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _))
