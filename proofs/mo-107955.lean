import OMAStatements.S_mo_107955

open OMA.S_mo_107955

private def preceding {α : Type} [LinearOrder α]
    (s : Finset α) (p : Equiv.Perm α) (v : α) : Finset α :=
  s.filter (fun u => p u < p v)

private def score {α : Type} [LinearOrder α]
    (k : ℕ) (s : Finset α) (p : Equiv.Perm α) (v : α) : ℚ :=
  (min k (preceding s p v).card : ℕ)

-- Sorting the images of the elements identifies their predecessor counts with their ranks.
private theorem sum_score_at_vertices {α : Type} [LinearOrder α]
    (k : ℕ) (s : Finset α) (p : Equiv.Perm α) :
    (∑ v ∈ s, score k s p v) = ∑ j ∈ Finset.range s.card, (min k j : ℕ) := by
  let t := s.map p.toEmbedding
  let o := t.orderIsoOfFin (Finset.card_map p.toEmbedding : t.card = s.card)
  let e : s ≃ Fin s.card := (Finset.equivMap (s := s) (f := p.toEmbedding)).trans o.symm.toEquiv
  have hlt (u v : s) : e u < e v ↔ p u < p v := o.symm.lt_iff_lt
  have hrank (v : s) : (preceding s p v).card = (e v : ℕ) := by
    rw [← Fin.card_Iio (e v)]
    refine Finset.card_bij (fun u hu => e ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_Iio.mpr ((hlt _ _).mpr (Finset.mem_filter.mp hu).2)
    · intro u hu w hw he
      exact congrArg Subtype.val (e.injective he)
    · intro j hj
      let u := e.symm j
      have he : e u = j := e.apply_symm_apply j
      have hmem : (u : α) ∈ preceding s p v :=
        Finset.mem_filter.mpr ⟨u.2, (hlt u v).mp (he.symm ▸ Finset.mem_Iio.mp hj)⟩
      exact ⟨u, hmem, he⟩
  rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  calc
    (∑ v ∈ s, score k s p v) = ∑ v : s, score k s p v := by
      simpa using (Finset.sum_attach s (fun v => score k s p v)).symm
    _ = ∑ j : Fin s.card, ((min k (j : ℕ) : ℕ) : ℚ) := by
      apply Fintype.sum_equiv e
      intro v
      rw [score, hrank v]

-- Swapping two labels within the set preserves the sum over all permutations.
private theorem sum_score_at_vertex_eq {α : Type} [LinearOrder α] [Fintype α]
    (k : ℕ) (s : Finset α) {v w : α} (hv : v ∈ s) (hw : w ∈ s) :
    (∑ p : Equiv.Perm α, score k s p v) = ∑ p : Equiv.Perm α, score k s p w := by
  let τ := Equiv.swap v w
  let e : Equiv.Perm α ≃ Equiv.Perm α :=
    { toFun := fun p => τ.trans p
      invFun := fun p => τ.trans p
      left_inv := by intro p; ext x; simp [τ]
      right_inv := by intro p; ext x; simp [τ] }
  apply Fintype.sum_equiv e
  intro p
  have hc : (preceding s p v).card = (preceding s (e p) w).card := by
    apply Finset.card_equiv τ
    intro u
    have hmem : u ∈ s ↔ τ u ∈ s := by
      by_cases h₁ : u = v
      · simp [h₁, τ, hv, hw]
      by_cases h₂ : u = w
      · simp [h₂, τ, hv, hw]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have hτw : τ w = v := Equiv.swap_apply_right _ _
    have hτu : τ (τ u) = u := Equiv.swap_apply_self _ _ _
    simp only [preceding, Finset.mem_filter]
    change (u ∈ s ∧ p u < p v) ↔ (τ u ∈ s ∧ p (τ (τ u)) < p (τ w))
    rw [hmem, hτw, hτu]
  simp only [score, hc]

private theorem sum_score_eq {α : Type} [LinearOrder α] [Fintype α]
    (k : ℕ) (s : Finset α) {v : α} (hv : v ∈ s) :
    (∑ p : Equiv.Perm α, score k s p v) =
      (Fintype.card (Equiv.Perm α) : ℚ) *
        ((∑ j ∈ Finset.range s.card, (min k j : ℕ)) / (s.card : ℚ)) := by
  have hcard : (s.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨v, hv⟩)
  rw [← mul_div_assoc]
  apply (eq_div_iff hcard).mpr
  calc
    (∑ p : Equiv.Perm α, score k s p v) * (s.card : ℚ) =
        ∑ w ∈ s, ∑ p : Equiv.Perm α, score k s p w := by
      rw [← nsmul_eq_mul', ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro w hw
      exact sum_score_at_vertex_eq k s hv hw
    _ = (Fintype.card (Equiv.Perm α) : ℚ) *
        (∑ j ∈ Finset.range s.card, (min k j : ℕ)) := by
      rw [Finset.sum_comm]
      simp_rw [sum_score_at_vertices, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_107955.main := by
  intro n k G _
  classical
  let s (v : Fin n) := insert v (G.neighborFinset v)
  let total (p : Equiv.Perm (Fin n)) := ∑ v, score k (s v) p v
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ total Finset.univ_nonempty
  have havg : (∑ v, gain k (G.degree v)) ≤ total p := by
    let m : ℚ := Fintype.card (Equiv.Perm (Fin n))
    have hm : 0 < m := by
      dsimp [m]
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
    apply le_of_mul_le_mul_left _ hm
    calc
      m * ∑ v, gain k (G.degree v) = ∑ q : Equiv.Perm (Fin n), total q := by
        unfold total
        rw [Finset.mul_sum, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        have hv : v ∈ s v := Finset.mem_insert_self _ _
        have hnot : v ∉ G.neighborFinset v := by simp
        have hcard : (s v).card = G.degree v + 1 := by
          change (insert v (G.neighborFinset v)).card = G.degree v + 1
          rw [Finset.card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree]
        rw [sum_score_eq k (s v) hv, hcard]
        simp [gain, m, Nat.cast_add]
      _ ≤ ∑ _q : Equiv.Perm (Fin n), total p :=
        Finset.sum_le_sum fun q hq => hp q hq
      _ = m * total p := by simp [m, nsmul_eq_mul]
  have hback (v : Fin n) :
      ∃ B ⊆ preceding (s v) p v, B.card = min k (preceding (s v) p v).card :=
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose back hsub hcount using hback
  refine ⟨fun v => (p v : ℕ), back, ?_, ?_⟩
  · intro v
    refine ⟨(hcount v).trans_le (min_le_left _ _), ?_⟩
    intro u hu
    obtain ⟨hus, hlt⟩ := Finset.mem_filter.mp (hsub v hu)
    have huv : u ≠ v := fun he => (lt_irrefl _ (he ▸ hlt))
    exact ⟨(G.mem_neighborFinset v u).mp ((Finset.mem_insert.mp hus).resolve_left huv), hlt⟩
  · simpa only [total, score, hcount] using havg
