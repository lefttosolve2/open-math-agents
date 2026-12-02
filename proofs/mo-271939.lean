import OMAStatements.S_mo_271939

open scoped BigOperators
open Finset

/-- Domination of all strict superlevel-set cardinalities implies domination of the sums. -/
private lemma sum_le_of_superlevel_cards {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ r : ℝ, ((univ.filter fun i => r < a i).card) ≤
      (univ.filter fun i => r < b i).card) : ∑ i, a i ≤ ∑ i, b i := by
  let A := a ∘ Tuple.sort a
  let B := b ∘ Tuple.sort b
  have reindex (x : Fin n → ℝ) (r : ℝ) :
      (univ.filter fun i => r < (x ∘ Tuple.sort x) i).card =
        (univ.filter fun i => r < x i).card := by
    conv_rhs => rw [← map_univ_equiv (Tuple.sort x), filter_map, card_map]
    rfl
  have hAB (i : Fin n) : A i ≤ B i := by
    by_contra! hi
    have ha : Ici i ⊆ univ.filter (fun j => B i < A j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, hi.trans_le (Tuple.monotone_sort a (mem_Ici.mp hj))⟩
    have hb : univ.filter (fun j => B i < B j) ⊆ Ioi i := by
      intro j hj
      apply mem_Ioi.mpr
      exact lt_of_not_ge fun hji => ((mem_filter.mp hj).2).not_ge (Tuple.monotone_sort b hji)
    have hcards : (Ici i).card ≤ (Ioi i).card := calc
      _ ≤ (univ.filter (fun j => B i < A j)).card := card_le_card ha
      _ ≤ (univ.filter (fun j => B i < B j)).card := by
        rw [reindex a, reindex b]
        exact h _
      _ ≤ _ := card_le_card hb
    rw [Fin.card_Ici, Fin.card_Ioi] at hcards
    have := i.isLt
    omega
  calc
    ∑ i, a i = ∑ i, A i := (Equiv.sum_comp (Tuple.sort a) a).symm
    _ ≤ ∑ i, B i := sum_le_sum fun i _ => hAB i
    _ = ∑ i, b i := Equiv.sum_comp (Tuple.sort b) b

/-- The Hahn–Banach approach proposed by Fedor Petrov in MathOverflow 271939.
Hall's condition bounds the sums of the two potentials of a separating functional. -/
theorem OMA.solution : type_of% @OMA.S_mo_271939.main := by
  intro n adj _ hall
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ _ => 0, fun s => s.elim0, fun s => s.elim0,
      fun s => s.elim0, fun t => t.elim0⟩
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let marginal : ((Fin n × Fin n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
    { toFun := fun w => (fun s => ∑ t, w (s, t), fun t => ∑ s, w (s, t))
      map_add' := by
        intro x y
        ext <;> simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext <;> simp [Finset.mul_sum] }
  let supported : Set ((Fin n × Fin n) → ℝ) := {w | ∀ s t, ¬ adj s t → w (s, t) = 0}
  have hclosed : IsClosed supported := by
    have hset : supported = ⋂ (s : Fin n) (t : Fin n) (_ : ¬ adj s t),
        {w : (Fin n × Fin n) → ℝ | w (s, t) = 0} := by
      ext w
      simp [supported]
    rw [hset]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply (s, t)) continuous_const
  have hconv : Convex ℝ supported := by
    intro x hx y hy a b _ _ _
    change ∀ s t, ¬ adj s t → (a • x + b • y) (s, t) = 0
    intro s t hst
    change a * x (s, t) + b * y (s, t) = 0
    rw [hx s t hst, hy s t hst, mul_zero, mul_zero, add_zero]
  -- The feasible pairs of marginals of probability weights on the edges.
  let C := marginal '' (stdSimplex ℝ (Fin n × Fin n) ∩ supported)
  have hCconv : Convex ℝ C :=
    ((convex_stdSimplex ℝ (Fin n × Fin n)).inter hconv).linear_image marginal
  have hCclosed : IsClosed C :=
    (((isCompact_stdSimplex ℝ (Fin n × Fin n)).inter_right hclosed).image
      marginal.continuous_of_finiteDimensional).isClosed
  let p : (Fin n → ℝ) × (Fin n → ℝ) := (fun _ => (n : ℝ)⁻¹, fun _ => (n : ℝ)⁻¹)
  have hp : p ∈ C := by
    by_contra hp
    obtain ⟨L, c, hL, hcp⟩ := geometric_hahn_banach_closed_point hCconv hCclosed hp
    let row (s : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) := (Pi.single s 1, 0)
    let col (t : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) := (0, Pi.single t 1)
    have htotal : ∑ i, (row i + col i) = (n : ℝ) • p := by
      ext i <;>
        simp [row, col, p, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, hnR]
    have hedges (s t : Fin n) (hst : adj s t) : row s + col t ∈ C := by
      have hw : Pi.single (s, t) (1 : ℝ) ∈ stdSimplex ℝ (Fin n × Fin n) ∩ supported := by
        refine ⟨single_mem_stdSimplex ℝ (s, t), ?_⟩
        intro i j hij
        rw [Pi.single_apply, if_neg]
        rintro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact hij hst
      have hm : marginal (Pi.single (s, t) 1) = row s + col t := by
        ext i
        · change (∑ j, (Pi.single (s, t) 1 : Fin n × Fin n → ℝ) (i, j)) =
            (Pi.single s 1 : Fin n → ℝ) i + 0
          by_cases hi : i = s <;>
            simp only [Pi.single_apply, Prod.mk.injEq, hi, true_and, false_and,
              if_true, if_false, sum_const_zero, sum_ite_eq', mem_univ, add_zero]
        · change (∑ j, (Pi.single (s, t) 1 : Fin n × Fin n → ℝ) (j, i)) =
            0 + (Pi.single t 1 : Fin n → ℝ) i
          by_cases hi : i = t <;>
            simp only [Pi.single_apply, Prod.mk.injEq, hi, and_true, and_false,
              if_true, if_false, sum_const_zero, sum_ite_eq', mem_univ, zero_add]
      rw [← hm]
      exact Set.mem_image_of_mem marginal hw
    let a (s : Fin n) : ℝ := L (row s)
    let b (t : Fin n) : ℝ := c - L (col t)
    have hab (s t : Fin n) (hst : adj s t) : a s ≤ b t := by
      have h := hL _ (hedges s t hst)
      rw [map_add] at h
      exact le_sub_iff_add_le.mpr h.le
    -- The neighbors of a strict superlevel set lie in the corresponding superlevel set.
    have hsum : ∑ s, a s ≤ ∑ t, b t := by
      apply sum_le_of_superlevel_cards
      intro r
      refine (hall (univ.filter fun s => r < a s)).trans (card_le_card ?_)
      intro t ht
      obtain ⟨s, hs, hst⟩ := mem_biUnion.mp ht
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hs).2).trans_le
        (hab s t (mem_filter.mp hst).2)⟩
    have hbound : L ((n : ℝ) • p) ≤ (n : ℝ) * c := by
      simp only [b, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      rw [← htotal, map_sum]
      simp_rw [map_add]
      rw [sum_add_distrib]
      dsimp only [a] at hsum
      linarith
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    rw [map_smul, smul_eq_mul] at hbound
    exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left hcp hnpos)
  obtain ⟨w, ⟨hw, hsupport⟩, hwMarginal⟩ := hp
  refine ⟨fun s t => (n : ℝ) * w (s, t), fun s t => mul_nonneg (Nat.cast_nonneg _) (hw.1 _),
    fun s t hst => mul_eq_zero_of_right _ (hsupport s t hst), ?_, ?_⟩
  · intro s
    have hs : ∑ t, w (s, t) = (n : ℝ)⁻¹ :=
      congrArg (fun v : (Fin n → ℝ) × (Fin n → ℝ) => v.1 s) hwMarginal
    rw [← mul_sum, hs, mul_inv_cancel₀ hnR]
  · intro t
    have ht : ∑ s, w (s, t) = (n : ℝ)⁻¹ :=
      congrArg (fun v : (Fin n → ℝ) × (Fin n → ℝ) => v.2 t) hwMarginal
    rw [← mul_sum, ht, mul_inv_cancel₀ hnR]
