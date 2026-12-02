import OMAStatements.S_mo_98876

open scoped BigOperators

private def hist {t : ℕ} (x : Fin t → ℕ) (r : ℕ) : ℚ :=
  ((Finset.univ.filter fun i : Fin t => x i = r).card : ℚ)

private lemma active_card_eq_sub_hist0 {t : ℕ} (x : Fin t → ℕ) :
    ((OMA.S_mo_98876.active x).card : ℚ) = (t : ℚ) - hist x 0 := by
  have hpart : (OMA.S_mo_98876.active x).card + (Finset.univ.filter fun i : Fin t => x i = 0).card = t := by
    have hdisj : Disjoint (OMA.S_mo_98876.active x) (Finset.univ.filter fun i : Fin t => x i = 0) := by
      unfold OMA.S_mo_98876.active
      rw [Finset.disjoint_filter]
      intro i _ hpos h0; omega
    have hunion : OMA.S_mo_98876.active x ∪ (Finset.univ.filter fun i : Fin t => x i = 0) = Finset.univ := by
      ext i
      simp only [OMA.S_mo_98876.active, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hq : ((OMA.S_mo_98876.active x).card : ℚ) + hist x 0 = (t : ℚ) := by
    dsimp only [hist]
    exact_mod_cast hpart
  linarith

private lemma hist_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) (hi : 0 < x i) :
    hist (Function.update x i (x i - 1)) = OMA.S_mo_98876.move (hist x) (x i) := by
  funext j
  simp only [hist, OMA.S_mo_98876.move]
  set A := Finset.univ.filter fun l : Fin t => x l = j
  set B := Finset.univ.filter fun l : Fin t => Function.update x i (x i - 1) l = j
  have hne : x i - 1 ≠ x i := by omega
  by_cases hj1 : x i - 1 = j
  · have hj2 : x i ≠ j := by omega
    rw [if_pos hj1, if_neg hj2]
    have hB : B = insert i A := by
      ext l
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hli : l = i
      · subst hli; simp [hj1]
      · simp [Function.update_of_ne hli, hli]
    have hiA : i ∉ A := by simp [A, hj2]
    rw [hB, Finset.card_insert_of_notMem hiA]
    push_cast; ring
  · rw [if_neg hj1]
    by_cases hj2 : x i = j
    · rw [if_pos hj2]
      have hA : A = insert i B := by
        ext l
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hli : l = i
        · subst hli; simp [hj2]
        · simp [Function.update_of_ne hli, hli]
      have hiB : i ∉ B := by simp [B, hj1]
      rw [hA, Finset.card_insert_of_notMem hiB]
      push_cast; ring
    · rw [if_neg hj2]
      have hAB : B = A := by
        ext l
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hli : l = i
        · subst hli; simp [hj1, hj2]
        · simp [Function.update_of_ne hli]
      rw [hAB]; ring

private lemma labeled_eq_bySize (t s : ℕ) (payoff : ℚ → ℚ) :
    ∀ k : ℕ, ∀ x : Fin t → ℕ, (∀ i, x i ≤ s) →
      OMA.S_mo_98876.labeled payoff k x = OMA.S_mo_98876.bySize t s payoff k (hist x)
  | 0, x, _ => by
    simp only [OMA.S_mo_98876.labeled, OMA.S_mo_98876.bySize, active_card_eq_sub_hist0]
  | k + 1, x, hxs => by
    simp only [OMA.S_mo_98876.labeled, OMA.S_mo_98876.bySize, active_card_eq_sub_hist0]
    congr 1
    have hmap : ∀ i ∈ OMA.S_mo_98876.active x, x i ∈ Finset.Icc 1 s := by
      intro i hi
      have hpos : 0 < x i := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr ⟨by omega, hxs i⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hr).1
    have hfiber : (OMA.S_mo_98876.active x).filter (fun i => x i = r) =
        Finset.univ.filter (fun i : Fin t => x i = r) := by
      ext i
      simp only [OMA.S_mo_98876.active, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩
    have hterm : ∀ i ∈ (OMA.S_mo_98876.active x).filter (fun i => x i = r),
        OMA.S_mo_98876.labeled payoff k (Function.update x i (x i - 1)) =
          OMA.S_mo_98876.bySize t s payoff k (OMA.S_mo_98876.move (hist x) r) := by
      intro i hi
      have hxi : x i = r := (Finset.mem_filter.mp hi).2
      have hle' : ∀ j : Fin t, Function.update x i (x i - 1) j ≤ s := by
        intro j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; have := hxs j; omega
        · rw [Function.update_of_ne hji]; exact hxs j
      rw [labeled_eq_bySize t s payoff k _ hle', hist_update x i (by omega), hxi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfiber, nsmul_eq_mul]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k _ payoff
  rw [labeled_eq_bySize t s payoff k (fun _ : Fin t => s) (fun _ => le_refl s)]
  congr 1
  funext r
  simp only [hist]
  split_ifs with hsr
  · subst hsr; simp
  · have hemp : (Finset.univ.filter fun _ : Fin t => s = r) = ∅ := by
      ext i; simp [hsr]
    rw [hemp]; simp
