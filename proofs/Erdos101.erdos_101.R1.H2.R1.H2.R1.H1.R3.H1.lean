import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H1
-- Credit: @trnorga

open EuclideanGeometry

lemma OMA.cnt {α : Type*} [Fintype α] [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (Finset.univ.filter (fun f : α → Fin 3 => f a = 0 ∧ f b = 1 ∧ f c = 2)).card * 27 =
      3 ^ Fintype.card α := by
  have hE : Finset.univ.filter (fun f : α → Fin 3 => f a = 0 ∧ f b = 1 ∧ f c = 2) =
      Fintype.piFinset (fun x => if x = a then ({0} : Finset (Fin 3)) else if x = b then {1}
        else if x = c then {2} else Finset.univ) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2, h3⟩ x
      by_cases ha : x = a
      · subst ha; simp [h1]
      by_cases hb : x = b
      · subst hb; simp [ha, h2]
      by_cases hc : x = c
      · subst hc; simp [ha, hb, h3]
      simp [ha, hb, hc]
    · intro h
      have h1 := h a; have h2 := h b; have h3 := h c
      simp only [if_true, Finset.mem_singleton] at h1
      simp only [Ne.symm hab, if_false, if_true, Finset.mem_singleton] at h2
      simp only [Ne.symm hac, Ne.symm hbc, if_false, if_true, Finset.mem_singleton] at h3
      exact ⟨h1, h2, h3⟩
  rw [hE, Fintype.card_piFinset]
  have h3 : ∀ x, (if x = a then ({0} : Finset (Fin 3)) else if x = b then {1}
      else if x = c then {2} else Finset.univ).card =
      if x ∈ ({a, b, c} : Finset α) then 1 else 3 := by
    intro x
    by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : x = c <;> simp_all
  rw [Finset.prod_congr rfl (fun x _ => h3 x), Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const]
  have hcard : (Finset.univ.filter (fun x => x ∈ ({a, b, c} : Finset α))).card = 3 := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_eq_three]
    exact ⟨a, b, c, hab, hac, hbc, rfl⟩
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x => x ∈ ({a, b, c} : Finset α))
  rw [Finset.card_univ] at this
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_add]
  congr 1; omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H1 := by
  classical
  intro S T hT
  by_cases hTe : T = ∅
  · exact ⟨∅, ∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, ∅, by simp,
      by simp [hTe], by simp⟩
  obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.2 hTe
  let good : (S → Fin 3) → (S × S × S) → Prop := fun f t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2
  have hsum : ∑ f : S → Fin 3, (T.filter (good f)).card * 27 = ∑ t ∈ T, 3 ^ Fintype.card S := by
    calc ∑ f : S → Fin 3, (T.filter (good f)).card * 27
        = ∑ f : S → Fin 3, ∑ t ∈ T, (if good f t then 27 else 0) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.card_filter, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      _ = ∑ t ∈ T, ∑ f : S → Fin 3, (if good f t then 27 else 0) := Finset.sum_comm
      _ = ∑ t ∈ T, 3 ^ Fintype.card S := Finset.sum_congr rfl fun t ht => by
          obtain ⟨h1, h2, h3⟩ := hT t ht
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
          exact OMA.cnt h1 h2 h3
  obtain ⟨f, hf⟩ : ∃ f : S → Fin 3, T.card ≤ 27 * (T.filter (good f)).card := by
    by_contra! H
    have : ∑ f : S → Fin 3, (T.filter (good f)).card * 27 < ∑ f : S → Fin 3, T.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => by rw [mul_comm]; exact H f
    rw [hsum, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_comm] at this
    exact lt_irrefl _ this
  let V : Fin 3 → Finset ℝ² := fun i =>
    (Finset.univ.filter (fun x : S => f x = i)).map (Function.Embedding.subtype _)
  have hV : ∀ i, V i ⊆ S := fun i x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx; exact y.2
  have hVm : ∀ (i : Fin 3) (x : S), f x = i → (x : ℝ²) ∈ V i := fun i x hx =>
    Finset.mem_map.2 ⟨x, by simp [hx], rfl⟩
  have hD : ∀ i j, i ≠ j → Disjoint (V i) (V j) := fun i j hij =>
    Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y', hy', he⟩ := Finset.mem_map.1 hx'
      have : y' = y := Subtype.ext he
      subst this
      simp only [Finset.mem_filter] at hy hy'
      exact hij (hy.2.symm.trans hy'.2)
  refine ⟨V 0, V 1, V 2, hV 0, hV 1, hV 2, hD 0 1 (by decide), hD 0 2 (by decide),
    hD 1 2 (by decide), T.filter (good f), Finset.filter_subset _ _, hf, fun t ht => ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 ht
  exact ⟨hVm 0 _ h1, hVm 1 _ h2, hVm 2 _ h3⟩
