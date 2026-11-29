import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R3

private lemma turan_digraph {V : Type} [DecidableEq V] :
    ∀ n : ℕ, ∀ (U : Finset V) (F : Finset (V × V)),
      U.card = n →
      (∀ e ∈ F, e.1 ∈ U ∧ e.2 ∈ U ∧ e.1 ≠ e.2) →
      ∃ T ⊆ U, U.card ^ 2 ≤ (U.card + 2 * F.card) * T.card ∧
        ∀ u ∈ T, ∀ v ∈ T, (u, v) ∉ F := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U F hcard hF
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let deg : V → ℕ := fun w =>
      (F.filter (fun e => e.1 = w)).card + (F.filter (fun e => e.2 = w)).card
    obtain ⟨v, hvU, hmin⟩ := Finset.exists_min_image U deg hUne
    let N := U.filter (fun u => u = v ∨ (v, u) ∈ F ∨ (u, v) ∈ F)
    have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hvU, Or.inl rfl⟩
    have hNU : N ⊆ U := Finset.filter_subset _ U
    have hs_pos : 1 ≤ N.card := Finset.card_pos.mpr ⟨v, hvN⟩
    have hs_le : N.card ≤ deg v + 1 := by
      let Out := (F.filter (fun e => e.1 = v)).image Prod.snd
      let In := (F.filter (fun e => e.2 = v)).image Prod.fst
      have hsub : N ⊆ insert v (Out ∪ In) := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with rfl | hvu | huv
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨hvu, rfl⟩, rfl⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨huv, rfl⟩, rfl⟩))
      calc N.card ≤ (insert v (Out ∪ In)).card := Finset.card_le_card hsub
        _ ≤ (Out ∪ In).card + 1 := Finset.card_insert_le _ _
        _ ≤ Out.card + In.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ (F.filter (fun e => e.1 = v)).card + (F.filter (fun e => e.2 = v)).card + 1 :=
            Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
        _ = deg v + 1 := rfl
    let F_hit := F.filter (fun e => e.1 ∈ N ∨ e.2 ∈ N)
    let F' := F.filter (fun e => e.1 ∉ N ∧ e.2 ∉ N)
    have hF_part : F_hit.card + F'.card = F.card := by
      have hdisj : Disjoint F_hit F' := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ha | hb
        · exact (Finset.mem_filter.mp h2).2.1 ha
        · exact (Finset.mem_filter.mp h2).2.2 hb
      have hunion : F_hit ∪ F' = F := by
        ext e
        simp only [F_hit, F', Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsum1 : ∑ w ∈ N, (F.filter (fun e => e.1 = w)).card ≤ F_hit.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun e he => ?_
        obtain ⟨w, hwN, hew⟩ := Finset.mem_biUnion.mp he
        obtain ⟨heF, rfl⟩ := Finset.mem_filter.mp hew
        exact Finset.mem_filter.mpr ⟨heF, Or.inl hwN⟩
      · intro w1 _ w2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum2 : ∑ w ∈ N, (F.filter (fun e => e.2 = w)).card ≤ F_hit.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun e he => ?_
        obtain ⟨w, hwN, hew⟩ := Finset.mem_biUnion.mp he
        obtain ⟨heF, rfl⟩ := Finset.mem_filter.mp hew
        exact Finset.mem_filter.mpr ⟨heF, Or.inr hwN⟩
      · intro w1 _ w2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hdeg_sum : N.card * deg v + 2 * F'.card ≤ 2 * F.card := by
      have hmin_sum : N.card * deg v ≤ ∑ w ∈ N, deg w := by
        simpa [smul_eq_mul] using Finset.card_nsmul_le_sum N deg (deg v) (fun w hw => hmin w (hNU hw))
      have hsplit : ∑ w ∈ N, deg w =
          (∑ w ∈ N, (F.filter (fun e => e.1 = w)).card) +
          (∑ w ∈ N, (F.filter (fun e => e.2 = w)).card) := Finset.sum_add_distrib
      omega
    let U' := U \ N
    have hU'_card : U'.card + N.card = U.card := Finset.card_sdiff_add_card_eq_card hNU
    have hU'_lt : U'.card < n := by omega
    have hF'_valid : ∀ e ∈ F', e.1 ∈ U' ∧ e.2 ∈ U' ∧ e.1 ≠ e.2 := by
      intro e he
      obtain ⟨heF, hn1, hn2⟩ := Finset.mem_filter.mp he
      obtain ⟨hu1, hu2, hne⟩ := hF e heF
      exact ⟨Finset.mem_sdiff.mpr ⟨hu1, hn1⟩, Finset.mem_sdiff.mpr ⟨hu2, hn2⟩, hne⟩
    obtain ⟨T', hT'U', hT'bound, hT'indep⟩ := ih U'.card hU'_lt U' F' rfl hF'_valid
    let T := insert v T'
    have hv_not_T' : v ∉ T' := fun hvT' => (Finset.mem_sdiff.mp (hT'U' hvT')).2 hvN
    have hT_card : T.card = T'.card + 1 := Finset.card_insert_of_notMem hv_not_T'
    refine ⟨T, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hvU
      · exact (Finset.mem_sdiff.mp (hT'U' hu')).1
    · rw [hT_card, ← hU'_card]
      zify at hT'bound hs_pos hs_le hdeg_sum ⊢
      set n' : ℤ := (U'.card : ℤ)
      set s : ℤ := (N.card : ℤ)
      set d : ℤ := (deg v : ℤ)
      set m : ℤ := (F.card : ℤ)
      set m' : ℤ := (F'.card : ℤ)
      set k : ℤ := (T'.card : ℤ)
      have hn'0 : 0 ≤ n' := Nat.cast_nonneg _
      have hm'0 : 0 ≤ m' := Nat.cast_nonneg _
      have hk0 : 0 ≤ k := Nat.cast_nonneg _
      have hsd : s * (s - 1) ≤ 2 * m - 2 * m' := by nlinarith
      by_cases hk_zero : k = 0
      · have hn'_zero : n' = 0 := by nlinarith
        nlinarith
      · have hk1 : 1 ≤ k := by omega
        have hsq : 0 ≤ (n' - s * k) ^ 2 := sq_nonneg _
        have hprod : 0 ≤ k * ((n' + s + 2 * m) * (k + 1) - (n' + s) ^ 2) := by
          have h1 : 0 ≤ k * ((n' + 2 * m') * k - n' ^ 2) :=
            mul_nonneg hk0 (by linarith)
          have h2 : 0 ≤ k * (k + 1) * (2 * m - 2 * m' - s * (s - 1)) :=
            mul_nonneg (by positivity) (by linarith)
          nlinarith
        nlinarith
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hF _ hxy).2.2 rfl
        · obtain ⟨hyU, hyN⟩ := Finset.mem_sdiff.mp (hT'U' hy')
          exact hyN (Finset.mem_filter.mpr ⟨hyU, Or.inr (Or.inl hxy)⟩)
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · obtain ⟨hxU, hxN⟩ := Finset.mem_sdiff.mp (hT'U' hx')
          exact hxN (Finset.mem_filter.mpr ⟨hxU, Or.inr (Or.inr hxy)⟩)
        · obtain ⟨_, hxN⟩ := Finset.mem_sdiff.mp (hT'U' hx')
          obtain ⟨_, hyN⟩ := Finset.mem_sdiff.mp (hT'U' hy')
          exact hT'indep x hx' y hy' (Finset.mem_filter.mpr ⟨hxy, hxN, hyN⟩)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3.H2 := by
  classical
  intro V U E C hE hloop
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
  let F := E.filter (fun uv => uv.1 ∈ U ∧ uv.2 ∈ U)
  have hFE : F.card ≤ E.card := Finset.card_filter_le _ _
  have hF : ∀ e ∈ F, e.1 ∈ U ∧ e.2 ∈ U ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨heE, h1, h2⟩ := Finset.mem_filter.mp he
    exact ⟨h1, h2, hloop e heE⟩
  obtain ⟨T, hTU, hTbound, hTindep⟩ := turan_digraph U.card U F rfl hF
  refine ⟨T, hTU, ?_, ?_⟩
  · have hpos : 0 < U.card := Finset.card_pos.mpr hUne
    have hFC : F.card ≤ C * U.card := hFE.trans hE
    have hmul : U.card * U.card ≤ U.card * ((4 * (C + 1)) * T.card) := by
      calc U.card * U.card = U.card ^ 2 := (sq U.card).symm
        _ ≤ (U.card + 2 * F.card) * T.card := hTbound
        _ ≤ (U.card + 2 * (C * U.card)) * T.card :=
            Nat.mul_le_mul_right T.card (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hFC) U.card)
        _ = U.card * ((2 * C + 1) * T.card) := by ring
        _ ≤ U.card * ((4 * (C + 1)) * T.card) :=
            Nat.mul_le_mul_left U.card (Nat.mul_le_mul_right T.card (by omega))
    exact Nat.le_of_mul_le_mul_left hmul hpos
  · intro u hu v hv huv
    exact hTindep u hu v hv (Finset.mem_filter.mpr ⟨huv, hTU hu, hTU hv⟩)
