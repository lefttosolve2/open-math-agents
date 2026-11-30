import OMAReductions.R_Erdos667_erdos_667_R1

open Filter SimpleGraph
open scoped Classical

theorem cnt667 (n : ℕ) (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    ((s ×ˢ s).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).card =
      (G.induce (s : Set (Fin n))).edgeSet.ncard := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  rw [← Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun q : Fin n × Fin n => s(q.1, q.2))
      (((s ×ˢ s).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2) : Finset _) : Set (Fin n × Fin n)) := by
    intro q hq r hr hqr
    rw [Finset.mem_coe, Finset.mem_filter] at hq hr
    have hq' := hq.2.1
    have hr' := hr.2.1
    rcases Sym2.eq_iff.mp hqr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      rw [h1, h2] at hq'
      exact lt_asymm hq' hr'
  rw [← Set.ncard_image_of_injOn hinj]
  congr 1
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨s(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩), ?_, by simp⟩
    exact (SimpleGraph.mem_edgeSet _).mpr hq.2.2
  · rintro ⟨z', hz', rfl⟩
    induction z' using Sym2.ind with
    | h a b =>
      have hadj : G.Adj a.1 b.1 := (SimpleGraph.mem_edgeSet _).mp hz'
      have hne : a.1 ≠ b.1 := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨(a.1, b.1), ?_, by simp⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨a.2, b.2⟩, hlt, hadj⟩
      · refine ⟨(b.1, a.1), ?_, by simp [Sym2.eq_swap]⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨b.2, a.2⟩, hlt, hadj.symm⟩

theorem OMA.solution : OMA.R_Erdos667_erdos_667_R1.H1 := by
  unfold OMA.R_Erdos667_erdos_667_R1.H1
  intro hH2 p
  -- bounds on the ratio
  have hHle : ∀ q n : ℕ, Erdos667.H p q n ≤ n := fun q n => Nat.findGreatest_le n
  have hlogH0 : ∀ q n : ℕ, 0 ≤ Real.log (Erdos667.H p q n : ℝ) := by
    intro q n
    rcases Nat.eq_zero_or_pos (Erdos667.H p q n) with h | h
    · rw [h]; simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hf0 : ∀ q : ℕ, ∀ᶠ n : ℕ in atTop,
      0 ≤ Real.log (Erdos667.H p q n : ℝ) / Real.log n := by
    intro q
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact div_nonneg (hlogH0 q n) this.le
  have hf1 : ∀ q : ℕ, ∀ᶠ n : ℕ in atTop,
      Real.log (Erdos667.H p q n : ℝ) / Real.log n ≤ 1 := by
    intro q
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [div_le_one hlogn]
    rcases Nat.eq_zero_or_pos (Erdos667.H p q n) with h | h
    · rw [h]; simp; exact hlogn.le
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hHle q n)
  have step : 3 ≤ p → ∀ q : ℕ, 1 ≤ q → q ≤ Nat.choose (p - 1) 2 →
      Erdos667.c p q < Erdos667.c p (q + 1) := by
    intro hp q hq1 hqC
    obtain ⟨a, b, hb, hlow, ⟨N₀, hup⟩⟩ := hH2 p q hp hq1 hqC
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hA : Erdos667.c p q ≤ (a : ℝ) / b := by
      unfold Erdos667.c
      apply Filter.liminf_le_of_frequently_le _ (isBoundedUnder_of_eventually_ge (hf0 q))
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hnN, m, hn2, hmab, G, hGd, hGfree⟩ := hlow N
      refine ⟨n, hnN, ?_⟩
      have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hLD : Erdos667.LocallyDense p q G := by
        intro s hs
        rw [← cnt667]
        exact hGd s hs
      have hcf : G.CliqueFree (m + 1) := by
        intro t ht
        obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hGfree t ht.card_eq
        exact hnadj (ht.isClique hu hv huv)
      have hHm : Erdos667.H p q n ≤ m := by
        by_contra hgt
        push_neg at hgt
        have hP := Nat.findGreatest_of_ne_zero (rfl : Erdos667.H p q n = _) (by omega)
        exact hP G hLD (hcf.mono (by omega))
      rw [div_le_div_iff₀ hlogn hbpos]
      rcases Nat.eq_zero_or_pos (Erdos667.H p q n) with h | h
      · rw [h]; simp; positivity
      · have hm1 : 1 ≤ m := le_trans h hHm
        have h1 : Real.log (Erdos667.H p q n : ℝ) ≤ Real.log (m : ℝ) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hHm)
        have h2 : Real.log ((m : ℝ) ^ b) ≤ Real.log ((n : ℝ) ^ a) :=
          Real.log_le_log (pow_pos (by exact_mod_cast (show 0 < m by omega)) b) (by exact_mod_cast hmab)
        rw [Real.log_pow, Real.log_pow] at h2
        nlinarith
    have hB : ((a : ℝ) + 1) / b ≤ Erdos667.c p (q + 1) := by
      unfold Erdos667.c
      apply Filter.le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (hf1 (q + 1)))
      filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
      have hnN : N₀ ≤ n := le_of_max_le_left hn
      have hn2 : 2 ≤ n := le_of_max_le_right hn
      have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      obtain ⟨m, hmab, hcl⟩ := hup n hnN
      have hPm : ∀ G : SimpleGraph (Fin n), Erdos667.LocallyDense p (q + 1) G → ¬ G.CliqueFree m := by
        intro G hG hcf
        obtain ⟨t, htc, htadj⟩ := hcl G (fun s hs => by rw [cnt667]; exact hG s hs)
        exact hcf t ⟨fun u hu v hv huv => htadj u hu v hv huv, htc⟩
      have hind : ∀ s : Finset (Fin n),
          (⊤ : SimpleGraph (Fin n)).induce (s : Set (Fin n)) = ⊤ := by
        intro s
        ext a b
        change (a : Fin n) ≠ b ↔ a ≠ b
        exact ⟨fun h e => h (congrArg Subtype.val e), fun h e => h (Subtype.ext e)⟩
      have hchoose : q + 1 ≤ p.choose 2 := by
        obtain ⟨k, hk⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
        rw [hk] at hqC ⊢
        rw [show k + 3 - 1 = k + 2 by omega] at hqC
        have h : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ (k + 2) 1
        rw [h, Nat.choose_one_right]; omega
      have htop : ∀ s : Finset (Fin n), s.card = p →
          q + 1 ≤ ((⊤ : SimpleGraph (Fin n)).induce (s : Set (Fin n))).edgeSet.ncard := by
        intro s hs
        rw [hind s, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
        simp only [Finset.coe_sort_coe, Fintype.card_coe, hs]
        exact hchoose
      have hmn : m ≤ n := by
        obtain ⟨t, htc, -⟩ := hcl ⊤ (fun s hs => by rw [cnt667]; exact htop s hs)
        have := Finset.card_le_univ t
        simp only [Fintype.card_fin] at this
        omega
      have hHm : m ≤ Erdos667.H p (q + 1) n := by
        unfold Erdos667.H
        exact Nat.le_findGreatest hmn hPm
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, zero_pow (by omega)] at hmab
          have := Nat.one_le_pow (a + 1) n (by omega)
          omega
        · exact h
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
      have h1 : Real.log (m : ℝ) ≤ Real.log (Erdos667.H p (q + 1) n : ℝ) :=
        Real.log_le_log hmpos (by exact_mod_cast hHm)
      have h2 : Real.log ((n : ℝ) ^ (a + 1)) ≤ Real.log ((m : ℝ) ^ b) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hmab)
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      rw [div_le_div_iff₀ hbpos hlogn]
      nlinarith
    have : (a : ℝ) / b < ((a : ℝ) + 1) / b := by
      rw [div_lt_div_iff_of_pos_right hbpos]; linarith
    linarith
  intro q hq q' hq' hlt
  by_cases hp : 3 ≤ p
  · have chain : ∀ k : ℕ, ∀ r : ℕ, 1 ≤ r → r + k + 1 ≤ Nat.choose (p - 1) 2 + 1 →
        Erdos667.c p r < Erdos667.c p (r + k + 1) := by
      intro k
      induction k with
      | zero =>
        intro r hr1 hr2
        exact step hp r hr1 (by omega)
      | succ k ih =>
        intro r hr1 hr2
        have e1 := ih r hr1 (by omega)
        have e2 := step hp (r + k + 1) (by omega) (by omega)
        rw [show r + (k + 1) + 1 = r + k + 1 + 1 by omega]
        linarith
    obtain ⟨k, rfl⟩ : ∃ k, q' = q + k + 1 := ⟨q' - q - 1, by omega⟩
    exact chain k q hq.1 hq'.2
  · exfalso
    have h0 : (p - 1).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have := hq.1
    have := hq'.2
    omega
