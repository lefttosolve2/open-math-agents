import OMAStatements.S_mo_280536

open OMA.S_mo_280536

namespace OMA.P_mo_280536

open Polynomial Set

lemma four (A A' u v : ℝ) : (A * u) * (A' * v) = (A * A') * (u * v) := by ring

lemma prod_pos_aux (s : ℕ → ℝ) (hs : ∀ i j, i < j → s i < s j) (N : ℕ) (t : ℝ)
    (ht : s (2 * N) ≤ t) : 0 < ∏ i ∈ Finset.range N, (t - s (2 * i + 1)) := by
  apply Finset.prod_pos
  intro i hi
  have hi' : i < N := Finset.mem_range.mp hi
  have := hs (2 * i + 1) (2 * N) (by omega)
  linarith

lemma prod_alt (s : ℕ → ℝ) (hs : ∀ i j, i < j → s i < s j) (N : ℕ) :
    ∀ i, i < N → (∏ j ∈ Finset.range N, (s (2 * i) - s (2 * j + 1))) *
      (∏ j ∈ Finset.range N, (s (2 * i + 2) - s (2 * j + 1))) < 0 := by
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    intro i hi
    rw [Finset.prod_range_succ, Finset.prod_range_succ, four]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · have h1 := ih i h
      have h2 : s (2 * i) - s (2 * N + 1) < 0 := by
        have := hs (2 * i) (2 * N + 1) (by omega)
        linarith
      have h3 : s (2 * i + 2) - s (2 * N + 1) < 0 := by
        have := hs (2 * i + 2) (2 * N + 1) (by omega)
        linarith
      exact mul_neg_of_neg_of_pos h1 (mul_pos_of_neg_of_neg h2 h3)
    · rw [h]
      have hA := prod_pos_aux s hs N (s (2 * N)) le_rfl
      have hA' := prod_pos_aux s hs N (s (2 * N + 2)) (hs _ _ (by omega)).le
      have h2 : s (2 * N) - s (2 * N + 1) < 0 := by
        have := hs (2 * N) (2 * N + 1) (by omega)
        linarith
      have h3 : 0 < s (2 * N + 2) - s (2 * N + 1) := by
        have := hs (2 * N + 1) (2 * N + 2) (by omega)
        linarith
      exact mul_neg_of_pos_of_neg (mul_pos hA hA') (mul_neg_of_neg_of_pos h2 h3)

lemma exists_lb (g : ℕ → ℝ) (N : ℕ) (h : ∀ i, i ≤ N → 0 < g i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, i ≤ N → m < g i := by
  induction N with
  | zero =>
    have h0 := h 0 le_rfl
    refine ⟨g 0 / 2, by linarith, ?_⟩
    intro i hi
    have : i = 0 := by omega
    rw [this]
    linarith
  | succ N ih =>
    obtain ⟨m, hm, hm'⟩ := ih (fun i hi => h i (by omega))
    have h0 := h (N + 1) le_rfl
    refine ⟨min m (g (N + 1) / 2), lt_min hm (by linarith), ?_⟩
    intro i hi
    rcases Nat.lt_or_ge i (N + 1) with h1 | h1
    · exact lt_of_le_of_lt (min_le_left _ _) (hm' i (by omega))
    · have : i = N + 1 := by omega
      rw [this]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

lemma zero_between (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : f a * f b < 0) : ∃ t, a < t ∧ t < b ∧ f t = 0 := by
  have hfa : f a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact lt_irrefl _ h
  have hfb : f b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  have key : ∃ t ∈ Icc a b, f t = 0 := by
    rcases lt_or_gt_of_ne hfa with ha | ha
    · have hb : 0 < f b := by
        by_contra hb
        push_neg at hb
        linarith [mul_nonneg_of_nonpos_of_nonpos ha.le hb]
      exact intermediate_value_Icc hab.le hf ⟨ha.le, hb.le⟩
    · have hb : f b < 0 := by
        by_contra hb
        push_neg at hb
        linarith [mul_nonneg ha.le hb]
      exact intermediate_value_Icc' hab.le hf ⟨hb.le, ha.le⟩
  obtain ⟨t, ⟨h1, h2⟩, h0⟩ := key
  refine ⟨t, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, h0⟩
  · intro hat
    rw [hat] at hfa
    exact hfa h0
  · intro htb
    rw [htb] at h0
    exact hfb h0

lemma block (B N : ℕ) (e : ℝ) : ∃ (P : Polynomial ℝ) (η : ℝ), 0 < e →
    (0 < η ∧ η ≤ e ∧ (∀ j ∈ P.support, B < j ∧ j ≤ B + 1 + N) ∧
    (∑ j ∈ P.support, |P.coeff j| ≤ e) ∧
    ∀ r : ℝ → ℝ, ContinuousOn r (Ioo 0 1) → (∀ t ∈ Ioo (0 : ℝ) 1, |r t| ≤ η) →
      (N : ℕ∞) ≤ {t ∈ Ioo (0 : ℝ) 1 | P.eval t + r t = 0}.encard) := by
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℕ → ℝ, (∀ j, 0 < s j) ∧ (∀ j, s j < 1) ∧
      (∀ i j, i < j → s i < s j) := by
    refine ⟨fun j => ((j : ℝ) + 1) / ((j : ℝ) + 2), ?_, ?_, ?_⟩
    · intro j
      show (0 : ℝ) < ((j : ℝ) + 1) / ((j : ℝ) + 2)
      positivity
    · intro j
      show ((j : ℝ) + 1) / ((j : ℝ) + 2) < 1
      have h2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      rw [div_lt_one₀ h2]
      linarith
    · intro i j hij
      have hi : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hlt : (i : ℝ) < j := by exact_mod_cast hij
      show ((i : ℝ) + 1) / ((i : ℝ) + 2) < ((j : ℝ) + 1) / ((j : ℝ) + 2)
      rw [div_lt_div_iff₀ hi hj]
      nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℝ,
      Q = ∏ i ∈ Finset.range N, (X - C (s (2 * i + 1))) := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : Polynomial ℝ, P0 = X ^ (B + 1) * Q := ⟨_, rfl⟩
  have hQeval : ∀ t : ℝ, Q.eval t = ∏ i ∈ Finset.range N, (t - s (2 * i + 1)) := by
    intro t
    simp [hQ, eval_prod]
  have hP0eval : ∀ t : ℝ,
      P0.eval t = t ^ (B + 1) * ∏ i ∈ Finset.range N, (t - s (2 * i + 1)) := by
    intro t
    simp [hP0, hQeval]
  have hQdeg : Q.natDegree ≤ N := by
    rw [hQ]
    refine (natDegree_prod_le _ _).trans ?_
    simp
  have hP0supp : ∀ j ∈ P0.support, B < j ∧ j ≤ B + 1 + N := by
    intro j hj
    have hc : P0.coeff j ≠ 0 := mem_support_iff.mp hj
    constructor
    · by_contra hlt
      apply hc
      rw [hP0, coeff_X_pow_mul', if_neg (by omega)]
    · have h1 : j ≤ P0.natDegree := le_natDegree_of_ne_zero hc
      have h2 : P0.natDegree ≤ (B + 1) + N := by
        rw [hP0]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        omega
      omega
  have hne : ∀ i, P0.eval (s (2 * i)) ≠ 0 := by
    intro i
    rw [hP0eval]
    apply mul_ne_zero (pow_ne_zero _ (hs0 _).ne')
    rw [Finset.prod_ne_zero_iff]
    intro j _
    rcases Nat.lt_or_ge (2 * i) (2 * j + 1) with h | h
    · exact (sub_neg.mpr (hs _ _ h)).ne
    · exact (sub_pos.mpr (hs _ _ (by omega))).ne'
  obtain ⟨m, hm, hmlt0⟩ := exists_lb (fun i => |P0.eval (s (2 * i))|) N
    (fun i _ => abs_pos.mpr (hne i))
  have hmlt : ∀ i, i ≤ N → m < |P0.eval (s (2 * i))| := hmlt0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ j ∈ P0.support, |P0.coeff j| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact Finset.sum_nonneg (fun j _ => abs_nonneg _)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = e / (A + m) := ⟨_, rfl⟩
  refine ⟨C c * P0, c * m, ?_⟩
  intro he
  have hAm : 0 < A + m := by linarith
  have hc : 0 < c := by
    rw [hcdef]
    exact div_pos he hAm
  have hsub : (C c * P0).support ⊆ P0.support := by
    intro j hj
    rw [mem_support_iff] at hj ⊢
    rw [coeff_C_mul] at hj
    exact right_ne_zero_of_mul hj
  refine ⟨mul_pos hc hm, ?_, ?_, ?_, ?_⟩
  · rw [hcdef, div_mul_eq_mul_div, div_le_iff₀ hAm]
    nlinarith [mul_nonneg he.le hA0]
  · intro j hj
    exact hP0supp j (hsub hj)
  · calc ∑ j ∈ (C c * P0).support, |(C c * P0).coeff j|
        ≤ ∑ j ∈ P0.support, |(C c * P0).coeff j| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => abs_nonneg _)
      _ = c * A := by
          rw [hA, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [coeff_C_mul, abs_mul, abs_of_pos hc]
      _ ≤ e := by
          rw [hcdef, div_mul_eq_mul_div, div_le_iff₀ hAm]
          nlinarith [mul_pos he hm]
  · intro r hr hrb
    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => (C c * P0).eval t + r t := ⟨_, rfl⟩
    have hfc : ∀ x y : ℝ, 0 < x → y < 1 → ContinuousOn f (Icc x y) := by
      intro x y hx hy
      rw [hf]
      apply ContinuousOn.add (Polynomial.continuous _).continuousOn
      exact hr.mono (fun t ht => ⟨lt_of_lt_of_le hx ht.1, lt_of_le_of_lt ht.2 hy⟩)
    have hsign : ∀ i, i ≤ N → (0 < P0.eval (s (2 * i)) → 0 < f (s (2 * i))) ∧
        (P0.eval (s (2 * i)) < 0 → f (s (2 * i)) < 0) := by
      intro i hi
      have h1 := hmlt i hi
      have h2 := hrb (s (2 * i)) ⟨hs0 _, hs1 _⟩
      have h3 : f (s (2 * i)) = c * P0.eval (s (2 * i)) + r (s (2 * i)) := by
        rw [hf]
        simp
      rw [h3]
      have h4 := abs_le.mp h2
      constructor
      · intro hp
        rw [abs_of_pos hp] at h1
        nlinarith [mul_lt_mul_of_pos_left h1 hc]
      · intro hn
        rw [abs_of_neg hn] at h1
        nlinarith [mul_lt_mul_of_pos_left h1 hc]
    have hz : ∀ i, ∃ t, i < N → (s (2 * i) < t ∧ t < s (2 * i + 2) ∧ f t = 0) := by
      intro i
      by_cases hi : i < N
      · have hprod := prod_alt s hs N i hi
        have hpp : P0.eval (s (2 * i)) * P0.eval (s (2 * i + 2)) < 0 := by
          rw [hP0eval, hP0eval, four]
          have e1 : 0 < s (2 * i) ^ (B + 1) := pow_pos (hs0 _) _
          have e2 : 0 < s (2 * i + 2) ^ (B + 1) := pow_pos (hs0 _) _
          exact mul_neg_of_pos_of_neg (mul_pos e1 e2) hprod
        have hq := hsign (i + 1) (by omega)
        rw [show 2 * (i + 1) = 2 * i + 2 from by ring] at hq
        obtain ⟨p1, n1⟩ := hsign i hi.le
        obtain ⟨p2, n2⟩ := hq
        have hff : f (s (2 * i)) * f (s (2 * i + 2)) < 0 := by
          rcases lt_or_gt_of_ne (hne i) with hneg | hpos
          · have hx : 0 < P0.eval (s (2 * i + 2)) := by
              by_contra hc2
              push_neg at hc2
              linarith [mul_nonneg_of_nonpos_of_nonpos hneg.le hc2]
            exact mul_neg_of_neg_of_pos (n1 hneg) (p2 hx)
          · have hx : P0.eval (s (2 * i + 2)) < 0 := by
              by_contra hc2
              push_neg at hc2
              linarith [mul_nonneg hpos.le hc2]
            exact mul_neg_of_pos_of_neg (p1 hpos) (n2 hx)
        obtain ⟨t, h1, h2, h3⟩ := zero_between f _ _ (hs _ _ (by omega))
          (hfc _ _ (hs0 _) (hs1 _)) hff
        exact ⟨t, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose τ hτ using hz
    have hsubset : τ '' (↑(Finset.range N) : Set ℕ) ⊆
        {t ∈ Ioo (0 : ℝ) 1 | (C c * P0).eval t + r t = 0} := by
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i < N := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      obtain ⟨h1, h2, h3⟩ := hτ i hi'
      show τ i ∈ Ioo (0 : ℝ) 1 ∧ (C c * P0).eval (τ i) + r (τ i) = 0
      refine ⟨⟨lt_trans (hs0 _) h1, lt_trans h2 (hs1 _)⟩, ?_⟩
      rw [hf] at h3
      exact h3
    have hmono : ∀ i j, i < j → j < N → τ i < τ j := by
      intro i j hij hj
      have a1 := (hτ i (by omega)).2.1
      have a2 := (hτ j hj).1
      have a3 : s (2 * i + 2) ≤ s (2 * j) := by
        rcases Nat.eq_or_lt_of_le (show 2 * i + 2 ≤ 2 * j by omega) with h | h
        · rw [h]
        · exact (hs _ _ h).le
      linarith
    have hinj : Set.InjOn τ (↑(Finset.range N) : Set ℕ) := by
      intro i hi j hj hij
      have hi' : i < N := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' : j < N := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hmono i j h hj').ne
      · exact h
      · exact absurd hij (hmono j i h hi').ne'
    calc (N : ℕ∞) = (↑(Finset.range N) : Set ℕ).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
      _ = (τ '' (↑(Finset.range N) : Set ℕ)).encard := (hinj.encard_image).symm
      _ ≤ _ := Set.encard_le_encard hsubset

end OMA.P_mo_280536

theorem OMA.solution : type_of% @OMA.S_mo_280536.main := by
  intro a
  choose Pf ηf hblk using OMA.P_mo_280536.block
  obtain ⟨b, hb0, hbs⟩ : ∃ b : ℕ → ℕ, b 0 = 0 ∧ ∀ k, b (k + 1) = b k + 1 + a (4 * b k) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℕ) 0 (fun _ x => x + 1 + a (4 * x)) k,
      rfl, fun _ => rfl⟩
  obtain ⟨ε, hε0, hεs⟩ : ∃ ε : ℕ → ℝ, ε 0 = 1 ∧
      ∀ k, ε (k + 1) = ηf (b k) (a (4 * b k)) (ε k) / 4 :=
    ⟨fun k => Nat.rec (motive := fun _ => ℝ) 1
      (fun k x => ηf (b k) (a (4 * b k)) x / 4) k, rfl, fun _ => rfl⟩
  have hεpos : ∀ k, 0 < ε k := by
    intro k
    induction k with
    | zero => rw [hε0]; exact one_pos
    | succ k ih =>
      rw [hεs]
      exact div_pos (hblk _ _ _ ih).1 (by norm_num)
  have hηle : ∀ k, ηf (b k) (a (4 * b k)) (ε k) ≤ ε k :=
    fun k => (hblk _ _ _ (hεpos k)).2.1
  have hηpos : ∀ k, 0 < ηf (b k) (a (4 * b k)) (ε k) :=
    fun k => (hblk _ _ _ (hεpos k)).1
  have hstep : ∀ k, ε (k + 1) ≤ ε k * (1 / 4) := by
    intro k
    rw [hεs]
    linarith [hηle k]
  have hdecay : ∀ n j, ε (n + j) ≤ ε n * (1 / 4 : ℝ) ^ j := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hstep (n + j)
      have e : n + (j + 1) = n + j + 1 := rfl
      rw [pow_succ, e]
      nlinarith
  have hgeo : ∀ x : ℝ, Summable (fun j : ℕ => x * (1 / 4 : ℝ) ^ j) := fun x =>
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left x
  have hsum : ∀ n, Summable (fun j => ε (n + j)) := by
    intro n
    exact Summable.of_nonneg_of_le (fun j => (hεpos _).le) (hdecay n) (hgeo _)
  refine ⟨b, ε, fun k => ηf (b k) (a (4 * b k)) (ε k),
    fun k => Pf (b k) (a (4 * b k)) (ε k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact strictMono_nat_of_lt_succ (fun k => by rw [hbs]; omega)
  · exact fun k => ⟨hεpos k, hηpos k⟩
  · intro k j hj
    have h1 := (hblk _ _ _ (hεpos k)).2.2.1 j hj
    rw [hbs]
    exact h1
  · exact fun k => (hblk _ _ _ (hεpos k)).2.2.2.1
  · intro k r hr hrb
    exact (hblk _ _ _ (hεpos k)).2.2.2.2 r hr hrb
  · have h1 := hsum 0
    simpa using h1
  · intro n
    have h1 : (∑' j : ℕ, ε (n + 1 + j)) ≤ ∑' j : ℕ, ε (n + 1) * (1 / 4 : ℝ) ^ j :=
      (hsum (n + 1)).tsum_le_tsum (hdecay (n + 1)) (hgeo _)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
    have h4 : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
    rw [h4, hεs n] at h1
    have h3 := hηpos n
    show (∑' j : ℕ, ε (n + 1 + j)) < ηf (b n) (a (4 * b n)) (ε n)
    linarith
