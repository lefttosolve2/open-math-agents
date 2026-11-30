import OMAStatements.S_mo_445902

-- Credit: @faddat

open OMA.S_mo_445902

theorem mo445902_aux_abs (r x n : ℝ) (hn : 0 < n) : |r - x / n| * n = |n * r - x| := by
  have h : n * r - x = (r - x / n) * n := by field_simp
  rw [h, abs_mul, abs_of_pos hn]

theorem mo445902_aux_alpha_le (r : ℝ) (n m : ℕ) : alpha r n ≤ |r - (m : ℝ) / (n : ℝ)| :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩ m

theorem mo445902_aux_dist_le (r : ℝ) (n : ℕ) (hn : 0 < n) :
    |(n : ℝ) * r - round ((n : ℝ) * r)| ≤ (n : ℝ) * alpha r n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : |(n : ℝ) * r - round ((n : ℝ) * r)| / n ≤ alpha r n := by
    apply le_ciInf
    intro m
    rw [div_le_iff₀ hn', mo445902_aux_abs r m n hn']
    exact_mod_cast round_le ((n : ℝ) * r) (m : ℤ)
  rw [div_le_iff₀ hn'] at h
  linarith

theorem mo445902_aux_alpha_le_dist (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (hn : 0 < n) :
    alpha r n ≤ |(n : ℝ) * r - round ((n : ℝ) * r)| / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ round ((n : ℝ) * r) := by
    rw [round_eq]; apply Int.floor_nonneg.mpr; positivity
  have h := mo445902_aux_alpha_le r n (round ((n : ℝ) * r)).toNat
  have hc : (((round ((n : ℝ) * r)).toNat : ℕ) : ℝ) = ((round ((n : ℝ) * r) : ℤ) : ℝ) := by
    have h1 := Int.toNat_of_nonneg h0
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h1
  rw [hc] at h
  rw [le_div_iff₀ hn']
  have h2 := mo445902_aux_abs r ((round ((n : ℝ) * r) : ℤ) : ℝ) n hn'
  nlinarith

theorem mo445902_aux_pos (r : ℝ) (hr : Irrational r) (n : ℕ) (hn : 0 < n) :
    0 < |(n : ℝ) * r - round ((n : ℝ) * r)| := by
  rw [abs_pos, sub_ne_zero]
  exact (hr.natCast_mul hn.ne').ne_int _

theorem mo445902_aux_eta (r : ℝ) (hr : Irrational r) (K : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ, 1 ≤ q → q < K → η ≤ |(q : ℝ) * r - round ((q : ℝ) * r)| := by
  induction K with
  | zero => exact ⟨1, one_pos, fun q _ h => absurd h (Nat.not_lt_zero q)⟩
  | succ K ih =>
    obtain ⟨η, hη, h⟩ := ih
    rcases Nat.eq_zero_or_pos K with hK | hK
    · exact ⟨1, one_pos, fun q h1 h2 => by omega⟩
    · refine ⟨min η |(K : ℝ) * r - round ((K : ℝ) * r)|, lt_min hη (mo445902_aux_pos r hr K hK), ?_⟩
      intro q h1 h2
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
      · exact (min_le_left _ _).trans (h q h1 h3)
      · subst h3; exact min_le_right _ _

theorem mo445902_aux_record (r : ℝ) (hr : Irrational r) (hr0 : 0 ≤ r) (k : ℕ) :
    1 ≤ appr r k ∧ ∀ q : ℕ, 1 ≤ q → q ≤ appr r k → alpha r (appr r k) ≤ alpha r q := by
  induction k with
  | zero =>
    have h0 : appr r 0 = 1 := rfl
    rw [h0]
    refine ⟨le_refl 1, ?_⟩
    intro q h1 h2
    have : q = 1 := le_antisymm h2 h1
    rw [this]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hS : appr r (k + 1) =
        sInf {m : ℕ | appr r k ≤ m ∧ alpha r m < alpha r (appr r k)} := rfl
    rw [hS]
    generalize appr r k = a at ih1 ih2
    have ha' : (0 : ℝ) < a := by exact_mod_cast ih1
    have hapos : 0 < alpha r a := by
      have h1 := mo445902_aux_pos r hr a ih1
      have h2 := mo445902_aux_dist_le r a ih1
      by_contra hneg
      have : (a : ℝ) * alpha r a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha'.le (not_lt.mp hneg)
      linarith
    have hne : {m : ℕ | a ≤ m ∧ alpha r m < alpha r a}.Nonempty := by
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / alpha r a)
      refine ⟨max a (m + 1), le_max_left _ _, ?_⟩
      generalize hMdef : max a (m + 1) = M
      have hmM : m + 1 ≤ M := by rw [← hMdef]; exact le_max_right _ _
      have hM : 0 < M := lt_of_lt_of_le (Nat.succ_pos m) hmM
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have h1 := mo445902_aux_alpha_le_dist r hr0 M hM
      have h2 : |(M : ℝ) * r - round ((M : ℝ) * r)| ≤ 1 / 2 := abs_sub_round _
      have h3 : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hmM
      rw [le_div_iff₀ hM'] at h1
      rw [div_lt_iff₀ hapos] at hm
      have h4 := mul_le_mul_of_nonneg_left h3 hapos.le
      have h5 : alpha r M * M < alpha r a * M := by linarith
      exact lt_of_mul_lt_mul_right h5 hM'.le
    have hmem := Nat.sInf_mem hne
    generalize hbdef : sInf {m : ℕ | a ≤ m ∧ alpha r m < alpha r a} = b at hmem
    refine ⟨ih1.trans hmem.1, ?_⟩
    intro q h1 h2
    rcases eq_or_lt_of_le h2 with h3 | h3
    · rw [h3]
    · have hq : q ∉ {m : ℕ | a ≤ m ∧ alpha r m < alpha r a} := by
        rw [← hbdef] at h3
        exact Nat.notMem_of_lt_sInf h3
      have h4 : alpha r a ≤ alpha r q := by
        by_cases hqa : q ≤ a
        · exact ih2 q h1 hqa
        · by_contra hc
          exact hq ⟨(not_le.mp hqa).le, not_le.mp hc⟩
      exact hmem.2.le.trans h4

theorem mo445902_aux_small (r : ℝ) (hr : Irrational r) (hr0 : 0 ≤ r) (η : ℝ) (hη : 0 < η) :
    ∃ A : ℕ, ∀ a : ℕ, A ≤ a → 1 ≤ a →
      (∀ q : ℕ, 1 ≤ q → q ≤ a → alpha r a ≤ alpha r q) →
      |(a : ℝ) * r - round ((a : ℝ) * r)| < η := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
  obtain ⟨η', hη', hmin⟩ := mo445902_aux_eta r hr (K + 1)
  obtain ⟨A, hA⟩ := exists_nat_gt (1 / η')
  refine ⟨A, fun a hAa ha hrec => ?_⟩
  obtain ⟨q, hq0, hqa, hq⟩ := Real.exists_nat_abs_mul_sub_round_le r ha
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by linarith
  have hqK : K + 1 ≤ q := by
    by_contra hlt
    have h1 := hmin q hq0 (not_le.mp hlt)
    have h2 : (1 : ℝ) / ((a : ℝ) + 1) < η' := by
      rw [div_lt_iff₀ ha1]
      rw [div_lt_iff₀ hη'] at hA
      have h3 : (A : ℝ) ≤ a := by exact_mod_cast hAa
      have h4 := mul_le_mul_of_nonneg_right h3 hη'.le
      linarith
    linarith
  have h1 := mo445902_aux_dist_le r a ha
  have h2 := hrec q hq0 hqa
  have h3 := mo445902_aux_alpha_le_dist r hr0 q hq0
  rw [le_div_iff₀ hq'] at h3
  rw [le_div_iff₀ ha1] at hq
  -- h3 : alpha r q * q ≤ d(q r),  hq : d(q r) * (a + 1) ≤ 1
  have hαq : alpha r a * q * ((a : ℝ) + 1) ≤ 1 := by
    have h4 : alpha r a * q ≤ |(q : ℝ) * r - round ((q : ℝ) * r)| :=
      (mul_le_mul_of_nonneg_right h2 hq'.le).trans h3
    exact (mul_le_mul_of_nonneg_right h4 ha1.le).trans hq
  have hKq : (K : ℝ) + 1 ≤ q := by exact_mod_cast hqK
  rw [div_lt_iff₀ hη] at hK
  -- d(a r) ≤ a * alpha r a, and alpha r a * q * (a+1) ≤ 1, q ≥ K+1, 1 < K η
  have hαnn : 0 ≤ alpha r a := by
    by_contra hneg
    have h5 : (a : ℝ) * alpha r a < 0 := mul_neg_of_pos_of_neg ha' (not_le.mp hneg)
    linarith [abs_nonneg ((a : ℝ) * r - round ((a : ℝ) * r))]
  have h6 : alpha r a * (a : ℝ) * ((K : ℝ) + 1) ≤ alpha r a * (a : ℝ) * q :=
    mul_le_mul_of_nonneg_left hKq (mul_nonneg hαnn ha'.le)
  have h7 : alpha r a * (a : ℝ) * q ≤ 1 := by nlinarith [mul_nonneg hαnn hq'.le]
  have h8 : (a : ℝ) * alpha r a * ((K : ℝ) + 1) ≤ 1 := by linarith
  have h9 : |(a : ℝ) * r - round ((a : ℝ) * r)| * ((K : ℝ) + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h8
  have h10 : (1 : ℝ) < η * ((K : ℝ) + 1) := by linarith
  have h11 : |(a : ℝ) * r - round ((a : ℝ) * r)| * ((K : ℝ) + 1) < η * ((K : ℝ) + 1) := by
    linarith
  exact lt_of_mul_lt_mul_right h11 (by positivity)

theorem mo445902_aux_sep (r : ℝ) (hr : Irrational r) (hr0 : 0 ≤ r) (D : ℕ) :
    ∃ A : ℕ, ∀ a b : ℕ, A ≤ a → a < b → a ∈ Set.range (appr r) → b ∈ Set.range (appr r) →
      a + D ≤ b := by
  obtain ⟨η, hη, hmin⟩ := mo445902_aux_eta r hr D
  obtain ⟨A, hA⟩ := mo445902_aux_small r hr hr0 (η / 2) (half_pos hη)
  refine ⟨A, ?_⟩
  intro a b hAa hab ha hb
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hri := mo445902_aux_record r hr hr0 i
  have hrj := mo445902_aux_record r hr hr0 j
  rw [hi] at hri
  rw [hj] at hrj
  have h1 := hA a hAa hri.1 hri.2
  have h2 := hA b (hAa.trans hab.le) hrj.1 hrj.2
  by_contra hlt
  have hd1 : 1 ≤ b - a := by omega
  have hd2 : b - a < D := by omega
  have h3 := hmin (b - a) hd1 hd2
  have h4 := round_le (((b - a : ℕ) : ℝ) * r) (round ((b : ℝ) * r) - round ((a : ℝ) * r))
  have h5 : ((b - a : ℕ) : ℝ) * r - ((round ((b : ℝ) * r) - round ((a : ℝ) * r) : ℤ) : ℝ)
      = ((b : ℝ) * r - round ((b : ℝ) * r)) - ((a : ℝ) * r - round ((a : ℝ) * r)) := by
    rw [Nat.cast_sub hab.le]; push_cast; ring
  rw [h5] at h4
  have h6 : |((b : ℝ) * r - round ((b : ℝ) * r)) - ((a : ℝ) * r - round ((a : ℝ) * r))|
      ≤ |(b : ℝ) * r - round ((b : ℝ) * r)| + |(a : ℝ) * r - round ((a : ℝ) * r)| := by
    rw [abs_le]
    constructor <;>
      linarith [le_abs_self ((b : ℝ) * r - round ((b : ℝ) * r)),
        neg_abs_le ((b : ℝ) * r - round ((b : ℝ) * r)),
        le_abs_self ((a : ℝ) * r - round ((a : ℝ) * r)),
        neg_abs_le ((a : ℝ) * r - round ((a : ℝ) * r))]
  linarith

theorem mo445902_aux_count (S : Set ℕ) (D A : ℕ) (hD : 0 < D)
    (hsep : ∀ a b : ℕ, A ≤ a → a < b → a ∈ S → b ∈ S → a + D ≤ b) (n : ℕ) :
    (S ∩ Set.Icc 1 (n + 1)).ncard ≤ A + ((n + 1) / D + 1) := by
  have hsub : S ∩ Set.Icc 1 (n + 1) ⊆
      (↑(Finset.range A) : Set ℕ) ∪ {a | a ∈ S ∧ A ≤ a ∧ a ≤ n + 1} := by
    intro a ha
    by_cases h : a < A
    · left; simpa using h
    · right; exact ⟨ha.1, not_lt.mp h, ha.2.2⟩
  have hfin2 : {a | a ∈ S ∧ A ≤ a ∧ a ≤ n + 1}.Finite :=
    (Set.finite_Iic (n + 1)).subset (fun a ha => ha.2.2)
  have h1 : (S ∩ Set.Icc 1 (n + 1)).ncard ≤
      ((↑(Finset.range A) : Set ℕ) ∪ {a | a ∈ S ∧ A ≤ a ∧ a ≤ n + 1}).ncard :=
    Set.ncard_le_ncard hsub ((Finset.finite_toSet _).union hfin2)
  have h2 := Set.ncard_union_le (↑(Finset.range A) : Set ℕ) {a | a ∈ S ∧ A ≤ a ∧ a ≤ n + 1}
  have h3 : (↑(Finset.range A) : Set ℕ).ncard = A := by
    rw [Set.ncard_coe_finset, Finset.card_range]
  have h4 : {a | a ∈ S ∧ A ≤ a ∧ a ≤ n + 1}.ncard ≤
      (↑(Finset.range ((n + 1) / D + 1)) : Set ℕ).ncard := by
    have key : ∀ a b : ℕ, a ∈ {a | a ∈ S ∧ A ≤ a ∧ a ≤ n + 1} →
        b ∈ {a | a ∈ S ∧ A ≤ a ∧ a ≤ n + 1} → a / D = b / D → ¬ a < b := by
      intro a b ha hb hab h
      have h5 := hsep a b ha.2.1 h ha.1 hb.1
      have h6 : a / D + 1 ≤ b / D := by
        calc a / D + 1 = (a + D) / D := (Nat.add_div_right a hD).symm
          _ ≤ b / D := Nat.div_le_div_right h5
      omega
    apply Set.ncard_le_ncard_of_injOn (fun a => a / D)
    · intro a ha
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.2.2)
    · intro a ha b hb hab
      have hab' : a / D = b / D := hab
      have k1 := key a b ha hb hab'
      have k2 := key b a hb ha hab'.symm
      omega
  rw [Set.ncard_coe_finset, Finset.card_range] at h4
  omega

theorem mo445902_aux_thin (r : ℝ) (hr : Irrational r) (hr0 : 0 ≤ r) :
    IsThin (Set.range (appr r)) := by
  unfold IsThin
  apply Filter.Tendsto.limsup_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt (2 / ε)
  have hD' : (0 : ℝ) < D := lt_trans (div_pos two_pos hε) hD
  have hD0 : 0 < D := by exact_mod_cast hD'
  obtain ⟨A, hA⟩ := mo445902_aux_sep r hr hr0 D
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((A : ℝ) + 1) / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hc := mo445902_aux_count (Set.range (appr r)) D A hD0 hA n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc' : ((Set.range (appr r) ∩ Set.Icc 1 (n + 1)).ncard : ℝ) ≤
      A + (((n : ℝ) + 1) / D + 1) := by
    have h1 : ((Set.range (appr r) ∩ Set.Icc 1 (n + 1)).ncard : ℝ) ≤
        ((A + ((n + 1) / D + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    have h2 : (((n + 1) / D : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / D := by
      have h3 := Nat.cast_div_le (α := ℝ) (m := n + 1) (n := D)
      simpa using h3
    push_cast at h1
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn1]
  have e1 : ((n : ℝ) + 1) / D ≤ (ε / 2) * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ hD']
    rw [div_lt_iff₀ hε] at hD
    nlinarith [mul_pos hn1 (sub_pos.mpr hD)]
  have e2 : (A : ℝ) + 1 < (ε / 2) * ((n : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hN
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h4 := mul_le_mul_of_nonneg_right h3 hε.le
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_445902.main :=
  ⟨Real.sqrt 2, irrational_sqrt_two, mo445902_aux_thin _ irrational_sqrt_two (Real.sqrt_nonneg 2)⟩
