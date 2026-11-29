import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R12.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R12.H2.R2
-- Credit: @tarnhold

private lemma greedy_step (N : ℕ) (hN : 0 < N) (S R : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hR : R ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ,
      (((R.filter (fun x => ¬ ∃ y ∈ S, N + x = y + t)).card : ℝ)) ≤
        (R.card : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) := by
  classical
  let D : Finset ℕ := Finset.Icc 1 (2 * N)
  have hDne : D.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hDcard : D.card = 2 * N := by simp [D]
  have hsum :
      R.card * S.card ≤ ∑ t ∈ D, (R.filter (fun x => ∃ y ∈ S, N + x = y + t)).card := by
    have hswap :
        (∑ t ∈ D, (R.filter (fun x => ∃ y ∈ S, N + x = y + t)).card) =
          ∑ x ∈ R, (D.filter (fun t => ∃ y ∈ S, N + x = y + t)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hpt : ∀ x ∈ R, S.card ≤ (D.filter (fun t => ∃ y ∈ S, N + x = y + t)).card := by
      intro x hxR
      have hxI : 1 ≤ x ∧ x ≤ N := Finset.mem_Icc.mp (hR hxR)
      let f : ℕ → ℕ := fun y => N + x - y
      have hsub : S.image f ⊆ D.filter (fun t => ∃ y ∈ S, N + x = y + t) := by
        intro t ht
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp ht
        have hyI : 1 ≤ y ∧ y ≤ N := Finset.mem_Icc.mp (hS hyS)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, ⟨y, hyS, by dsimp [f]; omega⟩⟩
      have hinj : Set.InjOn f (S : Set ℕ) := by
        intro y1 hy1 y2 hy2 heq
        have h1 : 1 ≤ y1 ∧ y1 ≤ N := Finset.mem_Icc.mp (hS hy1)
        have h2 : 1 ≤ y2 ∧ y2 ≤ N := Finset.mem_Icc.mp (hS hy2)
        dsimp [f] at heq
        omega
      calc
        S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (D.filter (fun t => ∃ y ∈ S, N + x = y + t)).card := Finset.card_le_card hsub
    calc
      R.card * S.card = ∑ _x ∈ R, S.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, (D.filter (fun t => ∃ y ∈ S, N + x = y + t)).card := Finset.sum_le_sum hpt
  obtain ⟨t, _, ht⟩ :
      ∃ t ∈ D, R.card * S.card ≤ D.card * (R.filter (fun x => ∃ y ∈ S, N + x = y + t)).card := by
    by_contra hno
    push Not at hno
    have hlt :
        ∑ t ∈ D, D.card * (R.filter (fun x => ∃ y ∈ S, N + x = y + t)).card <
          ∑ _t ∈ D, R.card * S.card :=
      Finset.sum_lt_sum_of_nonempty hDne fun t ht => hno t ht
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
    have hDpos : 0 < D.card := by omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  refine ⟨t, ?_⟩
  have hsplit :
      (R.filter (fun x => ∃ y ∈ S, N + x = y + t)).card +
        (R.filter (fun x => ¬ ∃ y ∈ S, N + x = y + t)).card = R.card :=
    Finset.card_filter_add_card_filter_not (s := R) (fun x => ∃ y ∈ S, N + x = y + t)
  rw [hDcard] at ht
  have hht : (R.card : ℝ) * (S.card : ℝ) ≤
      (2 * (N : ℝ)) * ((R.filter (fun x => ∃ y ∈ S, N + x = y + t)).card : ℝ) := by
    exact_mod_cast ht
  have hsp :
      ((R.filter (fun x => ∃ y ∈ S, N + x = y + t)).card : ℝ) +
        ((R.filter (fun x => ¬ ∃ y ∈ S, N + x = y + t)).card : ℝ) = (R.card : ℝ) := by
    exact_mod_cast hsplit
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hdiv :
      (R.card : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)) ≤
        ((R.filter (fun x => ∃ y ∈ S, N + x = y + t)).card : ℝ) :=
    (div_le_iff₀' h2N).mpr hht
  have hring : (R.card : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) =
      (R.card : ℝ) - (R.card : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)) := by ring
  linarith

private lemma greedy_iter (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    ∀ m : ℕ, ∃ (T R : Finset ℕ),
      T.card ≤ m ∧ R ⊆ Finset.Icc 1 N ∧
      (∀ x ∈ Finset.Icc 1 N, x ∉ R → ∃ t ∈ T, ∃ y ∈ S, N + x = y + t) ∧
      (R.card : ℝ) ≤ (N : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ m := by
  classical
  have hScard_le : S.card ≤ N := by
    have h := Finset.card_le_card hS
    simpa using h
  have hbase_nn : (0 : ℝ) ≤ 1 - (S.card : ℝ) / (2 * (N : ℝ)) := by
    have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hle : (S.card : ℝ) ≤ 2 * (N : ℝ) := by
      have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hScard_le
      linarith
    have hdiv : (S.card : ℝ) / (2 * (N : ℝ)) ≤ 1 := (div_le_one h2N).mpr hle
    linarith
  intro m
  induction m with
  | zero =>
    refine ⟨∅, Finset.Icc 1 N, by simp, Finset.Subset.refl _, ?_, ?_⟩
    · intro x hx hnot; exact (hnot hx).elim
    · simp
  | succ m ih =>
    obtain ⟨T, R, hTm, hRI, hcov, hRbd⟩ := ih
    obtain ⟨t, ht⟩ := greedy_step N hN S R hS hRI
    let R' : Finset ℕ := R.filter (fun x => ¬ ∃ y ∈ S, N + x = y + t)
    refine ⟨insert t T, R', ?_, (Finset.filter_subset _ _).trans hRI, ?_, ?_⟩
    · exact (Finset.card_insert_le t T).trans (Nat.add_le_add_right hTm 1)
    · intro x hxI hxnotR'
      by_cases hxR : x ∈ R
      · have hnot : ¬ (¬ ∃ y ∈ S, N + x = y + t) := fun h =>
          hxnotR' (Finset.mem_filter.mpr ⟨hxR, h⟩)
        push Not at hnot
        obtain ⟨y, hyS, heq⟩ := hnot
        exact ⟨t, Finset.mem_insert_self t T, y, hyS, heq⟩
      · obtain ⟨t0, ht0, y, hyS, heq⟩ := hcov x hxI hxR
        exact ⟨t0, Finset.mem_insert_of_mem ht0, y, hyS, heq⟩
    · calc
        (R'.card : ℝ)
            ≤ (R.card : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) := ht
        _ ≤ ((N : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ m) *
              (1 - (S.card : ℝ) / (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hRbd hbase_nn
        _ = (N : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ (m + 1) := by rw [pow_succ]; ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2.H2 := by
  classical
  intro N hN S hS hSne
  have hSposN : 0 < S.card := Finset.card_pos.mpr hSne
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSposN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge1
  have hScard_le : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_card hS
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  let u : ℝ := (S.card : ℝ) / (2 * (N : ℝ))
  have hu_le : u ≤ 1 := by
    dsimp [u]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hbase_nn : 0 ≤ 1 - u := by linarith
  let X : ℝ := 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (S.card : ℝ)
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  let m : ℕ := Nat.floor X + 1
  obtain ⟨T, R, hTm, _, hcov, hRbd⟩ := greedy_iter N hN S hS m
  have hm_gt : X < (m : ℝ) := by
    dsimp [m]
    push_cast
    exact Nat.lt_floor_add_one X
  have hm_le : (m : ℝ) ≤ X + 1 := by
    dsimp [m]
    push_cast
    linarith [Nat.floor_le hX_nn]
  have hR_lt_one : (R.card : ℝ) < 1 := by
    have h1 : (1 - u) ^ m ≤ Real.exp (-(m : ℝ) * u) := by
      have hexp : 1 - u ≤ Real.exp (-u) := by
        have h := Real.add_one_le_exp (-u)
        linarith
      calc
        (1 - u) ^ m ≤ (Real.exp (-u)) ^ m := pow_le_pow_left₀ hbase_nn hexp m
        _ = Real.exp ((m : ℝ) * (-u)) := (Real.exp_nat_mul (-u) m).symm
        _ = Real.exp (-(m : ℝ) * u) := by ring_nf
    have hmu : Real.log (N : ℝ) < (m : ℝ) * u := by
      have hXu : X * u = 1 + Real.log (N : ℝ) := by
        dsimp [X, u]
        field_simp
      have hu_pos : 0 < u := by dsimp [u]; positivity
      have : X * u < (m : ℝ) * u := mul_lt_mul_of_pos_right hm_gt hu_pos
      linarith
    have hNexp : (N : ℝ) * Real.exp (-(m : ℝ) * u) < 1 := by
      rw [← Real.exp_log hNpos, ← Real.exp_add]
      have : Real.log (N : ℝ) + -(m : ℝ) * u < 0 := by linarith
      simpa using Real.exp_lt_exp.mpr this
    calc
      (R.card : ℝ) ≤ (N : ℝ) * (1 - u) ^ m := hRbd
      _ ≤ (N : ℝ) * Real.exp (-(m : ℝ) * u) := mul_le_mul_of_nonneg_left h1 hNpos.le
      _ < 1 := hNexp
  have hRempty : R = ∅ := by
    have hR0 : R.card = 0 := by
      by_contra hne
      have hge1 : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    exact Finset.card_eq_zero.mp hR0
  refine ⟨T, ?_, ?_⟩
  · have hTle : (T.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hTm
    have hXS : X * (S.card : ℝ) = 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
      dsimp [X]
      exact div_mul_cancel₀ _ hSpos.ne'
    calc
      (T.card : ℝ) * (S.card : ℝ)
          ≤ (m : ℝ) * (S.card : ℝ) := mul_le_mul_of_nonneg_right hTle hSpos.le
      _ ≤ (X + 1) * (S.card : ℝ) := mul_le_mul_of_nonneg_right hm_le hSpos.le
      _ = X * (S.card : ℝ) + (S.card : ℝ) := by ring
      _ = 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) + (S.card : ℝ) := by rw [hXS]
      _ ≤ 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by nlinarith
  · intro x hx
    exact hcov x hx (by simp [hRempty])
