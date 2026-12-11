import OMAReductions.R_oeis_a309229_R1

-- Step oeis-a309229.R1.H1: hypothesis H1 of reduction oeis-a309229.R1
-- Credit: @josephabickel
-- H1 := (∀ n : ℕ, ∀ hn : 1 < n, ((Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) + (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n) = -g n) ∧ 2 * ((∑ i ∈ Finset.Icc 1 n, T i n : ℚ) / n) = -g n)

open OMA.S_oeis_a309229

private lemma card_filter_dvd_Icc {n d : ℕ} (hd : d ∣ n) (hd0 : 0 < d) :
    ((Finset.Icc 1 n).filter (fun i => d ∣ i)).card = n / d := by
  have hcard : ((Finset.Icc 1 n).filter (fun i => d ∣ i)).card = (Finset.Icc 1 (n / d)).card := by
    symm
    refine Finset.card_bij (fun k _ => d * k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · calc d * k ≤ d * (n / d) := Nat.mul_le_mul_left d hk.2
          _ = n := Nat.mul_div_cancel' hd
    · intro k₁ _ k₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hd0 h
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      rcases hi.2 with ⟨k, rfl⟩
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk
        have : k = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact hi.1.2)
  rw [hcard]
  simp

private lemma sum_A191898_diag_eq_zero {n : ℕ} (hn : 1 < n) : T n n = 0 := by
  unfold T A191898 g
  have hinner : ∀ i ∈ Finset.Icc 1 n,
      ∑ d ∈ (Nat.gcd i n).divisors, (ArithmeticFunction.moebius d : ℤ) * d =
      ∑ d ∈ n.divisors, if d ∣ i then (ArithmeticFunction.moebius d : ℤ) * d else 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    have hg0 : Nat.gcd i n ≠ 0 := by
      intro h
      have := (Nat.gcd_eq_zero_iff.mp h).2
      omega
    have hn0 : n ≠ 0 := by omega
    tauto
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hterm : ∀ d ∈ n.divisors,
      ∑ i ∈ Finset.Icc 1 n, (if d ∣ i then (ArithmeticFunction.moebius d : ℤ) * (d : ℤ) else 0) =
      (n : ℤ) * (ArithmeticFunction.moebius d : ℤ) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_dvd_Icc hd.1 hd0]
    have hmul : ((n / d : ℕ) : ℤ) * (d : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hd.1
    calc ((n / d : ℕ) : ℤ) * ((ArithmeticFunction.moebius d : ℤ) * (d : ℤ))
        = (((n / d : ℕ) : ℤ) * (d : ℤ)) * (ArithmeticFunction.moebius d : ℤ) := by ring
      _ = (n : ℤ) * (ArithmeticFunction.moebius d : ℤ) := by rw [hmul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hmob : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
    have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne (by omega)]
    rw [ArithmeticFunction.mul_apply] at h1
    have h2 : ∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
        ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [Nat.mem_divisors] at hd
      have hnd : n / d ≠ 0 := by
        have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd.1
        exact Nat.ne_of_gt (Nat.div_pos hdle (Nat.pos_of_dvd_of_pos hd.1 (by omega)))
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hnd]
    exact h2.symm.trans h1
  rw [hmob, mul_zero]

private lemma gcd_sub_self_left {n m : ℕ} (hm : m ≤ n) : Nat.gcd (n - m) n = Nat.gcd m n := by
  calc Nat.gcd (n - m) n
      = Nat.gcd (n - m) (m + (n - m)) := by rw [Nat.add_sub_of_le hm]
    _ = Nat.gcd (n - m) m := Nat.gcd_add_self_right (n - m) m
    _ = Nat.gcd m (n - m) := Nat.gcd_comm (n - m) m
    _ = Nat.gcd m ((n - m) + m) := (Nat.gcd_add_self_right m (n - m)).symm
    _ = Nat.gcd m n := by rw [Nat.sub_add_cancel hm]

private lemma T_pred_diag {n : ℕ} (hn : 1 < n) : T (n - 1) n = -g n := by
  have h0 := sum_A191898_diag_eq_zero hn
  have hsplit : T n n = T (n - 1) n + A191898 n n := by
    unfold T
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hAn : A191898 n n = g n := by
    unfold A191898
    rw [Nat.gcd_self]
  linarith

private lemma T_symm {n i : ℕ} (hn : 1 < n) (hi : i ≤ n - 1) :
    T i n + T (n - 1 - i) n = -g n := by
  have hsplit : T (n - 1) n = T i n + ∑ j ∈ Finset.Icc (i + 1) (n - 1), A191898 j n := by
    unfold T
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
  have hrev : ∑ j ∈ Finset.Icc (i + 1) (n - 1), A191898 j n = T (n - 1 - i) n := by
    unfold T
    symm
    refine Finset.sum_nbij (fun m => n - m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      unfold A191898
      rw [gcd_sub_self_left (by omega)]
  rw [hrev] at hsplit
  linarith [T_pred_diag hn]

theorem OMA.solution : OMA.R_oeis_a309229_R1.H1 := by
  intro n hn
  let σ : ℕ → ℕ := fun i => if i = n then n - 1 else if i = n - 1 then n else n - 1 - i
  have hσ_mem : ∀ i ∈ Finset.Icc 1 n, σ i ∈ Finset.Icc 1 n := by
    intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    dsimp only [σ]
    split_ifs <;> omega
  have hσ_inv : ∀ i ∈ Finset.Icc 1 n, σ (σ i) = i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    dsimp only [σ]
    split_ifs <;> omega
  have hσ_sum : ∀ i ∈ Finset.Icc 1 n, T i n + T (σ i) n = -g n := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    dsimp only [σ]
    split_ifs with h1 h2
    · subst h1
      rw [sum_A191898_diag_eq_zero hn, T_pred_diag hn, zero_add]
    · rw [h2, sum_A191898_diag_eq_zero hn, T_pred_diag hn, add_zero]
    · exact T_symm hn (by omega)
  constructor
  · set M := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n)
    set m := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n)
    obtain ⟨iM, hiM, hTiM⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n)
    obtain ⟨im, him, hTim⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hn.le) (fun i => T i n)
    have hle : M + m ≤ -g n := by
      have hm_le : m ≤ T (σ iM) n := Finset.inf'_le (fun i => T i n) (hσ_mem iM hiM)
      linarith [hσ_sum iM hiM]
    have hge : -g n ≤ M + m := by
      have hM_ge : T (σ im) n ≤ M := Finset.le_sup' (fun i => T i n) (hσ_mem im him)
      linarith [hσ_sum im him]
    omega
  · have hsum_int : 2 * ∑ i ∈ Finset.Icc 1 n, T i n = (n : ℤ) * (-g n) := by
      have hbij : ∑ i ∈ Finset.Icc 1 n, T (σ i) n = ∑ i ∈ Finset.Icc 1 n, T i n := by
        refine Finset.sum_nbij σ hσ_mem ?_ ?_ (fun _ _ => rfl)
        · intro a ha b hb h
          have ha' := hσ_inv a ha
          have hb' := hσ_inv b hb
          rw [← ha', ← hb', h]
        · intro b hb
          exact ⟨σ b, hσ_mem b hb, hσ_inv b hb⟩
      have hpair : ∑ i ∈ Finset.Icc 1 n, (T i n + T (σ i) n) = (n : ℤ) * (-g n) := by
        rw [Finset.sum_congr rfl hσ_sum, Finset.sum_const, Nat.card_Icc]
        simp
      rw [Finset.sum_add_distrib, hbij] at hpair
      linarith
    have hsum_q : 2 * (∑ i ∈ Finset.Icc 1 n, (T i n : ℚ)) = (n : ℚ) * (-(g n : ℚ)) := by
      exact_mod_cast hsum_int
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
    linarith
