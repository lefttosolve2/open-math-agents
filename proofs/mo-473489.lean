import OMAStatements.S_mo_473489

open Filter MeasureTheory
open scoped ENNReal Topology

private def X (n : ℕ) : ℝ := 2 ^ (4 ^ n : ℕ)

private lemma X_two (n : ℕ) : 2 ≤ X n := by
  unfold X
  exact le_self_pow₀ (by norm_num) (by positivity)

private lemma X_step (n : ℕ) : X (n + 1) = X n ^ 4 := by
  simp [X, pow_succ (4 : ℕ), pow_mul]

private lemma X_mono : StrictMono X := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [X_step]
  have h := X_two n
  nlinarith [sq_nonneg (X n), mul_nonneg (show 0 ≤ X n ^ 3 by positivity) (show 0 ≤ X n - 2 by linarith)]

private lemma X_large (t : ℝ) : ∃ n : ℕ, t < X n := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt t (show (1 : ℝ) < 2 by norm_num)
  have aux (n : ℕ) : n ≤ (4 : ℕ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have : 0 < (4 : ℕ)^n := by positivity
      omega
  exact ⟨k, hk.trans_le (pow_le_pow_right₀ (by norm_num) (aux k))⟩

private noncomputable def idx (t : ℝ) : ℕ := by
  classical
  exact Nat.find (show ∃ n : ℕ, t < X (n + 1) from by
    obtain ⟨n, hn⟩ := X_large t
    exact ⟨n, hn.trans (X_mono (Nat.lt_succ_self n))⟩)

private lemma idx_spec (t : ℝ) : t < X (idx t + 1) := by
  classical
  unfold idx
  exact Nat.find_spec (p := fun n => t < X (n + 1)) _

private lemma idx_le {t : ℝ} {n : ℕ} (h : t < X (n + 1)) : idx t ≤ n := by
  classical
  unfold idx
  exact Nat.find_min' (p := fun n => t < X (n + 1)) _ h

private noncomputable def f (t : ℝ) : ℝ := 1 / X (idx t) ^ 3

private lemma X_pos (n : ℕ) : 0 < X n := lt_of_lt_of_le (by norm_num) (X_two n)

private lemma inv_mono {m n : ℕ} (hm : m ≤ n) : 1 / X n ^ 3 ≤ 1 / X m ^ 3 := by
  have hp := X_pos m
  exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact X_mono.monotone hm)

private lemma f_integral : (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (f t)) = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨n, hn⟩ := X_large ((r : ℝ) + 1)
  have hnpos := X_pos n
  have hsub : Set.Ico (X n) (X (n + 1)) ⊆ Set.Ici (0 : ℝ) :=
    fun t ht => hnpos.le.trans ht.1
  calc
    (r : ENNReal) ≤ ENNReal.ofReal ((1 / X n ^ 3) * (X (n + 1) - X n)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), X_step]
      have hh : (r : ℝ) ≤ X n - 1 := by linarith
      calc
        (r : ℝ) * X n ^ 3 ≤ (X n - 1) * X n ^ 3 := by gcongr
        _ ≤ X n ^ 4 - X n := by
          have hpow : X n ≤ X n ^ 3 := le_self_pow₀ (by linarith [X_two n]) (by decide)
          nlinarith
    _ = ∫⁻ _ in Set.Ico (X n) (X (n + 1)), ENNReal.ofReal (1 / X n ^ 3) := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Ico, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ t in Set.Ico (X n) (X (n + 1)), ENNReal.ofReal (f t) := by
      apply setLIntegral_mono' measurableSet_Ico
      intro t ht
      exact ENNReal.ofReal_le_ofReal (inv_mono (idx_le ht.2))
    _ ≤ _ := lintegral_mono_set hsub

theorem OMA.solution : type_of% @OMA.S_mo_473489.main := by
  intro H
  obtain ⟨h, hp, _, _, hle, _, hr⟩ := H f (fun t _ => by dsimp [f]; have := X_pos (idx t); positivity)
    (fun a _ b _ hab => inv_mono (idx_le (hab.trans_lt (idx_spec b)))) f_integral
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hr 2 (by norm_num)).eventually_const_lt
    (show (1 / 4 : ℝ) < (2 : ℝ)⁻¹ by norm_num))
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt T (show (1 : ℝ) < 2 by norm_num)
  let c : ℝ := h (2 ^ K) * (2 ^ K : ℝ)^2
  have hc : 0 < c := mul_pos (hp _ (by positivity)) (by positivity)
  have lower (k : ℕ) (hk : K ≤ k) : c ≤ h (2 ^ k) * (2 ^ k : ℝ)^2 := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have ht : T ≤ (2 : ℝ)^k := hK.le.trans (pow_le_pow_right₀ (by norm_num) hk)
      have hs := (lt_div_iff₀ (hp (2 ^ k) (by positivity))).mp (hT _ ht)
      change (1 / 4 : ℝ) * h (2 ^ k) < h (2 * 2 ^ k) at hs
      rw [pow_succ, mul_comm (2 ^ k : ℝ) 2]
      refine ih.trans ?_
      calc
        h (2 ^ k) * (2 ^ k : ℝ)^2 = ((1 / 4) * h (2 ^ k)) * (2 * 2 ^ k : ℝ)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hs.le (by positivity)
  obtain ⟨n, hn⟩ := X_large (max (1 / c) ((2 : ℝ)^K))
  have hk : K ≤ (4 : ℕ)^n := by
    by_contra! hh
    exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num) hh.le : X n ≤ (2 : ℝ)^K))
      ((le_max_right _ _).trans_lt hn)
  have hi : n ≤ idx (X n) := by
    by_contra! hh
    exact (not_lt_of_ge (X_mono.monotone (Nat.succ_le_of_lt hh))) (idx_spec (X n))
  have hub : h (X n) ≤ 1 / X n ^ 3 := (hle _ (X_pos n).le).trans (inv_mono hi)
  have hlow : c ≤ h (X n) * X n ^ 2 := lower _ hk
  have hx := X_pos n
  have hfin : c ≤ 1 / X n := by
    refine hlow.trans ((mul_le_mul_of_nonneg_right hub (sq_nonneg (X n))).trans_eq ?_)
    field_simp
  have hc' := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hn : 1 / c < X n)
  have hh' := (le_div_iff₀ hx).mp hfin
  nlinarith
