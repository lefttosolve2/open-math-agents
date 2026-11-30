import OMAStatements.S_oeis_a276436
-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.P_oeis_a276436

open Polynomial Filter

private def NonnegPoly (p : ℤ[X]) : Prop :=
  ∀ k : ℕ, 0 ≤ p.coeff k

private lemma nonnegPoly_one : NonnegPoly (1 : ℤ[X]) := by
  intro k
  rw [Polynomial.coeff_one]
  split_ifs <;> omega

private lemma nonnegPoly_X : NonnegPoly (X : ℤ[X]) := by
  intro k
  rw [Polynomial.coeff_X]
  split_ifs <;> omega

private lemma nonnegPoly_add {p q : ℤ[X]} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p + q) := by
  intro k
  rw [Polynomial.coeff_add]
  exact add_nonneg (hp k) (hq k)

private lemma nonnegPoly_mul {p q : ℤ[X]} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p * q) := by
  intro k
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hp ij.1) (hq ij.2)

private lemma nonnegPoly_pow {p : ℤ[X]} (hp : NonnegPoly p) (m : ℕ) :
    NonnegPoly (p ^ m) := by
  induction m with
  | zero => simpa using nonnegPoly_one
  | succ m ih => rw [pow_succ]; exact nonnegPoly_mul ih hp

private lemma step_nonneg (N i : ℕ) : NonnegPoly (OMA.S_oeis_a276436.step N i) := by
  induction i with
  | zero => exact nonnegPoly_pow nonnegPoly_X N
  | succ i ih =>
    simpa [OMA.S_oeis_a276436.step] using nonnegPoly_pow (nonnegPoly_add nonnegPoly_X ih) _

private lemma a_nonneg (n : ℕ) : 0 ≤ OMA.S_oeis_a276436.a n :=
  step_nonneg (n + 1) ((n + 1) - 1) n

private lemma eval₂_nonneg {p : ℤ[X]} (hp : NonnegPoly p) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Polynomial.eval₂ (Int.castRingHom ℝ) x p := by
  rw [Polynomial.eval₂_eq_sum]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (by simp only [Int.coe_castRingHom]; exact_mod_cast hp k) (pow_nonneg hx k)

private lemma coeff_mul_pow_le_eval₂ {p : ℤ[X]} (hp : NonnegPoly p) {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) : (p.coeff n : ℝ) * x ^ n ≤ Polynomial.eval₂ (Int.castRingHom ℝ) x p := by
  by_cases h0 : p.coeff n = 0
  · simp only [h0, Int.cast_zero, zero_mul]
    exact eval₂_nonneg hp hx
  · rw [Polynomial.eval₂_eq_sum]
    have hmem : n ∈ p.support := Polynomial.mem_support_iff.mpr h0
    exact Finset.single_le_sum (f := fun k => (p.coeff k : ℝ) * x ^ k)
      (fun k _ => mul_nonneg (by exact_mod_cast hp k) (pow_nonneg hx k)) hmem

private def tower (x : ℝ) : ℕ → ℝ → ℝ
  | 0, y => y
  | m + 1, y => tower x m ((x + y) ^ (m + 1))

private lemma tower_mono {x : ℝ} (hx : 0 ≤ x) :
    ∀ (m : ℕ) {y₁ y₂ : ℝ}, 0 ≤ y₁ → y₁ ≤ y₂ → tower x m y₁ ≤ tower x m y₂
  | 0, _, _, _, hle => hle
  | m + 1, y₁, y₂, hy₁, hle => by
    simp only [tower]
    exact tower_mono hx m (pow_nonneg (by linarith) _)
      (pow_le_pow_left₀ (by linarith) (by linarith) _)

private lemma eval₂_step_eq_tower (x : ℝ) (N : ℕ) :
    ∀ m : ℕ, m ≤ N - 1 →
      Polynomial.eval₂ (Int.castRingHom ℝ) x (OMA.S_oeis_a276436.step N (N - 1)) =
      tower x m (Polynomial.eval₂ (Int.castRingHom ℝ) x
        (OMA.S_oeis_a276436.step N (N - 1 - m)))
  | 0, _ => by simp [tower]
  | m + 1, hm => by
    have ih := eval₂_step_eq_tower x N m (by omega)
    rw [ih]
    have hidx : N - 1 - m = (N - 1 - (m + 1)) + 1 := by omega
    have hexp : N - 1 - (N - 1 - (m + 1)) = m + 1 := by omega
    rw [hidx, OMA.S_oeis_a276436.step, hexp]
    simp [tower, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X]

private lemma eval₂_step_le_r_sub_x {x r : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) (hr1 : r ≤ 1)
    {M : ℕ} (hrM : r ^ M ≤ r - x) (N : ℕ) (hMN : M ≤ N) :
    ∀ i : ℕ, i ≤ N - 1 - M →
      Polynomial.eval₂ (Int.castRingHom ℝ) x (OMA.S_oeis_a276436.step N i) ≤ r - x
  | 0, _ => by
    simp only [OMA.S_oeis_a276436.step, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    calc x ^ N ≤ r ^ N := pow_le_pow_left₀ hx0 hxr N
      _ ≤ r ^ M := pow_le_pow_of_le_one (by linarith) hr1 hMN
      _ ≤ r - x := hrM
  | i + 1, hi => by
    have hih := eval₂_step_le_r_sub_x hx0 hxr hr1 hrM N hMN i (by omega)
    have hnonneg : 0 ≤ Polynomial.eval₂ (Int.castRingHom ℝ) x (OMA.S_oeis_a276436.step N i) :=
      eval₂_nonneg (step_nonneg N i) hx0
    have hexp : M ≤ N - 1 - i := by omega
    simp only [OMA.S_oeis_a276436.step, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_X]
    calc (x + Polynomial.eval₂ (Int.castRingHom ℝ) x (OMA.S_oeis_a276436.step N i)) ^
          (N - 1 - i)
        ≤ r ^ (N - 1 - i) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ r ^ M := pow_le_pow_of_le_one (by linarith) hr1 hexp
      _ ≤ r - x := hrM

private lemma uniform_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ (M : ℕ) (B : ℝ), ∀ n : ℕ, M ≤ n →
      (OMA.S_oeis_a276436.a n : ℝ) * x ^ n ≤ B := by
  set r : ℝ := (1 + x) / 2
  have hxr : x < r := by simp [r]; linarith
  have hr1 : r < 1 := by simp [r]; linarith
  have hr0 : 0 ≤ r := by linarith
  have hdiff : 0 < r - x := by linarith
  have htend : Tendsto (fun m : ℕ => r ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  obtain ⟨M, hM⟩ := (Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hdiff)))
  refine ⟨M, tower x M (r - x), fun n hn => ?_⟩
  have hN : M ≤ n + 1 := by omega
  have h1 : (OMA.S_oeis_a276436.a n : ℝ) * x ^ n ≤
      Polynomial.eval₂ (Int.castRingHom ℝ) x (OMA.S_oeis_a276436.f (n + 1)) :=
    coeff_mul_pow_le_eval₂ (step_nonneg (n + 1) ((n + 1) - 1)) hx0.le n
  have h2 : Polynomial.eval₂ (Int.castRingHom ℝ) x (OMA.S_oeis_a276436.f (n + 1)) =
      tower x M (Polynomial.eval₂ (Int.castRingHom ℝ) x
        (OMA.S_oeis_a276436.step (n + 1) ((n + 1) - 1 - M))) := by
    simpa [OMA.S_oeis_a276436.f] using eval₂_step_eq_tower x (n + 1) M (by omega)
  have h3 : Polynomial.eval₂ (Int.castRingHom ℝ) x
      (OMA.S_oeis_a276436.step (n + 1) ((n + 1) - 1 - M)) ≤ r - x :=
    eval₂_step_le_r_sub_x hx0.le hxr.le hr1.le (hM M le_rfl).le (n + 1) hN _ le_rfl
  have h4 : 0 ≤ Polynomial.eval₂ (Int.castRingHom ℝ) x
      (OMA.S_oeis_a276436.step (n + 1) ((n + 1) - 1 - M)) :=
    eval₂_nonneg (step_nonneg (n + 1) _) hx0.le
  calc (OMA.S_oeis_a276436.a n : ℝ) * x ^ n
      ≤ Polynomial.eval₂ (Int.castRingHom ℝ) x (OMA.S_oeis_a276436.f (n + 1)) := h1
    _ = tower x M (Polynomial.eval₂ (Int.castRingHom ℝ) x
          (OMA.S_oeis_a276436.step (n + 1) ((n + 1) - 1 - M))) := h2
    _ ≤ tower x M (r - x) := tower_mono hx0.le M h4 h3

end OMA.P_oeis_a276436

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276436.main) := by
  rintro ⟨hzero, -, c, hc1, -, htend⟩
  have hc0 : 0 < c := by linarith
  set x : ℝ := (1 + 1 / c) / 2
  have hinv_pos : 0 < 1 / c := one_div_pos.mpr hc0
  have hinv_lt : 1 / c < 1 := by rw [div_lt_one hc0]; exact hc1
  have hx0 : 0 < x := by dsimp only [x]; linarith
  have hx1 : x < 1 := by dsimp only [x]; linarith
  have hcx : 1 < c * x := by
    have : c * x = (c + 1) / 2 := by
      simp only [x]
      field_simp [hc0.ne']
    linarith
  set q : ℝ := (1 + c * x) / 2
  have hq1 : 1 < q := by simp [q]; linarith
  have hq_lt : q / x < c := by
    rw [div_lt_iff₀ hx0]
    simp only [q]
    linarith
  obtain ⟨M, B, hB⟩ := OMA.P_oeis_a276436.uniform_bound hx0 hx1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Ioi_mem_nhds hq_lt))
  set N₁ : ℕ := max (max N₀ 9) M
  have hpos : ∀ n : ℕ, 9 ≤ n → (0 : ℝ) < (OMA.S_oeis_a276436.a n : ℝ) := by
    intro n hn
    have hne : OMA.S_oeis_a276436.a n ≠ 0 := by
      intro h
      have := (hzero n).mp h
      omega
    have hge : 0 ≤ OMA.S_oeis_a276436.a n := OMA.P_oeis_a276436.a_nonneg n
    exact Int.cast_pos.mpr (lt_of_le_of_ne hge (Ne.symm hne))
  have hstep : ∀ k : ℕ,
      (OMA.S_oeis_a276436.a N₁ : ℝ) * x ^ N₁ * q ^ k ≤
      (OMA.S_oeis_a276436.a (N₁ + k) : ℝ) * x ^ (N₁ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hn0 : N₀ ≤ N₁ + k := by omega
      have hn9 : 9 ≤ N₁ + k := by omega
      have ha_pos : (0 : ℝ) < (OMA.S_oeis_a276436.a (N₁ + k) : ℝ) := hpos (N₁ + k) hn9
      have hrat : q / x < (OMA.S_oeis_a276436.a (N₁ + k + 1) : ℝ) /
          (OMA.S_oeis_a276436.a (N₁ + k) : ℝ) := hN₀ (N₁ + k) hn0
      have hmul : q * ((OMA.S_oeis_a276436.a (N₁ + k) : ℝ) * x ^ (N₁ + k)) ≤
          (OMA.S_oeis_a276436.a (N₁ + k + 1) : ℝ) * x ^ (N₁ + k + 1) := by
        have h1 : q / x * (OMA.S_oeis_a276436.a (N₁ + k) : ℝ) <
            (OMA.S_oeis_a276436.a (N₁ + k + 1) : ℝ) := (lt_div_iff₀ ha_pos).mp hrat
        have h2 : q * (OMA.S_oeis_a276436.a (N₁ + k) : ℝ) <
            (OMA.S_oeis_a276436.a (N₁ + k + 1) : ℝ) * x := by
          have := mul_lt_mul_of_pos_right h1 hx0
          have hqx : q / x * (OMA.S_oeis_a276436.a (N₁ + k) : ℝ) * x =
              q * (OMA.S_oeis_a276436.a (N₁ + k) : ℝ) := by
            field_simp [hx0.ne']
          linarith
        have hxp : 0 < x ^ (N₁ + k) := pow_pos hx0 _
        have h3 := mul_lt_mul_of_pos_right h2 hxp
        have h4 : (OMA.S_oeis_a276436.a (N₁ + k + 1) : ℝ) * x * x ^ (N₁ + k) =
            (OMA.S_oeis_a276436.a (N₁ + k + 1) : ℝ) * x ^ (N₁ + k + 1) := by
          rw [pow_succ]; ring
        linarith
      calc (OMA.S_oeis_a276436.a N₁ : ℝ) * x ^ N₁ * q ^ (k + 1)
          = q * ((OMA.S_oeis_a276436.a N₁ : ℝ) * x ^ N₁ * q ^ k) := by rw [pow_succ]; ring
        _ ≤ q * ((OMA.S_oeis_a276436.a (N₁ + k) : ℝ) * x ^ (N₁ + k)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ (OMA.S_oeis_a276436.a (N₁ + k + 1) : ℝ) * x ^ (N₁ + k + 1) := hmul
  have hC_pos : 0 < (OMA.S_oeis_a276436.a N₁ : ℝ) * x ^ N₁ :=
    mul_pos (hpos N₁ (by omega)) (pow_pos hx0 _)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (B / ((OMA.S_oeis_a276436.a N₁ : ℝ) * x ^ N₁))))
  have hlt : B < (OMA.S_oeis_a276436.a N₁ : ℝ) * x ^ N₁ * q ^ k := by
    have := (div_lt_iff₀ hC_pos).mp (hk k le_rfl)
    linarith
  have hle : (OMA.S_oeis_a276436.a N₁ : ℝ) * x ^ N₁ * q ^ k ≤ B :=
    (hstep k).trans (hB (N₁ + k) (by omega))
  linarith
