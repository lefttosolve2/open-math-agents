import OMAStatements.S_mo_473489
import Mathlib

/-! Proof: with T_j = 2^(3^j), let f = 1/T_j² on [T_j, T_(j+1)). Then f is positive and
antitone, and its integral over [T_j, T_j³) is T_j - 1/T_j, so ∫ f = ∞. If h ≤ f had
h(2t)/h(t) → 1/2, then h(2t) > h(t)/3 for t ≥ s, so h(2^k s) ≥ h(s)/3^k; at t = T_j with
2^k s ≤ T_j < 2^(k+1) s this gives h(s)/3^(k+1) ≤ 1/(4^k s²), false for large k. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MO473489

noncomputable def T (j : ℕ) : ℝ := (2 : ℝ) ^ (3 ^ j)

lemma T_ge_two (j : ℕ) : 2 ≤ T j := by
  unfold T
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (3 ^ j) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by norm_num))

lemma T_succ (j : ℕ) : T (j + 1) = T j ^ 3 := by
  unfold T; rw [pow_succ, pow_mul]

lemma T_mono : Monotone T := by
  intro a b hab
  unfold T
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hab)

lemma T_unbounded (r : ℝ) : ∃ j, r ≤ T j := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, hn.le.trans ?_⟩
  unfold T
  exact pow_le_pow_right₀ (by norm_num) (Nat.lt_pow_self (by norm_num)).le

lemma exists_idx (t : ℝ) : ∃ j, t < T (j + 1) := by
  obtain ⟨j, hj⟩ := T_unbounded (t + 1)
  exact ⟨j, by linarith [T_mono (Nat.le_succ j)]⟩

open Classical in
noncomputable def idx (t : ℝ) : ℕ := Nat.find (exists_idx t)

noncomputable def f (t : ℝ) : ℝ := 1 / T (idx t) ^ 2

lemma idx_eq {t : ℝ} {j : ℕ} (h1 : T j ≤ t) (h2 : t < T (j + 1)) : idx t = j := by
  classical
  unfold idx
  rw [Nat.find_eq_iff]
  refine ⟨h2, fun i hi => ?_⟩
  push Not
  exact le_trans (T_mono (by omega)) h1

lemma idx_mono : Monotone idx := by
  classical
  intro a b hab
  unfold idx
  exact Nat.find_mono fun j hj => lt_of_le_of_lt hab hj

lemma f_pos (t : ℝ) : 0 < f t := by
  unfold f; have := T_ge_two (idx t); positivity

lemma f_anti : Antitone f := by
  intro a b hab
  unfold f
  have h1 := T_ge_two (idx a)
  have h2 : T (idx a) ≤ T (idx b) := T_mono (idx_mono hab)
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by linarith) h2 2

lemma f_T (j : ℕ) : f (T j) = 1 / T j ^ 2 := by
  unfold f
  rw [idx_eq (le_refl _)]
  rw [T_succ]
  have := T_ge_two j
  nlinarith [mul_pos (by linarith : (0:ℝ) < T j) (by linarith : (0:ℝ) < T j)]

lemma f_lint : (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (f t)) = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨j, hj⟩ := T_unbounded ((r : ℝ) + 1)
  have hT := T_ge_two j
  calc (r : ℝ≥0∞) ≤ ENNReal.ofReal (1 / T j ^ 2) * volume (Set.Ico (T j) (T (j + 1))) := by
        rw [Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity), T_succ, ← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have e : 1 / T j ^ 2 * (T j ^ 3 - T j) = T j - 1 / T j := by field_simp
        rw [e]
        have : 1 / T j ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
    _ = ∫⁻ t in Set.Ico (T j) (T (j + 1)), ENNReal.ofReal (1 / T j ^ 2) := by
        rw [setLIntegral_const]
    _ = ∫⁻ t in Set.Ico (T j) (T (j + 1)), ENNReal.ofReal (f t) := by
        apply setLIntegral_congr_fun measurableSet_Ico
        intro t ht
        simp only [f, idx_eq ht.1 ht.2]
    _ ≤ ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (f t) := by
        apply lintegral_mono_set
        intro t ht
        exact le_trans (by linarith) ht.1


lemma no_h (h : ℝ → ℝ) (hpos : ∀ t : ℝ, 0 ≤ t → 0 < h t) (hanti : AntitoneOn h (Set.Ici 0))
    (hle : ∀ t : ℝ, 0 ≤ t → h t ≤ f t)
    (hlim : Tendsto (fun t : ℝ => h (2 * t) / h t) atTop (𝓝 (2⁻¹))) : False := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).1 (1 / 3) (by norm_num))
  set s := max T1 1 with hs
  have hs1 : 1 ≤ s := le_max_right _ _
  have step : ∀ t, s ≤ t → h t / 3 < h (2 * t) := by
    intro t ht
    have h1 := hT1 t (le_trans (le_max_left _ _) ht)
    have h2 := hpos t (by linarith)
    rw [lt_div_iff₀ h2] at h1
    linarith
  have pw : ∀ k : ℕ, h s / 3 ^ k ≤ h (2 ^ k * s) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : s ≤ 2 ^ k * s := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
      have := step _ hk
      rw [pow_succ, pow_succ, mul_comm (2 ^ k : ℝ) 2, mul_assoc]
      rw [div_mul_eq_div_div]
      linarith [div_le_div_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 3)]
  set a := h s with ha
  have ha0 : 0 < a := hpos s (by linarith)
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (3 / (a * s ^ 2)) (by norm_num : (1 : ℝ) < 4 / 3)
  obtain ⟨j, hj⟩ := T_unbounded (2 ^ (k0 + 1) * s)
  have hx : 1 ≤ T j / s := by
    rw [le_div_iff₀ (by linarith)]
    have : s ≤ 2 ^ (k0 + 1) * s := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
    linarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  have hspos : 0 < s := by linarith
  rw [le_div_iff₀ hspos] at hk1
  rw [div_lt_iff₀ hspos] at hk2
  have hkk : k0 < k := by
    have : (2 : ℝ) ^ (k0 + 1) < 2 ^ (k + 1) := by
      have := mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_refl _) (lt_of_le_of_lt hj hk2)) hspos
      nlinarith
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hTpos : 0 ≤ T j := by linarith [T_ge_two j]
  have e1 : h (2 ^ (k + 1) * s) ≤ h (T j) :=
    hanti (Set.mem_Ici.2 hTpos) (Set.mem_Ici.2 (by positivity)) hk2.le
  have e2 : h (T j) ≤ 1 / T j ^ 2 := by rw [← f_T]; exact hle _ hTpos
  have e3 : 1 / T j ^ 2 ≤ 1 / (2 ^ k * s) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hk1 2)
  have key : a / 3 ^ (k + 1) ≤ 1 / (2 ^ k * s) ^ 2 := le_trans (pw (k + 1)) (e1.trans (e2.trans e3))
  have hk0' : 3 / (a * s ^ 2) < (4 / 3) ^ k :=
    lt_of_lt_of_le hk0 (pow_le_pow_right₀ (by norm_num) hkk.le)
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hk0'
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at key
  have e4 : (2 : ℝ) ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
  have e5 : (2 ^ k * s) ^ 2 = 4 ^ k * s ^ 2 := by rw [mul_pow, sq, e4]
  rw [e5, pow_succ (3 : ℝ) k] at key
  have e6 : a * (4 ^ k * s ^ 2) = 4 ^ k * (a * s ^ 2) := by ring
  linarith


theorem final :
    ¬ (∀ f : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → 0 < f t) →
      AntitoneOn f (Set.Ici 0) →
      (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (f t)) = ⊤ →
      ∃ h : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → 0 < h t) ∧
        AntitoneOn h (Set.Ici 0) ∧ ContinuousOn h (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → h t ≤ f t) ∧
        (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (h t)) = ⊤ ∧
        ∀ a : ℝ, 0 < a →
          Tendsto (fun t : ℝ => h (a * t) / h t) atTop (𝓝 (a⁻¹))) := by
  intro H
  obtain ⟨h, hpos, hanti, _, hle, _, hlim⟩ :=
    H f (fun t _ => f_pos t) (f_anti.antitoneOn _) f_lint
  exact no_h h hpos hanti hle (hlim 2 (by norm_num))

end MO473489

theorem OMA.solution : type_of% @OMA.S_mo_473489.main := MO473489.final
