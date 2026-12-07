import OMAStatements.S_oeis_a293636

namespace A
open OMA.S_oeis_a293636

lemma tab_len N : (tab N).length = N := by
  induction N with | zero => rfl | succ N ih => show (tab N ++ [step (tab N) N]).length = N + 1; rw [List.length_append, ih]; rfl

lemma tab_getD N i (hi : i < N) : (tab N).getD i 0 = a i := by
  unfold a
  induction N, hi using Nat.le_induction with
  | base => rfl
  | succ N _ ih => show (tab N ++ [step (tab N) N]).getD i 0 = _; rw [List.getD_append _ _ _ _ (by rw [tab_len]; omega), ih]

def e n := ∑ i ∈ (n - 1).properDivisors, a i + ∑ j ∈ (n - 2).properDivisors, a j

lemma a_dec n (hn : 3 ≤ n) : a n = a (n - 1) + a (n - 2) + e n := by
  have hst : a n = step (tab n) n := by
    unfold a; show (tab n ++ [step (tab n) n]).getD n 0 = _
    rw [List.getD_append_right _ _ _ _ (by rw [tab_len])]; simp [tab_len]
  have hrec : a n = ∑ i ∈ (n - 1).divisors, a i + ∑ j ∈ (n - 2).divisors, a j := by
    rw [hst]; unfold step; rw [if_neg (by omega), if_neg (by omega)]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => tab_getD n i (by have := Nat.divisor_le hi; omega))
      (Finset.sum_congr rfl fun j hj => tab_getD n j (by have := Nat.divisor_le hj; omega))
  rw [hrec, e, ← Nat.cons_self_properDivisors (by omega : n - 1 ≠ 0), ← Nat.cons_self_properDivisors (by omega : n - 2 ≠ 0),
    Finset.sum_cons, Finset.sum_cons]; ring

lemma e_le n : e n ≤ 2 * ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), a i := by
  have sub m : m.properDivisors ⊆ Finset.Icc 1 (m / 2) := fun d hd => by
    obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.1 hd
    have : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hk; omega
    have hk2 : 2 ≤ k := by by_contra! h; interval_cases k <;> simp at hk <;> omega
    exact Finset.mem_Icc.2 ⟨this, (Nat.le_div_iff_mul_le (by decide)).2 (hk ▸ Nat.mul_le_mul_left d hk2)⟩
  have h1 := Finset.sum_le_sum_of_subset (f := a) (sub (n - 1))
  have h2 := Finset.sum_le_sum_of_subset (f := a) ((sub (n - 2)).trans (Finset.Icc_subset_Icc_right (show (n - 2) / 2 ≤ (n - 1) / 2 by omega)))
  unfold e; omega

lemma a0 : a 0 = 0 := by decide
lemma a1 : a 1 = 1 := by decide
lemma a2 : a 2 = 1 := by decide

noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2
lemma φsq : φ ^ 2 = φ + 1 := by unfold φ; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
lemma φgt : (1.6 : ℝ) < φ := by
  have : (2.2 : ℝ) < Real.sqrt 5 := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold φ; linarith
lemma φpos : 0 < φ := by linarith [φgt]

lemma φpow n : φ ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * φ + (Nat.fib n : ℝ) := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, ih, Nat.fib_add_two]; push_cast; nlinarith [φsq]

noncomputable def u (n : ℕ) : ℝ := (a n : ℝ) + (φ - 1) * (a (n - 1) : ℝ)
noncomputable def v (n : ℕ) : ℝ := u n / φ ^ n

lemma v_rec n (hn : 3 ≤ n) : v n = v (n - 1) + (e n : ℝ) / φ ^ n := by
  have hu : u n = φ * u (n - 1) + (e n : ℝ) := by
    have h' : (a n : ℝ) = (a (n - 1) : ℝ) + (a (n - 2) : ℝ) + (e n : ℝ) := by exact_mod_cast a_dec n hn
    unfold u; rw [show n - 1 - 1 = n - 2 by omega, h']; linear_combination -(a (n - 2) : ℝ) * φsq
  have hp : φ ^ n = φ * φ ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have := φpos.ne'; unfold v; rw [hu, hp]; field_simp

lemma v_nn (n : ℕ) : 0 ≤ v n := div_nonneg (by unfold u; have := φgt; nlinarith [Nat.cast_nonneg (α := ℝ) (a n), Nat.cast_nonneg (α := ℝ) (a (n - 1))]) (pow_pos φpos n).le

lemma v_mono : Monotone v := monotone_nat_of_le_succ fun n => by
  rcases n with _ | _ | n
  · rw [show v 0 = 0 by unfold v u; simp [a0]]; exact v_nn 1
  · have h1 : v 1 = 1 / φ := by unfold v u; simp [a0, a1]
    have h2 : v 2 = 1 / φ := by
      unfold v u; rw [show (2 : ℕ) - 1 = 1 from rfl, a1, a2, pow_two]; have := φpos.ne'; push_cast; field_simp; ring
    rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 1 + 1 = 2 from rfl, h1, h2]
  · have h := v_rec (n + 3) (by omega); rw [show n + 3 - 1 = n + 2 by omega] at h
    have : 0 ≤ (e (n + 3) : ℝ) / φ ^ (n + 3) := div_nonneg (Nat.cast_nonneg _) (pow_pos φpos _).le
    change v (n + 2) ≤ v (n + 3); linarith

lemma v_upper M (hM : 3 ≤ M) (hq : 20 * (4 / 5 : ℝ) ^ (M - 2) ≤ 1) n (hn : M ≤ n) :
    v n ≤ v M * (1 + 20 * ((4 / 5 : ℝ) ^ (M - 2) - (4 / 5 : ℝ) ^ (n - 2))) := by
  have hgs h : ∑ i ∈ Finset.Icc 1 h, φ ^ i = φ ^ (h + 2) - φ ^ 2 := by
    induction h with
    | zero => simp
    | succ h ih => rw [Finset.sum_Icc_succ_top (by omega), ih, show φ ^ (h + 1 + 2) = φ ^ (h + 1) * φ ^ 2 by rw [← pow_add],
        show φ ^ (h + 2) = φ ^ (h + 1) * φ by rw [← pow_succ], φsq]; ring
  have hst k (hk : 3 ≤ k) : v k ≤ v (k - 1) + 2 * v (k - 1) * (4 / 5 : ℝ) ^ (k - 3) := by
    have he1 : (e k : ℝ) ≤ 2 * ∑ i ∈ Finset.Icc 1 ((k - 1) / 2), (a i : ℝ) := by exact_mod_cast e_le k
    have he2 : ∑ i ∈ Finset.Icc 1 ((k - 1) / 2), (a i : ℝ) ≤ (φ ^ ((k - 1) / 2 + 2) - φ ^ 2) * v (k - 1) := by
      rw [← hgs, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi => ?_
      have hu : (a i : ℝ) ≤ u i := by unfold u; have := φgt; linarith [mul_nonneg (show 0 ≤ φ - 1 by linarith) (Nat.cast_nonneg (α := ℝ) (a (i - 1)))]
      have heq : u i = φ ^ i * v i := by unfold v; have := (pow_pos φpos i).ne'; field_simp
      exact hu.trans (heq ▸ mul_le_mul_of_nonneg_left (v_mono (by rw [Finset.mem_Icc] at hi; omega)) (pow_pos φpos i).le)
    have hrb : φ ^ ((k - 1) / 2 + 2) ≤ φ ^ k * (4 / 5 : ℝ) ^ (k - 3) := by
      set m := k - ((k - 1) / 2 + 2)
      have h1 : φ ^ k = φ ^ ((k - 1) / 2 + 2) * φ ^ m := by rw [← pow_add]; congr 1; omega
      have h2 : (4 / 5 : ℝ) ^ (2 * m) ≤ (4 / 5 : ℝ) ^ (k - 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : (1 : ℝ) ≤ φ ^ m * (4 / 5 : ℝ) ^ (2 * m) := by rw [pow_mul, ← mul_pow]; exact one_le_pow₀ (by linarith [φgt])
      have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (pow_pos φpos m).le)
      rw [h1]; nlinarith [mul_le_mul_of_nonneg_left h4 (pow_pos φpos ((k - 1) / 2 + 2)).le]
    have hv := v_nn (k - 1)
    have h3 : (e k : ℝ) / φ ^ k ≤ 2 * v (k - 1) * (4 / 5 : ℝ) ^ (k - 3) := (div_le_iff₀ (pow_pos φpos k)).2 <| by
      nlinarith [mul_le_mul_of_nonneg_left hrb (show 0 ≤ 2 * v (k - 1) by positivity), mul_nonneg (sq_nonneg φ) hv]
    rw [v_rec k hk]; linarith
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hMn ih =>
    have h := hst (n + 1) (by omega); rw [show n + 1 - 1 = n by omega, show n + 1 - 3 = n - 2 by omega] at h
    rw [show n + 1 - 2 = n - 2 + 1 by omega, pow_succ]
    have hvM := v_nn M; have hq0 : 0 ≤ (4 / 5 : ℝ) ^ (n - 2) := by positivity
    have hle : v n ≤ 2 * v M := ih.trans (by nlinarith [mul_le_mul_of_nonneg_left (show 1 + 20 * ((4 / 5 : ℝ) ^ (M - 2) - (4 / 5 : ℝ) ^ (n - 2)) ≤ 2 by linarith) hvM])
    have h5 := mul_le_mul_of_nonneg_right (show 2 * v n ≤ 2 * (2 * v M) by linarith) hq0
    nlinarith

lemma lim_rec (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (x w : ℕ → ℝ) (L : ℝ)
    (hx : Filter.Tendsto x Filter.atTop (nhds L)) (hw : ∀ n, w (n + 1) = x (n + 1) - θ * w n) :
    Filter.Tendsto w Filter.atTop (nhds (L / (1 + θ))) := by
  set c := L / (1 + θ)
  have hcL : L = (1 + θ) * c := (mul_div_cancel₀ L (by linarith)).symm
  rw [Metric.tendsto_atTop] at hx ⊢; intro ε hε
  obtain ⟨N1, hN1⟩ := hx (ε * (1 - θ) / 2) (by nlinarith)
  have hd k : |w (N1 + k) - c| ≤ θ ^ k * |w N1 - c| + ε / 2 := by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hxk := hN1 (N1 + k + 1) (by omega); rw [Real.dist_eq] at hxk
      rw [show w (N1 + (k + 1)) - c = (x (N1 + k + 1) - L) - θ * (w (N1 + k) - c) by rw [show N1 + (k + 1) = N1 + k + 1 by ring, hw, hcL]; ring]
      have h3 := abs_sub (x (N1 + k + 1) - L) (θ * (w (N1 + k) - c)); rw [abs_mul, abs_of_nonneg hθ0] at h3
      have := mul_le_mul_of_nonneg_left ih hθ0; rw [pow_succ]; nlinarith
  have hpow : Filter.Tendsto (fun k => θ ^ k * |w N1 - c|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const |w N1 - c|
  obtain ⟨k0, hk0⟩ := Metric.tendsto_atTop.1 hpow (ε / 2) (by linarith)
  refine ⟨N1 + k0, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N1 + k := ⟨n - N1, by omega⟩
  have hk := hk0 k (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  rw [Real.dist_eq]; linarith [hd k]

abbrev A200 : ℕ := 1149517769103883001206254224464527607409034
abbrev A199 : ℕ := 710441051978153450491264579585693085664180
abbrev F199 : ℕ := 173402521172797813159685037284371942044301
abbrev F198 : ℕ := 107168651819712326877926895128666735145224

lemma ha200 : a 200 = A200 := by decide +kernel
lemma ha199 : a 199 = A199 := by decide +kernel
lemma hf199 : Nat.fib 199 = F199 := by decide +kernel
lemma hf198 : Nat.fib 198 = F198 := by decide +kernel

lemma u200 : u 200 = ((A200 : ℝ) - A199) + A199 * φ := by
  unfold u; rw [show (a 200 : ℝ) = A200 by exact_mod_cast ha200, show (a (200 - 1) : ℝ) = A199 by exact_mod_cast ha199]; ring

lemma den200 : φ ^ 199 * (2 * φ - 1) = ((F199 : ℝ) + 2 * F198) * φ + (2 * F199 - F198) := by
  have h := φpow 198
  rw [show (Nat.fib 199 : ℝ) = F199 by exact_mod_cast hf199, show (Nat.fib 198 : ℝ) = F198 by exact_mod_cast hf198] at h
  rw [show (199 : ℕ) = 198 + 1 from rfl, h]; linear_combination (2 * (F199 : ℝ)) * φsq

lemma v_le n : v n ≤ v 200 * (1 + 1 / 10 ^ 17) := by
  have hv := v_nn 200
  rcases le_total n 200 with h | h
  · nlinarith [v_mono h]
  · have := v_upper 200 (by norm_num) (by norm_num) n h
    have : 20 * (4 / 5 : ℝ) ^ (200 - 2) ≤ 1 / 10 ^ 17 := by norm_num
    have : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (n - 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + 20 * ((4 / 5 : ℝ) ^ (200 - 2) - (4 / 5 : ℝ) ^ (n - 2)) ≤ 1 + 1 / 10 ^ 17 by linarith) hv]

end A

open A in
theorem OMA.solution : type_of% @OMA.S_oeis_a293636.main := by
  have hφ0 := φpos.ne'
  have hbdd : BddAbove (Set.range v) := ⟨v 200 * (1 + 1 / 10 ^ 17), by rintro _ ⟨n, rfl⟩; exact v_le n⟩
  set L := ⨆ i, v i
  have hlim : Filter.Tendsto v Filter.atTop (nhds L) := tendsto_atTop_ciSup v_mono hbdd
  have hL1 : v 200 ≤ L := le_ciSup hbdd 200
  have hL2 : L ≤ v 200 * (1 + 1 / 10 ^ 17) := ciSup_le v_le
  have hθ0 : 0 ≤ (φ - 1) / φ := div_nonneg (by linarith [φgt]) φpos.le
  have hθ1 : (φ - 1) / φ < 1 := (div_lt_one φpos).2 (by linarith)
  have hw := lim_rec ((φ - 1) / φ) hθ0 hθ1 v (fun n => (OMA.S_oeis_a293636.a n : ℝ) / φ ^ n) L hlim fun n => by
    unfold v u; rw [show n + 1 - 1 = n by omega, pow_succ]; field_simp; ring
  have h1θ : 1 + (φ - 1) / φ = (2 * φ - 1) / φ := by field_simp; ring
  have h2φ : 0 < 2 * φ - 1 := by linarith [φgt]
  have h1θp : 0 < 1 + (φ - 1) / φ := h1θ ▸ div_pos h2φ φpos
  have hv200 : v 200 / (1 + (φ - 1) / φ) = u 200 / (φ ^ 199 * (2 * φ - 1)) := by
    rw [h1θ]; unfold v; rw [show (200 : ℕ) = 199 + 1 from rfl, pow_succ]; field_simp
  have hden : 0 < φ ^ 199 * (2 * φ - 1) := mul_pos (pow_pos φpos _) h2φ
  have hlo : (1.83226227102725 : ℝ) ≤ L / (1 + (φ - 1) / φ) := by
    have h1 : (1.83226227102725 : ℝ) * (φ ^ 199 * (2 * φ - 1)) ≤ u 200 := by
      rw [u200, den200]
      linarith [mul_le_mul_of_nonneg_right (by norm_num : (1.83226227102725 : ℝ) * ((F199 : ℝ) + 2 * F198) ≤ A199) φpos.le,
        (by norm_num : (1.83226227102725 : ℝ) * (2 * (F199 : ℝ) - F198) ≤ (A200 : ℝ) - A199)]
    exact ((le_div_iff₀ hden).2 h1).trans (hv200 ▸ div_le_div_of_nonneg_right hL1 h1θp.le)
  refine ⟨L / (1 + (φ - 1) / φ), hlo, ?_, ?_⟩
  · have h1 : u 200 * (1 + 1 / 10 ^ 17) < (1.83226227102726 : ℝ) * (φ ^ 199 * (2 * φ - 1)) := by
      rw [u200, den200]
      linarith [mul_le_mul_of_nonneg_right (by norm_num : (A199 : ℝ) * (1 + 1 / 10 ^ 17) ≤ (1.83226227102726 : ℝ) * ((F199 : ℝ) + 2 * F198)) φpos.le,
        (by norm_num : ((A200 : ℝ) - A199) * (1 + 1 / 10 ^ 17) < (1.83226227102726 : ℝ) * (2 * (F199 : ℝ) - F198))]
    have h2 : v 200 * (1 + 1 / 10 ^ 17) / (1 + (φ - 1) / φ) < (1.83226227102726 : ℝ) := by
      rw [mul_div_right_comm, hv200, div_mul_eq_mul_div, div_lt_iff₀ hden]; exact h1
    exact (div_le_div_of_nonneg_right hL2 h1θp.le).trans_lt h2
  · apply Asymptotics.isEquivalent_of_tendsto_one
    have h3 := hw.div_const (L / (1 + (φ - 1) / φ))
    rw [div_self (by linarith : L / (1 + (φ - 1) / φ) ≠ 0)] at h3
    refine h3.congr' (Filter.Eventually.of_forall fun n => ?_)
    simp only [Pi.div_apply]; have := (pow_pos φpos n).ne'; change _ = (OMA.S_oeis_a293636.a n : ℝ) / (L / (1 + (φ - 1) / φ) * φ ^ n); field_simp
