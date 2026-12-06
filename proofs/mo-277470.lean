import OMAStatements.S_mo_277470

open Real Filter Topology Finset
open OMA.S_mo_277470

namespace MOH

lemma log2_gt : (1/2:ℝ) < Real.log 2 := by
  have := Real.lt_log_one_add_of_pos (x := 1) one_pos; norm_num at this; linarith

lemma log_ip2_pos (i : ℕ) : 0 < Real.log ((i:ℝ) + 2) := by
  apply Real.log_pos; have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith

lemma log_ip2_ge (i : ℕ) : (1/2:ℝ) ≤ Real.log ((i:ℝ) + 2) := by
  have h2 : Real.log 2 ≤ Real.log ((i:ℝ) + 2) := by
    apply Real.log_le_log (by norm_num); have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
  linarith [log2_gt]

lemma point_pos (i : ℕ) : 0 < point i := by
  unfold point
  have : (0:ℝ) ≤ i := Nat.cast_nonneg i
  exact mul_pos (by linarith) (log_ip2_pos i)

lemma point_ge (i : ℕ) : ((i:ℝ) + 1) / 2 ≤ point i := by
  unfold point
  have : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have := log_ip2_ge i
  nlinarith

lemma point_lt_succ (i : ℕ) : point i < point (i+1) := by
  unfold point
  push_cast
  have h0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : Real.log ((i:ℝ) + 2) < Real.log ((i:ℝ) + 1 + 2) := by
    apply Real.log_lt_log (by linarith); linarith
  have := log_ip2_pos i
  nlinarith

lemma point_strictMono : StrictMono point := strictMono_nat_of_lt_succ point_lt_succ

lemma exists_gt (t : ℝ) : ∃ K : ℕ, t < point K := by
  refine ⟨⌈2*t⌉₊, ?_⟩
  have h1 := Nat.le_ceil (2*t)
  have h2 := point_ge ⌈2*t⌉₊
  linarith

noncomputable def N (t : ℝ) : ℕ := Nat.find (exists_gt t)

lemma N_spec (t : ℝ) (k : ℕ) : k < N t ↔ point k ≤ t := by
  unfold N
  rw [Nat.lt_find_iff]
  constructor
  · intro h; exact not_lt.mp (h k le_rfl)
  · intro h m hm; exact not_lt.mpr (le_trans (point_strictMono.monotone hm) h)

lemma N_mono {s t : ℝ} (h : s ≤ t) : N s ≤ N t := by
  by_contra hc
  push Not at hc
  have := (N_spec s (N t)).mp hc
  have h2 : ¬ (N t < N t) := lt_irrefl _
  exact h2 ((N_spec t (N t)).mpr (le_trans this h))

lemma N_le (t : ℝ) (ht : 0 ≤ t) : (N t : ℝ) ≤ 2 * t := by
  rcases Nat.eq_zero_or_pos (N t) with h | h
  · rw [h]; simp; linarith
  · have hk : N t - 1 < N t := by omega
    have := (N_spec t _).mp hk
    have h2 := point_ge (N t - 1)
    have h3 : ((N t - 1 : ℕ) : ℝ) = (N t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h3] at h2
    linarith

noncomputable def w (i : ℕ) : ℝ := 1 / point i

lemma w_pos (i : ℕ) : 0 < w i := by unfold w; exact one_div_pos.mpr (point_pos i)

noncomputable def F (t : ℝ) : ℝ := ∑ k ∈ range (N t), w k

lemma F_nonneg (t : ℝ) : 0 ≤ F t := Finset.sum_nonneg (fun k _ => (w_pos k).le)

lemma F_sub {s t : ℝ} (h : s ≤ t) : F t - F s = ∑ k ∈ Ico (N s) (N t), w k := by
  unfold F; rw [Finset.sum_Ico_eq_sub _ (N_mono h)]

lemma F_mono {s t : ℝ} (h : s ≤ t) : F s ≤ F t := by
  have := F_sub h
  have : 0 ≤ ∑ k ∈ Ico (N s) (N t), w k := Finset.sum_nonneg (fun k _ => (w_pos k).le)
  linarith


lemma log_sub_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (a - b) / a ≤ Real.log a - Real.log b := by
  have := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', inv_div] at this
  have e : (a - b) / a = 1 - b / a := by field_simp
  linarith

lemma log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log a - Real.log b ≤ (a - b) / b := by
  have := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at this
  have e : (a - b) / b = a / b - 1 := by field_simp
  linarith

lemma w_eq (i : ℕ) : w i = 1 / (((i:ℝ) + 1) * Real.log ((i:ℝ) + 2)) := rfl

noncomputable def P (K : ℕ) : ℝ := ∑ i ∈ range K, w i

lemma F_eq (t : ℝ) : F t = P (N t) := rfl

lemma anti_step (K : ℕ) (hK : 2 ≤ K) :
    w K ≤ Real.log (Real.log ((K:ℝ) + 1)) - Real.log (Real.log (K:ℝ)) := by
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hb : 0 < Real.log (K:ℝ) := Real.log_pos (by linarith)
  have ha : 0 < Real.log ((K:ℝ) + 1) := Real.log_pos (by linarith)
  have h1 := log_sub_ge ha hb
  have h2 := log_sub_ge (show (0:ℝ) < K + 1 by linarith) (show (0:ℝ) < K by linarith)
  have h3 : Real.log ((K:ℝ) + 1) ≤ Real.log ((K:ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  have e : ((K:ℝ) + 1 - K) / (K + 1) = 1 / (K + 1) := by ring_nf
  rw [e] at h2
  rw [w_eq]
  have h4 : 1 / (((K:ℝ) + 1) * Real.log ((K:ℝ) + 2)) ≤ 1 / (((K:ℝ) + 1) * Real.log ((K:ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : 1 / (((K:ℝ) + 1) * Real.log ((K:ℝ) + 1)) ≤
      (Real.log ((K:ℝ) + 1) - Real.log K) / Real.log ((K:ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    have h6 : 1 ≤ (Real.log ((K:ℝ) + 1) - Real.log K) * ((K:ℝ) + 1) :=
      (div_le_iff₀ (by positivity)).mp h2
    nlinarith [mul_le_mul_of_nonneg_right h6 ha.le]
  linarith

lemma low_step (i : ℕ) :
    Real.log (Real.log ((i:ℝ) + 3)) - Real.log (Real.log ((i:ℝ) + 2)) ≤ w i := by
  have h0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hb := log_ip2_pos i
  have ha : 0 < Real.log ((i:ℝ) + 3) := Real.log_pos (by linarith)
  have h1 := log_sub_le ha hb
  have h2 := log_sub_le (show (0:ℝ) < i + 3 by linarith) (show (0:ℝ) < i + 2 by linarith)
  have e : ((i:ℝ) + 3 - (i + 2)) / (i + 2) = 1 / (i + 2) := by ring_nf
  rw [e] at h2
  rw [w_eq]
  have h3 : (Real.log ((i:ℝ) + 3) - Real.log ((i:ℝ) + 2)) / Real.log ((i:ℝ) + 2) ≤
      (1 / ((i:ℝ) + 2)) / Real.log ((i:ℝ) + 2) := div_le_div_of_nonneg_right h2 hb.le
  have h4 : (1 / ((i:ℝ) + 2)) / Real.log ((i:ℝ) + 2) ≤ 1 / (((i:ℝ) + 1) * Real.log ((i:ℝ) + 2)) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hb.le
  linarith

lemma P_low (K : ℕ) : Real.log (Real.log ((K:ℝ) + 2)) - Real.log (Real.log 2) ≤ P K := by
  induction K with
  | zero => simp [P]
  | succ K ih =>
    unfold P at *
    rw [Finset.sum_range_succ]
    have := low_step K
    push_cast
    have e : (K:ℝ) + 1 + 2 = K + 3 := by ring
    rw [e]
    linarith

noncomputable def aa (K : ℕ) : ℝ := P K - Real.log (Real.log (K:ℝ))

lemma aa_anti : Antitone (fun K => aa (K + 2)) := by
  apply antitone_nat_of_succ_le
  intro K
  simp only [aa, P]
  rw [show K + 1 + 2 = (K + 2) + 1 by ring, Finset.sum_range_succ]
  have := anti_step (K+2) (by omega)
  push_cast at *
  linarith

lemma aa_bdd : BddBelow (Set.range (fun K => aa (K + 2))) := by
  refine ⟨-Real.log (Real.log 2), ?_⟩
  rintro _ ⟨K, rfl⟩
  simp only [aa]
  have h1 := P_low (K+2)
  push_cast at *
  have h0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have h2 : Real.log (Real.log ((K:ℝ) + 2)) ≤ Real.log (Real.log ((K:ℝ) + 2 + 2)) := by
    apply Real.log_le_log (Real.log_pos (by linarith))
    exact Real.log_le_log (by linarith) (by linarith)
  linarith

lemma aa_tendsto : ∃ C, Tendsto aa atTop (𝓝 C) := by
  refine ⟨_, (Filter.tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_ciInf aa_anti aa_bdd)⟩

lemma N_tendsto : Tendsto N atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨point b, fun t ht => ?_⟩
  exact ((N_spec t b).mpr ht).le

lemma logdiv_tendsto (c : ℝ) : Tendsto (fun u : ℝ => (c + Real.log u) / u) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h2 : Tendsto (fun u : ℝ => c * u⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul c
  have := h2.add h1
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  field_simp

lemma loglog_gap (M : ℕ) (hM : 2 ≤ M) (t : ℝ) (h1 : point M ≤ t) (h2 : t < point (M+1)) :
    0 ≤ Real.log (Real.log t) - Real.log (Real.log ((M:ℝ)+1)) ∧
    Real.log (Real.log t) - Real.log (Real.log ((M:ℝ)+1)) ≤
      (2 * Real.log 2 + Real.log (Real.log ((M:ℝ)+1))) / Real.log ((M:ℝ)+1) := by
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hl2 := log2_gt
  have hL2 : 1 ≤ Real.log ((M:ℝ) + 2) := by
    have : Real.log 4 ≤ Real.log ((M:ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hpM : point M = ((M:ℝ) + 1) * Real.log ((M:ℝ) + 2) := rfl
  have hpM1 : point (M+1) = ((M:ℝ) + 2) * Real.log ((M:ℝ) + 3) := by
    unfold point; push_cast; ring_nf
  have hL1pos : 0 < Real.log ((M:ℝ) + 1) := Real.log_pos (by linarith)
  have ht0 : 0 < t := lt_of_lt_of_le (point_pos M) h1
  have hlo : Real.log ((M:ℝ) + 1) ≤ Real.log t := by
    have := Real.log_le_log (point_pos M) h1
    rw [hpM, Real.log_mul (by positivity) (ne_of_gt (by linarith))] at this
    have := Real.log_nonneg hL2
    linarith
  have hhi : Real.log t ≤ Real.log ((M:ℝ) + 2) + Real.log (Real.log ((M:ℝ) + 3)) := by
    have hh := Real.log_le_log ht0 h2.le
    have : 0 < Real.log ((M:ℝ) + 3) := Real.log_pos (by linarith)
    rw [hpM1, Real.log_mul (by positivity) this.ne'] at hh
    exact hh
  have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hL1pos hlo
  constructor
  · have := Real.log_le_log hL1pos hlo; linarith
  · have k1 := log_sub_le hlogt_pos hL1pos
    have k2 := log_sub_le (show (0:ℝ) < M + 2 by linarith) (show (0:ℝ) < M + 1 by linarith)
    have k3 : ((M:ℝ) + 2 - (M + 1)) / (M + 1) ≤ Real.log 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have k4 : Real.log (Real.log ((M:ℝ) + 3)) ≤ Real.log 2 + Real.log (Real.log ((M:ℝ) + 1)) := by
      rw [← Real.log_mul (by norm_num) hL1pos.ne']
      apply Real.log_le_log (Real.log_pos (by linarith))
      have : Real.log ((M:ℝ) + 3) ≤ Real.log (((M:ℝ) + 1)^2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_pow] at this; push_cast at this; linarith
    calc Real.log (Real.log t) - Real.log (Real.log ((M:ℝ)+1))
        ≤ (Real.log t - Real.log ((M:ℝ)+1)) / Real.log ((M:ℝ)+1) := k1
      _ ≤ (2 * Real.log 2 + Real.log (Real.log ((M:ℝ)+1))) / Real.log ((M:ℝ)+1) := by
          apply div_le_div_of_nonneg_right _ hL1pos.le
          linarith

lemma lemmaA : ∃ C, Tendsto (fun t => F t - Real.log (Real.log t)) atTop (𝓝 C) := by
  obtain ⟨C, hC⟩ := aa_tendsto
  refine ⟨C, ?_⟩
  have h1 : Tendsto (fun t => aa (N t)) atTop (𝓝 C) := hC.comp N_tendsto
  have hlogN : Tendsto (fun t => Real.log (N t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp N_tendsto)
  have hg : Tendsto (fun t => (2 * Real.log 2 + Real.log (Real.log (N t : ℝ))) / Real.log (N t : ℝ))
      atTop (𝓝 0) := (logdiv_tendsto (2 * Real.log 2)).comp hlogN
  have h2 : Tendsto (fun t => Real.log (Real.log t) - Real.log (Real.log (N t : ℝ))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    · filter_upwards [eventually_ge_atTop (point 2)] with t ht
      have h3 : 3 ≤ N t := (N_spec t 2).mpr ht
      obtain ⟨M, hM⟩ : ∃ M, N t = M + 1 := ⟨N t - 1, by omega⟩
      have a1 : point M ≤ t := (N_spec t M).mp (by omega)
      have a2 : t < point (M+1) := by
        have : ¬ (M + 1 < N t) := by omega
        rw [N_spec] at this; exact not_le.mp this
      have := (loglog_gap M (by omega) t a1 a2).1
      rw [hM]; push_cast; exact this
    · filter_upwards [eventually_ge_atTop (point 2)] with t ht
      have h3 : 3 ≤ N t := (N_spec t 2).mpr ht
      obtain ⟨M, hM⟩ : ∃ M, N t = M + 1 := ⟨N t - 1, by omega⟩
      have a1 : point M ≤ t := (N_spec t M).mp (by omega)
      have a2 : t < point (M+1) := by
        have : ¬ (M + 1 < N t) := by omega
        rw [N_spec] at this; exact not_le.mp this
      have := (loglog_gap M (by omega) t a1 a2).2
      rw [hM]; push_cast; exact this
  have := h1.sub h2
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun t => ?_)
  simp only [aa, F_eq]; ring

noncomputable def pw (y c : ℝ) : ℝ := Real.exp (c * Real.log y)

lemma log_pw (y c : ℝ) : Real.log (pw y c) = c * Real.log y := by unfold pw; rw [Real.log_exp]

lemma pw_pos (y c : ℝ) : 0 < pw y c := Real.exp_pos _

lemma pw_tendsto (c : ℝ) (hc : 0 < c) : Tendsto (fun y => pw y c) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.const_mul_atTop hc))

lemma Adiff (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun n : ℕ => F (pw n c) - F (pw n d)) atTop (𝓝 (Real.log c - Real.log d)) := by
  obtain ⟨C, hC⟩ := lemmaA
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := hC.comp ((pw_tendsto c hc).comp hcast)
  have h2 := hC.comp ((pw_tendsto d hd).comp hcast)
  have := (h1.sub h2).add_const (Real.log c - Real.log d)
  rw [show C - C + (Real.log c - Real.log d) = Real.log c - Real.log d by ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  simp only [Function.comp]
  rw [log_pw, log_pw, Real.log_mul hc.ne' hl.ne', Real.log_mul hd.ne' hl.ne']
  ring

lemma Fdiv : Tendsto (fun t => F t / Real.log t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := lemmaA
  have h1 : Tendsto (fun t => (F t - Real.log (Real.log t)) * (Real.log t)⁻¹) atTop (𝓝 (C * 0)) :=
    hC.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have h2 := (logdiv_tendsto 0).comp Real.tendsto_log_atTop
  have := h1.add h2
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hl : 0 < Real.log t := Real.log_pos ht
  simp only [Function.comp]
  field_simp
  ring

lemma cauchy_approx (T : ℕ → ℝ)
    (h : ∀ ε > 0, ∃ g : ℕ → ℝ, ∃ l, Tendsto g atTop (𝓝 l) ∧ ∀ᶠ n in atTop, |T n - g n| ≤ ε) :
    ∃ L, Tendsto T atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨g, l, hg, hT⟩ := h (ε/4) (by linarith)
  have hg' : ∀ᶠ n in atTop, |g n - l| < ε/4 := by
    have := (Metric.tendsto_nhds.mp hg) (ε/4) (by linarith)
    filter_upwards [this] with n hn
    rwa [Real.dist_eq] at hn
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hT.and hg')
  refine ⟨M, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have a := hM n hn
  have b := hM M le_rfl
  have := abs_sub_le (T n) (g n) (T M)
  have := abs_sub_le (g n) l (T M)
  have := abs_sub_le l (g M) (T M)
  rw [abs_sub_comm l (g M)] at this
  have := abs_sub_comm (g M) (T M)
  linarith [a.1, a.2, b.1, b.2]

lemma le_N_iff (s : ℝ) (j : ℕ) : N s ≤ j ↔ s < point j := by
  rw [← not_lt, N_spec, not_le]

lemma point0_lt_one : point 0 < 1 := by
  have h : point 0 = Real.log 2 := by unfold point; norm_num
  rw [h]; have := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num); linarith

lemma point_ge_one (i : ℕ) (hi : 1 ≤ i) : 1 ≤ point i := by
  have := point_ge i
  have : (1:ℝ) ≤ i := by exact_mod_cast hi
  linarith

lemma N_point0 : N (point 0) = 1 := by
  apply le_antisymm
  · rw [← not_lt]; intro h
    have := (N_spec (point 0) 1).mp h
    linarith [point_lt_succ 0]
  · exact Nat.one_le_iff_ne_zero.mpr (fun h => by
      have := (N_spec (point 0) 0).mpr le_rfl; omega)

lemma ind_sum (a s y : ℝ) (has : a ≤ s) (hsy : s ≤ y) :
    ∑ j ∈ Ico (N a) (N y), (if s < point j then w j else 0) = F y - F s := by
  rw [F_sub hsy, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, le_N_iff]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_le_of_lt has h1, h2⟩, h1⟩

noncomputable def fT (y : ℝ) (i j : ℕ) : ℝ := if y < point i * point j then w i * w j else 0

lemma fT_nonneg (y : ℝ) (i j : ℕ) : 0 ≤ fT y i j := by
  unfold fT; split_ifs
  · exact (mul_pos (w_pos i) (w_pos j)).le
  · exact le_rfl

lemma fT_symm (y : ℝ) (i j : ℕ) : fT y i j = fT y j i := by
  unfold fT; rw [mul_comm (point i), mul_comm (w i)]

noncomputable def T (y : ℝ) : ℝ := ∑ i ∈ Ico 1 (N y), w i * (F y - F (y / point i))

noncomputable def Tsm (y d : ℝ) : ℝ := ∑ i ∈ Ico 1 (N (pw y d)), w i * (F y - F (y / point i))

noncomputable def P3 (y d : ℝ) : ℝ :=
  ∑ i ∈ Ico (N (pw y d)) (N y), w i * (F y - F (max (pw y d) (y / point i)))

lemma row_full (y : ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < N y) :
    ∑ j ∈ Ico 1 (N y), fT y i j = w i * (F y - F (y / point i)) := by
  have hx := (N_spec y i).mp hi2
  have hx1 := point_ge_one i hi1
  have hxp := point_pos i
  have h0 := point0_lt_one
  have hp0 := point_pos 0
  rw [← N_point0, ← ind_sum (point 0) (y / point i) y ?_ ?_, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    unfold fT
    have : (y / point i < point j) ↔ (y < point i * point j) := by
      rw [div_lt_iff₀ hxp, mul_comm]
    by_cases h : y < point i * point j
    · rw [if_pos h, if_pos (this.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (this.mp h')), mul_zero]
  · rw [le_div_iff₀ hxp]; nlinarith
  · rw [div_le_iff₀ hxp]; nlinarith

lemma row_P3 (y d : ℝ) (hy : 1 ≤ y) (hd : 0 ≤ d) (i : ℕ) (hi1 : N (pw y d) ≤ i) (hi2 : i < N y) :
    ∑ j ∈ Ico (N (pw y d)) (N y), fT y i j = w i * (F y - F (max (pw y d) (y / point i))) := by
  have hx := (N_spec y i).mp hi2
  have hxa := (le_N_iff _ i).mp hi1
  have hpw1 : 1 ≤ pw y d := by
    unfold pw; apply Real.one_le_exp; exact mul_nonneg hd (Real.log_nonneg hy)
  have hxp := point_pos i
  rw [← ind_sum (pw y d) (max (pw y d) (y / point i)) y (le_max_left _ _) ?_, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := (le_N_iff _ j).mp (Finset.mem_Ico.mp hj).1
    unfold fT
    have : (max (pw y d) (y / point i) < point j) ↔ (y < point i * point j) := by
      rw [max_lt_iff, div_lt_iff₀ hxp, mul_comm]
      exact ⟨fun h => h.2, fun h => ⟨hj', h⟩⟩
    by_cases h : y < point i * point j
    · rw [if_pos h, if_pos (this.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (this.mp h')), mul_zero]
  · apply max_le (le_trans hxa.le hx)
    rw [div_le_iff₀ hxp]; nlinarith

lemma T_bounds (y d : ℝ) (hy : 1 ≤ y) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    P3 y d ≤ T y ∧ T y ≤ 2 * Tsm y d + P3 y d := by
  set A := N (pw y d) with hA
  set B := N y with hB
  have hpw1 : 1 ≤ pw y d := by
    unfold pw; apply Real.one_le_exp; exact mul_nonneg hd0.le (Real.log_nonneg hy)
  have hpwy : pw y d ≤ y := by
    have hy0 : 0 < y := by linarith
    have : pw y d ≤ pw y 1 := by
      unfold pw; apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hd1 (Real.log_nonneg hy)
    unfold pw at this; rw [one_mul, Real.exp_log hy0] at this; exact this
  have hA1 : 1 ≤ A := by
    rw [hA, ← N_point0]; exact N_mono (by linarith [point0_lt_one])
  have hAB : A ≤ B := N_mono hpwy
  have hT : T y = ∑ i ∈ Ico 1 B, ∑ j ∈ Ico 1 B, fT y i j := by
    unfold T; apply Finset.sum_congr rfl
    intro i hi; rw [row_full y i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2]
  have hTsm : Tsm y d = ∑ i ∈ Ico 1 A, ∑ j ∈ Ico 1 B, fT y i j := by
    unfold Tsm; apply Finset.sum_congr rfl
    intro i hi
    rw [row_full y i (Finset.mem_Ico.mp hi).1 (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hAB)]
  have hP3 : P3 y d = ∑ i ∈ Ico A B, ∑ j ∈ Ico A B, fT y i j := by
    unfold P3; apply Finset.sum_congr rfl
    intro i hi; rw [row_P3 y d hy hd0.le i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2]
  set M := ∑ i ∈ Ico A B, ∑ j ∈ Ico 1 A, fT y i j with hM
  have hsplit : T y = Tsm y d + M + P3 y d := by
    rw [hT, hTsm, hP3, hM, ← Finset.sum_Ico_consecutive _ hA1 hAB, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_Ico_consecutive _ hA1 hAB]
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => fT_nonneg y i j))
  have hTsm0 : 0 ≤ Tsm y d := by
    rw [hTsm]; exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => fT_nonneg y i j))
  have hMle : M ≤ Tsm y d := by
    rw [hM, Finset.sum_comm, hTsm]
    apply Finset.sum_le_sum
    intro j _
    have : ∑ i ∈ Ico A B, fT y i j ≤ ∑ i ∈ Ico 1 B, fT y i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hA1)
        (fun i _ _ => fT_nonneg y i j)
    refine le_trans this (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro i _; exact fT_symm y i j
  constructor <;> linarith

lemma tele (g : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) : ∑ j ∈ Ico a b, (g (j+1) - g j) = g b - g a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

lemma harm (A : ℕ) : ∑ i ∈ Ico 1 A, 1 / ((i:ℝ) + 1) ≤ Real.log A := by
  rcases Nat.eq_zero_or_pos A with h | h
  · subst h; simp
  · calc ∑ i ∈ Ico 1 A, 1 / ((i:ℝ) + 1) ≤ ∑ i ∈ Ico 1 A, (Real.log ((i+1:ℕ):ℝ) - Real.log (i:ℝ)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
          have := log_sub_ge (show (0:ℝ) < i + 1 by linarith) (show (0:ℝ) < i by linarith)
          push_cast
          have e : ((i:ℝ) + 1 - i) / (i + 1) = 1 / (i + 1) := by ring_nf
          linarith
      _ = Real.log A - Real.log ((1:ℕ):ℝ) := tele (fun i => Real.log (i:ℝ)) 1 A h
      _ = Real.log A := by simp

lemma point_succ_le (j : ℕ) : point (j+1) ≤ 4 * point j := by
  unfold point; push_cast
  have h0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : Real.log ((j:ℝ) + 1 + 2) ≤ 2 * Real.log ((j:ℝ) + 2) := by
    have e : 2 * Real.log ((j:ℝ) + 2) = Real.log (((j:ℝ) + 2)^2) := by rw [Real.log_pow]; norm_num
    rw [e]; apply Real.log_le_log (by linarith); nlinarith
  have h2 := log_ip2_pos j
  have h3 : 0 ≤ Real.log ((j:ℝ) + 1 + 2) := Real.log_nonneg (by linarith)
  nlinarith

lemma point_succ_sub (j : ℕ) : Real.log ((j:ℝ) + 2) ≤ point (j+1) - point j := by
  unfold point; push_cast
  have h0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : Real.log ((j:ℝ) + 2) ≤ Real.log ((j:ℝ) + 1 + 2) := Real.log_le_log (by linarith) (by linarith)
  nlinarith

lemma log_point_le (j : ℕ) : Real.log (point j) ≤ 2 * Real.log ((j:ℝ) + 2) := by
  have h0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have e : 2 * Real.log ((j:ℝ) + 2) = Real.log (((j:ℝ) + 2)^2) := by rw [Real.log_pow]; norm_num
  rw [e]
  apply Real.log_le_log (point_pos j)
  unfold point
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < j + 2 by linarith)
  have := log_ip2_pos j
  push_cast; nlinarith

lemma pw_half_sq (y : ℝ) (hy : 0 < y) : pw y (1/2) * pw y (1/2) = y := by
  unfold pw; rw [← Real.exp_add]; ring_nf; exact Real.exp_log hy

lemma w_le_tel (y : ℝ) (hy : 1 < y) (j : ℕ) (hj : pw y (1/2) < point j) :
    w j ≤ (16 / Real.log y) * (Real.log (point (j+1)) - Real.log (point j)) := by
  have hly : 0 < Real.log y := Real.log_pos hy
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hl2 := log_ip2_pos j
  have hcond : Real.log y < 4 * Real.log ((j:ℝ) + 2) := by
    have := Real.log_lt_log (pw_pos _ _) hj
    rw [log_pw] at this
    have := log_point_le j
    linarith
  have k1 := log_sub_ge (point_pos (j+1)) (point_pos j)
  have k2 := point_succ_sub j
  have k3 := point_succ_le j
  have hp := point_pos j
  have hp1 := point_pos (j+1)
  have k4 : 1 / (4 * ((j:ℝ) + 1)) ≤ (point (j+1) - point j) / point (j+1) := by
    rw [div_le_div_iff₀ (by positivity) hp1]
    have : point j = ((j:ℝ) + 1) * Real.log ((j:ℝ) + 2) := rfl
    nlinarith
  rw [w_eq]
  have k5 : 1 / (((j:ℝ) + 1) * Real.log ((j:ℝ) + 2)) ≤ (16 / Real.log y) * (1 / (4 * ((j:ℝ) + 1))) := by
    rw [show (16 / Real.log y) * (1 / (4 * ((j:ℝ) + 1))) = 4 / (((j:ℝ) + 1) * Real.log y) by
      field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc _ ≤ _ := k5
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (le_trans k4 k1) (by positivity)

lemma Fdiff_small (y s : ℝ) (hy : 1 < y) (hs : pw y (1/2) ≤ s) (hsy : s ≤ y) :
    F y - F s ≤ (16 / Real.log y) * (Real.log 4 + Real.log y - Real.log s) := by
  have hly : 0 < Real.log y := Real.log_pos hy
  have hs0 : 0 < s := lt_of_lt_of_le (pw_pos _ _) hs
  rw [F_sub hsy]
  have hNy : 1 ≤ N y := by
    rw [← N_point0]; exact N_mono (by linarith [point0_lt_one])
  calc ∑ k ∈ Ico (N s) (N y), w k
      ≤ ∑ k ∈ Ico (N s) (N y), (16 / Real.log y) * (Real.log (point (k+1)) - Real.log (point k)) := by
        apply Finset.sum_le_sum
        intro k hk
        apply w_le_tel y hy k
        exact lt_of_le_of_lt hs ((le_N_iff s k).mp (Finset.mem_Ico.mp hk).1)
    _ = (16 / Real.log y) * (Real.log (point (N y)) - Real.log (point (N s))) := by
        rw [← Finset.mul_sum, tele (fun k => Real.log (point k)) _ _ (N_mono hsy)]
    _ ≤ (16 / Real.log y) * (Real.log 4 + Real.log y - Real.log s) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have a1 : s < point (N s) := (le_N_iff s (N s)).mp le_rfl
        have a2 : Real.log s < Real.log (point (N s)) := Real.log_lt_log hs0 a1
        obtain ⟨M, hM⟩ : ∃ M, N y = M + 1 := ⟨N y - 1, by omega⟩
        have a3 : point M ≤ y := (N_spec y M).mp (by omega)
        have a4 := point_succ_le M
        rw [hM]
        have a5 : Real.log (point (M+1)) ≤ Real.log (4 * y) :=
          Real.log_le_log (point_pos _) (by linarith)
        rw [Real.log_mul (by norm_num) (by linarith)] at a5
        linarith

lemma Tsm_bound (y d : ℝ) (hy : 1 < y) (hd0 : 0 < d) (hd1 : d ≤ 1/2) :
    Tsm y d ≤ 32 * d + 16 * (Real.log 4 * F (pw y d) + 2 * Real.log 2) / Real.log y := by
  have hly : 0 < Real.log y := Real.log_pos hy
  have hy0 : 0 < y := by linarith
  set A := N (pw y d) with hA
  have hpwle : pw y d ≤ pw y (1/2) := by
    unfold pw; apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hd1 hly.le
  have hsq := pw_half_sq y hy0
  have hph := pw_pos y (1/2)
  have hterm : ∀ i ∈ Ico 1 A, w i * (F y - F (y / point i)) ≤
      (16 / Real.log y) * (w i * Real.log 4 + 2 * (1 / ((i:ℝ) + 1))) := by
    intro i hi
    have hi1 := (Finset.mem_Ico.mp hi).1
    have hxi : point i ≤ pw y d := (N_spec _ i).mp (Finset.mem_Ico.mp hi).2
    have hx1 := point_ge_one i hi1
    have hxp := point_pos i
    have hs1 : pw y (1/2) ≤ y / point i := by
      rw [le_div_iff₀ hxp]; nlinarith
    have hs2 : y / point i ≤ y := by rw [div_le_iff₀ hxp]; nlinarith
    have hF := Fdiff_small y (y / point i) hy hs1 hs2
    rw [Real.log_div hy0.ne' hxp.ne'] at hF
    have hlx : w i * Real.log (point i) ≤ 2 * (1 / ((i:ℝ) + 1)) := by
      have := log_point_le i
      rw [w_eq]
      have h2 := log_ip2_pos i
      have h0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      field_simp
      linarith
    have hw := w_pos i
    calc w i * (F y - F (y / point i))
        ≤ w i * ((16 / Real.log y) * (Real.log 4 + Real.log (point i))) := by
          apply mul_le_mul_of_nonneg_left _ hw.le; linarith
      _ = (16 / Real.log y) * (w i * Real.log 4 + w i * Real.log (point i)) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hwF : ∑ i ∈ Ico 1 A, w i ≤ F (pw y d) := by
    unfold F; rw [← hA, Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le 1))
      (fun i _ _ => (w_pos i).le)
  have hH := harm A
  have hlogA : Real.log (A:ℝ) ≤ Real.log 2 + d * Real.log y := by
    rcases Nat.eq_zero_or_pos A with h | h
    · rw [h]; simp
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
      have := mul_nonneg hd0.le hly.le
      linarith
    · have hA' : (A:ℝ) ≤ 2 * pw y d := N_le _ (pw_pos _ _).le
      have := Real.log_le_log (by exact_mod_cast h) hA'
      rw [Real.log_mul (by norm_num) (pw_pos _ _).ne', log_pw] at this
      exact this
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hTsm : Tsm y d = ∑ i ∈ Ico 1 A, w i * (F y - F (y / point i)) := rfl
  rw [hTsm]
  calc _ ≤ _ := hsum
    _ ≤ (16 / Real.log y) * (F (pw y d) * Real.log 4 + 2 * (Real.log 2 + d * Real.log y)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_right hwF hl4
        linarith
    _ = _ := by field_simp; ring

lemma pw_mono (y : ℝ) (hy : 1 ≤ y) {a b : ℝ} (h : a ≤ b) : pw y a ≤ pw y b := by
  unfold pw; apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right h (Real.log_nonneg hy)

lemma pw_add (y a b : ℝ) : pw y a * pw y b = pw y (a + b) := by
  unfold pw; rw [← Real.exp_add]; ring_nf

lemma pw_one (y : ℝ) (hy : 0 < y) : pw y 1 = y := by
  unfold pw; rw [one_mul, Real.exp_log hy]

lemma pw_max (y : ℝ) (hy : 1 ≤ y) (a b : ℝ) : pw y (max a b) = max (pw y a) (pw y b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pw_mono y hy h)]
  · rw [max_eq_left h, max_eq_left (pw_mono y hy h)]

lemma div_pw (y : ℝ) (hy : 0 < y) (a : ℝ) : y / pw y a = pw y (1 - a) := by
  rw [div_eq_iff (pw_pos _ _).ne', pw_add]; ring_nf; rw [pw_one y hy]

lemma strips (g : ℕ → ℕ) (hg : Monotone g) (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Ico (g 0) (g m), f i = ∑ r ∈ range m, ∑ i ∈ Ico (g r) (g (r+1)), f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive _ (hg (Nat.zero_le m)) (hg (Nat.le_succ m))]

noncomputable def cc (δ : ℝ) (m : ℕ) (r : ℕ) : ℝ := Real.exp ((1 - (r:ℝ)/m) * Real.log δ)

noncomputable def ee (δ : ℝ) (m : ℕ) (r : ℕ) : ℝ := max δ (1 - cc δ m r)

lemma cc_mono (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) : Monotone (cc δ m) := by
  apply monotone_nat_of_le_succ
  intro r
  unfold cc
  apply Real.exp_le_exp.mpr
  have hl : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1
  have : (r:ℝ)/m ≤ ((r+1:ℕ):ℝ)/m := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m); push_cast; linarith
  nlinarith

lemma cc_zero (δ : ℝ) (hδ0 : 0 < δ) (m : ℕ) : cc δ m 0 = δ := by
  unfold cc; simp [Real.exp_log hδ0]

lemma cc_m (δ : ℝ) (m : ℕ) (hm : 1 ≤ m) : cc δ m m = 1 := by
  unfold cc
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have : (m:ℝ) ≠ 0 := by positivity
  rw [div_self this]; simp

lemma log_cc (δ : ℝ) (m r : ℕ) : Real.log (cc δ m r) = (1 - (r:ℝ)/m) * Real.log δ := by
  unfold cc; rw [Real.log_exp]

lemma cc_pos (δ : ℝ) (m r : ℕ) : 0 < cc δ m r := Real.exp_pos _

noncomputable def LL (y δ : ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ range m, (F (pw y (cc δ m (r+1))) - F (pw y (cc δ m r))) * (F (pw y 1) - F (pw y (ee δ m r)))

noncomputable def UU (y δ : ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ range m, (F (pw y (cc δ m (r+1))) - F (pw y (cc δ m r))) * (F (pw y 1) - F (pw y (ee δ m (r+1))))

lemma P3_bounds (y δ : ℝ) (m : ℕ) (hy : 1 < y) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1/2) (hm : 1 ≤ m) :
    LL y δ m ≤ P3 y δ ∧ P3 y δ ≤ UU y δ m := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := hy.le
  have hgm : Monotone (fun r => N (pw y (cc δ m r))) := fun a b h =>
    N_mono (pw_mono y hy1 (cc_mono δ hδ0 (by linarith) m h))
  have hP3 : P3 y δ = ∑ r ∈ range m, ∑ i ∈ Ico (N (pw y (cc δ m r))) (N (pw y (cc δ m (r+1)))),
      w i * (F y - F (max (pw y δ) (y / point i))) := by
    unfold P3
    rw [← strips (fun r => N (pw y (cc δ m r))) hgm _ m]
    simp only [cc_zero δ hδ0, cc_m δ m hm, pw_one y hy0]
  have hstrip : ∀ r, ∀ i ∈ Ico (N (pw y (cc δ m r))) (N (pw y (cc δ m (r+1)))),
      pw y (ee δ m (r+1)) ≤ max (pw y δ) (y / point i) ∧ max (pw y δ) (y / point i) ≤ pw y (ee δ m r) := by
    intro r i hi
    have h1 := (le_N_iff _ i).mp (Finset.mem_Ico.mp hi).1
    have h2 := (N_spec _ i).mp (Finset.mem_Ico.mp hi).2
    have hxp := point_pos i
    unfold ee
    rw [pw_max y hy1, pw_max y hy1]
    constructor
    · apply max_le_max le_rfl
      rw [← div_pw y hy0]
      exact div_le_div_of_nonneg_left hy0.le hxp h2
    · apply max_le_max le_rfl
      rw [← div_pw y hy0]
      exact (div_lt_div_of_pos_left hy0 (pw_pos _ _) h1).le
  have hFy : F (pw y 1) = F y := by rw [pw_one y hy0]
  constructor
  · rw [hP3, LL]
    apply Finset.sum_le_sum
    intro r _
    rw [F_sub (pw_mono y hy1 (cc_mono δ hδ0 (by linarith) m (Nat.le_succ r))), Finset.sum_mul, hFy]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (w_pos i).le
    linarith [F_mono (hstrip r i hi).2]
  · rw [hP3, UU]
    apply Finset.sum_le_sum
    intro r _
    rw [F_sub (pw_mono y hy1 (cc_mono δ hδ0 (by linarith) m (Nat.le_succ r))), Finset.sum_mul, hFy]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (w_pos i).le
    linarith [F_mono (hstrip r i hi).1]


lemma UU_sub_LL (y δ : ℝ) (m : ℕ) : UU y δ m - LL y δ m = ∑ r ∈ range m,
    (F (pw y (cc δ m (r+1))) - F (pw y (cc δ m r))) * (F (pw y (ee δ m r)) - F (pw y (ee δ m (r+1)))) := by
  unfold UU LL; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro r _; ring

lemma ee_pos (δ : ℝ) (hδ : 0 < δ) (m r : ℕ) : 0 < ee δ m r := lt_of_lt_of_le hδ (le_max_left _ _)

lemma LL_tendsto (δ : ℝ) (hδ : 0 < δ) (m : ℕ) : ∃ l, Tendsto (fun n : ℕ => LL n δ m) atTop (𝓝 l) := by
  refine ⟨_, tendsto_finsetSum _ (fun r _ =>
    (Adiff _ _ (cc_pos δ m (r+1)) (cc_pos δ m r)).mul (Adiff 1 _ one_pos (ee_pos δ hδ m r)))⟩

lemma diff_tendsto (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    Tendsto (fun n : ℕ => UU n δ m - LL n δ m) atTop (𝓝 (∑ r ∈ range m,
      (Real.log (cc δ m (r+1)) - Real.log (cc δ m r)) * (Real.log (ee δ m r) - Real.log (ee δ m (r+1))))) := by
  simp only [UU_sub_LL]
  exact tendsto_finsetSum _ (fun r _ =>
    (Adiff _ _ (cc_pos δ m (r+1)) (cc_pos δ m r)).mul (Adiff _ _ (ee_pos δ hδ m r) (ee_pos δ hδ m (r+1))))

lemma diff_limit_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1/2) (m : ℕ) (hm : 1 ≤ m) :
    ∑ r ∈ range m, (Real.log (cc δ m (r+1)) - Real.log (cc δ m r)) *
      (Real.log (ee δ m r) - Real.log (ee δ m (r+1))) ≤ (Real.log δ)^2 / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hc : ∀ r, Real.log (cc δ m (r+1)) - Real.log (cc δ m r) = - Real.log δ / m := by
    intro r; rw [log_cc, log_cc]; push_cast; field_simp; ring
  simp only [hc]
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun r => Real.log (ee δ m r))]
  have he0 : ee δ m 0 ≤ 1 := by
    unfold ee; rw [cc_zero δ hδ0]; apply max_le <;> linarith
  have hem : ee δ m m = δ := by
    unfold ee; rw [cc_m δ m hm]; simp [hδ0.le]
  rw [hem]
  have hl0 : Real.log (ee δ m 0) ≤ 0 := Real.log_nonpos (ee_pos δ hδ0 m 0).le he0
  have hlδ : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le (by linarith)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm']
  nlinarith

lemma resid_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => 16 * (Real.log 4 * F (pw n δ) + 2 * Real.log 2) / Real.log n) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  have h1 := (Fdiv.comp ((pw_tendsto δ hδ).comp hcast))
  have h2 : Tendsto (fun n : ℕ => (Real.log (n:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlog
  have := ((h1.const_mul (16 * Real.log 4 * δ)).add (h2.const_mul (32 * Real.log 2)))
  rw [mul_zero, mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  simp only [Function.comp]
  rw [log_pw]
  field_simp
  ring

lemma T_tendsto : ∃ L, Tendsto (fun n : ℕ => T n) atTop (𝓝 L) := by
  apply cauchy_approx
  intro ε hε
  set δ := min (1/2) (ε/256) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1/2 := min_le_left _ _
  have hδ2 : δ ≤ ε/256 := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.log δ)^2 / (ε/4))
  have hm1 : 1 ≤ m := by
    have : (0:ℝ) ≤ (Real.log δ)^2 / (ε/4) := by positivity
    have : (0:ℝ) < m := by linarith
    exact_mod_cast this
  have hm' : (0:ℝ) < m := by exact_mod_cast hm1
  have hlim := diff_limit_le δ hδ0 hδ1 m hm1
  have hlim2 : (Real.log δ)^2 / m ≤ ε/4 := by
    rw [div_le_iff₀ hm']; rw [div_lt_iff₀ (by linarith)] at hm; linarith
  obtain ⟨l, hl⟩ := LL_tendsto δ hδ0 m
  refine ⟨fun n => LL n δ m, l, hl, ?_⟩
  have e1 := (diff_tendsto δ hδ0 m).eventually (gt_mem_nhds (show _ < ε/4 + ε/4 by linarith))
  have e2 := (resid_tendsto δ hδ0).eventually (gt_mem_nhds (show (0:ℝ) < ε/8 by linarith))
  filter_upwards [e1, e2, eventually_ge_atTop 2] with n h1 h2 hn
  have hn' : (1:ℝ) < n := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hT := T_bounds n δ hn'.le hδ0 (by linarith)
  have hP := P3_bounds n δ m hn' hδ0 hδ1 hm1
  have hS := Tsm_bound n δ hn' hδ0 hδ1
  have hS0 : 0 ≤ Tsm n δ := by
    unfold Tsm
    apply Finset.sum_nonneg; intro i hi
    apply mul_nonneg (w_pos i).le
    apply sub_nonneg.mpr; apply F_mono
    have hi1 := (Finset.mem_Ico.mp hi).1
    have hx1 := point_ge_one i hi1
    rw [div_le_iff₀ (point_pos i)]; nlinarith
  rw [abs_le]; constructor <;> nlinarith


lemma N_le_div_log (t : ℝ) (ht : 1 < t) : (N t : ℝ) ≤ 2 * t / Real.log t := by
  have hlt : 0 < Real.log t := Real.log_pos ht
  rw [le_div_iff₀ hlt]
  rcases Nat.eq_zero_or_pos (N t) with h | h
  · rw [h]; simp; positivity
  obtain ⟨k, hk⟩ : ∃ k, N t = k + 1 := ⟨N t - 1, by omega⟩
  have hx : point k ≤ t := (N_spec t k).mp (by omega)
  rw [hk]; push_cast
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hpk : point k = ((k:ℝ) + 1) * Real.log ((k:ℝ) + 2) := rfl
  set s := Real.sqrt t with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hss : s * s = t := Real.mul_self_sqrt (by linarith)
  have hlogt : Real.log t = 2 * Real.log s := by
    rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
  by_cases hc : s ≤ (k:ℝ) + 2
  · have : Real.log s ≤ Real.log ((k:ℝ) + 2) := Real.log_le_log hs0 hc
    nlinarith
  · push Not at hc
    have : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
    have hls : 0 ≤ Real.log s := by linarith
    nlinarith

lemma floor_div_bounds (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (x ≤ n → 1/x - 1/n ≤ (⌊(n:ℝ)/x⌋:ℝ)/n ∧ (⌊(n:ℝ)/x⌋:ℝ)/n ≤ 1/x) ∧
    ((n:ℝ) < x → (⌊(n:ℝ)/x⌋:ℝ)/n = 0) ∧ 0 ≤ (⌊(n:ℝ)/x⌋:ℝ)/n := by
  have hz : 0 ≤ (n:ℝ)/x := div_nonneg (Nat.cast_nonneg n) hx.le
  have h1 := Int.floor_le ((n:ℝ)/x)
  have h2 := Int.lt_floor_add_one ((n:ℝ)/x)
  have h0 : (0:ℝ) ≤ (⌊(n:ℝ)/x⌋:ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hz
  refine ⟨fun h => ?_, fun h => ?_, div_nonneg h0 (Nat.cast_nonneg n)⟩
  · have hn : (0:ℝ) < n := lt_of_lt_of_le hx h
    constructor
    · rw [le_div_iff₀ hn]
      have : (1/x - 1/n) * n = (n:ℝ)/x - 1 := by field_simp
      linarith
    · rw [div_le_iff₀ hn]
      have : 1/x * n = (n:ℝ)/x := by field_simp
      linarith
  · have : ⌊(n:ℝ)/x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hz, by rw [div_lt_one hx]; exact h⟩
    rw [this]; simp

noncomputable def hh (n : ℕ) (i j : ℕ) : ℝ := if point i * point j ≤ n then w i * w j else 0
noncomputable def bb (n : ℕ) (i j : ℕ) : ℝ := if point i ≤ n ∧ point j ≤ n then w i * w j else 0
noncomputable def c1 (n : ℕ) (i j : ℕ) : ℝ := if point i * point j ≤ n then 1 / n else 0
noncomputable def c2 (n : ℕ) (i j : ℕ) : ℝ := if point i ≤ n ∧ point j ≤ n then (w i + w j) / n else 0

lemma c1_nonneg (n i j : ℕ) : 0 ≤ c1 n i j := by unfold c1; split_ifs <;> positivity
lemma c2_nonneg (n i j : ℕ) : 0 ≤ c2 n i j := by
  unfold c2; split_ifs
  · have := w_pos i; have := w_pos j; positivity
  · exact le_rfl

lemma A_est (n i j : ℕ) :
    |(⌊(n:ℝ)/(point i * point j)⌋:ℝ)/n - hh n i j| ≤ c1 n i j := by
  obtain ⟨h1, h2, h3⟩ := floor_div_bounds n _ (mul_pos (point_pos i) (point_pos j))
  unfold hh c1; split_ifs with h
  · obtain ⟨a, b⟩ := h1 h
    have : w i * w j = 1/(point i * point j) := by
      unfold w; have := point_pos i; have := point_pos j; field_simp
    rw [abs_le]; constructor <;> linarith
  · rw [h2 (not_le.mp h)]; simp

lemma B_est (n i j : ℕ) :
    |(⌊(n:ℝ)/point i⌋:ℝ)/n * ((⌊(n:ℝ)/point j⌋:ℝ)/n) - bb n i j| ≤ c2 n i j := by
  obtain ⟨a1, a2, a3⟩ := floor_div_bounds n _ (point_pos i)
  obtain ⟨b1, b2, b3⟩ := floor_div_bounds n _ (point_pos j)
  set u := (⌊(n:ℝ)/point i⌋:ℝ)/n
  set v := (⌊(n:ℝ)/point j⌋:ℝ)/n
  unfold bb c2; split_ifs with h
  · obtain ⟨p1, p2⟩ := a1 h.1
    obtain ⟨q1, q2⟩ := b1 h.2
    have wi : w i = 1 / point i := rfl
    have wj : w j = 1 / point j := rfl
    rw [← wi] at p1 p2; rw [← wj] at q1 q2
    have hwi := w_pos i
    have e : w i * w j - u * v = w i * (w j - v) + v * (w i - u) := by ring
    have k1 : w i * (w j - v) ≤ w i * (1/n) := mul_le_mul_of_nonneg_left (by linarith) hwi.le
    have k2 : v * (w i - u) ≤ w j * (1/n) := mul_le_mul q2 (by linarith) (by linarith) (w_pos j).le
    have k3 : 0 ≤ w i * (w j - v) := mul_nonneg hwi.le (by linarith)
    have k4 : 0 ≤ v * (w i - u) := mul_nonneg b3 (by linarith)
    have e2 : (w i + w j) / n = w i * (1/n) + w j * (1/n) := by ring
    rw [abs_le, e2]; constructor <;> linarith
  · have : u * v = 0 := by
      rcases not_and_or.mp h with h' | h'
      · rw [a2 (not_le.mp h'), zero_mul]
      · rw [b2 (not_le.mp h'), mul_zero]
    rw [this]; simp

lemma term_eq (n i j : ℕ) : term n i j = if i = j then 0 else
    (⌊(n:ℝ)/(point i * point j)⌋:ℝ)/n - (⌊(n:ℝ)/point i⌋:ℝ)/n * ((⌊(n:ℝ)/point j⌋:ℝ)/n) := rfl

lemma term_est (n i j : ℕ) :
    |term n i j - ((hh n i j - bb n i j) - if i = j then hh n i j - bb n i j else 0)| ≤ c1 n i j + c2 n i j := by
  rw [term_eq]
  have := c1_nonneg n i j; have := c2_nonneg n i j
  split_ifs with h
  · simp; linarith
  · have := A_est n i j; have := B_est n i j
    rw [sub_zero]
    calc _ = |((⌊(n:ℝ)/(point i * point j)⌋:ℝ)/n - hh n i j) -
          ((⌊(n:ℝ)/point i⌋:ℝ)/n * ((⌊(n:ℝ)/point j⌋:ℝ)/n) - bb n i j)| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith


noncomputable def K (n : ℕ) : ℕ := N ((n:ℝ) / point 0)

lemma n_le_K (n : ℕ) : (n:ℝ) ≤ (n:ℝ) / point 0 := by
  rw [le_div_iff₀ (point_pos 0)]
  have := point0_lt_one; have := point_pos 0; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; nlinarith

lemma big_of_ge_K (n i : ℕ) (h : K n ≤ i) : (n:ℝ) < point i ∧ ∀ j, (n:ℝ) < point i * point j := by
  have h1 := (le_N_iff _ i).mp h
  have h0 := point_pos 0
  have h2 : (n:ℝ) < point i * point 0 := by rwa [div_lt_iff₀ h0] at h1
  have hpi := point_pos i
  refine ⟨lt_of_le_of_lt (n_le_K n) h1, fun j => ?_⟩
  have : point 0 ≤ point j := point_strictMono.monotone (Nat.zero_le j)
  nlinarith

lemma term_zero_out (n i j : ℕ) (h : K n ≤ i ∨ K n ≤ j) : term n i j = 0 := by
  rw [term_eq]
  split_ifs with hij
  · rfl
  have hA := (floor_div_bounds n _ (mul_pos (point_pos i) (point_pos j))).2.1
  have hu := (floor_div_bounds n _ (point_pos i)).2.1
  have hv := (floor_div_bounds n _ (point_pos j)).2.1
  rcases h with h | h
  · obtain ⟨a, b⟩ := big_of_ge_K n i h
    rw [hA (b j), hu a]; ring
  · obtain ⟨a, b⟩ := big_of_ge_K n j h
    rw [hA (by rw [mul_comm]; exact b i), hv a]; ring

lemma S_eq (n : ℕ) : ∑' ij : ℕ × ℕ, term n ij.1 ij.2 = ∑ i ∈ range (K n), ∑ j ∈ range (K n), term n i j := by
  rw [tsum_eq_sum (s := range (K n) ×ˢ range (K n)) ?_, Finset.sum_product]
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  exact term_zero_out n p.1 p.2 hp

noncomputable def gg (n : ℕ) (i j : ℕ) : ℝ :=
  if (point i ≤ n ∧ point j ≤ n) ∧ ¬ point i * point j ≤ n then w i * w j else 0
noncomputable def qq (n : ℕ) (i j : ℕ) : ℝ :=
  if point i * point j ≤ n ∧ ¬ (point i ≤ n ∧ point j ≤ n) then w i * w j else 0

lemma hb_eq (n i j : ℕ) : hh n i j - bb n i j = qq n i j - gg n i j := by
  unfold hh bb qq gg
  by_cases h1 : point i * point j ≤ n <;> by_cases h2 : (point i ≤ n ∧ point j ≤ n) <;> simp [h1, h2]

lemma T_double (y : ℝ) : T y = ∑ i ∈ Ico 1 (N y), ∑ j ∈ Ico 1 (N y), fT y i j := by
  unfold T; apply Finset.sum_congr rfl
  intro i hi; rw [row_full y i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2]

lemma gg_zero (n i j : ℕ) (h : i ∉ Ico 1 (N n) ∨ j ∉ Ico 1 (N n)) : gg n i j = 0 := by
  unfold gg; rw [if_neg]
  rintro ⟨⟨hi, hj⟩, hp⟩
  have p0 := point0_lt_one
  have hpi := point_pos i; have hpj := point_pos j
  rcases h with h | h <;> apply h <;> rw [Finset.mem_Ico]
  · refine ⟨Nat.one_le_iff_ne_zero.mpr (fun h0 => hp ?_), (N_spec _ i).mpr hi⟩
    subst h0; nlinarith
  · refine ⟨Nat.one_le_iff_ne_zero.mpr (fun h0 => hp ?_), (N_spec _ j).mpr hj⟩
    subst h0; nlinarith

lemma N_le_K (n : ℕ) : N n ≤ K n := N_mono (n_le_K n)

lemma gg_sum (n : ℕ) : ∑ i ∈ range (K n), ∑ j ∈ range (K n), gg n i j = T n := by
  have hsub : Ico 1 (N n) ⊆ range (K n) := by
    intro x hx; rw [Finset.mem_range]; have := N_le_K n; rw [Finset.mem_Ico] at hx; omega
  rw [T_double, ← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro j hj
      unfold gg fT
      have a := (N_spec _ i).mp (Finset.mem_Ico.mp hi).2
      have b := (N_spec _ j).mp (Finset.mem_Ico.mp hj).2
      simp [a, b, not_le]
    · intro j _ hj; exact gg_zero n i j (Or.inr hj)
  · intro i _ hi
    exact Finset.sum_eq_zero (fun j _ => gg_zero n i j (Or.inl hi))


noncomputable def rr (n : ℕ) (i j : ℕ) : ℝ := if i = 0 ∧ (n:ℝ) < point j then w i * w j else 0

lemma rr_nonneg (n i j : ℕ) : 0 ≤ rr n i j := by
  unfold rr; split_ifs
  · exact (mul_pos (w_pos i) (w_pos j)).le
  · exact le_rfl

lemma qq_le (n i j : ℕ) (hn : 1 ≤ n) : qq n i j ≤ rr n i j + rr n j i := by
  have := rr_nonneg n i j; have := rr_nonneg n j i
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold qq; split_ifs with h
  · obtain ⟨hp, hb⟩ := h
    have hpi := point_pos i; have hpj := point_pos j
    rcases not_and_or.mp hb with h' | h'
    · push Not at h'
      have hj : j = 0 := by
        by_contra hj
        have := point_ge_one j (Nat.one_le_iff_ne_zero.mpr hj)
        nlinarith
      have : rr n j i = w i * w j := by unfold rr; rw [if_pos ⟨hj, h'⟩, mul_comm]
      linarith
    · push Not at h'
      have hi : i = 0 := by
        by_contra hi
        have := point_ge_one i (Nat.one_le_iff_ne_zero.mpr hi)
        nlinarith
      have : rr n i j = w i * w j := by unfold rr; rw [if_pos ⟨hi, h'⟩]
      linarith
  · linarith

lemma N_zero : N 0 = 0 := by
  by_contra h
  have := (N_spec 0 0).mp (Nat.pos_of_ne_zero h)
  linarith [point_pos 0]

lemma rr_sum (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ range (K n), ∑ j ∈ range (K n), rr n i j
    = w 0 * (F ((n:ℝ) / point 0) - F n) := by
  have hK : 0 < K n := by
    unfold K; rw [N_spec]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have := n_le_K n; linarith [point0_lt_one]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hK)]
  · rw [← ind_sum 0 n ((n:ℝ) / point 0) (Nat.cast_nonneg n) (n_le_K n), N_zero, Finset.mul_sum,
      ← Finset.range_eq_Ico]
    apply Finset.sum_congr rfl; intro j _
    unfold rr; split_ifs <;> simp_all
  · intro i _ hi
    apply Finset.sum_eq_zero; intro j _; unfold rr; simp [hi]

lemma qq_sum_le (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ range (K n), ∑ j ∈ range (K n), qq n i j
    ≤ 2 * (w 0 * (F ((n:ℝ) / point 0) - F n)) := by
  calc _ ≤ ∑ i ∈ range (K n), ∑ j ∈ range (K n), (rr n i j + rr n j i) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => qq_le n i j hn))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => rr n j i), rr_sum n hn]; ring

lemma diag_le (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    |hh n i i - bb n i i| ≤ if i < N n then 1 / (n:ℝ) else (0:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpi := point_pos i
  unfold hh bb
  by_cases h1 : point i * point i ≤ n <;> by_cases h2 : point i ≤ n
  · simp [h1, h2]; split_ifs <;> positivity
  · exfalso; push Not at h2; nlinarith
  · have hi : i < N n := (N_spec _ i).mpr h2
    simp only [h1, h2, and_self, if_false, if_true, hi]
    push Not at h1
    rw [zero_sub, abs_neg, abs_of_pos (mul_pos (w_pos i) (w_pos i))]
    unfold w
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · simp [h1, h2]; split_ifs <;> positivity

lemma sum_ind_le (K M : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ j ∈ range K, (if j < M then c else 0) ≤ M * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  have : (range K).filter (fun j => j < M) ⊆ range M := by
    intro x hx; simp at hx; simp; omega
  exact_mod_cast (Finset.card_le_card this).trans (by simp)

lemma diag_sum_le (n : ℕ) (hn : 1 ≤ n) :
    |∑ i ∈ range (K n), (hh n i i - bb n i i)| ≤ (N n : ℝ) / n := by
  calc _ ≤ ∑ i ∈ range (K n), |hh n i i - bb n i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (K n), (if i < N n then 1 / (n:ℝ) else 0) :=
        Finset.sum_le_sum (fun i _ => diag_le n hn i)
    _ ≤ (N n : ℝ) * (1 / n) := sum_ind_le _ _ _ (by positivity)
    _ = _ := by ring


lemma sum_range_ext (M K : ℕ) (h : M ≤ K) (f : ℕ → ℝ) (hf : ∀ i, M ≤ i → f i = 0) :
    ∑ i ∈ range K, f i = ∑ i ∈ range M, f i :=
  (Finset.sum_subset (Finset.range_subset_range.mpr h)
    (fun i _ hni => hf i (by simpa using hni))).symm

lemma sum_range_ite (M K : ℕ) (h : M ≤ K) (f : ℕ → ℝ) :
    ∑ i ∈ range K, (if i < M then f i else 0) = ∑ i ∈ range M, f i := by
  rw [sum_range_ext M K h _ (fun i hi => by simp; omega)]
  apply Finset.sum_congr rfl; intro i hi; simp at hi; simp [hi]

lemma c2_sum (n : ℕ) : ∑ i ∈ range (K n), ∑ j ∈ range (K n), c2 n i j = 2 * (N n : ℝ) * F n / n := by
  have hc : ∀ i j, c2 n i j = if i < N n then (if j < N n then (w i + w j) / n else 0) else 0 := by
    intro i j; unfold c2; simp only [← N_spec]
    by_cases a : i < N n <;> by_cases b : j < N n <;> simp [a, b]
  rw [sum_range_ext (N n) (K n) (N_le_K n) _
    (fun i hi => Finset.sum_eq_zero (fun j _ => by rw [hc, if_neg (by omega)]))]
  have : ∀ i ∈ range (N n), ∑ j ∈ range (K n), c2 n i j = ∑ j ∈ range (N n), (w i + w j) / n := by
    intro i hi; simp at hi
    rw [sum_range_ext (N n) (K n) (N_le_K n) _ (fun j hj => by rw [hc, if_pos hi, if_neg (by omega)])]
    apply Finset.sum_congr rfl; intro j hj; simp at hj; rw [hc, if_pos hi, if_pos hj]
  rw [Finset.sum_congr rfl this]
  simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold F; ring

noncomputable def e1 (n : ℕ) (i j : ℕ) : ℝ :=
  if point i ≤ Real.sqrt n ∧ point j ≤ n / point i then 1 / n else 0

lemma e1_nonneg (n i j : ℕ) : 0 ≤ e1 n i j := by unfold e1; split_ifs <;> positivity

lemma c1_le (n i j : ℕ) : c1 n i j ≤ e1 n i j + e1 n j i := by
  have := e1_nonneg n i j; have := e1_nonneg n j i
  unfold c1; split_ifs with h
  · have hpi := point_pos i; have hpj := point_pos j
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rcases le_total (point i) (point j) with hij | hij
    · have a : point i ≤ Real.sqrt n := (Real.le_sqrt hpi.le hn0).mpr (by nlinarith)
      have b : point j ≤ n / point i := by rw [le_div_iff₀ hpi]; linarith
      have : e1 n i j = 1 / n := by unfold e1; rw [if_pos ⟨a, b⟩]
      linarith
    · have a : point j ≤ Real.sqrt n := (Real.le_sqrt hpj.le hn0).mpr (by nlinarith)
      have b : point i ≤ n / point j := by rw [le_div_iff₀ hpj]; linarith
      have : e1 n j i = 1 / n := by unfold e1; rw [if_pos ⟨a, b⟩]
      linarith
  · linarith

lemma e1_row (n : ℕ) (hn : 2 ≤ n) (i : ℕ) :
    ∑ j ∈ range (K n), e1 n i j ≤ if i < N (Real.sqrt n) then 4 * w i / Real.log n else 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hs1 : 1 < Real.sqrt n := by nlinarith
  have hln : 0 < Real.log n := Real.log_pos (by linarith)
  by_cases h : point i ≤ Real.sqrt n
  · have hi : i < N (Real.sqrt n) := (N_spec _ i).mpr h
    rw [if_pos hi]
    have hpi := point_pos i
    set t := (n:ℝ) / point i with ht
    have he : ∀ j, e1 n i j = if j < N t then 1 / (n:ℝ) else 0 := by
      intro j; unfold e1; simp only [← N_spec]
      have hi' := hi; rw [← N_spec] at h; simp [h, ht]
    simp only [he]
    have hts : Real.sqrt n ≤ t := by rw [ht, le_div_iff₀ hpi]; nlinarith
    have ht1 : 1 < t := lt_of_lt_of_le hs1 hts
    have hlt : Real.log n ≤ 2 * Real.log t := by
      have := Real.log_le_log (by linarith) hts
      rw [Real.log_sqrt hn0.le] at this; linarith
    have hlt0 : 0 < Real.log t := Real.log_pos ht1
    calc _ ≤ (N t : ℝ) * (1 / n) := sum_ind_le _ _ _ (by positivity)
      _ ≤ (2 * t / Real.log t) * (1 / n) :=
          mul_le_mul_of_nonneg_right (N_le_div_log t ht1) (by positivity)
      _ = 2 / (point i * Real.log t) := by rw [ht]; field_simp
      _ ≤ 4 / (point i * Real.log n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      _ = 4 * w i / Real.log n := by unfold w; field_simp
  · have hi : ¬ i < N (Real.sqrt n) := fun h' => h ((N_spec _ i).mp h')
    rw [if_neg hi]
    apply le_of_eq; apply Finset.sum_eq_zero; intro j _; unfold e1; simp [h]

lemma c1_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ range (K n), ∑ j ∈ range (K n), c1 n i j ≤ 8 * F n / Real.log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hln : 0 < Real.log n := Real.log_pos (by linarith)
  have hsK : N (Real.sqrt n) ≤ K n := by
    apply N_mono; refine le_trans ?_ (n_le_K n)
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsn : F (Real.sqrt n) ≤ F n := by
    apply F_mono; rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hrow : ∀ i, ∑ j ∈ range (K n), e1 n i j ≤ if i < N (Real.sqrt n) then 4 * w i / Real.log n else 0 :=
    e1_row n hn
  calc _ ≤ ∑ i ∈ range (K n), ∑ j ∈ range (K n), (e1 n i j + e1 n j i) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => c1_le n i j))
    _ = 2 * ∑ i ∈ range (K n), ∑ j ∈ range (K n), e1 n i j := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => e1 n j i)]; ring
    _ ≤ 2 * ∑ i ∈ range (K n), (if i < N (Real.sqrt n) then 4 * w i / Real.log n else 0) := by
        gcongr with i; exact hrow i
    _ = 2 * (4 * F (Real.sqrt n) / Real.log n) := by
        rw [sum_range_ite _ _ hsK]
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]; unfold F; ring
    _ ≤ 8 * F n / Real.log n := by
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right hln]; linarith


lemma qq_nonneg (n i j : ℕ) : 0 ≤ qq n i j := by
  unfold qq; split_ifs
  · exact (mul_pos (w_pos i) (w_pos j)).le
  · exact le_rfl

lemma diag_sum_eq (M : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range M, ∑ j ∈ range M, (if i = j then f i j else 0) = ∑ i ∈ range M, f i i := by
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.sum_ite_eq (range M) i (fun j => f i j), if_pos hi]

lemma p0_eq : point 0 = Real.log 2 := by unfold point; norm_num

lemma qq_tail (n : ℕ) (hn : 2 ≤ n) :
    2 * (w 0 * (F ((n:ℝ) / point 0) - F n)) ≤ 32 * w 0 * (Real.log 4 - Real.log (point 0)) / Real.log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp0 := point_pos 0
  have hp1 := point0_lt_one
  have hp2 : 1/2 < point 0 := by rw [p0_eq]; exact log2_gt
  set y := (n:ℝ) / point 0 with hy
  have hny := n_le_K n
  have hy1 : 1 < y := by linarith
  have hln : 0 < Real.log n := Real.log_pos (by linarith)
  have hly : Real.log y = Real.log n - Real.log (point 0) := Real.log_div (by linarith) hp0.ne'
  have hlp0 : Real.log (point 0) < 0 := Real.log_neg hp0 hp1
  have hpw : pw y (1/2) ≤ n := by
    have hsq := pw_half_sq y (by linarith)
    have hyn : y ≤ (n:ℝ) * n := by
      rw [hy, div_le_iff₀ hp0]; nlinarith
    have := pw_pos y (1/2)
    nlinarith
  have hF := Fdiff_small y n hy1 hpw hny
  rw [hly] at hF
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hF' : F y - F n ≤ 16 * (Real.log 4 - Real.log (point 0)) / Real.log n := by
    refine le_trans hF ?_
    rw [show (16 / (Real.log n - Real.log (point 0))) * (Real.log 4 + (Real.log n - Real.log (point 0)) - Real.log n)
      = 16 * (Real.log 4 - Real.log (point 0)) / (Real.log n - Real.log (point 0)) by ring]
    apply div_le_div_of_nonneg_left (by nlinarith) hln (by linarith)
  have hw0 := w_pos 0
  calc _ ≤ 2 * (w 0 * (16 * (Real.log 4 - Real.log (point 0)) / Real.log n)) := by
        have := mul_le_mul_of_nonneg_left hF' hw0.le; linarith
    _ = _ := by ring

noncomputable def EE (n : ℕ) : ℝ :=
  12 * (F n / Real.log n) + (32 * w 0 * (Real.log 4 - Real.log (point 0)) + 2) * (Real.log n)⁻¹

lemma EE_tendsto : Tendsto EE atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := Fdiv.comp hcast
  have h2 := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hcast)
  have := (h1.const_mul 12).add (h2.const_mul (32 * w 0 * (Real.log 4 - Real.log (point 0)) + 2))
  rw [mul_zero, mul_zero, add_zero] at this
  exact this

lemma main_est (n : ℕ) (hn : 2 ≤ n) :
    |∑' ij : ℕ × ℕ, term n ij.1 ij.2 + T n| ≤ EE n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hln : 0 < Real.log n := Real.log_pos (by linarith)
  set M := K n
  set X : ℕ → ℕ → ℝ := fun i j => (hh n i j - bb n i j) - if i = j then hh n i j - bb n i j else 0
  have key : ∑' ij : ℕ × ℕ, term n ij.1 ij.2 + T n =
      ∑ i ∈ range M, ∑ j ∈ range M, (term n i j - X i j)
      + ∑ i ∈ range M, ∑ j ∈ range M, qq n i j
      - ∑ i ∈ range M, (hh n i i - bb n i i) := by
    rw [S_eq, ← gg_sum n, ← diag_sum_eq M (fun i j => hh n i j - bb n i j)]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    simp only [X]; rw [hb_eq]; ring
  have h1 : |∑ i ∈ range M, ∑ j ∈ range M, (term n i j - X i j)| ≤
      ∑ i ∈ range M, ∑ j ∈ range M, c1 n i j + ∑ i ∈ range M, ∑ j ∈ range M, c2 n i j := by
    calc _ ≤ ∑ i ∈ range M, |∑ j ∈ range M, (term n i j - X i j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range M, ∑ j ∈ range M, |term n i j - X i j| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i ∈ range M, ∑ j ∈ range M, (c1 n i j + c2 n i j) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => term_est n i j))
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hc1 := c1_sum n hn
  have hc2 := c2_sum n
  have hq := qq_sum_le n hn1
  have hq0 : 0 ≤ ∑ i ∈ range M, ∑ j ∈ range M, qq n i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => qq_nonneg n i j))
  have hqt := qq_tail n hn
  have hd := diag_sum_le n hn1
  have hN := N_le_div_log n (by linarith)
  have hF0 := F_nonneg n
  have hn0 : (0:ℝ) < n := by linarith
  have hc2' : 2 * (N n : ℝ) * F n / n ≤ 4 * F n / Real.log n := by
    rw [div_le_div_iff₀ hn0 hln]
    have : (N n : ℝ) * Real.log n ≤ 2 * n := by rwa [le_div_iff₀ hln] at hN
    nlinarith
  have hd' : (N n : ℝ) / n ≤ 2 / Real.log n := by
    rw [div_le_div_iff₀ hn0 hln]; rwa [le_div_iff₀ hln] at hN
  rw [key]
  have habs : |∑ i ∈ range M, ∑ j ∈ range M, (term n i j - X i j)
      + ∑ i ∈ range M, ∑ j ∈ range M, qq n i j - ∑ i ∈ range M, (hh n i i - bb n i i)| ≤
      |∑ i ∈ range M, ∑ j ∈ range M, (term n i j - X i j)| + ∑ i ∈ range M, ∑ j ∈ range M, qq n i j
      + |∑ i ∈ range M, (hh n i i - bb n i i)| := by
    have := abs_sub (∑ i ∈ range M, ∑ j ∈ range M, (term n i j - X i j)
      + ∑ i ∈ range M, ∑ j ∈ range M, qq n i j) (∑ i ∈ range M, (hh n i i - bb n i i))
    have := abs_add_le (∑ i ∈ range M, ∑ j ∈ range M, (term n i j - X i j))
      (∑ i ∈ range M, ∑ j ∈ range M, qq n i j)
    rw [abs_of_nonneg hq0] at this
    linarith
  have hE : EE n = 8 * F n / Real.log n + 4 * F n / Real.log n
      + 32 * w 0 * (Real.log 4 - Real.log (point 0)) / Real.log n + 2 / Real.log n := by
    unfold EE; field_simp; ring
  rw [hE]
  linarith

end MOH

theorem OMA.solution : type_of% @OMA.S_mo_277470.main := by
  obtain ⟨L, hL⟩ := MOH.T_tendsto
  refine ⟨-L, ?_⟩
  have h0 : Tendsto (fun n : ℕ => ∑' ij : ℕ × ℕ, term n ij.1 ij.2 + MOH.T n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ MOH.EE_tendsto
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs]; exact MOH.main_est n hn
  have := hL.neg.add h0
  rw [add_zero] at this
  refine this.congr (fun n => ?_)
  ring
