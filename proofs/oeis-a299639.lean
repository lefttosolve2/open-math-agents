import OMAStatements.S_oeis_a299639

-- Problem: A299639 record values tend to 2 sqrt(1 - cos 1): amplitude form plus density of n mod 2 pi
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a299639.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A299639

open OMA.S_oeis_a299639
open Filter Topology

noncomputable def amplitude : ℝ := 2 * Real.sqrt 2 * Real.sin (1 / 2)
noncomputable def phase : ℝ := 1 / 2 + Real.pi / 4

lemma half_sin_pos : 0 < Real.sin (1 / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

lemma amplitude_pos : 0 < amplitude := by
  unfold amplitude
  have := half_sin_pos
  positivity

lemma amplitude_eq : amplitude = 2 * Real.sqrt (1 - Real.cos 1) := by
  have h : Real.cos 1 = 1 - 2 * Real.sin (1 / 2) ^ 2 := by
    convert Real.cos_two_mul_eq_one_sub (1 / 2) using 1
    norm_num
  have hs : 1 - Real.cos 1 = (Real.sqrt 2 * Real.sin (1 / 2)) ^ 2 := by
    rw [h, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hs, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) half_sin_pos.le)]
  unfold amplitude
  ring

lemma difference_eq (n : ℕ) : d n = amplitude * Real.cos ((n : ℝ) + phase) := by
  let t : ℝ := n + 1 / 2
  have ht : ((n : ℝ) + 1 + n) / 2 = t := by dsimp [t]; ring
  have hhalf : ((n : ℝ) + 1 - n) / 2 = 1 / 2 := by ring
  have hp : (n : ℝ) + phase = t + Real.pi / 4 := by dsimp [phase, t]; ring
  have hcos := Real.cos_sub_cos ((n : ℝ) + 1) n
  have hsin := Real.sin_sub_sin ((n : ℝ) + 1) n
  rw [ht, hhalf] at hcos hsin
  unfold d amplitude
  rw [hp, Real.cos_add t (Real.pi / 4), Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination hcos + hsin +
    (Real.sin (1 / 2) * (Real.sin t - Real.cos t)) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

lemma difference_lt (n : ℕ) : d n < amplitude := by
  have hne : Real.cos ((n : ℝ) + phase) ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h
    unfold phase at hk
    have hz : (8 * k - 1 : ℤ) ≠ 0 := by omega
    apply irrational_pi.ne_rational (4 * (n : ℤ) + 2) (8 * k - 1)
    apply (eq_div_iff (by exact_mod_cast hz)).2
    push_cast
    linarith only [hk]
  rw [difference_eq]
  simpa only [mul_one] using
    (mul_lt_mul_of_pos_left (lt_of_le_of_ne (Real.cos_le_one _) hne) amplitude_pos)

lemma phase_hit (θ c : ℝ) (hc : c < 1) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ c < Real.cos ((m : ℝ) + θ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  have hi : Irrational (1 / (2 * Real.pi)) := by
    simpa only [one_div, Nat.cast_ofNat] using
      (irrational_pi.natCast_mul (m := 2) (by decide)).inv
  have hd : DenseRange (fun k : ℤ => k • ((1 : ℝ) : Real.Angle)) :=
    (AddCircle.denseRange_zsmul_coe_iff (a := 1) (p := 2 * Real.pi)).2 hi
  have hcl : MapClusterPt (-(θ : Real.Angle)) atTop
      (fun n : ℕ => n • ((1 : ℝ) : Real.Angle)) :=
    ((mapClusterPt_atTop_nsmul_tfae (-(θ : Real.Angle)) ((1 : ℝ) : Real.Angle)).out 0 3).2 (hd _)
  have hcont : Continuous (fun y : Real.Angle => Real.Angle.cos (y + (θ : Real.Angle))) :=
    Real.Angle.continuous_cos.comp (continuous_id.add continuous_const)
  have hn : ∀ᶠ y : Real.Angle in 𝓝 (-(θ : Real.Angle)),
      c < Real.Angle.cos (y + (θ : Real.Angle)) :=
    (isOpen_lt continuous_const hcont).mem_nhds (by simpa using hc)
  obtain ⟨m, hm, h⟩ := (Filter.frequently_atTop.1 (hcl.frequently hn)) (N + 1)
  refine ⟨m, by omega, ?_⟩
  change c < Real.Angle.cos (m • ((1 : ℝ) : Real.Angle) + (θ : Real.Angle)) at h
  simpa only [← Real.Angle.coe_nsmul, ← Real.Angle.coe_add, Real.Angle.cos_coe,
    nsmul_eq_mul, mul_one] using h

lemma difference_hit {c : ℝ} (hc : c < amplitude) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ c < d m := by
  have hr : c / amplitude < 1 := (div_lt_iff₀ amplitude_pos).2 (by simpa)
  obtain ⟨m, hm, hcos⟩ := phase_hit phase _ hr N
  exact ⟨m, hm, by rw [difference_eq, mul_comm]; exact (div_lt_iff₀ amplitude_pos).1 hcos⟩

lemma record_step (n : ℕ) : a n < a (n + 1) ∧ d (a n) < d (a (n + 1)) := by
  have hs : {m : ℕ | a n < m ∧ d (a n) < d m}.Nonempty :=
    difference_hit (difference_lt (a n)) (a n)
  exact Nat.sInf_mem hs

lemma record_bound (n : ℕ) : ∀ j ≤ a n, d j ≤ d (a n) := by
  induction n with
  | zero =>
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero (by simpa only [a] using hj)
    subst j
    rfl
  | succ n ih =>
    intro j hj
    rcases eq_or_lt_of_le hj with heq | hlt
    · exact heq ▸ le_rfl
    by_cases hprev : j ≤ a n
    · exact (ih j hprev).trans (record_step n).2.le
    · have hle : d j ≤ d (a n) := by
        by_contra! h
        have hm : j ∈ {m : ℕ | a n < m ∧ d (a n) < d m} := ⟨by omega, h⟩
        exact (not_le_of_gt hlt) (Nat.sInf_le hm)
      exact hle.trans (record_step n).2.le

lemma record_limit : Tendsto (fun n => d (a n)) atTop (𝓝 amplitude) := by
  have hi : StrictMono a := strictMono_nat_of_lt_succ (fun n => (record_step n).1)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j, _, hj⟩ := difference_hit (show amplitude - ε < amplitude by linarith) 0
  refine ⟨j, fun n hn => ?_⟩
  have hlow := record_bound n j (hn.trans (hi.id_le n))
  have hu := difference_lt (a n)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.le)]
  linarith

end A299639

theorem OMA.solution : type_of% @OMA.S_oeis_a299639.main := by
  simpa only [← A299639.amplitude_eq] using A299639.record_limit
