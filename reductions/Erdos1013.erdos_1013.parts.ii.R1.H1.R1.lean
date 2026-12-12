import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R1

/-! Convergence from graph constructions along multiples of each sufficiently large seed. -/
open Filter Erdos1013

namespace OMA.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1

/-- A coarse lower bound suffices, with no sharp constant. -/
def H1 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, d ≤ ((h3 k : ℝ) / ((k : ℝ)^2 * Real.log (k : ℝ)))

/-- Amplify a fixed chromatic number to sufficiently large multiples.
The threshold for the multiplier may depend on the seed. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      G.chromaticNumber = ↑(t * k) ∧ (n : ℝ) ≤ (((h3 k : ℝ) / ((k : ℝ)^2 * Real.log (k : ℝ))) + ε) * ((((t * k) : ℕ) : ℝ)^2 * Real.log (((t * k) : ℕ) : ℝ))

/-- Deleting vertices one at a time should give this comparison. -/
def H3 : Prop := Monotone h3

lemma scale_pos (k : ℕ) (hk : 1 < k) : 0 < ((k : ℝ)^2 * Real.log (k : ℝ)) := by
  have hl := Real.log_pos (show 1 < (k : ℝ) by exact_mod_cast hk)
  positivity

lemma shift (k : ℕ) :
    Tendsto (fun n : ℕ => ((((n + k) : ℕ) : ℝ)^2 * Real.log (((n + k) : ℕ) : ℝ)) / ((n : ℝ)^2 * Real.log (n : ℝ))) atTop (nhds 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ) / n) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (k : ℝ))).div_atTop hn
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).add h
    rw [add_zero] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop 1] with n hN
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp [Nat.cast_add, add_div, hn0]
  have hl := (hr.log one_ne_zero).div_atTop (Real.tendsto_log_atTop.comp hn)
  have hh := (hr.pow 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hl)
  rw [one_pow, add_zero, one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1] with n hN
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hp : ((n + k : ℕ) : ℝ) ≠ 0 := by positivity
  have hlog := (Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hN)).ne'
  simp only [Function.comp_apply, Real.log_div hp hn0]
  field_simp
  ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1013_erdos_1013_parts_ii_R1.H1 := by
  intro h₁ h₂ h₃
  obtain ⟨d, hd, hlow⟩ := h₁
  let S := {b : ℝ | ∀ᶠ n : ℕ in atTop, ((h3 n : ℝ) / ((n : ℝ)^2 * Real.log (n : ℝ))) ≤ b}
  have bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ((h3 k : ℝ) / ((k : ℝ)^2 * Real.log (k : ℝ))) + ε ∈ S := by
    intro ε he
    filter_upwards [h₂ (ε/2) (by positivity), hlow, eventually_gt_atTop 1] with k hk hdk hk1
    obtain ⟨T, hT⟩ := eventually_atTop.1 hk
    have ht := (tendsto_const_nhds (x := ((h3 k : ℝ) / ((k : ℝ)^2 * Real.log (k : ℝ))) + ε/2)).mul (shift k)
    rw [mul_one] at ht
    change ∀ᶠ n : ℕ in atTop, ((h3 n : ℝ) / ((n : ℝ)^2 * Real.log (n : ℝ))) ≤ ((h3 k : ℝ) / ((k : ℝ)^2 * Real.log (k : ℝ))) + ε
    filter_upwards [eventually_ge_atTop (T*k), eventually_gt_atTop 1,
      ht.eventually (gt_mem_nhds (show ((h3 k : ℝ) / ((k : ℝ)^2 * Real.log (k : ℝ))) + ε/2 < ((h3 k : ℝ) / ((k : ℝ)^2 * Real.log (k : ℝ))) + ε by linarith))] with n hn hn1 hu
    let t := n / k + 1
    have htk : T ≤ t := Nat.le.step ((Nat.le_div_iff_mul_le (by omega : 0 < k)).2 hn)
    have hlo : n ≤ t*k := by
      unfold t
      rw [Nat.add_mul, one_mul]
      have := Nat.mod_add_div n k
      have := Nat.mod_lt n (by omega : 0 < k)
      rw [Nat.mul_comm (n/k)]
      omega
    have hhi : t*k ≤ n+k := by
      unfold t
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self n k) k
    obtain ⟨m, G, hf, hc, hm⟩ := hT t htk
    have hs : ((((t*k) : ℕ) : ℝ)^2 * Real.log (((t*k) : ℕ) : ℝ)) ≤ ((((n+k) : ℕ) : ℝ)^2 * Real.log (((n+k) : ℕ) : ℝ)) := by
      have ha : ((t*k : ℕ) : ℝ) ≤ ((n+k : ℕ) : ℝ) := by exact_mod_cast hhi
      have hb : 1 < ((t*k : ℕ) : ℝ) := by exact_mod_cast hn1.trans_le hlo
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) ha 2)
        (Real.log_le_log (by positivity) ha) (Real.log_pos hb).le (by positivity)
    apply le_trans _ (le_of_lt hu)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (le_trans (show (h3 n : ℝ) ≤ m by exact_mod_cast (h₃ hlo).trans (h3_le G hf hc))
        (hm.trans (mul_le_mul_of_nonneg_left hs (by linarith)))) (scale_pos n hn1).le
  obtain ⟨k, hk⟩ := (bound 1 one_pos).exists
  have sne : S.Nonempty := ⟨_, hk⟩
  have lb : d ∈ lowerBounds S := by
    intro b hb
    obtain ⟨n, hn, hm⟩ := (hlow.and hb).exists
    exact hn.trans hm
  let c := sInf S
  have hc : 0 < c := hd.trans_le (le_csInf sne lb)
  have lim : Tendsto (fun n : ℕ => (h3 n : ℝ) / ((n : ℝ)^2 * Real.log n)) atTop (nhds c) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [bound ((c-a)/2) (by linarith)] with n hn
      have h : c ≤ ((h3 n : ℝ) / ((n : ℝ)^2 * Real.log (n : ℝ))) + (c-a)/2 := csInf_le ⟨d, lb⟩ hn
      linarith
    · intro b hb
      obtain ⟨a, ha, hab⟩ := exists_lt_of_csInf_lt sne hb
      exact (show ∀ᶠ n in atTop, ((h3 n : ℝ) / ((n : ℝ)^2 * Real.log (n : ℝ))) ≤ a from ha).mono fun n hn => hn.trans_lt hab
  refine ⟨c, hc, ?_⟩
  have h := lim.div_const c
  rw [div_self hc.ne'] at h
  apply h.congr
  intro n
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end OMA.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1
