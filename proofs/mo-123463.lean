import OMAStatements.S_mo_123463

namespace OMA.S_mo_123463
open Finset Filter
noncomputable section

private def harmonic (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, z ^ (k + 1) * (wt k : ℂ)

private lemma wtpos (k : ℕ) : 0 < wt k := by unfold wt; positivity

private lemma step (z : ℂ) (k : ℕ) :
    harmonic z (k+1) = harmonic z k + z ^ (k+1) * (wt k : ℂ) := by
  simp only [harmonic, sum_range_succ]

private lemma unitwt {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖z ^ k * (x : ℂ)‖ = x := by
  rw [norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hx]

private lemma low {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖harmonic z n - harmonic 1 n‖ ≤ n * ‖1-z‖ := by
  have h (k : ℕ) : ‖z ^ k - 1‖ ≤ k * ‖1-z‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show z ^ (k + 1) - 1 = (z ^ k - 1) * z + (z-1) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, hz, mul_one, norm_sub_rev z 1, Nat.cast_succ]
      linarith
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [step, step 1, one_pow, one_mul,
      show ∀ a b c d : ℂ, a+b*c-(d+c) = (a-d)+(b-1)*c from by intros; ring]
    apply (norm_add_le _ _).trans
    have he : (↑n + 1) * wt n = 1 := by unfold wt; field_simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wtpos _), Nat.cast_succ]
    have hu := h (n+1)
    rw [Nat.cast_succ] at hu
    nlinarith [mul_le_mul_of_nonneg_right hu (wtpos n).le,
      congrArg (fun x : ℝ => x * ‖1-z‖) he]

private lemma high {z : ℂ} (hz : ‖z‖ = 1) {m n : ℕ} (h : m ≤ n) :
    ‖1-z‖ * ‖harmonic z n - harmonic z m‖ ≤ 2 * wt m := by
  have aux : ‖(1-z) * (harmonic z n - harmonic z m) +
      z ^ (n+1) * (wt n : ℂ)‖ ≤ 2 * wt m - wt n := by
    induction n, h using Nat.le_induction with
    | base =>
      rw [sub_self, mul_zero, zero_add, unitwt hz _ (wtpos m).le]
      linarith
    | succ n _ ih =>
      have hd : 0 ≤ wt n - wt (n+1) := by
        unfold wt
        rw [Nat.cast_succ]
        exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
      rw [step, show (1-z)*(harmonic z n + z^(n+1)*(wt n : ℂ)-harmonic z m) +
          z^(n+1+1)*(wt (n+1) : ℂ) = ((1-z)*(harmonic z n-harmonic z m) +
          z^(n+1)*(wt n : ℂ)) - z^(n+1+1)*((wt n - wt (n+1) : ℝ) : ℂ)
          by rw [Complex.ofReal_sub]; ring]
      apply (norm_sub_le _ _).trans
      rw [unitwt hz _ hd]
      linarith
  rw [← norm_mul]
  have h' := norm_sub_le ((1-z) * (harmonic z n - harmonic z m) +
      z ^ (n+1) * (wt n : ℂ)) (z ^ (n+1) * (wt n : ℂ))
  rw [add_sub_cancel_right, unitwt hz _ (wtpos n).le] at h'
  linarith


private lemma near_one {z : ℂ} (hz : ‖z‖ = 1) (he : z ≠ 1) (n m : ℕ)
    (hm : m = ⌊‖1-z‖⁻¹⌋₊) :
    ‖harmonic z n - harmonic 1 (min m n)‖ ≤ 3 := by
  have hd : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
  have hp : ↑m * ‖1-z‖ ≤ 1 := by
    rw [hm]
    apply (le_div_iff₀ hd).mp
    rw [one_div]
    exact Nat.floor_le (by positivity)
  rcases le_total n m with h | h
  · rw [min_eq_right h]
    exact (low hz n).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd.le).trans
      (hp.trans (by norm_num)))
  rw [min_eq_left h]
  have hl : wt m ≤ ‖1-z‖ := by
    rw [wt, hm, inv_le_comm₀ (by positivity) hd]
    exact (Nat.lt_floor_add_one _).le
  have hh : ‖harmonic z n - harmonic z m‖ ≤ 2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith [high hz h]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (harmonic z m) _).trans
    (by linarith [low hz m])

private lemma two_sided {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : ‖1-z‖ = ‖1-w‖) (n : ℕ) :
    ‖harmonic z n - harmonic w n‖ ≤ 6 := by
  by_cases hz' : z = 1
  · rw [hz', sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h
    simp [hz', ← h]
  have hw' : w ≠ 1 := by
    intro e
    rw [e, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h
    exact hz' h.symm
  let m := ⌊‖1-z‖⁻¹⌋₊
  have hz0 := near_one hz hz' n m rfl
  have hw0 := near_one hw hw' n m (by unfold m; rw [h])
  rw [norm_sub_rev] at hw0
  exact (norm_sub_le_norm_sub_add_norm_sub _ (harmonic 1 (min m n)) _).trans
    (by linarith)

private lemma wave_le {s : ℂ} {σ t : ℝ} (hs : s.re ≤ σ) (ht : 0 ≤ t) :
    ‖wave s t‖ ≤ Real.exp (σ*t) := by
  simp only [wave, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs ht)

private lemma dipole_le {s r : ℂ} {σ t : ℝ} (hs : s.re ≤ σ) (hr : r.re ≤ σ)
    (ht : 0 ≤ t) :
    ‖wave s t - wave r t‖ ≤ 2 * ‖s-r‖ * t * Real.exp (σ*t) := by
  by_cases h : ‖(s-r)*(t : ℂ)‖ ≤ 1
  · have he : wave s t - wave r t =
        (Complex.exp ((s-r)*(t : ℂ))-1) * wave r t := by
      unfold wave
      rw [sub_mul _ 1, one_mul, ← Complex.exp_add, sub_mul, sub_add_cancel]
    rw [he, norm_mul]
    apply le_trans (mul_le_mul (Complex.norm_exp_sub_one_le h) (wave_le hr ht)
      (norm_nonneg _) (by positivity))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, ← mul_assoc 2]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at h
    refine (norm_sub_le _ _).trans ((add_le_add (wave_le hs ht) (wave_le hr ht)).trans ?_)
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

private lemma phase_le (x : ℝ) (n : ℕ) :
    ‖harmonic (phase x) n - harmonic (phase (-x)) n‖ ≤ 6 := by
  apply two_sided (Complex.norm_exp_ofReal_mul_I x) (Complex.norm_exp_ofReal_mul_I (-x))
  have hc : phase (-x) = (starRingEnd ℂ) (phase x) := by
    unfold phase
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg, neg_mul, mul_neg]
  change ‖1-phase x‖ = ‖1-phase (-x)‖
  rw [hc, ← Complex.norm_conj (1-phase x), map_sub, map_one]

private lemma side_eq (a s : ℂ) (ω θ : ℝ) (n : ℕ) (t : ℝ) :
    side a s ω θ n t = a * wave s t * harmonic (phase (ω*t+θ)) n := by
  rw [side, harmonic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold wave phase
  rw [← Complex.exp_nat_mul, show (s+((k : ℂ)+1)*ω*Complex.I)*t =
    s*t + ((k : ℂ)+1)*ω*Complex.I*t by ring, Complex.exp_add]
  have h : ((↑(k+1) : ℂ) * (((ω*t+θ : ℝ) : ℂ) * Complex.I)) =
      ((((k : ℝ)+1)*θ : ℝ) : ℂ) * Complex.I + ((k : ℂ)+1)*ω*Complex.I*t := by
    push_cast
    ring
  rw [h, Complex.exp_add]
  ring

private lemma packet_le {σ t : ℝ} (ht : 0 ≤ t) {a : ℝ} {m : ℕ} {f : ℝ → ℂ}
    (h : Packet σ f a m) :
    0 ≤ a ∧ ‖f t‖ ≤ a * (1+t)^m * Real.exp (σ*t) := by
  induction h with
  | single a s hs =>
    refine ⟨norm_nonneg _, ?_⟩
    rw [norm_mul, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (wave_le hs ht) (norm_nonneg _)
  | dipole a s r hs hr =>
    refine ⟨by positivity, ?_⟩
    rw [norm_mul, pow_one]
    calc
      _ ≤ ‖a‖ * (2 * ‖s-r‖ * t * Real.exp (σ*t)) :=
        mul_le_mul_of_nonneg_left (dipole_le hs hr ht) (norm_nonneg _)
      _ = 2 * ‖a‖ * ‖s-r‖ * t * Real.exp (σ*t) := by ring
      _ ≤ _ := by gcongr; linarith
  | progression a s hs ω θ n =>
    refine ⟨by positivity, ?_⟩
    change ‖side a s ω θ n t - side a s (-ω) (-θ) n t‖ ≤ _
    rw [side_eq, side_eq, ← mul_sub, show -ω*t + -θ = -(ω*t+θ) by ring,
      norm_mul, norm_mul, pow_zero, mul_one]
    calc
      _ ≤ ‖a‖ * Real.exp (σ*t) * 6 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (wave_le hs ht) (norm_nonneg _))
          (phase_le _ n) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  | @add f g a b m n _ _ ih jh =>
    obtain ⟨ha,hf⟩ := ih
    obtain ⟨hb,hg⟩ := jh
    refine ⟨add_nonneg ha hb, ?_⟩
    apply (norm_add_le _ _).trans
    apply (add_le_add hf hg).trans
    rw [add_mul, add_mul]
    have ht' : 1 ≤ 1 + t := by linarith
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _
  | higher _ ih =>
    refine ⟨ih.1, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, pow_succ]
    calc
      _ ≤ (1+t) * _ := mul_le_mul (by linarith) ih.2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

private lemma envelope {F : ℝ → ℂ} {σ A t : ℝ} {d : ℕ}
    (h : Controlled σ A d F) (ht : 0 ≤ t) :
    0 ≤ A ∧ ‖F t‖ ≤ A * (1+t)^d * Real.exp (σ*t) := by
  obtain ⟨p,hp,hl⟩ := h
  constructor
  · obtain ⟨a,m,hf,ha,_⟩ := hp 0
    exact (packet_le ht hf).1.trans ha
  apply le_of_tendsto (hl t ht).norm
  apply Eventually.of_forall
  intro n
  obtain ⟨a,m,hf,ha,hm⟩ := hp n
  apply (packet_le ht hf).2.trans
  have hu : 1 ≤ 1 + t := by linarith
  have h₀ := (packet_le ht hf).1
  have h₁ := h₀.trans ha
  gcongr

private lemma inflated {F : ℝ → ℂ} {σ A t ε : ℝ} {d : ℕ}
    (h : Controlled σ A d F) (he : 0 < ε) (ht : 0 ≤ t) :
    ‖F t‖ ≤ cost A d ε * Real.exp ((σ+ε)*t) := by
  obtain ⟨ha,hf⟩ := envelope h ht
  have h₁ := Real.pow_div_factorial_le_exp (ε * (1+t)) (by positivity) d
  rw [mul_pow, div_le_iff₀ (by positivity)] at h₁
  have h₂ : (1+t)^d ≤ (d.factorial : ℝ) / ε^d * Real.exp (ε*(1+t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    simpa [mul_comm] using h₁
  calc
    _ ≤ A * (1+t)^d * Real.exp (σ*t) := hf
    _ ≤ A * ((d.factorial : ℝ) / ε^d * Real.exp (ε*(1+t))) * Real.exp (σ*t) := by
      gcongr
    _ = cost A d ε * Real.exp ((σ+ε)*t) := by
      rw [cost, show ε*(1+t) = ε+ε*t by ring, add_mul, Real.exp_add, Real.exp_add]
      ring

private lemma gauge {F : ℝ → ℂ} {x A t ε : ℝ} {d : ℕ}
    (h : Controlled (x-2*ε) A d F) (he : 0 < ε) (k : ℕ) (ht : 1 ≤ t) :
    ‖normalized x k F t‖ ≤ cost A d ε * Real.exp (-ε*t) := by
  have ht₀ : 0 < t := by linarith
  have hf := inflated h he ht₀.le
  have ha := (envelope h ht₀.le).1
  have hc : 0 ≤ cost A d ε := by unfold cost; positivity
  rw [normalized, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht₀, abs_of_pos (Real.exp_pos _),
    div_le_iff₀ (by positivity)]
  apply hf.trans
  rw [show (x-2*ε+ε)*t = -ε*t+x*t by ring, Real.exp_add, ← mul_assoc,
    ← mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)

private lemma vanishes {F : ℝ → ℂ} {x A ε : ℝ} {d : ℕ}
    (h : Controlled (x-2*ε) A d F) (he : 0 < ε) (k : ℕ) :
    Tendsto (normalized x k F) atTop (nhds 0) := by
  have hlim := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos he))
  have he' : Tendsto (fun t : ℝ => cost A d ε * Real.exp (-ε*t)) atTop (nhds 0) := by
    simpa [Function.comp_def] using hlim.const_mul (cost A d ε)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he'
    (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 1).mono
      fun _ ht => gauge h he k ht)

private lemma main_term (x : ℝ) (k : ℕ) (c : ℕ → ℂ) :
    Tendsto (normalized x k (principal x k c)) atTop (nhds (c k)) := by
  have elim : (∑ i ∈ range (k+1), if i = k then c k else 0) = c k := by simp
  have hsum : Tendsto (fun t : ℝ => ∑ i ∈ range (k+1), c i / (t : ℂ)^(k-i)) atTop
      (nhds (∑ i ∈ range (k+1), if i = k then c k else 0)) := by
    apply tendsto_finsetSum
    intro i hi
    by_cases h : i = k
    · subst i; simp
    rw [if_neg h]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hk : k-i ≠ 0 := by have := mem_range.mp hi; omega
    apply ((tendsto_const_nhds (x := ‖c i‖)).div_atTop (tendsto_pow_atTop hk)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [elim] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hx : (Real.exp (x*t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [normalized, principal, mul_div_mul_left _ _ hx, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [pow_sub₀ _ ht' hi']
  field_simp

private lemma near_limit {x : ℝ} {G : ℕ → ℝ → ℂ} {ε B : ℕ → ℝ} {m : ℕ → ℕ}
    (he : ∀ j, 0 < ε j)
    (hg : ∀ j, Controlled (x-2*ε j) (B j) (m j) (G j))
    (hs : Summable (fun j => cost (B j) (m j) (ε j))) (k : ℕ) :
    Tendsto (fun t => ∑' j, normalized x k (G j) t) atTop (nhds 0) := by
  rw [← tsum_zero (β := ℕ) (α := ℂ)]
  apply tendsto_tsum_of_dominated_convergence (f := fun t j => normalized x k (G j) t)
    (g := fun _ => (0 : ℂ)) hs (fun j => vanishes (hg j) (he j) k)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  intro j
  have hb := (envelope (hg j) (by norm_num : (0 : ℝ) ≤ 0)).1
  have hej := he j
  apply (gauge (hg j) hej k ht).trans
  have hc : 0 ≤ cost (B j) (m j) (ε j) := by unfold cost; positivity
  apply mul_le_of_le_one_right hc
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

end
end OMA.S_mo_123463

open OMA.S_mo_123463 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_123463.main := by
  refine ⟨fun _ _ _ _ h _ ht => (packet_le ht h).2, ?_⟩
  constructor
  · intro x δ A d F _ h t ht
    exact ⟨(envelope h ht).2, fun _ he _ => inflated h he ht⟩
  intro x δ A d k c X P Q G ε B m hδ hp he hq hl hs hx
  let F := fun t => X t - (∑' j, G j t) - principal x k c t
  have hg : ∀ j, Controlled (x-2*ε j) (B j) (m j) (G j) :=
    fun j => ⟨Q j, hq j, hl j⟩
  have hf : Controlled (x-δ) A d F := by
    refine ⟨P, hp, ?_⟩
    intro t ht
    have hu : Tendsto (fun n => ∑' j, Q j n t) atTop (nhds (∑' j, G j t)) := by
      apply tendsto_tsum_of_dominated_convergence (f := fun n j => Q j n t)
        (g := fun j => G j t) (hs.mul_right (Real.exp (x*t))) (fun j => hl j t ht)
      apply Eventually.of_forall
      intro n j
      have hz : Controlled (x-2*ε j) (B j) (m j) (Q j n) :=
        ⟨fun _ => Q j n, fun _ => hq j n, fun _ _ => tendsto_const_nhds⟩
      have hb := (envelope hz ht).1
      have hej := he j
      have hc : 0 ≤ cost (B j) (m j) (ε j) := by unfold cost; positivity
      apply (inflated hz hej ht).trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) ht)) hc
    apply (((hx t ht).sub hu).sub (tendsto_const_nhds (x := principal x k c t))).congr'
    exact Eventually.of_forall fun n => by ring
  have hhalf : 0 < δ/2 := by linarith
  have hf' : Controlled (x-2*(δ/2)) A d F := by
    rw [show x-2*(δ/2) = x-δ by ring]
    exact hf
  have h := ((main_term x k c).add (vanishes hf' hhalf k)).add (near_limit he hg hs k)
  rw [add_zero, add_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro t
  simp only [normalized, tsum_div_const, F]
  ring
