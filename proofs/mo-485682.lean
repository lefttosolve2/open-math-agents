import OMAStatements.S_mo_485682

namespace OMA.S_mo_485682

open Complex Finset
noncomputable section

variable {n : ℕ} {g : Fin n → ℝ} {A D T L u v t : ℝ} {N K : ℕ}

private lemma phAdd (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp only [phase, ofReal_add, mul_add, Complex.exp_add]

private lemma phNorm (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private def F (g : Fin n → ℝ) (A t : ℝ) :=
  ∑ i, phase (g i * A) / rho (g i) * phase (g i * t)

private lemma normalize (g : Fin n → ℝ) (A t : ℝ) :
    ‖S g (Real.exp (A+t))‖ / Real.sqrt (Real.exp (A+t)) = ‖F g A t‖ := by
  have hp := Real.exp_pos (A+t)
  have h : S g (Real.exp (A+t)) = (Real.exp ((A+t)/2) : ℂ) * F g A t := by
    unfold S F
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le, Real.log_exp, Complex.ofReal_exp ((A+t)/2)]
    rw [show ((A+t : ℝ) : ℂ) * rho (g i) =
      ↑((A+t)/2 : ℝ) + I * ↑(g i * A) + I * ↑(g i * t) by
        unfold rho
        push_cast
        ring, Complex.exp_add, Complex.exp_add]
    unfold phase
    ring
  rw [h, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_half]
  exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

private lemma move (g : Fin n → ℝ) (A t v : ℝ) :
    ‖F g A t - F g A v‖ ≤ n * |t-v| := by
  unfold F
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hs : (∑ _i : Fin n, |t-v|) = n * |t-v| := by simp
  rw [← hs]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, show phase (g i * t) - phase (g i * v) =
      phase (g i * v) * (phase (g i * (t-v)) - 1) by
        rw [mul_sub, mul_one, ← phAdd, show g i * v + g i * (t-v) = g i * t by ring],
      norm_mul, norm_mul, phNorm, one_mul, norm_div, phNorm]
  have h : |g i| ≤ ‖rho (g i)‖ := by simpa [rho] using abs_im_le_norm (rho (g i))
  have b : ‖phase (g i * (t-v)) - 1‖ ≤ |g i| * |t-v| := by
    simpa [phase, Real.norm_eq_abs, abs_mul] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := g i * (t-v))
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1 / ‖rho (g i)‖)).trans ?_
  rw [← mul_assoc, one_div, inv_mul_eq_div]
  exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ h (norm_nonneg _))

private lemma binMem (hL : 0 < L) (hN : 2*T*L < N) (hu : |u| ≤ T) :
    bin T L u ∈ range N := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  have hp : 0 ≤ (u+T)*L := mul_nonneg (by linarith) hL.le
  rw [mem_range, bin, Nat.floor_lt hp]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show u+T ≤ 2*T by linarith) hL.le) hN

private lemma offsetBounds (hL : 0 < L) (hu : |u| ≤ T) :
    0 ≤ offset T L u ∧ offset T L u ≤ 1 / L := by
  have hp : 0 ≤ (u+T)*L := mul_nonneg (by linarith [(abs_le.mp hu).1]) hL.le
  unfold offset bin
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hL).mpr (Nat.floor_le hp))
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hL, add_comm (1 : ℝ)]
    exact (Nat.lt_floor_add_one _).le

private def approx (A T L v u : ℝ) (K : ℕ) : ℂ :=
  (phase (u*A) / rho u * phase (bin T L u / L * v) * phase (-T*v)) *
    ∑ m ∈ range K, (I * ↑(offset T L u * v)) ^ m / m.factorial

private lemma expandOutput (hL : 0 < L) (hN : 2*T*L < N) (hg : ∀ i, |g i| ≤ T)
    (A : ℝ) (K k : ℕ) :
    output g A T L N K k =
      ∑ i, approx A T L (k * spacing L N) (g i) K := by
  let v := k * spacing L N
  have hb : ∀ i ∈ (univ : Finset (Fin n)), bin T L (g i) ∈ range N :=
    fun i _ => binMem hL hN (hg i)
  have hd (m : ℕ) :
      (∑ j ∈ range N, bucket g A T L m j * phase (j / L * v)) =
        ∑ i, (phase (g i * A) / rho (g i)) * (I * offset T L (g i)) ^ m *
          phase (bin T L (g i) / L * v) := by
    rw [← sum_fiberwise_of_maps_to (g := fun i => bin T L (g i)) hb]
    refine sum_congr rfl fun j _ => ?_
    unfold bucket
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  change phase (-T*v) * (∑ m ∈ range K, ((v : ℂ) ^ m / m.factorial) *
    ∑ j ∈ range N, bucket g A T L m j * phase (j / L * v)) = _
  simp_rw [hd, approx, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun m _ => ?_
  change phase (-T*v) * _ = (phase (g i * A) / rho (g i) *
    phase (bin T L (g i) / L * v) * phase (-T*v)) *
    ((I * ↑(offset T L (g i) * v)) ^ m / m.factorial)
  rw [ofReal_mul (offset T L (g i)) v, ← mul_assoc I, mul_pow (I * ↑(offset T L (g i))) (v : ℂ)]
  ring

private lemma errorOne (hL : 0 < L) (hu : |u| ≤ T) (hv : v ∈ Set.Icc 0 D)
    (A : ℝ) (K : ℕ) :
    ‖phase (u*A) / rho u * phase (u*v) - approx A T L v u K‖ ≤
      1 / ‖rho u‖ * ((D/L)^K * Real.exp (D/L)) := by
  let z := I * ↑(offset T L u * v)
  have hz : ‖z‖ ≤ D/L := by
    obtain ⟨h₁,h₂⟩ := offsetBounds hL hu
    dsimp [z]
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h₁ hv.1)]
    exact (mul_le_mul h₂ hv.2 hv.1 (by positivity)).trans_eq (by ring)
  have hphase : phase (u*v) =
      phase (bin T L u / L * v) * phase (-T*v) * Complex.exp z := by
    change _ = _ * phase (offset T L u * v)
    rw [← phAdd, ← phAdd]
    unfold offset
    congr 1
    ring
  unfold approx
  rw [hphase, ← mul_assoc, ← mul_assoc, ← mul_sub,
    norm_mul, norm_mul, norm_mul, phNorm, phNorm, norm_div, phNorm, mul_one, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Complex.norm_exp_sub_sum_le_norm_mul_exp z K).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz K) (Real.exp_le_exp.mpr hz)
      (Real.exp_pos _).le (pow_nonneg ((norm_nonneg z).trans hz) _))

private lemma bound (hL : 0 < L) (hN : 2*T*L < N) (hg : ∀ i, |g i| ≤ T)
    (A : ℝ) (K k : ℕ) (hv : (k : ℝ) * spacing L N ∈ Set.Icc 0 D)
    (ht : |t - k * spacing L N| ≤ spacing L N) :
    |‖S g (Real.exp (A+t))‖ / Real.sqrt (Real.exp (A+t)) -
       ‖output g A T L N K k‖| ≤ budget g D L N K := by
  let v := k * spacing L N
  rw [normalize, expandOutput hL hN hg]
  refine (abs_norm_sub_norm_le _ _).trans ((norm_sub_le_norm_sub_add_norm_sub _ (F g A v) _).trans ?_)
  unfold budget
  refine add_le_add ((move g A t v).trans (mul_le_mul_of_nonneg_left ht (by positivity))) ?_
  unfold F
  rw [← sum_sub_distrib, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => errorOne hL (hg i) hv A K)

private lemma certificate : Certificate := by
  intro n g A D T L N K hD hL hN hlen hg
  dsimp only
  have hp : 0 < spacing L N := by unfold spacing; positivity
  have hmem (k : ℕ) (hk : k ≤ ⌊D / spacing L N⌋₊) :
      (k : ℝ) * spacing L N ∈ Set.Icc 0 D :=
    ⟨by positivity, (le_div_iff₀ hp).mp ((Nat.cast_le.mpr hk).trans
      (Nat.floor_le (div_nonneg hD hp.le)))⟩
  constructor
  · intro t ht
    let k := ⌊t / spacing L N⌋₊
    have hk : k ≤ ⌊D / spacing L N⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hp.le)
    refine ⟨k, hk, bound hL hlen hg A K k (hmem k hk) ?_⟩
    have ha : k * spacing L N ≤ t := (le_div_iff₀ hp).mp
      (Nat.floor_le (div_nonneg ht.1 hp.le))
    have hb : t < (↑k + 1) * spacing L N :=
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith
  · intro k hk
    exact ⟨_, hmem k hk, bound hL hlen hg A K k (hmem k hk) (by simpa using hp.le)⟩

private lemma anyAccuracy : Precision := by
  intro n g D T ε hD he
  let W := ∑ i, 1 / ‖rho (g i)‖
  let L := 2 * D
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt
    (max (2 * T * L) (n * (2 * Real.pi * L) / (ε / 2))) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt
    (W * Real.exp (D/L) / (ε / 2)) (by norm_num : (1 : ℝ) < 2)
  rw [max_lt_iff] at hr
  refine ⟨r, K, ?_, ?_⟩
  · push_cast
    exact hr.1
  change n * spacing L (2 ^ r) + W * ((D / L)^K * Real.exp (D / L)) ≤ ε
  have hn : n * spacing L (2 ^ r) < ε / 2 := by
    unfold spacing
    push_cast
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    rw [mul_comm (ε / 2)]
    exact (div_lt_iff₀ (by positivity)).mp hr.2
  have hw : W * ((D / L)^K * Real.exp (D / L)) < ε / 2 := by
    rw [show (D / L)^K = 1 / (2 : ℝ)^K by
          rw [show D / L = 1 / 2 by unfold L; field_simp, div_pow, one_pow],
        div_mul_eq_mul_div, one_mul, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    rw [mul_comm (ε / 2)]
    exact (div_lt_iff₀ (by positivity)).mp hK
  linarith

end
end OMA.S_mo_485682

open OMA.S_mo_485682 in
theorem OMA.solution : type_of% @OMA.S_mo_485682.main := by
  exact ⟨certificate, anyAccuracy⟩
