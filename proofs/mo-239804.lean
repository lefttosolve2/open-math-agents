import OMAStatements.S_mo_239804
import Mathlib

namespace OMA.W95A
open MeasureTheory OMA.S_mo_239804

variable {m : ℕ} {μ : Measure (E m)}

lemma polyFun_cont (p : MvPolynomial (Fin m) ℂ) : Continuous (polyFun p) := by
  unfold polyFun
  exact (MvPolynomial.continuous_eval p).comp (by fun_prop)

lemma ae_sphere (hs : μ (Metric.sphere (0 : E m) 1)ᶜ = 0) :
    ∀ᵐ z ∂μ, z ∈ Metric.sphere (0 : E m) 1 := by
  rw [ae_iff]; exact hs

lemma memLp_poly [IsFiniteMeasure μ] (hs : μ (Metric.sphere (0 : E m) 1)ᶜ = 0)
    (p : MvPolynomial (Fin m) ℂ) : MemLp (polyFun p) 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0:E m) 1).exists_bound_of_continuousOn
    (polyFun_cont p).continuousOn
  refine MemLp.of_bound (polyFun_cont p).aestronglyMeasurable C ?_
  filter_upwards [ae_sphere hs] with z hz using hC z hz

noncomputable def PL [IsFiniteMeasure μ] (hs : μ (Metric.sphere (0 : E m) 1)ᶜ = 0) :
    MvPolynomial (Fin m) ℂ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun p := (memLp_poly hs p).toLp _
  map_add' p q := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_poly hs (p+q)),
      Lp.coeFn_add ((memLp_poly hs p).toLp _) ((memLp_poly hs q).toLp _),
      MemLp.coeFn_toLp (memLp_poly hs p), MemLp.coeFn_toLp (memLp_poly hs q)] with z h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; simp [polyFun]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_poly hs (c • p)),
      Lp.coeFn_smul c ((memLp_poly hs p).toLp _),
      MemLp.coeFn_toLp (memLp_poly hs p)] with z h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; simp [polyFun]

lemma PL_coe [IsFiniteMeasure μ] (hs : μ (Metric.sphere (0 : E m) 1)ᶜ = 0)
    (p : MvPolynomial (Fin m) ℂ) : ⇑(PL hs p) =ᵐ[μ] polyFun p :=
  MemLp.coeFn_toLp (memLp_poly hs p)

lemma PL_inner [IsFiniteMeasure μ] (hs : μ (Metric.sphere (0 : E m) 1)ᶜ = 0)
    (p q : MvPolynomial (Fin m) ℂ) :
    inner ℂ (PL hs p) (PL hs q) = ∫ z, (starRingEnd ℂ) (polyFun p z) * polyFun q z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [PL_coe hs p, PL_coe hs q] with z h1 h2
  rw [h1, h2, RCLike.inner_apply']

lemma PL_normsq [IsFiniteMeasure μ] (hs : μ (Metric.sphere (0 : E m) 1)ᶜ = 0)
    (p : MvPolynomial (Fin m) ℂ) :
    ‖PL hs p‖ ^ 2 = ∫ z, ‖polyFun p z‖ ^ 2 ∂μ := by
  have h := PL_inner hs p p
  rw [inner_self_eq_norm_sq_to_K] at h
  have : (fun z => (starRingEnd ℂ) (polyFun p z) * polyFun p z) =
      fun z => ((‖polyFun p z‖ ^ 2 : ℝ) : ℂ) := by
    funext z; rw [Complex.conj_mul']; push_cast; rfl
  rw [this, integral_complex_ofReal] at h
  have h' : ((‖PL hs p‖ ^ 2 : ℝ) : ℂ) = ((∫ z, ‖polyFun p z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    push_cast; exact h
  exact Complex.ofReal_injective h'

lemma poly_rot (θ : Fin m → ℂ) (α : Fin m →₀ ℕ) (z : E m) :
    polyFun (MvPolynomial.monomial α 1) (WithLp.toLp 2 (fun i => θ i * z i)) =
      (α.prod fun n e => θ n ^ e) * polyFun (MvPolynomial.monomial α 1) z := by
  simp only [polyFun, MvPolynomial.eval_monomial, one_mul]
  rw [← Finsupp.prod_mul]
  apply Finsupp.prod_congr
  intro n _
  simp [mul_pow]

lemma prod_mulSingle (j : Fin m) (l : ℂ) (α : Fin m →₀ ℕ) :
    (α.prod fun n e => (Pi.mulSingle j l : Fin m → ℂ) n ^ e) = l ^ (α j) := by
  unfold Finsupp.prod
  by_cases hj : j ∈ α.support
  · rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hj h
  · rw [Finsupp.notMem_support_iff] at hj
    rw [hj, pow_zero]
    apply Finset.prod_eq_one
    intro b hb
    have : b ≠ j := by rintro rfl; exact (Finsupp.mem_support_iff.mp hb) hj
    simp [this]

lemma orth [IsFiniteMeasure μ] (hR : IsReinhardt μ) (α β : Fin m →₀ ℕ) (j : Fin m)
    (hj : α j ≠ β j) :
    ∫ z, (starRingEnd ℂ) (polyFun (MvPolynomial.monomial α 1) z) *
      polyFun (MvPolynomial.monomial β 1) z ∂μ = 0 := by
  set F : E m → ℂ := fun z => (starRingEnd ℂ) (polyFun (MvPolynomial.monomial α 1) z) *
      polyFun (MvPolynomial.monomial β 1) z with hF
  set t : ℝ := Real.pi / ((β j : ℝ) - (α j : ℝ)) with ht
  set l : ℂ := Complex.exp (t * Complex.I) with hl
  have hl1 : ‖l‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  set θ : Fin m → ℂ := Pi.mulSingle j l
  have hθ : ∀ i, ‖θ i‖ = 1 := by
    intro i; by_cases h : i = j
    · subst h; simp [θ, hl1]
    · simp [θ, h]
  have hmap := hR θ hθ
  have hT : Continuous (fun z : E m => WithLp.toLp 2 (fun i => θ i * z i)) := by fun_prop
  have hFc : Continuous F := by
    simp only [hF]
    exact (Complex.continuous_conj.comp (polyFun_cont _)).mul (polyFun_cont _)
  have h1 : ∫ z, F z ∂μ = ∫ z, F (WithLp.toLp 2 (fun i => θ i * z i)) ∂μ := by
    conv_lhs => rw [← hmap]
    rw [integral_map hT.aemeasurable hFc.aestronglyMeasurable]
  have hc : ∀ z, F (WithLp.toLp 2 (fun i => θ i * z i)) =
      ((starRingEnd ℂ) (l ^ α j) * l ^ β j) * F z := by
    intro z
    simp only [hF, poly_rot, prod_mulSingle, θ, map_mul]
    ring
  simp only [hc, integral_const_mul] at h1
  have hne : (starRingEnd ℂ) (l ^ α j) * l ^ β j = -1 := by
    have hd : ((β j : ℝ) - (α j : ℝ)) ≠ 0 := by
      intro h; apply hj; exact_mod_cast (sub_eq_zero.mp h).symm
    rw [hl, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj,
      ← Complex.exp_add]
    have : (starRingEnd ℂ) (↑(α j) * (↑t * Complex.I)) + ↑(β j) * (↑t * Complex.I)
        = Real.pi * Complex.I := by
      simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
      have : ((β j : ℂ) - (α j : ℂ)) * (t : ℂ) = Real.pi := by
        rw [ht]; push_cast
        have hd' : ((β j : ℂ) - (α j : ℂ)) ≠ 0 := by exact_mod_cast hd
        field_simp
      linear_combination Complex.I * this
    rw [this, Complex.exp_pi_mul_I]
  rw [hne] at h1
  have : (2:ℂ) * ∫ z, F z ∂μ = 0 := by linear_combination h1
  simpa using this


lemma mono_single_eval (i : Fin m) (c : ℂ) (n : ℕ) :
    polyFun (MvPolynomial.monomial (Finsupp.single i n) 1) (EuclideanSpace.single i c) = c ^ n := by
  simp [polyFun, MvPolynomial.eval_monomial, Finsupp.prod_single_index]

lemma mono_other_eval (i : Fin m) (c : ℂ) (α : Fin m →₀ ℕ) (j : Fin m) (hj : j ≠ i)
    (hα : α j ≠ 0) :
    polyFun (MvPolynomial.monomial α 1) (EuclideanSpace.single i c) = 0 := by
  simp only [polyFun, MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  apply Finset.prod_eq_zero (i := j) (Finsupp.mem_support_iff.mpr hα)
  simp [hj, zero_pow hα]

lemma classify (i : Fin m) (α : Fin m →₀ ℕ) :
    α = Finsupp.single i (α i) ∨ ∃ j, j ≠ i ∧ α j ≠ 0 := by
  by_cases h : ∃ j, j ≠ i ∧ α j ≠ 0
  · exact Or.inr h
  · left; push Not at h; ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [Ne.symm hj, h j hj]

lemma key [IsFiniteMeasure μ] (hs : μ (Metric.sphere (0 : E m) 1)ᶜ = 0) (hR : IsReinhardt μ)
    (i : Fin m) (c : ℂ) (u : Lp ℂ 2 μ) (hu : u ∈ H2 μ)
    (hrep : ∀ p, inner ℂ u (PL hs p) = polyFun p (EuclideanSpace.single i c)) :
    HasSum (fun n => ‖c‖ ^ (2 * n) /
      ‖PL hs (MvPolynomial.monomial (Finsupp.single i n) 1)‖ ^ 2) (‖u‖ ^ 2) := by
  set e : ℕ → Lp ℂ 2 μ := fun n => PL hs (MvPolynomial.monomial (Finsupp.single i n) 1) with he
  set a : ℕ → ℝ := fun n => ‖e n‖ ^ 2 with ha
  have o1 : ∀ n (α : Fin m →₀ ℕ), α ≠ Finsupp.single i n →
      inner ℂ (e n) (PL hs (MvPolynomial.monomial α 1)) = 0 := by
    intro n α hα
    rw [he, PL_inner]
    obtain ⟨j, hj⟩ : ∃ j, (Finsupp.single i n) j ≠ α j := by
      by_contra h; push Not at h; exact hα (Finsupp.ext fun j => (h j).symm)
    exact orth hR _ _ j hj
  have o2 : ∀ n, inner ℂ u (e n) = c ^ n := fun n => by
    rw [he, hrep]; exact mono_single_eval i c n
  have o3 : ∀ n, a n = 0 → c ^ n = 0 := by
    intro n h
    have : e n = 0 := by simpa [ha] using h
    rw [← o2, this, inner_zero_right]
  have o4 : ∀ n, inner ℂ (e n) (e n) = (a n : ℂ) := fun n => by
    rw [inner_self_eq_norm_sq_to_K]; simp [ha]
  set v : ℕ → Lp ℂ 2 μ := fun N =>
    ∑ n ∈ Finset.range N, ((starRingEnd ℂ) (c ^ n) / (a n : ℂ)) • e n with hv
  have hvα : ∀ N (α : Fin m →₀ ℕ), inner ℂ (v N) (PL hs (MvPolynomial.monomial α 1)) =
      ∑ n ∈ Finset.range N, (c ^ n / (a n : ℂ)) *
        inner ℂ (e n) (PL hs (MvPolynomial.monomial α 1)) := by
    intro N α
    simp only [hv, sum_inner, inner_smul_left, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
  have hr : ∀ N (α : Fin m →₀ ℕ), (∀ n, α = Finsupp.single i n → n < N) →
      inner ℂ (u - v N) (PL hs (MvPolynomial.monomial α 1)) = 0 := by
    intro N α hα
    rw [inner_sub_left, hvα, hrep]
    rcases classify i α with h | ⟨j, hj, hαj⟩
    · obtain ⟨n0, rfl⟩ : ∃ n0, α = Finsupp.single i n0 := ⟨_, h⟩
      have hn0 := hα n0 rfl
      rw [mono_single_eval, Finset.sum_eq_single n0]
      · change c ^ n0 - c ^ n0 / (a n0 : ℂ) * inner ℂ (e n0) (e n0) = 0
        rw [o4]
        by_cases h0 : a n0 = 0
        · rw [o3 n0 h0]; simp
        · rw [div_mul_cancel₀ _ (by exact_mod_cast h0 : (a n0 : ℂ) ≠ 0), sub_self]
      · intro n _ hn
        rw [o1 n _ (fun h' => hn (Finsupp.single_injective i h').symm), mul_zero]
      · intro h'; exact absurd (Finset.mem_range.mpr hn0) h'
    · rw [mono_other_eval i c α j hj hαj, Finset.sum_eq_zero]
      · simp
      · intro n _
        rw [o1 n α (fun h' => hαj (by rw [h']; simp [Ne.symm hj])),
          mul_zero]
  have hrp : ∀ N (p : MvPolynomial (Fin m) ℂ), p.totalDegree < N →
      inner ℂ (u - v N) (PL hs p) = 0 := by
    intro N p hp
    rw [p.as_sum, map_sum, inner_sum]
    apply Finset.sum_eq_zero
    intro α hα
    have : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
        MvPolynomial.coeff α p • MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, inner_smul_right, hr, mul_zero]
    intro n hn
    have h1 := MvPolynomial.le_totalDegree hα
    rw [hn, Finsupp.sum_single_index rfl] at h1
    omega
  have hrv : ∀ N, inner ℂ (u - v N) (v N) = 0 := by
    intro N
    rw [hv, inner_sum]
    apply Finset.sum_eq_zero
    intro n hn
    rw [inner_smul_right, he, hr, mul_zero]
    intro n' hn'
    rw [Finsupp.single_injective i hn'] at hn
    exact Finset.mem_range.mp hn
  have hpy : ∀ N, ‖u‖ ^ 2 = ‖v N‖ ^ 2 + ‖u - v N‖ ^ 2 := by
    intro N
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v N) (u - v N)
      (inner_eq_zero_symm.mp (hrv N))
    rw [add_sub_cancel] at this
    nlinarith [this]
  have hvn : ∀ N, ‖v N‖ ^ 2 = ∑ n ∈ Finset.range N, ‖c‖ ^ (2 * n) / a n := by
    intro N
    have h1 : ((‖v N‖ ^ 2 : ℝ) : ℂ) = inner ℂ (v N) (v N) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : inner ℂ (v N) (v N) = inner ℂ u (v N) := by
      have : inner ℂ (u - v N) (v N) = 0 := hrv N
      rw [inner_sub_left] at this
      exact (sub_eq_zero.mp this).symm
    have h3 : inner ℂ u (v N) = ∑ n ∈ Finset.range N, (((‖c‖ ^ (2 * n) / a n : ℝ)) : ℂ) := by
      rw [hv, inner_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [inner_smul_right, o2, div_mul_eq_mul_div, Complex.conj_mul', norm_pow]
      push_cast; ring
    apply Complex.ofReal_injective
    rw [h1, h2, h3]; push_cast; rfl
  have hrlim : Filter.Tendsto (fun N => ‖u - v N‖) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨b, ⟨p, hp⟩, hb⟩ := Metric.mem_closure_iff.mp hu ε hε
    have hbp : b = PL hs p := Lp.ext (hp.trans (PL_coe hs p).symm)
    refine ⟨p.totalDegree + 1, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hle : ‖u - v N‖ ≤ ‖u - b‖ := by
      have h0 : inner ℂ (u - v N) (v N - PL hs p) = 0 := by
        rw [inner_sub_right, hrv, hrp N p (by omega), sub_zero]
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
      rw [sub_add_sub_cancel, ← hbp] at this
      nlinarith [norm_nonneg (u - v N), norm_nonneg (u - b), norm_nonneg (v N - PL hs p)]
    rw [dist_eq_norm] at hb; exact lt_of_le_of_lt hle hb
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have : Filter.Tendsto (fun N => ‖u‖ ^ 2 - ‖u - v N‖ ^ 2) Filter.atTop (nhds (‖u‖ ^ 2 - 0 ^ 2)) :=
    tendsto_const_nhds.sub (hrlim.pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at this
  refine this.congr (fun N => ?_)
  rw [hpy N, hvn N]; ring


lemma num1 (n : ℕ) : (n:ℝ) * (1/16:ℝ) ^ (n-1) ≤ 16 * (1/4:ℝ) ^ n := by
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have h2 : ((k:ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
    have e1 : (1/16:ℝ) ^ k = (1/4) ^ k * (1/4) ^ k := by rw [← mul_pow]; norm_num
    have h3 : (2:ℝ) ^ k * (1/4) ^ k ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hp : 0 ≤ (1/4:ℝ) ^ k := by positivity
    have h4 : ((k:ℝ) + 1) * (1/4) ^ k ≤ 1 := le_trans (mul_le_mul_of_nonneg_right h2 hp) h3
    push_cast; rw [e1, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h4 hp]

lemma num2 (n : ℕ) : (n:ℝ) * (((n-1 : ℕ) : ℝ) * (1/16:ℝ) ^ (n-1-1)) ≤ 256 * (1/4:ℝ) ^ n := by
  rcases n with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_sub_cancel]
    have h2 : ((k:ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
    have h2' : ((k:ℝ) + 2) ≤ 2 * 2 ^ k := by
      linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num)]
    set r : ℝ := (1/2:ℝ) ^ k with hr
    have e1 : (1/16:ℝ) ^ k = r ^ 4 := by rw [hr, ← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : (1/4:ℝ) ^ k = r ^ 2 := by rw [hr, ← pow_mul, mul_comm, pow_mul]; norm_num
    have h3 : (2:ℝ) ^ k * r = 1 := by
      rw [hr, ← mul_pow]; norm_num
    have hp : 0 ≤ r := by positivity
    have h4 : ((k:ℝ) + 1) * r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h2 hp]
    have h5 : ((k:ℝ) + 2) * r ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_right h2' hp]
    have h6 : (((k:ℝ) + 1) * r) * (((k:ℝ) + 2) * r) ≤ 2 :=
      le_trans (mul_le_mul h4 h5 (by positivity) (by norm_num)) (by norm_num)
    push_cast
    rw [e1, show k + 1 + 1 = k + 2 by ring, pow_add, e2]
    have hr2 : 0 ≤ r ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h6 hr2]


lemma single_line (i : Fin m) (c d : ℂ) (t : ℝ) :
    EuclideanSpace.single i c + t • EuclideanSpace.single i d =
      (EuclideanSpace.single i (c + t * d) : E m) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [Complex.real_smul]
  · simp [hj]

lemma dz_main (h : E m → ℂ) (i : Fin m) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hsum : Summable fun n => b n * (1/4:ℝ) ^ n)
    (hh : ∀ c : ℂ, ‖c‖ < 1/4 →
      h (EuclideanSpace.single i c) = ((∑' n, b n * (Complex.normSq c) ^ n : ℝ) : ℂ)) :
    dz i (dzbar i h) 0 = (b 1 : ℂ) := by
  set G : ℝ → ℝ := fun y => ∑' n, b n * y ^ n with hG
  set G' : ℝ → ℝ := fun y => ∑' n, b n * ((n:ℝ) * y ^ (n-1)) with hG'
  set G'' : ℝ → ℝ := fun y => ∑' n, b n * ((n:ℝ) * (((n-1 : ℕ) : ℝ) * y ^ (n-1-1))) with hG''
  set t : Set ℝ := Metric.ball 0 (1/16) with ht
  have hyt : ∀ y ∈ t, |y| ≤ 1/16 := by
    intro y hy; rw [ht, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy; exact hy.le
  have b1 : ∀ n, ∀ y ∈ t, ‖b n * ((n:ℝ) * y ^ (n-1))‖ ≤ 16 * (b n * (1/4:ℝ) ^ n) := by
    intro n y hy
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (hb n), Real.norm_natCast,
      Real.norm_eq_abs]
    have : (n:ℝ) * |y| ^ (n-1) ≤ (n:ℝ) * (1/16:ℝ) ^ (n-1) := by
      gcongr; exact hyt y hy
    nlinarith [num1 n, hb n]
  have b2 : ∀ n, ∀ y ∈ t,
      ‖b n * ((n:ℝ) * (((n-1 : ℕ) : ℝ) * y ^ (n-1-1)))‖ ≤ 256 * (b n * (1/4:ℝ) ^ n) := by
    intro n y hy
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (hb n), Real.norm_natCast,
      Real.norm_natCast, Real.norm_eq_abs]
    have : (n:ℝ) * (((n-1 : ℕ) : ℝ) * |y| ^ (n-1-1)) ≤
        (n:ℝ) * (((n-1 : ℕ) : ℝ) * (1/16:ℝ) ^ (n-1-1)) := by
      gcongr; exact hyt y hy
    nlinarith [num2 n, hb n]
  have h0t : (0:ℝ) ∈ t := by simp [ht]
  have hDG : ∀ y ∈ t, HasDerivAt G (G' y) y := by
    intro y hy
    refine hasDerivAt_tsum_of_isPreconnected (hsum.mul_left 16) Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (fun n y _ => (hasDerivAt_pow n y).const_mul (b n))
      b1 h0t ?_ hy
    refine Summable.of_norm_bounded hsum (fun n => ?_)
    rcases n with _ | n
    · simp [Real.norm_of_nonneg (hb 0)]
    · simp; exact hb _
  have hDG' : HasDerivAt G' (G'' 0) 0 := by
    refine hasDerivAt_tsum_of_isPreconnected (hsum.mul_left 256) Metric.isOpen_ball
      (convex_ball _ _).isPreconnected
      (fun n y _ => (((hasDerivAt_pow (n-1) y).const_mul (n:ℝ)).const_mul (b n))) b2 h0t ?_ h0t
    exact Summable.of_norm_bounded (hsum.mul_left 16) (fun n => b1 n 0 h0t)
  -- first derivatives of h on the axis
  have L1 : ∀ c d : ℂ, ‖c‖ < 1/16 → ‖d‖ = 1 →
      lineDeriv ℝ h (EuclideanSpace.single i c) (EuclideanSpace.single i d) =
        ((G' (Complex.normSq c) * (2 * (c.re * d.re + c.im * d.im)) : ℝ) : ℂ) := by
    intro c d hc hd
    apply HasLineDerivAt.lineDeriv
    unfold HasLineDerivAt
    simp only [single_line]
    have hφ : HasDerivAt (fun s : ℝ => Complex.normSq (c + s * d))
        (2 * (c.re * d.re + c.im * d.im)) 0 := by
      have e : (fun s : ℝ => Complex.normSq (c + s * d)) =
          fun s => (c.re + s * d.re) * (c.re + s * d.re) + (c.im + s * d.im) * (c.im + s * d.im) := by
        funext s; simp [Complex.normSq_apply]
      rw [e]
      have h1 := ((hasDerivAt_id (0:ℝ)).mul_const d.re).const_add c.re
      have h2 := ((hasDerivAt_id (0:ℝ)).mul_const d.im).const_add c.im
      exact ((h1.mul h1).add (h2.mul h2)).congr_deriv (by simp; ring)
    have hm : Complex.normSq c ∈ t := by
      rw [ht, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (Complex.normSq_nonneg c), Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg c]
    have hc' := ((hDG _ hm).comp_of_eq 0 hφ (by simp)).ofReal_comp
    apply hc'.congr_of_eventuallyEq
    have : ∀ᶠ s : ℝ in nhds 0, |s| < 1/16 := by
      have := Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/16)
      filter_upwards [this] with s hs
      simpa [Metric.mem_ball] using hs
    filter_upwards [this] with s hs
    rw [hh]
    · rfl
    · calc ‖c + s * d‖ ≤ ‖c‖ + ‖(s:ℂ) * d‖ := norm_add_le _ _
        _ = ‖c‖ + |s| := by rw [norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ < 1/4 := by linarith
  have hdzbar : ∀ c : ℂ, ‖c‖ < 1/16 →
      dzbar i h (EuclideanSpace.single i c) = (G' (Complex.normSq c) : ℂ) * c := by
    intro c hc
    unfold dzbar
    rw [L1 c 1 hc (by simp), L1 c Complex.I hc (by simp)]
    apply Complex.ext <;> simp <;> ring
  -- second derivative at 0
  have L2 : ∀ d : ℂ, ‖d‖ = 1 →
      lineDeriv ℝ (dzbar i h) 0 (EuclideanSpace.single i d) = (G' 0 : ℂ) * d := by
    intro d hd
    apply HasLineDerivAt.lineDeriv
    unfold HasLineDerivAt
    have hz : ∀ s : ℝ, (0 : E m) + s • EuclideanSpace.single i d = EuclideanSpace.single i (s * d) := by
      intro s
      have := single_line (m := m) i 0 d s
      rw [zero_add] at this; rw [← this]; simp
    simp only [hz]
    have hsq : HasDerivAt (fun s : ℝ => s * s) 0 0 := by
      exact ((hasDerivAt_id (0:ℝ)).mul (hasDerivAt_id (0:ℝ))).congr_deriv (by simp)
    have hA := ((hDG'.comp_of_eq 0 hsq (by simp)).ofReal_comp).mul
      ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const d)
    have hA' : HasDerivAt (fun s : ℝ => ((G' (s * s) : ℝ) : ℂ) * ((s : ℂ) * d))
        ((G' 0 : ℂ) * d) 0 := by
      exact hA.congr_deriv (by simp)
    apply hA'.congr_of_eventuallyEq
    have : ∀ᶠ s : ℝ in nhds 0, |s| < 1/16 := by
      have := Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/16)
      filter_upwards [this] with s hs
      simpa [Metric.mem_ball] using hs
    filter_upwards [this] with s hs
    rw [hdzbar]
    · congr 3
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq d, hd]; ring
    · rw [norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hs
  have hG'0 : G' 0 = b 1 := by
    rw [hG']
    simp only
    rw [tsum_eq_single 1]
    · simp
    · intro n hn
      rcases n with _ | _ | n
      · simp
      · exact absurd rfl hn
      · simp
  unfold dz
  rw [L2 1 (by simp), L2 Complex.I (by simp), hG'0]
  ring_nf
  rw [Complex.I_sq]; ring


lemma nope : ¬ (type_of% @OMA.S_mo_239804.main) := by
  rintro ⟨m, hm, μ, hfin, hs, hR, K, ⟨k, hk1, hk2⟩, hK0, hder⟩
  have i0 : Fin m := ⟨0, by omega⟩
  set a : Fin m → ℕ → ℝ := fun i n =>
    ‖PL hs (MvPolynomial.monomial (Finsupp.single i n) (1:ℂ))‖ ^ 2 with ha
  have hw : ∀ (i : Fin m) (c : ℂ), ‖c‖ < 1 →
      (EuclideanSpace.single i c : E m) ∈ Metric.ball (0 : E m) 1 := by
    intro i c hc
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single]; exact hc
  have hsumK : ∀ (i : Fin m) (c : ℂ), ‖c‖ < 1 → HasSum (fun n => ‖c‖ ^ (2 * n) / a i n)
      (‖k (EuclideanSpace.single i c)‖ ^ 2) := fun i c hc =>
    key hs hR i c _ (hk1 _ (hw i c hc)).1
      (fun p => (hk1 _ (hw i c hc)).2 p (PL hs p) (PL_coe hs p))
  have hKw : ∀ (i : Fin m) (c : ℂ), ‖c‖ < 1 → K (EuclideanSpace.single i c)
      (EuclideanSpace.single i c) = ((‖k (EuclideanSpace.single i c)‖ ^ 2 : ℝ) : ℂ) := by
    intro i c hc
    rw [hk2 _ (hw i c hc) _ (hw i c hc), inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hterm : ∀ (i : Fin m) (c : ℂ) (n : ℕ),
      ‖c‖ ^ (2 * n) / a i n = 1 / a i n * Complex.normSq c ^ n := by
    intro i c n
    rw [Complex.normSq_eq_norm_sq, ← pow_mul]; ring
  have hh : ∀ (i : Fin m) (c : ℂ), ‖c‖ < 1/4 →
      (fun z => K z z) (EuclideanSpace.single i c) =
        ((∑' n, 1 / a i n * Complex.normSq c ^ n : ℝ) : ℂ) := by
    intro i c hc
    have hc1 : ‖c‖ < 1 := by linarith
    simp only
    rw [hKw i c hc1, ← (hsumK i c hc1).tsum_eq]
    simp only [hterm]
  have hsum4 : ∀ i, Summable (fun n => 1 / a i n * (1/4:ℝ) ^ n) := by
    intro i
    have := (hsumK i (1/2) (by norm_num)).summable
    refine this.congr (fun n => ?_)
    rw [hterm]; congr 2; rw [Complex.normSq_eq_norm_sq]; norm_num
  have hd : ∀ i, (1 / a i 1 : ℝ) = 1 := by
    intro i
    have h1 := dz_main (fun z => K z z) i (fun n => 1 / a i n) (fun n => by positivity)
      (hsum4 i) (hh i)
    rw [hder i i, if_pos rfl] at h1
    exact_mod_cast h1.symm
  have ha1 : ∀ i, a i 1 = 1 := by
    intro i; have := hd i
    rcases eq_or_ne (a i 1) 0 with h | h
    · rw [h] at this; simp at this
    · field_simp at this; linarith
  have ha0 : a i0 0 = 1 := by
    have h1 := hh i0 0 (by norm_num)
    simp only [map_zero] at h1
    have e0 : (EuclideanSpace.single i0 (0:ℂ) : E m) = 0 := by simp
    rw [e0, hK0, tsum_eq_single 0 (fun n hn => by simp [hn])] at h1
    simp at h1
    norm_cast at h1
  -- integrals
  have hae := ae_sphere hs
  have hA0 : a i0 0 = ∫ z, (1:ℝ) ∂μ := by
    rw [ha]; simp only
    rw [PL_normsq]
    apply integral_congr_ae
    filter_upwards with z
    simp [polyFun]
  have hA1 : ∀ i, a i 1 = ∫ z, ‖(z : E m) i‖ ^ 2 ∂μ := by
    intro i
    rw [ha]; simp only
    rw [PL_normsq]
    apply integral_congr_ae
    filter_upwards with z
    simp [polyFun, MvPolynomial.eval_monomial, Finsupp.prod_single_index]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun z : E m => ‖(z : E m) i‖ ^ 2) μ := by
    intro i _
    have := (memLp_poly hs (MvPolynomial.X i)).integrable_norm_pow (p := 2) (by norm_num)
    simpa [polyFun] using this
  have hsumint : ∑ i, a i 1 = ∫ z, (1:ℝ) ∂μ := by
    simp only [hA1]
    rw [← integral_finsetSum _ hint]
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [← EuclideanSpace.norm_sq_eq, hz, one_pow]
  rw [← hA0, ha0] at hsumint
  simp only [ha1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hsumint
  have : (m:ℝ) ≥ 2 := by exact_mod_cast hm
  linarith

end OMA.W95A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239804.main) := OMA.W95A.nope
