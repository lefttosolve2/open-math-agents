import OMAStatements.S_mo_450249

open MeasureTheory Complex Real
open scoped ENNReal

namespace OMA.P450249

/-- planar dot product on ℂ -/
def dot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

lemma dot_comm (a b : ℂ) : dot a b = dot b a := by unfold dot; ring
lemma dot_sub_left (a b c : ℂ) : dot (a - b) c = dot a c - dot b c := by
  unfold dot; simp only [sub_re, sub_im]; ring
lemma dot_add_left (a b c : ℂ) : dot (a + b) c = dot a c + dot b c := by
  unfold dot; simp only [add_re, add_im]; ring
lemma dot_smul_left (r : ℝ) (a c : ℂ) : dot ((r : ℂ) * a) c = r * dot a c := by
  unfold dot; simp only [mul_re, mul_im, ofReal_re, ofReal_im]; ring
lemma dot_self (a : ℂ) : dot a a = ‖a‖ ^ 2 := by
  unfold dot; rw [Complex.sq_norm, Complex.normSq_apply]

lemma abs_dot_le (a b : ℂ) : |dot a b| ≤ ‖a‖ * ‖b‖ := by
  have h1 : (dot a b) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, ← dot_self, ← dot_self]; unfold dot
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (by positivity))

lemma dot_le (a b : ℂ) : dot a b ≤ ‖a‖ * ‖b‖ := le_trans (le_abs_self _) (abs_dot_le a b)

/-- unit vector at angle θ -/
noncomputable def uv (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

lemma norm_uv (θ : ℝ) : ‖uv θ‖ = 1 := by
  have : ‖uv θ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [uv]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have h0 : 0 ≤ ‖uv θ‖ := norm_nonneg _
  nlinarith


lemma nsq (a : ℂ) : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

section Proj
variable {T : Set ℂ}

lemma vi_of_nearest (hcv : Convex ℝ T) {y z : ℂ} (hz : z ∈ T)
    (hmin : ∀ t ∈ T, ‖y - z‖ ≤ ‖y - t‖) : ∀ t ∈ T, dot (y - z) (t - z) ≤ 0 := by
  intro t ht
  by_contra hD
  push Not at hD
  set D := dot (y - z) (t - z)
  set Q := ‖t - z‖ ^ 2
  have hQ : 0 ≤ Q := by positivity
  set l : ℝ := D / (Q + D)
  have hl0 : 0 < l := div_pos hD (by linarith)
  have hl1 : l ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hmem : z + (l : ℂ) * (t - z) ∈ T := by
    have := hcv hz ht (by linarith : (0:ℝ) ≤ 1 - l) hl0.le (by ring)
    convert this using 1
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  have h1 := hmin _ hmem
  have h2 : ‖y - z‖ ^ 2 ≤ ‖y - (z + (l : ℂ) * (t - z))‖ ^ 2 := by
    have := norm_nonneg (y - z); nlinarith
  have hexp : ‖y - (z + (l : ℂ) * (t - z))‖ ^ 2 = ‖y - z‖ ^ 2 - 2 * l * D + l ^ 2 * Q := by
    simp only [Q, D, nsq, dot]; simp; ring
  rw [hexp] at h2
  have h3 : 2 * D ≤ l * Q := by nlinarith
  have h4 : l * Q < D := by
    have : l * (Q + D) = D := div_mul_cancel₀ D (by linarith)
    nlinarith
  linarith

lemma exists_nearest (hc : IsCompact T) (hne : T.Nonempty) (y : ℂ) :
    ∃ z ∈ T, ∀ t ∈ T, ‖y - z‖ ≤ ‖y - t‖ := by
  obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn hne (f := fun t => ‖y - t‖) (by fun_prop)
  exact ⟨z, hz, fun t ht => hm ht⟩

open Classical in
noncomputable def proj (T : Set ℂ) (y : ℂ) : ℂ :=
  if h : ∃ z ∈ T, ∀ t ∈ T, ‖y - z‖ ≤ ‖y - t‖ then h.choose else y

lemma proj_spec (hc : IsCompact T) (hne : T.Nonempty) (y : ℂ) :
    proj T y ∈ T ∧ ∀ t ∈ T, ‖y - proj T y‖ ≤ ‖y - t‖ := by
  have h := exists_nearest hc hne y
  unfold proj; rw [dif_pos h]; exact h.choose_spec

lemma proj_vi (hc : IsCompact T) (hcv : Convex ℝ T) (hne : T.Nonempty) (y : ℂ) :
    ∀ t ∈ T, dot (y - proj T y) (t - proj T y) ≤ 0 :=
  vi_of_nearest hcv (proj_spec hc hne y).1 (proj_spec hc hne y).2

lemma proj_eq (hc : IsCompact T) (hcv : Convex ℝ T) (hne : T.Nonempty) {y z : ℂ} (hz : z ∈ T)
    (h : ∀ t ∈ T, dot (y - z) (t - z) ≤ 0) : proj T y = z := by
  have h1 := proj_vi hc hcv hne y z hz
  have h2 := h _ (proj_spec hc hne y).1
  set g := proj T y
  have : ‖z - g‖ ^ 2 ≤ 0 := by
    rw [nsq]; simp only [dot, sub_re, sub_im] at h1 h2 ⊢; nlinarith
  have : ‖z - g‖ = 0 := by nlinarith [norm_nonneg (z - g)]
  rw [norm_eq_zero, sub_eq_zero] at this; exact this.symm

lemma proj_lip (hc : IsCompact T) (hcv : Convex ℝ T) (hne : T.Nonempty) :
    LipschitzWith 1 (proj T) := by
  apply LipschitzWith.of_dist_le_mul
  intro y1 y2
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h1 := proj_vi hc hcv hne y1 _ (proj_spec hc hne y2).1
  have h2 := proj_vi hc hcv hne y2 _ (proj_spec hc hne y1).1
  set g1 := proj T y1; set g2 := proj T y2
  have key : ‖g1 - g2‖ ^ 2 ≤ dot (y1 - y2) (g1 - g2) := by
    rw [nsq]; simp only [dot, sub_re, sub_im] at h1 h2 ⊢; nlinarith
  have := dot_le (y1 - y2) (g1 - g2)
  have hn := norm_nonneg (g1 - g2)
  have hn2 := norm_nonneg (y1 - y2)
  by_cases h0 : ‖g1 - g2‖ = 0
  · rw [h0]; exact hn2
  · have hp : 0 < ‖g1 - g2‖ := lt_of_le_of_ne hn (Ne.symm h0)
    nlinarith

end Proj

lemma norm_mul_sin_arg' (x : ℂ) : ‖x‖ * Real.sin (arg x) = x.im := Complex.norm_mul_sin_arg x

lemma dot_eq_norm_mul_uv (t ν : ℂ) : dot t ν = ‖ν‖ * dot t (uv (arg ν)) := by
  have h1 := Complex.norm_mul_cos_arg ν
  have h2 := Complex.norm_mul_sin_arg ν
  simp only [dot, uv]; rw [← h1, ← h2]; ring

lemma clm_eq_dot (f : StrongDual ℝ ℂ) (t : ℂ) : f t = dot t ⟨f 1, f I⟩ := by
  have ht : t = t.re • (1 : ℂ) + t.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [ht]
  rw [map_add, map_smul, map_smul]; simp [dot, smul_eq_mul]

section Width
variable {T : Set ℂ} {w : ℝ}

lemma support_normal (hc : IsCompact T) (hcv : Convex ℝ T) (hint : (interior T).Nonempty)
    {z : ℂ} (hz : z ∉ interior T) : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ t ∈ T, dot t ν ≤ dot z ν := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hz
  refine ⟨⟨f 1, f I⟩, ?_, ?_⟩
  · intro h0
    obtain ⟨a, ha⟩ := hint
    have := hf a ha
    rw [clm_eq_dot f a, clm_eq_dot f z, h0] at this
    simp [dot] at this
  · intro t ht
    have hcl : T ⊆ closure (interior T) := by
      rw [hcv.closure_interior_eq_closure_of_nonempty_interior hint, hc.isClosed.closure_eq]
    have hsub : closure (interior T) ⊆ {a | f a ≤ f z} :=
      closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
    have := hsub (hcl ht)
    simp only [Set.mem_ofPred_eq] at this
    rwa [clm_eq_dot f t, clm_eq_dot f z] at this

lemma face_unique (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w)
    {ν : ℂ} (hν : ν ≠ 0) {z1 z2 : ℂ} (h1 : z1 ∈ T) (h2 : z2 ∈ T)
    (hm1 : ∀ t ∈ T, dot t ν ≤ dot z1 ν) (hm2 : ∀ t ∈ T, dot t ν ≤ dot z2 ν) : z1 = z2 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hwid (arg ν)
  set u := uv (arg ν)
  have hn : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hw0 : 0 ≤ w := le_trans (norm_nonneg _) (hdiam p hp q hq)
  have key : ∀ z ∈ T, (∀ t ∈ T, dot t ν ≤ dot z ν) → z = p + (w : ℂ) * u := by
    intro z hz hm
    have a1 := hm q hq
    rw [dot_eq_norm_mul_uv q ν, dot_eq_norm_mul_uv z ν] at a1
    have a2 : dot q u ≤ dot z u := le_of_mul_le_mul_left a1 hn
    have a3 : w ≤ dot (z - p) u := by rw [dot_sub_left] at hpq ⊢; linarith
    have a4 := hdiam p hp z hz
    have hu : ‖u‖ = 1 := norm_uv _
    have a5 : ‖z - p - (w : ℂ) * u‖ ^ 2 ≤ 0 := by
      have e : ‖z - p - (w : ℂ) * u‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * w * dot (z - p) u + w ^ 2 * ‖u‖ ^ 2 := by
        simp only [nsq, dot]; simp; ring
      rw [e, hu]
      have : ‖z - p‖ ^ 2 ≤ w ^ 2 := by
        have := norm_nonneg (z - p); nlinarith
      nlinarith
    have : ‖z - p - (w : ℂ) * u‖ = 0 := by nlinarith [norm_nonneg (z - p - (w : ℂ) * u)]
    rw [norm_eq_zero] at this
    linear_combination this
  rw [key z1 h1 hm1, key z2 h2 hm2]

end Width

lemma uv_re (θ : ℝ) : (uv θ).re = Real.cos θ := rfl
lemma uv_im (θ : ℝ) : (uv θ).im = Real.sin θ := rfl

lemma decomp (z : ℂ) (θ : ℝ) :
    z = (dot z (uv θ) : ℂ) * uv θ + (dot z (I * uv θ) : ℂ) * (I * uv θ) := by
  have hs := Real.sin_sq_add_cos_sq θ
  apply Complex.ext
  · simp only [dot, uv_re, uv_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination (-z.re) * hs
  · simp only [dot, uv_re, uv_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination (-z.im) * hs
    

lemma dot_uv_add (z : ℂ) (θ α : ℝ) :
    dot z (uv (θ + α)) = Real.cos α * dot z (uv θ) + Real.sin α * dot z (I * uv θ) := by
  simp [dot, uv, Real.cos_add, Real.sin_add]; ring

lemma dot_uv_sub (z : ℂ) (θ α : ℝ) :
    dot z (uv (θ - α)) = Real.cos α * dot z (uv θ) - Real.sin α * dot z (I * uv θ) := by
  simp [dot, uv, Real.cos_sub, Real.sin_sub]; ring

lemma edge_measure (θ a lo hi : ℝ) :
    μH[1] {y : ℂ | dot y (uv θ) = a ∧ lo ≤ dot y (I * uv θ) ∧ dot y (I * uv θ) ≤ hi}
      ≤ ENNReal.ofReal (hi - lo) := by
  set F : ℝ → ℂ := fun b => (a : ℂ) * uv θ + (b : ℂ) * (I * uv θ)
  have hF : Isometry F := by
    rw [isometry_iff_dist_eq]; intro x y
    simp only [F, dist_eq_norm]
    have : (a : ℂ) * uv θ + (x : ℂ) * (I * uv θ) - ((a : ℂ) * uv θ + (y : ℂ) * (I * uv θ))
        = ((x - y : ℝ) : ℂ) * (I * uv θ) := by push_cast; ring
    rw [this, norm_mul, norm_mul, Complex.norm_I, norm_uv, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hsub : {y : ℂ | dot y (uv θ) = a ∧ lo ≤ dot y (I * uv θ) ∧ dot y (I * uv θ) ≤ hi}
      ⊆ F '' Set.Icc lo hi := by
    rintro y ⟨h1, h2, h3⟩
    refine ⟨dot y (I * uv θ), ⟨h2, h3⟩, ?_⟩
    simp only [F]; rw [← h1]; exact (decomp y θ).symm
  calc _ ≤ μH[1] (F '' Set.Icc lo hi) := measure_mono hsub
    _ = μH[1] (Set.Icc lo hi) := hF.hausdorffMeasure_image (Or.inl zero_le_one) _
    _ = ENNReal.ofReal (hi - lo) := by rw [hausdorffMeasure_real, Real.volume_Icc]

open Classical in
noncomputable def pm (T : Set ℂ) (ν : ℂ) : ℂ :=
  if h : ∃ z ∈ T, ∀ t ∈ T, dot t ν ≤ dot z ν then h.choose else 0

lemma pm_spec {T : Set ℂ} (hc : IsCompact T) (hne : T.Nonempty) (ν : ℂ) :
    pm T ν ∈ T ∧ ∀ t ∈ T, dot t ν ≤ dot (pm T ν) ν := by
  have h : ∃ z ∈ T, ∀ t ∈ T, dot t ν ≤ dot z ν := by
    obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn hne (f := fun t => dot t ν)
      (by unfold dot; fun_prop)
    exact ⟨z, hz, fun t ht => hm ht⟩
  unfold pm; rw [dif_pos h]; exact h.choose_spec

noncomputable def nv (M k : ℕ) : ℂ := uv (k * (π / M))
noncomputable def HH (T : Set ℂ) (M k : ℕ) : ℝ := dot (pm T (nv M k)) (nv M k)

lemma uv_add_two_pi_nat (θ : ℝ) (n : ℕ) : uv (θ + n * (2 * π)) = uv θ := by
  apply Complex.ext
  · simp only [uv_re]; exact Real.cos_add_nat_mul_two_pi θ n
  · simp only [uv_im]; exact Real.sin_add_nat_mul_two_pi θ n

lemma nv_mod {M : ℕ} (hM : 0 < M) (j : ℕ) : nv M (j % (2 * M)) = nv M j := by
  unfold nv
  conv_rhs => rw [← Nat.mod_add_div j (2 * M)]
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have : ((j % (2 * M) + 2 * M * (j / (2 * M)) : ℕ) : ℝ) * (π / M)
      = ((j % (2 * M) : ℕ) : ℝ) * (π / M) + ((j / (2 * M) : ℕ) : ℝ) * (2 * π) := by
    push_cast; field_simp
  rw [this, uv_add_two_pi_nat]

lemma HH_mod (T : Set ℂ) {M : ℕ} (hM : 0 < M) (j : ℕ) : HH T M (j % (2 * M)) = HH T M j := by
  unfold HH; rw [nv_mod hM]

lemma nv_add_M {M : ℕ} (hM : 0 < M) (k : ℕ) : nv M (k + M) = - nv M k := by
  unfold nv
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have : ((k + M : ℕ) : ℝ) * (π / M) = (k : ℝ) * (π / M) + π := by
    push_cast; field_simp
  rw [this]
  apply Complex.ext <;> simp [uv, Real.cos_add_pi, Real.sin_add_pi]

lemma nv_succ (M k : ℕ) : nv M (k + 1) = uv ((k : ℝ) * (π / M) + π / M) := by
  unfold nv; push_cast; ring_nf

lemma nv_pred {M : ℕ} (hM : 0 < M) (k : ℕ) :
    nv M (k + (2 * M - 1)) = uv ((k : ℝ) * (π / M) - π / M) := by
  unfold nv
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have h1 : ((k + (2 * M - 1) : ℕ) : ℝ) * (π / M) = ((k : ℝ) * (π / M) - π / M) + ((1 : ℕ) : ℝ) * (2 * π) := by
    have : ((2 * M - 1 : ℕ) : ℝ) = 2 * M - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [this]; field_simp; ring
  rw [h1, uv_add_two_pi_nat]

section Poly
variable {T : Set ℂ} {w : ℝ}

lemma HH_ge (hc : IsCompact T) (hne : T.Nonempty) (M k : ℕ) :
    ∀ t ∈ T, dot t (nv M k) ≤ HH T M k := (pm_spec hc hne _).2

lemma HH_mem (hc : IsCompact T) (hne : T.Nonempty) (M k : ℕ) : pm T (nv M k) ∈ T :=
  (pm_spec hc hne _).1

lemma HH_add (hc : IsCompact T) (hne : T.Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    HH T M k + HH T M (k + M) = w := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hwid ((k : ℝ) * (π / M))
  have hn : nv M (k + M) = - nv M k := nv_add_M hM k
  have e : ∀ a : ℂ, dot a (- nv M k) = - dot a (nv M k) := by intro a; simp [dot]; ring
  have a1 := HH_ge hc hne M k q hq
  have a2 := HH_ge hc hne M (k + M) p hp
  rw [hn, e] at a2
  have b1 : HH T M (k + M) = - dot (pm T (nv M (k + M))) (nv M k) := by
    unfold HH; rw [hn, e]
  have hpq' : dot q (nv M k) - dot p (nv M k) = w := by
    rw [← dot_sub_left]; exact hpq
  apply le_antisymm
  · rw [b1]; unfold HH
    have := dot_le (pm T (nv M k) - pm T (nv M (k + M))) (nv M k)
    rw [dot_sub_left, nv, norm_uv, mul_one, ← nv] at this
    have h2 := hdiam _ (HH_mem hc hne M (k + M)) _ (HH_mem hc hne M k)
    linarith
  · linarith

lemma dot_comm_smul (s : ℝ) (ν n : ℂ) : dot ((s : ℂ) * ν) n = s * dot ν n := dot_smul_left s ν n

lemma frontier_cover (hc : IsCompact T) (hcv : Convex ℝ T) (hint : (interior T).Nonempty)
    {M : ℕ} (hM : 2 ≤ M) {z : ℂ} (hz : z ∈ frontier T) :
    ∃ k < 2 * M, ∃ y : ℂ, (∀ j, dot y (nv M j) ≤ HH T M j) ∧ dot y (nv M k) = HH T M k ∧
      proj T y = z := by
  have hne : T.Nonempty := hint.mono interior_subset
  have hzT : z ∈ T := by
    have := frontier_subset_closure hz; rwa [hc.isClosed.closure_eq] at this
  have hzi : z ∉ interior T := hz.2
  obtain ⟨ν, hν0, hν⟩ := support_normal hc hcv hint hzi
  set K := (Finset.range (2 * M)).filter (fun k => 0 < dot ν (nv M k))
  have hα : 0 < Real.sin (π / M) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      positivity
    · rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < M))]
      have : (2:ℝ) ≤ M := by exact_mod_cast hM
      nlinarith [Real.pi_pos]
  have hKne : K.Nonempty := by
    have h0 : nv M 0 = 1 := by apply Complex.ext <;> simp [nv, uv]
    have hMv : nv M M = -1 := by
      have := nv_add_M (by omega : 0 < M) 0; rw [zero_add] at this; rw [this, h0]
    have h1 : nv M (1 + M) = - nv M 1 := nv_add_M (by omega) 1
    have hn1 : nv M 1 = uv (π / M) := by simp [nv]
    by_cases hre : ν.re = 0
    · have him : ν.im ≠ 0 := by
        intro h; apply hν0; exact Complex.ext hre h
      rcases lt_or_gt_of_ne him with h | h
      · refine ⟨1 + M, ?_⟩
        simp only [K, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [h1, hn1]; simp only [dot, neg_re, neg_im, uv_re, uv_im, hre]; nlinarith
      · refine ⟨1, ?_⟩
        simp only [K, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [hn1]; simp only [dot, uv_re, uv_im, hre]; nlinarith
    · rcases lt_or_gt_of_ne hre with h | h
      · refine ⟨M, ?_⟩
        simp only [K, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [hMv]; simp [dot]; linarith
      · refine ⟨0, ?_⟩
        simp only [K, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [h0]; simp [dot]; linarith
  set sf : ℕ → ℝ := fun k => (HH T M k - dot z (nv M k)) / dot ν (nv M k)
  obtain ⟨k, hkK, hkmin⟩ := K.exists_min_image sf hKne
  simp only [K, Finset.mem_filter, Finset.mem_range] at hkK
  have hs0 : 0 ≤ sf k := div_nonneg (by linarith [HH_ge hc hne M k z hzT]) hkK.2.le
  refine ⟨k, hkK.1, z + (sf k : ℂ) * ν, ?_, ?_, ?_⟩
  · have hj : ∀ j < 2 * M, dot (z + (sf k : ℂ) * ν) (nv M j) ≤ HH T M j := by
      intro j hj
      rw [dot_add_left, dot_comm_smul]
      by_cases hpos : 0 < dot ν (nv M j)
      · have := hkmin j (by simp [K, hj, hpos])
        have e : sf j * dot ν (nv M j) = HH T M j - dot z (nv M j) := div_mul_cancel₀ _ hpos.ne'
        nlinarith
      · push Not at hpos
        have := HH_ge hc hne M j z hzT
        nlinarith
    intro j
    rw [← nv_mod (by omega : 0 < M) j, ← HH_mod T (by omega : 0 < M) j]
    exact hj _ (Nat.mod_lt _ (by omega))
  · rw [dot_add_left, dot_comm_smul]
    have e : sf k * dot ν (nv M k) = HH T M k - dot z (nv M k) := div_mul_cancel₀ _ hkK.2.ne'
    linarith
  · apply proj_eq hc hcv hne hzT
    intro t ht
    have : z + (sf k : ℂ) * ν - z = (sf k : ℂ) * ν := by ring
    rw [this, dot_comm_smul, dot_comm, dot_sub_left]
    have := hν t ht
    nlinarith

end Poly

lemma sum_shift (f : ℕ → ℝ) (n : ℕ) (h : f n = f 0) :
    ∑ k ∈ Finset.range n, f (k + 1) = ∑ k ∈ Finset.range n, f k := by
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  linarith

section Upper
variable {T : Set ℂ} {w : ℝ}

lemma sum_HH (hc : IsCompact T) (hne : T.Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) {M : ℕ} (hM : 0 < M) :
    ∑ k ∈ Finset.range (2 * M), HH T M k = M * w := by
  rw [two_mul, Finset.sum_range_add]
  rw [← Finset.sum_add_distrib]
  have : ∀ k ∈ Finset.range M, HH T M k + HH T M (M + k) = w := by
    intro k _; rw [add_comm M k]; exact HH_add hc hne hdiam hwid hM k
  rw [Finset.sum_congr rfl this]; simp

theorem upper_bound (hc : IsCompact T) (hcv : Convex ℝ T) (hint : (interior T).Nonempty)
    (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) {M : ℕ} (hM : 2 ≤ M) :
    μH[1] (frontier T) ≤
      ENNReal.ofReal (M * w * (2 - 2 * Real.cos (π / M)) / Real.sin (π / M)) := by
  have hne : T.Nonempty := hint.mono interior_subset
  have hM0 : 0 < M := by omega
  set α := π / M
  set c := Real.cos α
  set sn := Real.sin α
  have hsn : 0 < sn := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0:ℝ) < M := by exact_mod_cast hM0
      positivity
    · rw [div_lt_iff₀ (by exact_mod_cast hM0)]
      have : (2:ℝ) ≤ M := by exact_mod_cast hM
      nlinarith [Real.pi_pos]
  set H := HH T M
  set lo : ℕ → ℝ := fun k => (H k * c - H (k + (2 * M - 1))) / sn
  set hi : ℕ → ℝ := fun k => (H (k + 1) - H k * c) / sn
  set E : ℕ → Set ℂ := fun k => {y : ℂ | dot y (uv (k * α)) = H k ∧
    lo k ≤ dot y (I * uv (k * α)) ∧ dot y (I * uv (k * α)) ≤ hi k}
  have hcover : frontier T ⊆ ⋃ k ∈ Finset.range (2 * M), proj T '' E k := by
    intro z hz
    obtain ⟨k, hk, y, hall, heq, hpy⟩ := frontier_cover hc hcv hint hM hz
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨k, hk, y, ⟨heq, ?_, ?_⟩, hpy⟩
    · have h1 := hall (k + (2 * M - 1))
      rw [nv_pred hM0, dot_uv_sub] at h1
      have heq' : dot y (uv (k * α)) = H k := heq
      rw [heq'] at h1
      simp only [lo]; rw [div_le_iff₀ hsn]; linarith
    · have h1 := hall (k + 1)
      rw [nv_succ, dot_uv_add] at h1
      have heq' : dot y (uv (k * α)) = H k := heq
      rw [heq'] at h1
      simp only [hi]; rw [le_div_iff₀ hsn]; linarith
  have hL : ∀ k, 0 ≤ hi k - lo k := by
    intro k
    have p := HH_mem hc hne M k
    have a1 := HH_ge hc hne M (k + 1) _ p
    have a2 := HH_ge hc hne M (k + (2 * M - 1)) _ p
    rw [nv_succ, dot_uv_add] at a1
    rw [nv_pred hM0, dot_uv_sub] at a2
    have e : dot (pm T (nv M k)) (uv (k * α)) = H k := rfl
    rw [e] at a1 a2
    simp only [hi, lo]; rw [← sub_div]; apply div_nonneg _ hsn.le
    change 0 ≤ HH T M (k + 1) - HH T M k * c - (HH T M k * c - HH T M (k + (2 * M - 1)))
    linarith
  have hsum : ∑ k ∈ Finset.range (2 * M), (hi k - lo k) = M * w * (2 - 2 * c) / sn := by
    have e : ∀ k, hi k - lo k = (H (k + 1) + H (k + (2 * M - 1)) - 2 * c * H k) / sn := by
      intro k; simp only [hi, lo]; ring
    simp only [e]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have s0 : ∑ k ∈ Finset.range (2 * M), H k = M * w := sum_HH hc hne hdiam hwid hM0
    have s1 : ∑ k ∈ Finset.range (2 * M), H (k + 1) = ∑ k ∈ Finset.range (2 * M), H k := by
      apply sum_shift
      have := HH_mod T hM0 (2 * M); rw [Nat.mod_self] at this; exact this.symm
    have s2 : ∑ k ∈ Finset.range (2 * M), H (k + (2 * M - 1)) = ∑ k ∈ Finset.range (2 * M), H k := by
      rw [← sum_shift (fun k => H (k + (2 * M - 1))) (2 * M)]
      · apply Finset.sum_congr rfl; intro k _
        show H (k + 1 + (2 * M - 1)) = H k
        have : k + 1 + (2 * M - 1) = k + 2 * M := by omega
        rw [this]; show HH T M _ = HH T M _
        rw [← HH_mod T hM0 (k + 2 * M), ← HH_mod T hM0 k]; congr 1; simp
      · show H (2 * M + (2 * M - 1)) = H (0 + (2 * M - 1))
        show HH T M _ = HH T M _
        rw [← HH_mod T hM0 (2 * M + (2 * M - 1)), ← HH_mod T hM0 (0 + (2 * M - 1))]
        congr 1; simp
    rw [s1, s2, s0]; ring
  calc μH[1] (frontier T) ≤ μH[1] (⋃ k ∈ Finset.range (2 * M), proj T '' E k) := measure_mono hcover
    _ ≤ ∑ k ∈ Finset.range (2 * M), μH[1] (proj T '' E k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (2 * M), μH[1] (E k) := by
        apply Finset.sum_le_sum; intro k _
        have := (proj_lip hc hcv hne).hausdorffMeasure_image_le (zero_le_one) (E k)
        simpa using this
    _ ≤ ∑ k ∈ Finset.range (2 * M), ENNReal.ofReal (hi k - lo k) := by
        apply Finset.sum_le_sum; intro k _
        exact edge_measure _ _ _ _
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (2 * M), (hi k - lo k)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]; intro k _; exact hL k
    _ = _ := by rw [hsum]

end Upper

section Lower
variable {T : Set ℂ} {w : ℝ}

noncomputable def sp (T : Set ℂ) (θ : ℝ) : ℂ := pm T (uv θ)

lemma sp_opp (hc : IsCompact T) (hne : T.Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) (θ : ℝ) :
    sp T θ - (w : ℂ) * uv θ ∈ T := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hwid θ
  set u := uv θ
  have hu : ‖u‖ = 1 := norm_uv θ
  obtain ⟨hz, hm⟩ := pm_spec hc hne u
  set z := pm T u
  have a1 := hm q hq
  have a3 : w ≤ dot (z - p) u := by rw [dot_sub_left] at hpq ⊢; linarith
  have a4 := hdiam p hp z hz
  have hw0 : 0 ≤ w := le_trans (norm_nonneg _) (hdiam p hp q hq)
  have a5 : ‖z - p - (w : ℂ) * u‖ ^ 2 ≤ 0 := by
    have e : ‖z - p - (w : ℂ) * u‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * w * dot (z - p) u + w ^ 2 * ‖u‖ ^ 2 := by
      simp only [nsq, dot]; simp; ring
    rw [e, hu]
    have : ‖z - p‖ ^ 2 ≤ w ^ 2 := by
      have := norm_nonneg (z - p); nlinarith
    nlinarith
  have h0 : ‖z - p - (w : ℂ) * u‖ = 0 := by nlinarith [norm_nonneg (z - p - (w : ℂ) * u)]
  rw [norm_eq_zero] at h0
  have : sp T θ - (w : ℂ) * u = p := by
    show z - (w : ℂ) * u = p
    linear_combination h0
  rw [this]; exact hp

lemma sp_lip (hc : IsCompact T) (hne : T.Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) (θ θ' : ℝ) :
    ‖sp T θ - sp T θ'‖ ≤ w * ‖uv θ - uv θ'‖ := by
  have hw0 : 0 ≤ w := by
    obtain ⟨p, hp⟩ := hne
    exact le_trans (norm_nonneg _) (hdiam p hp p hp)
  set p := sp T θ
  set p' := sp T θ'
  set u := uv θ
  set u' := uv θ'
  have hpT : p ∈ T := (pm_spec hc hne u).1
  have hp'T : p' ∈ T := (pm_spec hc hne u').1
  have hq := sp_opp hc hne hdiam hwid θ
  have hq' := sp_opp hc hne hdiam hwid θ'
  have h1 := hdiam _ hq' _ hpT
  have h2 := hdiam _ hq _ hp'T
  have hu : ‖u‖ ^ 2 = 1 := by rw [norm_uv]; norm_num
  have hu' : ‖u'‖ ^ 2 = 1 := by rw [norm_uv]; norm_num
  set d := p - p'
  have e1 : ‖p - (p' - (w : ℂ) * u')‖ ^ 2 = ‖d‖ ^ 2 + 2 * w * dot d u' + w ^ 2 * ‖u'‖ ^ 2 := by
    simp only [d, nsq, dot]; simp; ring
  have e2 : ‖p' - (p - (w : ℂ) * u)‖ ^ 2 = ‖d‖ ^ 2 - 2 * w * dot d u + w ^ 2 * ‖u‖ ^ 2 := by
    simp only [d, nsq, dot]; simp; ring
  have s1 : ‖p - (p' - (w : ℂ) * u')‖ ^ 2 ≤ w ^ 2 := by
    have := norm_nonneg (p - (p' - (w : ℂ) * u')); nlinarith
  have s2 : ‖p' - (p - (w : ℂ) * u)‖ ^ 2 ≤ w ^ 2 := by
    have := norm_nonneg (p' - (p - (w : ℂ) * u)); nlinarith
  have e3 : dot d u - dot d u' = dot d (u - u') := by simp only [dot, sub_re, sub_im]; ring
  have key : ‖d‖ ^ 2 ≤ w * dot d (u - u') := by rw [← e3]; nlinarith
  have cs := dot_le d (u - u')
  have hd := norm_nonneg d
  have hn := norm_nonneg (u - u')
  by_cases h0 : ‖d‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖d‖ := lt_of_le_of_ne hd (Ne.symm h0)
    have : ‖d‖ * ‖d‖ ≤ ‖d‖ * (w * ‖u - u'‖) := by nlinarith
    exact le_of_mul_le_mul_left this hp

lemma uv_cont : Continuous uv := by
  have : uv = fun θ : ℝ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    funext θ; apply Complex.ext <;> simp [uv, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [this]; fun_prop

lemma sp_cont (hc : IsCompact T) (hne : T.Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) : Continuous (sp T) := by
  rw [continuous_iff_continuousAt]
  intro θ
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun θ' => ‖uv θ' - uv θ‖) (nhds θ) (nhds 0) :=
    (tendsto_iff_norm_sub_tendsto_zero).1 (uv_cont.tendsto θ)
  have h2 := h1.const_mul w
  rw [mul_zero] at h2
  exact squeeze_zero (fun _ => norm_nonneg _) (fun θ' => sp_lip hc hne hdiam hwid θ' θ) h2

lemma sp_frontier (hc : IsCompact T) (hne : T.Nonempty) (θ : ℝ) : sp T θ ∈ frontier T := by
  obtain ⟨hz, hm⟩ := pm_spec hc hne (uv θ)
  refine ⟨subset_closure hz, fun hi => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
  have hmem : sp T θ + ((ε / 2 : ℝ) : ℂ) * uv θ ∈ T := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_uv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have := hm _ hmem
  rw [dot_add_left, dot_smul_left, dot_self, norm_uv] at this
  unfold sp at this
  linarith

lemma sp_meas (hc : IsCompact T) (hne : T.Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) {a b : ℝ} (hab : a ≤ b)
    (d : ℂ) (hd : ‖d‖ = 1) :
    ENNReal.ofReal (dot (sp T b - sp T a) d) ≤ μH[1] (sp T '' Set.Icc a b) := by
  set g : ℂ → ℝ := fun z => dot z d
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [g, NNReal.coe_one, one_mul, dist_eq_norm]
    rw [← dot_sub_left]
    have := abs_dot_le (x - y) d
    rwa [hd, mul_one] at this
  have hcont : Continuous (g ∘ sp T) := by
    have := sp_cont hc hne hdiam hwid
    simp only [g, dot]; fun_prop
  have hsub : Set.Icc (g (sp T a)) (g (sp T b)) ⊆ g '' (sp T '' Set.Icc a b) := by
    rw [Set.image_image]
    exact intermediate_value_Icc hab hcont.continuousOn
  calc ENNReal.ofReal (dot (sp T b - sp T a) d)
      = μH[1] (Set.Icc (g (sp T a)) (g (sp T b))) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, dot_sub_left]
    _ ≤ μH[1] (g '' (sp T '' Set.Icc a b)) := measure_mono hsub
    _ ≤ μH[1] (sp T '' Set.Icc a b) := by
        have := hg.hausdorffMeasure_image_le (zero_le_one) (sp T '' Set.Icc a b)
        simpa using this

lemma w_pos (hint : (interior T).Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w) : 0 < w := by
  obtain ⟨z, hz⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have h1 : z ∈ T := hball (Metric.mem_ball_self hε)
  have h2 : z + ((ε / 2 : ℝ) : ℂ) ∈ T := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have := hdiam _ h1 _ h2
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
  linarith

lemma trig_comb (a b φ : ℝ) :
    Real.sin (a + b) * Real.cos φ = Real.sin a * Real.cos (φ - b) + Real.sin b * Real.cos (φ + a) ∧
    Real.sin (a + b) * Real.sin φ = Real.sin a * Real.sin (φ - b) + Real.sin b * Real.sin (φ + a) := by
  constructor <;> simp only [Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub] <;> ring

lemma dot_comb (t : ℂ) {θ φ θ' : ℝ} :
    Real.sin (θ' - θ) * dot t (uv φ) =
      Real.sin (θ' - φ) * dot t (uv θ) + Real.sin (φ - θ) * dot t (uv θ') := by
  obtain ⟨h1, h2⟩ := trig_comb (θ' - φ) (φ - θ) φ
  have e1 : θ' - φ + (φ - θ) = θ' - θ := by ring
  have e2 : φ - (φ - θ) = θ := by ring
  have e3 : φ + (θ' - φ) = θ' := by ring
  rw [e1, e2, e3] at h1 h2
  simp only [dot, uv_re, uv_im]
  linear_combination t.re * h1 + t.im * h2

lemma cone_unique (hc : IsCompact T) (hne : T.Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) {θ φ θ' : ℝ}
    (h1 : θ ≤ φ) (h2 : φ ≤ θ') (h3 : θ' - θ < π) (he : sp T θ = sp T θ') :
    sp T φ = sp T θ := by
  rcases eq_or_lt_of_le (le_trans h1 h2) with hEq | hlt
  · have : φ = θ := by linarith [hEq ▸ h2]
    rw [this]
  obtain ⟨hy, hm⟩ := pm_spec hc hne (uv θ)
  have hm' := (pm_spec hc hne (uv θ')).2
  have hs : 0 < Real.sin (θ' - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h3
  have hs1 : 0 ≤ Real.sin (θ' - φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin (φ - θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hmax : ∀ t ∈ T, dot t (uv φ) ≤ dot (sp T θ) (uv φ) := by
    intro t ht
    have a := hm t ht
    have b := hm' t ht
    have b' : dot t (uv θ') ≤ dot (sp T θ) (uv θ') := by rw [he]; exact b
    have c1 := dot_comb t (θ := θ) (φ := φ) (θ' := θ')
    have c2 := dot_comb (sp T θ) (θ := θ) (φ := φ) (θ' := θ')
    have : Real.sin (θ' - θ) * dot t (uv φ) ≤ Real.sin (θ' - θ) * dot (sp T θ) (uv φ) := by
      rw [c1, c2]
      have := mul_le_mul_of_nonneg_left a hs1
      have := mul_le_mul_of_nonneg_left b' hs2
      unfold sp at *; linarith
    exact le_of_mul_le_mul_left this hs
  have hν : uv φ ≠ 0 := by
    intro h; have := norm_uv φ; rw [h, norm_zero] at this; norm_num at this
  exact face_unique hdiam hwid hν (pm_spec hc hne (uv φ)).1 hy (pm_spec hc hne (uv φ)).2 hmax

lemma sp_add_two_pi (θ : ℝ) : sp T (θ + 2 * π) = sp T θ := by
  unfold sp
  have := uv_add_two_pi_nat θ 1
  simp only [Nat.cast_one, one_mul] at this
  rw [this]

lemma sp_inter (hc : IsCompact T) (hne : T.Nonempty) (hint : (interior T).Nonempty)
    (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) {M : ℕ} (hM : 0 < M)
    {k j : ℕ} (hkj : k < j) (hj : j < 2 * M) {y : ℂ}
    (hyk : y ∈ sp T '' Set.Icc ((k : ℝ) * (π / M)) (((k : ℝ) + 1) * (π / M)))
    (hyj : y ∈ sp T '' Set.Icc ((j : ℝ) * (π / M)) (((j : ℝ) + 1) * (π / M))) :
    ∃ m ∈ Finset.range (2 * M + 1), y = sp T ((m : ℝ) * (π / M)) := by
  obtain ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩ := hyk
  obtain ⟨θ', ⟨hθ1', hθ2'⟩, he⟩ := hyj
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hα : 0 < π / M := by positivity
  have hkj' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
  have hj' : (j : ℝ) + 1 ≤ 2 * M := by exact_mod_cast hj
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2pi : 2 * (M : ℝ) * (π / M) = 2 * π := by field_simp
  rcases lt_trichotomy (θ' - θ) π with hlt | heq | hgt
  · refine ⟨k + 1, Finset.mem_range.2 (by omega), ?_⟩
    push_cast
    have := cone_unique hc hne hdiam hwid (θ := θ) (φ := ((k : ℝ) + 1) * (π / M)) (θ' := θ')
      hθ2 (by nlinarith) hlt he.symm
    exact this.symm
  · exfalso
    have hw := w_pos hint hdiam
    obtain ⟨p, hp, q, hq, hpq⟩ := hwid θ
    have a1 := (pm_spec hc hne (uv θ)).2 q hq
    have a2 := (pm_spec hc hne (uv θ')).2 p hp
    have hθ' : θ' = θ + π := by linarith
    have huv : uv θ' = - uv θ := by
      rw [hθ']; apply Complex.ext <;> simp [uv, Real.cos_add_pi, Real.sin_add_pi]
    rw [huv] at a2
    have e : ∀ a : ℂ, dot a (- uv θ) = - dot a (uv θ) := by intro a; simp [dot]; ring
    rw [e, e] at a2
    have he' : pm T (- uv θ) = pm T (uv θ) := by rw [← huv]; exact he
    rw [he'] at a2
    rw [dot_sub_left] at hpq
    linarith
  · refine ⟨j + 1, Finset.mem_range.2 (by omega), ?_⟩
    push_cast
    have h0 : 0 ≤ θ := le_trans (by positivity) hθ1
    have := cone_unique hc hne hdiam hwid (θ := θ') (φ := ((j : ℝ) + 1) * (π / M))
      (θ' := θ + 2 * π) hθ2' (by nlinarith) (by linarith)
      (by rw [sp_add_two_pi]; exact he)
    rw [this, he]

lemma ofReal_sum_le' (s : Finset ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans ENNReal.ofReal_add_le (add_le_add le_rfl ih)

lemma hH1_singleton (x : ℂ) : μH[1] ({x} : Set ℂ) = 0 := by
  have hL : LipschitzWith 0 (fun _ : ℝ => x) := LipschitzWith.const x
  have := hL.hausdorffMeasure_image_le (zero_le_one) ({0} : Set ℝ)
  simp only [Set.image_singleton] at this
  refine le_antisymm ?_ (by simp)
  refine le_trans this ?_
  simp

lemma dot_I_diff (z : ℂ) (β δ : ℝ) :
    dot z (I * uv (β - δ)) - dot z (I * uv (β + δ)) = 2 * Real.sin δ * dot z (uv β) := by
  simp only [dot, mul_re, mul_im, I_re, I_im, uv_re, uv_im, Real.sin_sub, Real.cos_sub,
    Real.sin_add, Real.cos_add]
  ring

lemma sum_identity (hc : IsCompact T) (hne : T.Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) {M : ℕ} (hM : 0 < M) :
    ∑ k ∈ Finset.range (2 * M), dot (sp T (((k : ℝ) + 1) * (π / M)) - sp T ((k : ℝ) * (π / M)))
      (I * uv ((k : ℝ) * (π / M) + π / M / 2)) = 2 * Real.sin (π / M / 2) * (M * w) := by
  set α := π / M with hα
  set f : ℕ → ℝ := fun k => dot (sp T ((k : ℝ) * α)) (I * uv ((k : ℝ) * α - α / 2))
  set g : ℕ → ℝ := fun k => dot (sp T ((k : ℝ) * α)) (I * uv ((k : ℝ) * α + α / 2))
  have hf : ∀ k : ℕ, f (k + 1) = dot (sp T (((k : ℝ) + 1) * α)) (I * uv ((k : ℝ) * α + α / 2)) := by
    intro k; simp only [f]; push_cast
    rw [show ((k : ℝ) + 1) * α - α / 2 = (k : ℝ) * α + α / 2 by ring]
  have hterm : ∀ k ∈ Finset.range (2 * M),
      dot (sp T (((k : ℝ) + 1) * α) - sp T ((k : ℝ) * α)) (I * uv ((k : ℝ) * α + α / 2))
        = f (k + 1) - g k := by
    intro k _; rw [hf, dot_sub_left]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hMr : (M : ℝ) ≠ 0 := by positivity
  have hshift : ∑ k ∈ Finset.range (2 * M), f (k + 1) = ∑ k ∈ Finset.range (2 * M), f k := by
    apply sum_shift
    simp only [f]
    have e1 : ((2 * M : ℕ) : ℝ) * α = 0 * α + 2 * π := by push_cast; rw [hα]; field_simp; ring
    have e2 : ((2 * M : ℕ) : ℝ) * α - α / 2 = ((0 : ℕ) : ℝ) * α - α / 2 + ((1 : ℕ) : ℝ) * (2 * π) := by
      push_cast; rw [hα]; field_simp; ring
    rw [e2, uv_add_two_pi_nat, e1, sp_add_two_pi]
    push_cast; ring_nf
  rw [hshift, ← Finset.sum_sub_distrib]
  have hfg : ∀ k ∈ Finset.range (2 * M), f k - g k = 2 * Real.sin (α / 2) * HH T M k := by
    intro k _
    simp only [f, g]
    rw [dot_I_diff]
    rfl
  rw [Finset.sum_congr rfl hfg, ← Finset.mul_sum, sum_HH hc hne hdiam hwid hM]

theorem lower_bound (hc : IsCompact T) (hint : (interior T).Nonempty)
    (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) {M : ℕ} (hM : 0 < M) :
    ENNReal.ofReal (2 * Real.sin (π / M / 2) * (M * w)) ≤ μH[1] (frontier T) := by
  have hne : T.Nonempty := hint.mono interior_subset
  set α := π / M with hα
  set A : ℕ → Set ℂ := fun k => sp T '' Set.Icc ((k : ℝ) * α) (((k : ℝ) + 1) * α)
  set S : Set ℂ := ⋃ m ∈ Finset.range (2 * M + 1), {sp T ((m : ℝ) * α)}
  set B : ℕ → Set ℂ := fun k => A k \ S
  have hS0 : μH[1] S = 0 := by
    refine le_antisymm ?_ (by simp)
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    simp [hH1_singleton]
  have hAB : ∀ k, μH[1] (A k) ≤ μH[1] (B k) := by
    intro k
    calc μH[1] (A k) ≤ μH[1] (B k ∪ S) := measure_mono (by
          intro y hy; by_cases h : y ∈ S
          · exact Or.inr h
          · exact Or.inl ⟨hy, h⟩)
      _ ≤ μH[1] (B k) + μH[1] S := measure_union_le _ _
      _ = μH[1] (B k) := by rw [hS0, add_zero]
  have hAc : ∀ k, IsCompact (A k) := fun k =>
    isCompact_Icc.image (sp_cont hc hne hdiam hwid)
  have hSm : MeasurableSet S :=
    Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_singleton _)
  have hBm : ∀ k ∈ Finset.range (2 * M), MeasurableSet (B k) := fun k _ =>
    (hAc k).isClosed.measurableSet.diff hSm
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 * M)) : Set ℕ) B := by
    intro k hk j hj hkj
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨hyk, hyS⟩ ⟨hyj, -⟩
    apply hyS
    simp only [Finset.coe_range, Set.mem_Iio] at hk hj
    have mk : ∀ {m}, m ∈ Finset.range (2 * M + 1) → y = sp T ((m : ℝ) * α) → y ∈ S := by
      intro m hm hy
      exact Set.mem_biUnion hm (by rw [hy]; rfl)
    rcases lt_or_gt_of_ne hkj with h | h
    · obtain ⟨m, hm, hy⟩ := sp_inter hc hne hint hdiam hwid hM h hj hyk hyj
      exact mk hm hy
    · obtain ⟨m, hm, hy⟩ := sp_inter hc hne hint hdiam hwid hM h hk hyj hyk
      exact mk hm hy
  have hsub : (⋃ k ∈ Finset.range (2 * M), B k) ⊆ frontier T := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨k, -, ⟨θ, -, rfl⟩, -⟩ := hy
    exact sp_frontier hc hne θ
  have hAk : ∀ k : ℕ, ENNReal.ofReal (dot (sp T (((k : ℝ) + 1) * α) - sp T ((k : ℝ) * α))
      (I * uv ((k : ℝ) * α + α / 2))) ≤ μH[1] (A k) := by
    intro k
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hα0 : 0 ≤ α := by positivity
    apply sp_meas hc hne hdiam hwid (by nlinarith)
    rw [norm_mul, Complex.norm_I, norm_uv, one_mul]
  rw [← sum_identity hc hne hdiam hwid hM]
  calc _ ≤ ∑ k ∈ Finset.range (2 * M), ENNReal.ofReal (dot (sp T (((k : ℝ) + 1) * α) -
          sp T ((k : ℝ) * α)) (I * uv ((k : ℝ) * α + α / 2))) := ofReal_sum_le' _ _
    _ ≤ ∑ k ∈ Finset.range (2 * M), μH[1] (B k) :=
        Finset.sum_le_sum (fun k _ => le_trans (hAk k) (hAB k))
    _ = μH[1] (⋃ k ∈ Finset.range (2 * M), B k) := (measure_biUnion_finset hdisj hBm).symm
    _ ≤ μH[1] (frontier T) := measure_mono hsub

end Lower

lemma squeeze_aux {h a C : ℝ} (H : ∀ M : ℕ, 4 ≤ M → h - a ≤ C / M) : h ≤ a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM⟩ := exists_nat_gt (max 4 (C / (h - a)))
  have hM4 : (4 : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hMC : C / (h - a) < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hd : 0 < h - a := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have h1 := H M (by exact_mod_cast hM4.le)
  rw [div_lt_iff₀ hd] at hMC
  rw [le_div_iff₀ hMpos] at h1
  nlinarith

lemma x_facts {M : ℕ} (hM : 4 ≤ M) :
    0 < π / M ∧ π / M ≤ 1 ∧ (M : ℝ) * (π / M) = π ∧ (0 : ℝ) < M := by
  have hMr : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  refine ⟨by positivity, ?_, by field_simp, hMpos⟩
  rw [div_le_one hMpos]; linarith [Real.pi_le_four]

lemma upper_real {w : ℝ} (hw : 0 ≤ w) {M : ℕ} (hM : 4 ≤ M) :
    M * w * (2 - 2 * Real.cos (π / M)) / Real.sin (π / M) - π * w ≤ (π ^ 3 * w) / M := by
  obtain ⟨hx0, hx1, hMx, hMpos⟩ := x_facts hM
  set x := π / M
  have hs := Real.sin_gt_sub_cube hx0
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have hs5 : 5 * x / 6 ≤ Real.sin x := by nlinarith
  have hspos : 0 < Real.sin x := by linarith
  have hMw : 0 ≤ (M : ℝ) * w := by positivity
  have step1 : M * w * (2 - 2 * Real.cos x) / Real.sin x - π * w ≤ π * w * x ^ 2 / 5 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hspos]
    have a1 : (M : ℝ) * w * (2 - 2 * Real.cos x) ≤ M * w * x ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hMw
    have a2 : (M : ℝ) * w * x ^ 2 = π * w * x := by rw [← hMx]; ring
    have a3 : x - Real.sin x ≤ x ^ 2 * Real.sin x / 5 := by nlinarith
    have hpw : 0 ≤ π * w := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a3 hpw]
  have step2 : π * w * x ^ 2 / 5 ≤ (π ^ 3 * w) / M := by
    have hx2 : x ^ 2 = π ^ 2 / M ^ 2 := by simp only [x]; ring
    rw [hx2, div_le_div_iff₀ (by norm_num) hMpos]
    have h4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
    have : (1 : ℝ) ≤ M := by linarith
    have hp : 0 ≤ π ^ 3 * w := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left this hp]
  linarith

lemma lower_real {w : ℝ} (hw : 0 ≤ w) {M : ℕ} (hM : 4 ≤ M) :
    π * w - 2 * Real.sin (π / M / 2) * (M * w) ≤ (π ^ 3 * w) / M := by
  obtain ⟨hx0, hx1, hMx, hMpos⟩ := x_facts hM
  set x := π / M
  have hs := Real.sin_gt_sub_cube (x := x / 2) (by positivity)
  have hMw : 0 ≤ (M : ℝ) * w := by positivity
  have step1 : π * w - 2 * Real.sin (x / 2) * (M * w) ≤ π * w * x ^ 2 / 24 := by
    have a1 : 2 * (x / 2 - (x / 2) ^ 3 / 6) * (M * w) ≤ 2 * Real.sin (x / 2) * (M * w) := by
      have := mul_le_mul_of_nonneg_right hs.le hMw; linarith
    have a2 : 2 * (x / 2 - (x / 2) ^ 3 / 6) * (M * w) = π * w - π * w * x ^ 2 / 24 := by
      rw [← hMx]; ring
    linarith
  have step2 : π * w * x ^ 2 / 24 ≤ (π ^ 3 * w) / M := by
    have hx2 : x ^ 2 = π ^ 2 / M ^ 2 := by simp only [x]; ring
    rw [hx2, div_le_div_iff₀ (by norm_num) hMpos]
    have h4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
    have : (1 : ℝ) ≤ M := by linarith
    have hp : 0 ≤ π ^ 3 * w := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left this hp]
  linarith

theorem perimeter_eq {T : Set ℂ} {w : ℝ} (hc : IsCompact T) (hcv : Convex ℝ T)
    (hint : (interior T).Nonempty) (hdiam : ∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w)
    (hwid : ∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) :
    μH[1] (frontier T) = ENNReal.ofReal (π * w) := by
  have hw := (w_pos hint hdiam).le
  set H := μH[1] (frontier T)
  have hU : ∀ M : ℕ, 4 ≤ M → H ≤ ENNReal.ofReal (M * w * (2 - 2 * Real.cos (π / M)) / Real.sin (π / M)) :=
    fun M hM => upper_bound hc hcv hint hdiam hwid (by omega)
  have hUnn : ∀ M : ℕ, 4 ≤ M → 0 ≤ (M * w * (2 - 2 * Real.cos (π / M)) / Real.sin (π / M)) := by
    intro M hM
    obtain ⟨hx0, hx1, -, hMpos⟩ := x_facts hM
    have hsn : 0 < Real.sin (π / M) := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_gt_three])
    have := Real.cos_le_one (π / M)
    apply div_nonneg _ hsn.le
    apply mul_nonneg (by positivity); linarith
  have hfin : H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU 4 le_rfl)
  set h := H.toReal
  have hH : H = ENNReal.ofReal h := (ENNReal.ofReal_toReal hfin).symm
  have hup : ∀ M : ℕ, 4 ≤ M → h - π * w ≤ (π ^ 3 * w) / M := by
    intro M hM
    have := ENNReal.toReal_le_of_le_ofReal (hUnn M hM) (hU M hM)
    have := upper_real hw hM
    linarith
  have hlo : ∀ M : ℕ, 4 ≤ M → π * w - h ≤ (π ^ 3 * w) / M := by
    intro M hM
    have h1 : ENNReal.ofReal (2 * Real.sin (π / M / 2) * (M * w)) ≤ H :=
      lower_bound hc hint hdiam hwid (M := M) (by omega)
    rw [hH, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    have := lower_real hw hM
    linarith
  have e : h = π * w := le_antisymm (squeeze_aux hup) (by
    have := squeeze_aux hlo; linarith)
  rw [hH, e]

end OMA.P450249

namespace OMA.P450249
open OMA.S_mo_450249

lemma intrinsicFrontier_eq_frontier_of_top (s : Set ℂ) (hs : affineSpan ℝ s = ⊤) :
    intrinsicFrontier ℝ s = frontier s := by
  have key : ∀ A : AffineSubspace ℝ ℂ, A = ⊤ →
      ((↑) : A → ℂ) '' frontier ((↑) ⁻¹' s) = frontier s := by
    intro A hA
    have hopen : IsOpen (A : Set ℂ) := by rw [hA]; simp
    have h := hopen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val s
    change Subtype.val '' frontier (Subtype.val ⁻¹' s : Set (A : Set ℂ)) = _
    rw [← h]
    rw [Set.image_preimage_eq_inter_range]
    simp [hA]
  exact key _ hs


lemma dot_eq_inner (a b : ℂ) : dot a b = inner ℝ a b := by
  rw [Complex.inner]; simp [dot]; ring

theorem transfer (K : Set Space) (hK : IsCompact K) (hcv : Convex ℝ K)
    (hint : (interior K).Nonempty) (w : ℝ)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ w)
    (hwid : ∀ v : Space, ‖v‖ = 1 → ∃ p ∈ K, ∃ q ∈ K, inner ℝ (q - p) v = w)
    (u : Space) (hu : ‖u‖ = 1) :
    ∃ T : Set ℂ, IsCompact T ∧ Convex ℝ T ∧ (interior T).Nonempty ∧
      (∀ p ∈ T, ∀ q ∈ T, ‖q - p‖ ≤ w) ∧
      (∀ θ : ℝ, ∃ p ∈ T, ∃ q ∈ T, dot (q - p) (uv θ) = w) ∧
      shadowPerimeter K u = μH[1] (frontier T) := by
  classical
  set E : Submodule ℝ Space := (ℝ ∙ u)ᗮ with hE
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  haveI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  have hfin : Module.finrank ℝ E = 2 := Submodule.finrank_orthogonal_span_singleton hu0
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hfin)
  let ψ : ℂ ≃ₗᵢ[ℝ] E := Complex.orthonormalBasisOneI.repr.trans b.repr.symm
  let Φ : ℂ →ₗᵢ[ℝ] Space := E.subtypeₗᵢ.comp ψ.toLinearIsometry
  have hΦ : ∀ z, Φ z = ((ψ z : E) : Space) := fun z => rfl
  have huu : inner ℝ u u = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  let P : Space →ₗ[ℝ] Space :=
    { toFun := fun x => x - (inner ℝ x u) • u
      map_add' := by intro x y; simp [inner_add_left, add_smul]; abel
      map_smul' := by intro c x; simp [inner_smul_left, smul_sub, smul_smul] }
  have hPapp : ∀ x, P x = x - (inner ℝ x u) • u := fun x => rfl
  have hPu : ∀ x, inner ℝ (P x) u = (0:ℝ) := by
    intro x; rw [hPapp, inner_sub_left, inner_smul_left, huu]; simp
  have hPE : ∀ x, P x ∈ E := by
    intro x; rw [hE, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact hPu x
  let F : Space →ₗ[ℝ] ℂ := ψ.symm.toLinearIsometry.toLinearMap ∘ₗ (P.codRestrict E hPE)
  have hF : ∀ x, F x = ψ.symm ⟨P x, hPE x⟩ := fun x => rfl
  have hΦF : ∀ x, Φ (F x) = P x := by intro x; rw [hΦ, hF]; simp
  have hΦE : ∀ z, inner ℝ (Φ z) u = (0:ℝ) := by
    intro z
    have h2 : ((ψ z : E) : Space) ∈ (ℝ ∙ u)ᗮ := (ψ z).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at h2
    exact h2
  have hFΦ : ∀ z, F (Φ z) = z := by
    intro z
    rw [hF]
    have : (⟨P (Φ z), hPE _⟩ : E) = ψ z := by
      apply Subtype.ext; simp only [hPapp, hΦE, zero_smul, sub_zero]; rfl
    rw [this]; simp
  have hFc : Continuous F := LinearMap.continuous_of_finiteDimensional F
  have hPnorm : ∀ v, ‖P v‖ ≤ ‖v‖ := by
    intro v
    have h1 : ‖P v‖ ^ 2 = ‖v‖ ^ 2 - (inner ℝ v u) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have : inner ℝ (P v) (P v) = inner ℝ (P v) v := by
        have e : inner ℝ (P v) (P v) = inner ℝ (P v) (v - inner ℝ v u • u) := rfl
        rw [e, inner_sub_right, inner_smul_right, hPu]; simp
      rw [this, hPapp, inner_sub_left, inner_smul_left, real_inner_comm u v]; simp; ring
    have : ‖P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [h1]; nlinarith [sq_nonneg (inner ℝ v u)]
    exact le_of_sq_le_sq (by simpa using this) (norm_nonneg _) |> fun h => by
      nlinarith [norm_nonneg (P v), norm_nonneg v]
  set T : Set ℂ := F '' K with hT
  have hTint : (interior T).Nonempty := by
    obtain ⟨x0, hx0⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x0 hx0
    refine ⟨F x0, mem_interior.2 ⟨Metric.ball (F x0) r, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩⟩
    intro z hz
    refine ⟨x0 + Φ (z - F x0), interior_subset (hball ?_), ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      rw [add_sub_cancel_left, Φ.norm_map]; exact hz
    · rw [map_add, hFΦ]; abel
  have hTspan : affineSpan ℝ T = ⊤ :=
    ((hcv.linear_image F).interior_nonempty_iff_affineSpan_eq_top).1 hTint
  have hsh : shadow K u = Φ '' T := by
    rw [hT, Set.image_image]
    simp only [hΦF]
    rfl
  refine ⟨T, hK.image hFc, hcv.linear_image F, hTint, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [← map_sub, ← Φ.norm_map, hΦF]
    exact (hPnorm _).trans (by rw [norm_sub_rev]; exact hdiam p hp q hq)
  · intro θ
    have hv : ‖Φ (uv θ)‖ = 1 := by rw [Φ.norm_map, norm_uv]
    obtain ⟨p, hp, q, hq, hpq⟩ := hwid _ hv
    refine ⟨F p, ⟨p, hp, rfl⟩, F q, ⟨q, hq, rfl⟩, ?_⟩
    rw [dot_eq_inner, ← map_sub, ← Φ.inner_map_map, hΦF, hPapp, inner_sub_left,
      inner_smul_left, real_inner_comm (Φ (uv θ)) u, hΦE]
    simpa using hpq
  · unfold shadowPerimeter
    rw [hsh]
    have : (Φ '' T) = Φ.toAffineIsometry '' T := by rw [LinearIsometry.coe_toAffineIsometry]
    rw [this, AffineIsometry.intrinsicFrontier_image, LinearIsometry.coe_toAffineIsometry,
      Φ.isometry.hausdorffMeasure_image (Or.inl zero_le_one),
      intrinsicFrontier_eq_frontier_of_top T hTspan]


end OMA.P450249

namespace OMA.P450249
open OMA.S_mo_450249

noncomputable def KK : Set Space :=
  {z | ‖z‖ ^ 2 ≤ 4 ∧ ‖z‖ ^ 2 + 2 * Real.sqrt (z 1 ^ 2 + z 2 ^ 2) ≤ 2 * Real.sqrt 3 * z 0}

lemma nsq3 (z : Space) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma inner3 (x y : Space) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma mk_apply (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : Space) 0 = a ∧
    (WithLp.toLp 2 ![a, b, c] : Space) 1 = b ∧ (WithLp.toLp 2 ![a, b, c] : Space) 2 = c := by
  simp

lemma mem_KK_iff (z : Space) : z ∈ KK ↔ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≤ 4 ∧
    z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + 2 * Real.sqrt (z 1 ^ 2 + z 2 ^ 2) ≤ 2 * Real.sqrt 3 * z 0 := by
  simp only [KK, Set.mem_ofPred_eq, nsq3]

lemma rsq (z : Space) : Real.sqrt (z 1 ^ 2 + z 2 ^ 2) ^ 2 = z 1 ^ 2 + z 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma cs2 (a b c d : ℝ) : -(Real.sqrt (a^2+b^2) * Real.sqrt (c^2+d^2)) ≤ a * c + b * d ∧
    a * c + b * d ≤ Real.sqrt (a^2+b^2) * Real.sqrt (c^2+d^2) := by
  have h1 := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ c^2+d^2 by positivity)
  have hp : 0 ≤ Real.sqrt (a^2+b^2) * Real.sqrt (c^2+d^2) := by positivity
  have key : (a*c+b*d)^2 ≤ (Real.sqrt (a^2+b^2) * Real.sqrt (c^2+d^2))^2 := by
    rw [mul_pow, h1, h2]; nlinarith [sq_nonneg (a*d-b*c)]
  exact abs_le.mp (abs_le_of_sq_le_sq' key hp |> fun h => abs_le.mpr h)

theorem KK_compact : IsCompact KK := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hc : ∀ i : Fin 3, Continuous (fun z : Space => z i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    apply IsClosed.inter
    · exact isClosed_le (f := fun z : Space => ‖z‖ ^ 2) (g := fun _ => (4:ℝ)) (by fun_prop) (by fun_prop)
    · exact isClosed_le (f := fun z : Space => ‖z‖ ^ 2 + 2 * Real.sqrt (z 1 ^ 2 + z 2 ^ 2))
        (g := fun z : Space => 2 * Real.sqrt 3 * z 0)
        (by have := hc 1; have := hc 2; fun_prop) (by have := hc 0; fun_prop)
  · apply (Metric.isBounded_closedBall (x := (0:Space)) (r := 2)).subset
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right]
    have := hz.1
    nlinarith [norm_nonneg z]

theorem KK_convex : Convex ℝ KK := by
  intro x hx y hy a b ha hb hab
  rw [mem_KK_iff] at *
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hrx := rsq x
  have hry := rsq y
  have hrx0 := Real.sqrt_nonneg (x 1 ^ 2 + x 2 ^ 2)
  have hry0 := Real.sqrt_nonneg (y 1 ^ 2 + y 2 ^ 2)
  have hcs := (cs2 (x 1) (x 2) (y 1) (y 2)).2
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have hr : Real.sqrt ((a * x 1 + b * y 1) ^ 2 + (a * x 2 + b * y 2) ^ 2) ≤
      a * Real.sqrt (x 1 ^ 2 + x 2 ^ 2) + b * Real.sqrt (y 1 ^ 2 + y 2 ^ 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (a * Real.sqrt (x 1 ^ 2 + x 2 ^ 2) + b * Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) ^ 2 =
        a ^ 2 * (x 1 ^ 2 + x 2 ^ 2) + 2 * (a * b) * (Real.sqrt (x 1 ^ 2 + x 2 ^ 2) *
          Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) + b ^ 2 * (y 1 ^ 2 + y 2 ^ 2) := by
      linear_combination a ^ 2 * hrx + b ^ 2 * hry
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hcs hab0]
  have hN : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 + (a * x 2 + b * y 2) ^ 2 ≤
      a * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg hab0 (add_nonneg (add_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (x 1 - y 1))) (sq_nonneg (x 2 - y 2)))]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

theorem KK_interior : (interior KK).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1, 0, 0], mem_interior.mpr ⟨Metric.ball (WithLp.toLp 2 ![1, 0, 0]) (1/10), ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h2 : ‖z - WithLp.toLp 2 ![1, 0, 0]‖ ^ 2 < 1 / 100 := by
    nlinarith [norm_nonneg (z - WithLp.toLp 2 ![1, 0, 0])]
  rw [nsq3] at h2
  simp at h2
  have hs : (17/10 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr : Real.sqrt (z 1 ^ 2 + z 2 ^ 2) ≤ 1/10 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg (z 0 - 1)]
  rw [mem_KK_iff]
  have h0 : 9/10 ≤ z 0 := by nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1), sq_nonneg (z 2)]
  constructor
  · nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1), sq_nonneg (z 2)]
  · nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1), sq_nonneg (z 2)]
lemma fin_step (d e w1 w2 : ℝ) (h : d^2+e^2 ≤ w1*d + w2*e) (hw : w1^2+w2^2 ≤ 4) :
    d^2+e^2 ≤ 4 := by
  by_contra hc
  push Not at hc
  have h1 : (w1*d+w2*e)^2 ≤ 4*(d^2+e^2) := by nlinarith [sq_nonneg (w1*e - w2*d)]
  have h2 : (d^2+e^2)^2 ≤ (w1*d+w2*e)^2 := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

lemma coneB (s : ℝ) (hs : s^2 = 3) (hs0 : 0 < s) (p1 p2 q1 q2 : ℝ)
    (hq0 : q1^2+q2^2 ≤ 4) (hqB : (q1-s)^2+(q2-1)^2 ≤ 4) (hqC : (q1-s)^2+(q2+1)^2 ≤ 4)
    (hpB : (p1-s)^2+(p2-1)^2 ≤ 4) (hd : 0 ≤ q1-p1) (hse : q1-p1 ≤ s*(q2-p2)) :
    (q1-p1)^2+(q2-p2)^2 ≤ 4 := by
  have hX : (q1-s)*s + (q2-1) ≤ 0 := by nlinarith
  have hY : q2 - 1 ≤ 0 := by nlinarith [sq_nonneg (q1-s)]
  have hid : s*((q1-s)*(q1-p1) + (q2-1)*(q2-p2)) =
      (q1-p1)*((q1-s)*s + (q2-1)) + (s*(q2-p2) - (q1-p1))*(q2-1) := by ring
  have h1 : s*((q1-s)*(q1-p1) + (q2-1)*(q2-p2)) ≤ 0 := by
    rw [hid]
    have := mul_nonpos_of_nonneg_of_nonpos hd hX
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hse) hY
    linarith
  have h2 : (q1-s)*(q1-p1) + (q2-1)*(q2-p2) ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  apply fin_step (q1-p1) (q2-p2) (s-p1) (1-p2)
  · nlinarith
  · nlinarith

lemma coneA (s : ℝ) (hs : s^2 = 3) (hs0 : 0 < s) (p1 p2 q1 q2 : ℝ)
    (hq0 : q1^2+q2^2 ≤ 4) (hqB : (q1-s)^2+(q2-1)^2 ≤ 4) (hqC : (q1-s)^2+(q2+1)^2 ≤ 4)
    (hp0 : p1^2+p2^2 ≤ 4) (h1 : s*(q2-p2) ≤ -(q1-p1)) (h2 : q1-p1 ≤ s*(q2-p2)) :
    (q1-p1)^2+(q2-p2)^2 ≤ 4 := by
  have hB : 0 ≤ s*q1 + q2 := by nlinarith
  have hC : 0 ≤ s*q1 - q2 := by nlinarith
  have hid : s*(q1*(q1-p1) + q2*(q2-p2)) =
      -((-(q1-p1) - s*(q2-p2))/2)*(s*q1+q2) - ((-(q1-p1) + s*(q2-p2))/2)*(s*q1-q2) := by ring
  have h3 : s*(q1*(q1-p1) + q2*(q2-p2)) ≤ 0 := by
    rw [hid]
    have := mul_nonneg (show 0 ≤ (-(q1-p1) - s*(q2-p2))/2 by linarith) hB
    have := mul_nonneg (show 0 ≤ (-(q1-p1) + s*(q2-p2))/2 by linarith) hC
    linarith
  have h4 : q1*(q1-p1) + q2*(q2-p2) ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  apply fin_step (q1-p1) (q2-p2) (-p1) (-p2)
  · nlinarith
  · nlinarith

lemma reul (s : ℝ) (hs : s^2 = 3) (hs0 : 0 < s) (p1 p2 q1 q2 : ℝ)
    (hp0 : p1^2+p2^2 ≤ 4) (hpB : (p1-s)^2+(p2-1)^2 ≤ 4) (hpC : (p1-s)^2+(p2+1)^2 ≤ 4)
    (hq0 : q1^2+q2^2 ≤ 4) (hqB : (q1-s)^2+(q2-1)^2 ≤ 4) (hqC : (q1-s)^2+(q2+1)^2 ≤ 4) :
    (q1-p1)^2+(q2-p2)^2 ≤ 4 := by
  have hC : ∀ a1 a2 b1 b2 : ℝ, b1^2+b2^2 ≤ 4 → (b1-s)^2+(b2-1)^2 ≤ 4 → (b1-s)^2+(b2+1)^2 ≤ 4 →
      (a1-s)^2+(a2+1)^2 ≤ 4 → 0 ≤ b1-a1 → s*(b2-a2) ≤ -(b1-a1) → (b1-a1)^2+(b2-a2)^2 ≤ 4 := by
    intro a1 a2 b1 b2 h0 hB hC' ha hd hse
    have := coneB s hs hs0 a1 (-a2) b1 (-b2) (by nlinarith) (by nlinarith) (by nlinarith)
      (by nlinarith) hd (by nlinarith)
    nlinarith
  rcases le_total 0 (q1-p1) with hd | hd
  · rcases le_total (q1-p1) (s*(q2-p2)) with h1 | h1
    · exact coneB s hs hs0 p1 p2 q1 q2 hq0 hqB hqC hpB hd h1
    rcases le_total (s*(q2-p2)) (-(q1-p1)) with h2 | h2
    · exact hC p1 p2 q1 q2 hq0 hqB hqC hpC hd h2
    · have := coneA s hs hs0 q1 q2 p1 p2 hp0 hpB hpC hq0 (by linarith) (by linarith)
      nlinarith
  · rcases le_total (s*(q2-p2)) (-(q1-p1)) with h1 | h1
    · rcases le_total (q1-p1) (s*(q2-p2)) with h2 | h2
      · exact coneA s hs hs0 p1 p2 q1 q2 hq0 hqB hqC hp0 h1 h2
      · have := coneB s hs hs0 q1 q2 p1 p2 hp0 hpB hpC hqB (by linarith) (by linarith)
        nlinarith
    · have := hC q1 q2 p1 p2 hp0 hpB hpC hqC (by linarith) (by linarith)
      nlinarith

lemma body_of_KK (z : Space) (hz : z ∈ KK) :
    z 0 ^ 2 + Real.sqrt (z 1 ^ 2 + z 2 ^ 2) ^ 2 ≤ 4 ∧
    (z 0 - Real.sqrt 3) ^ 2 + (Real.sqrt (z 1 ^ 2 + z 2 ^ 2) - 1) ^ 2 ≤ 4 ∧
    (z 0 - Real.sqrt 3) ^ 2 + (Real.sqrt (z 1 ^ 2 + z 2 ^ 2) + 1) ^ 2 ≤ 4 := by
  rw [mem_KK_iff] at hz
  have h := rsq z
  have h0 := Real.sqrt_nonneg (z 1 ^ 2 + z 2 ^ 2)
  have := s3
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem KK_diam : ∀ x ∈ KK, ∀ y ∈ KK, ‖x - y‖ ≤ 2 := by
  intro x hx y hy
  obtain ⟨hx0, hxB, hxC⟩ := body_of_KK x hx
  obtain ⟨hy0, hyB, hyC⟩ := body_of_KK y hy
  have h := reul (Real.sqrt 3) s3 s3pos (x 0) (Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) (y 0)
    (-Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) hx0 hxB hxC (by nlinarith) (by nlinarith) (by nlinarith)
  have hcs := (cs2 (x 1) (x 2) (y 1) (y 2)).1
  have hn : ‖x - y‖ ^ 2 ≤ 4 := by
    rw [nsq3]
    simp only [PiLp.sub_apply]
    nlinarith [rsq x, rsq y]
  nlinarith [norm_nonneg (x - y)]
lemma width_neg (v : Space) (hv : ‖v‖ = 1) (h0 : v 0 ≤ 0) :
    ∃ p ∈ KK, ∃ q ∈ KK, inner ℝ (q - p) v = 2 := by
  have hn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← nsq3, hv]; norm_num
  have key : ∀ p q : Space, q = p + (2:ℝ) • v → inner ℝ (q - p) v = 2 := by
    intro p q h; subst h
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; norm_num
  have hρ2 := rsq v
  have hρ0 := Real.sqrt_nonneg (v 1 ^ 2 + v 2 ^ 2)
  have hs := s3
  have hs0 := s3pos
  generalize Real.sqrt (v 1 ^ 2 + v 2 ^ 2) = ρ at hρ2 hρ0
  by_cases hρ : ρ < 1/2
  · refine ⟨-(2:ℝ) • v, ?_, 0, ?_, key _ _ (by rw [neg_smul, neg_add_cancel])⟩
    · rw [mem_KK_iff]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hr : Real.sqrt ((-2 * v 1) ^ 2 + (-2 * v 2) ^ 2) ≤ 2 * ρ := by
        rw [Real.sqrt_le_iff]; constructor <;> nlinarith
      have hk : 1 + ρ ≤ -(Real.sqrt 3 * v 0) := by
        by_contra hc
        push Not at hc
        have h1 : 0 ≤ -(Real.sqrt 3 * v 0) := by nlinarith
        have h2 : (Real.sqrt 3 * v 0) ^ 2 < (1 + ρ) ^ 2 := by nlinarith
        nlinarith
      constructor <;> nlinarith
    · rw [mem_KK_iff]; simp
  · push Not at hρ
    have hρpos : 0 < ρ := by linarith
    obtain ⟨t, htρ⟩ : ∃ t, t * ρ = 1 := ⟨ρ⁻¹, inv_mul_cancel₀ (ne_of_gt hρpos)⟩
    have hρ1 : ρ ≤ 1 := by nlinarith [sq_nonneg (v 0)]
    refine ⟨WithLp.toLp 2 ![Real.sqrt 3, -(t * v 1), -(t * v 2)], ?_,
      WithLp.toLp 2 ![Real.sqrt 3, -(t * v 1), -(t * v 2)] + (2:ℝ) • v, ?_, key _ _ rfl⟩
    · obtain ⟨a0, a1, a2⟩ := mk_apply (Real.sqrt 3) (-(t * v 1)) (-(t * v 2))
      rw [mem_KK_iff, a0, a1, a2]
      have e : (-(t * v 1)) ^ 2 + (-(t * v 2)) ^ 2 = 1 := by
        linear_combination -t ^ 2 * hρ2 + (t * ρ + 1) * htρ
      rw [e, Real.sqrt_one]
      constructor <;> nlinarith
    · obtain ⟨a0, a1, a2⟩ := mk_apply (Real.sqrt 3) (-(t * v 1)) (-(t * v 2))
      rw [mem_KK_iff]
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, a0, a1, a2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have e : (-(t * v 1) + 2 * v 1) ^ 2 + (-(t * v 2) + 2 * v 2) ^ 2 = (2 * ρ - 1) ^ 2 := by
        linear_combination (2 - t) ^ 2 * (-hρ2) + (t * ρ + 1 - 4 * ρ) * htρ
      rw [e, Real.sqrt_sq (by linarith)]
      have hk : 1 - ρ ≤ -(Real.sqrt 3 * v 0) := by
        have h1 : 0 ≤ -(Real.sqrt 3 * v 0) := by
          have := mul_nonpos_of_nonneg_of_nonpos hs0.le h0; linarith
        have h2 : (1 - ρ) ^ 2 ≤ (-(Real.sqrt 3 * v 0)) ^ 2 := by
          have e2 : (-(Real.sqrt 3 * v 0)) ^ 2 = 3 * (1 - ρ ^ 2) := by
            linear_combination (v 0 ^ 2) * hs + 3 * hn + 3 * hρ2
          rw [e2]; nlinarith
        exact (pow_le_pow_iff_left₀ (by linarith) h1 (by norm_num)).mp h2
      have hv0 : v 0 ^ 2 = 1 - ρ ^ 2 := by linarith
      have E : (Real.sqrt 3 + 2 * v 0) ^ 2 + (-(t * v 1) + 2 * v 1) ^ 2 + (-(t * v 2) + 2 * v 2) ^ 2
          = 8 + 4 * (Real.sqrt 3 * v 0) - 4 * ρ := by
        linear_combination e + hs + 4 * hv0
      rw [E]
      constructor
      · linarith
      · have : 2 * Real.sqrt 3 * (Real.sqrt 3 + 2 * v 0) = 6 + 4 * (Real.sqrt 3 * v 0) := by
          linear_combination 2 * hs
        rw [this]; linarith

theorem KK_width : ∀ v : Space, ‖v‖ = 1 → ∃ p ∈ KK, ∃ q ∈ KK, inner ℝ (q - p) v = 2 := by
  intro v hv
  by_cases h : v 0 ≤ 0
  · exact width_neg v hv h
  · obtain ⟨p, hp, q, hq, hpq⟩ := width_neg (-v) (by rw [norm_neg, hv])
      (by rw [PiLp.neg_apply]; linarith)
    refine ⟨q, hq, p, hp, ?_⟩
    rw [inner_neg_right, show q - p = -(p - q) by abel, inner_neg_left] at hpq
    linarith

theorem KK_not_ball : ¬ ∃ (x : Space) (r : ℝ), KK = Metric.closedBall x r := by
  rintro ⟨x, r, h⟩
  have m : ∀ z, z ∈ KK → ‖z - x‖ ^ 2 ≤ r ^ 2 ∧ 0 ≤ r := by
    intro z hz
    rw [h, Metric.mem_closedBall, dist_eq_norm] at hz
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) hz 2, (norm_nonneg _).trans hz⟩
  have hs := s3
  have hs0 := s3pos
  have h0 : (0 : Space) ∈ KK := by rw [mem_KK_iff]; simp
  have hr0 := (m 0 h0).2
  have mem' : ∀ z, ‖z - x‖ ≤ r → z ∈ KK := by
    intro z hz; rw [h, Metric.mem_closedBall, dist_eq_norm]; exact hz
  have hw : x + EuclideanSpace.single 0 r ∈ KK := mem' _ (by
    rw [add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hr0])
  have hw' : x - EuclideanSpace.single 0 r ∈ KK := mem' _ (by
    rw [sub_sub_cancel_left, norm_neg, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg hr0])
  have hd := KK_diam _ hw _ hw'
  have hd2 : ‖x + EuclideanSpace.single 0 r - (x - EuclideanSpace.single 0 r)‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (x + EuclideanSpace.single 0 r - (x - EuclideanSpace.single 0 r))]
  rw [nsq3] at hd2
  simp at hd2
  have P1 : WithLp.toLp 2 ![Real.sqrt 3, 1, 0] ∈ KK := by
    obtain ⟨a0, a1, a2⟩ := mk_apply (Real.sqrt 3) 1 0
    rw [mem_KK_iff, a0, a1, a2]
    norm_num
    nlinarith
  have P2 : WithLp.toLp 2 ![Real.sqrt 3, -1, 0] ∈ KK := by
    obtain ⟨a0, a1, a2⟩ := mk_apply (Real.sqrt 3) (-1) 0
    rw [mem_KK_iff, a0, a1, a2]
    norm_num
    nlinarith
  have q0 := (m 0 h0).1
  have q1 := (m _ P1).1
  have q2 := (m _ P2).1
  rw [nsq3] at q0 q1 q2
  simp at q0 q1 q2
  nlinarith

end OMA.P450249

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450249.main) := by
  intro h
  refine OMA.P450249.KK_not_ball (h _ OMA.P450249.KK_compact OMA.P450249.KK_convex
    OMA.P450249.KK_interior ⟨ENNReal.ofReal (Real.pi * 2), fun u hu => ?_⟩)
  obtain ⟨T, hTc, hTcv, hTi, hTd, hTw, hper⟩ := OMA.P450249.transfer _ OMA.P450249.KK_compact
    OMA.P450249.KK_convex OMA.P450249.KK_interior 2 OMA.P450249.KK_diam OMA.P450249.KK_width u hu
  rw [hper]
  exact OMA.P450249.perimeter_eq hTc hTcv hTi hTd hTw
