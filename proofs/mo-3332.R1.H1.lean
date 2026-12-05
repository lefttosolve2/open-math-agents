import OMAReductions.R_mo_3332_R1
import Mathlib

/-!
# Two-dimensional Brouwer fixed point theorem (mo-3332.R1.H1)

Every continuous self-map of the closed unit disk of `EuclideanSpace ℝ (Fin 2)` has a fixed point.

Proof (a self-contained "no continuous logarithm on the circle" argument, carried out in `ℂ`):

* `mo3332_exists_log`: a continuous nowhere-vanishing `g` on the closed unit disk has a continuous
  logarithm `G` there.  By compactness `‖g‖ ≥ m > 0` and `g` is uniformly continuous, so for `M`
  large the ratios `g ((k+1)/M * z) / g (k/M * z)` lie in `ball 1 1 ⊆ slitPlane`; summing their
  principal logarithms telescopes to a logarithm of `g z / g 0`.
* `mo3332_no_log_on_circle`: there is no continuous `s` on the unit circle with `exp (s z) = z`:
  `t ↦ (s (exp (i t)) - i t) / (2 π i)` would be continuous, integer valued, and drop by `1`
  between `0` and `2π`, contradicting the intermediate value theorem.
* `mo3332_brouwer_complex`: if `f` had no fixed point, `g z = z - f z` would not vanish on the
  disk, so `g = exp G`.  On the circle `g z / z = 1 - f z / z` avoids the ray `(-∞, 0]`
  (as `‖f z‖ ≤ 1`), so it has the continuous principal logarithm, and `G z - log (g z / z)` is a
  continuous logarithm of the identity on the circle: contradiction.
* Finally the statement is transported along the linear isometry `ℂ ≃ EuclideanSpace ℝ (Fin 2)`.
-/

open Metric

/-- There is no continuous logarithm of the identity on the unit circle. -/
lemma mo3332_no_log_on_circle (s : ℂ → ℂ) (hs : ContinuousOn s (sphere (0:ℂ) 1))
    (hexp : ∀ z ∈ sphere (0:ℂ) 1, Complex.exp (s z) = z) : False := by
  set φ : ℝ → ℂ := fun t => s (Complex.exp (t * Complex.I)) - t * Complex.I with hφ
  have hmem : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ sphere (0:ℂ) 1 := by
    intro t; simp [Complex.norm_exp_ofReal_mul_I]
  have hφc : Continuous φ := by
    have h1 : Continuous fun t : ℝ => Complex.exp (t * Complex.I) := by fun_prop
    have h2 : Continuous fun t : ℝ => s (Complex.exp (t * Complex.I)) :=
      hs.comp_continuous h1 hmem
    exact h2.sub (by fun_prop)
  have hφ1 : ∀ t, ∃ n : ℤ, φ t = n * (2 * Real.pi * Complex.I) := by
    intro t
    apply Complex.exp_eq_one_iff.mp
    simp only [hφ]
    rw [Complex.exp_sub, hexp _ (hmem t)]
    exact div_self (Complex.exp_ne_zero _)
  set ψ : ℝ → ℝ := fun t => (φ t).im / (2 * Real.pi) with hψ
  have hψc : Continuous ψ := (Complex.continuous_im.comp hφc).div_const _
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  have hψ1 : ∀ t, ∃ n : ℤ, ψ t = n := by
    intro t
    obtain ⟨n, hn⟩ := hφ1 t
    refine ⟨n, ?_⟩
    simp only [hψ, hn]
    have : ((n:ℂ) * (2 * Real.pi * Complex.I)).im = n * (2 * Real.pi) := by simp
    rw [this]; field_simp
  have h2pi : φ (2 * Real.pi) = φ 0 - 2 * Real.pi * Complex.I := by
    simp only [hφ]
    have : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((0:ℝ):ℂ) * Complex.I) := by
      push_cast; rw [Complex.exp_two_pi_mul_I]; simp
    rw [this]; push_cast; ring
  have hψ2 : ψ (2 * Real.pi) = ψ 0 - 1 := by
    simp only [hψ, h2pi]
    have : (φ 0 - 2 * Real.pi * Complex.I).im = (φ 0).im - 2 * Real.pi := by simp
    rw [this]; field_simp
  obtain ⟨n, hn⟩ := hψ1 0
  have hmemI : (n:ℝ) - 1/2 ∈ Set.Icc (ψ (2 * Real.pi)) (ψ 0) := by
    rw [hψ2, hn]; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hpi.le hψc.continuousOn hmemI
  obtain ⟨k, hk⟩ := hψ1 t
  rw [hk] at ht
  have h1 : (2:ℝ) * k = 2 * n - 1 := by linarith
  have h2 : (2:ℤ) * k = 2 * n - 1 := by exact_mod_cast h1
  omega

/-- Telescoping product of ratios of nonzero complex numbers. -/
lemma mo3332_prod_tele (a : ℕ → ℂ) (n : ℕ) (h : ∀ k ≤ n, a k ≠ 0) :
    ∏ k ∈ Finset.range n, a (k + 1) / a k = a n / a 0 := by
  induction n with
  | zero => simp [div_self (h 0 le_rfl)]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun k hk => h k (Nat.le_succ_of_le hk))]
    have h0 := h 0 (Nat.zero_le _)
    have hn := h n (Nat.le_succ n)
    field_simp

/-- A continuous nowhere-vanishing function on the closed unit disk has a continuous logarithm. -/
lemma mo3332_exists_log (g : ℂ → ℂ) (hg : ContinuousOn g (closedBall (0:ℂ) 1))
    (hne : ∀ z ∈ closedBall (0:ℂ) 1, g z ≠ 0) :
    ∃ G : ℂ → ℂ, ContinuousOn G (closedBall (0:ℂ) 1) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, Complex.exp (G z) = g z := by
  have hcpt : IsCompact (closedBall (0:ℂ) 1) := isCompact_closedBall 0 1
  obtain ⟨z₀, hz₀, hmin⟩ := hcpt.exists_isMinOn ⟨0, by simp⟩ hg.norm
  set m := ‖g z₀‖ with hm_def
  have hm : 0 < m := norm_pos_iff.mpr (hne z₀ hz₀)
  have hmle : ∀ z ∈ closedBall (0:ℂ) 1, m ≤ ‖g z‖ := fun z hz => hmin hz
  have huc := hcpt.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδg⟩ := huc m hm
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set M : ℕ := N + 1 with hM
  have hMpos : (0:ℝ) < M := by positivity
  have hM0 : (M:ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have hscale : ∀ (k : ℕ), k ≤ M → ∀ z ∈ closedBall (0:ℂ) 1,
      ((k:ℂ)/M) * z ∈ closedBall (0:ℂ) 1 := by
    intro k hk z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have : (k:ℝ)/M ≤ 1 := by rw [div_le_one hMpos]; exact_mod_cast hk
    calc (k:ℝ)/M * ‖z‖ ≤ 1 * 1 := mul_le_mul this hz (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hslit : ∀ k < M, ∀ z ∈ closedBall (0:ℂ) 1,
      g (((k+1:ℕ):ℂ)/M * z) / g ((k:ℂ)/M * z) ∈ Complex.slitPlane := by
    intro k hk z hz
    have ha := hscale (k+1) hk z hz
    have hb := hscale k hk.le z hz
    have hd : dist (((k+1:ℕ):ℂ)/M * z) ((k:ℂ)/M * z) < δ := by
      rw [dist_eq_norm, ← sub_mul, ← sub_div]
      have : ((k+1:ℕ):ℂ) - k = 1 := by push_cast; ring
      rw [this, norm_mul, norm_div, norm_one, Complex.norm_natCast]
      rw [mem_closedBall_zero_iff] at hz
      calc 1/(M:ℝ) * ‖z‖ ≤ 1/(M:ℝ) * 1 := by gcongr
        _ < δ := by rw [mul_one]; simpa [hM] using hN
    have h1 := hδg _ ha _ hb hd
    have hb0 := hne _ hb
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball, dist_eq_norm]
    rw [div_sub_one hb0, norm_div, div_lt_one (norm_pos_iff.mpr hb0)]
    rw [dist_eq_norm] at h1
    exact lt_of_lt_of_le h1 (hmle _ hb)
  have hcomp : ∀ k ≤ M, ContinuousOn (fun z => g ((k:ℂ)/M * z)) (closedBall (0:ℂ) 1) := by
    intro k hk
    exact hg.comp (continuousOn_const.mul continuousOn_id) (fun z hz => hscale k hk z hz)
  refine ⟨fun z => Complex.log (g 0) + ∑ k ∈ Finset.range M,
      Complex.log (g (((k+1:ℕ):ℂ)/M * z) / g ((k:ℂ)/M * z)), ?_, ?_⟩
  · refine continuousOn_const.add (continuousOn_finsetSum _ fun k hk => ?_)
    have hk' : k < M := Finset.mem_range.mp hk
    refine ContinuousOn.clog ?_ (fun z hz => hslit k hk' z hz)
    exact (hcomp (k+1) hk').div (hcomp k hk'.le) (fun z hz => hne _ (hscale k hk'.le z hz))
  · intro z hz
    have h0 : g 0 ≠ 0 := hne 0 (by simp)
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_sum]
    have hprod : ∏ k ∈ Finset.range M,
        Complex.exp (Complex.log (g (((k+1:ℕ):ℂ)/M * z) / g ((k:ℂ)/M * z)))
        = ∏ k ∈ Finset.range M, (g (((k+1:ℕ):ℂ)/M * z) / g ((k:ℂ)/M * z)) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k < M := Finset.mem_range.mp hk
      refine Complex.exp_log (div_ne_zero (hne _ (hscale (k+1) hk' z hz))
        (hne _ (hscale k hk'.le z hz)))
    rw [hprod, mo3332_prod_tele (fun k : ℕ => g ((k:ℂ)/M * z)) M
      (fun k hk => hne _ (hscale k hk z hz))]
    have e1 : ((M:ℕ):ℂ)/M * z = z := by rw [div_self hM0, one_mul]
    have e2 : ((0:ℕ):ℂ)/M * z = 0 := by simp
    rw [e1, e2]
    field_simp

/-- Brouwer's fixed point theorem for the closed unit disk of `ℂ`. -/
lemma mo3332_brouwer_complex (f : ℂ → ℂ) (hf : ContinuousOn f (closedBall (0:ℂ) 1))
    (hmaps : ∀ z ∈ closedBall (0:ℂ) 1, f z ∈ closedBall (0:ℂ) 1) :
    ∃ z ∈ closedBall (0:ℂ) 1, f z = z := by
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => z - f z with hgdef
  have hg : ContinuousOn g (closedBall 0 1) := continuousOn_id.sub hf
  have hne : ∀ z ∈ closedBall (0:ℂ) 1, g z ≠ 0 :=
    fun z hz h0 => hcon z hz (sub_eq_zero.mp h0).symm
  obtain ⟨G, hG, hexp⟩ := mo3332_exists_log g hg hne
  have hsub : sphere (0:ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hz0 : ∀ z ∈ sphere (0:ℂ) 1, z ≠ 0 := by
    rintro z hz rfl; simp at hz
  have hslit : ∀ z ∈ sphere (0:ℂ) 1, g z / z ∈ Complex.slitPlane := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hzne := hz0 z hz
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨hre, him⟩ := hnot
    set w := g z / z with hw
    have hwr : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hfz : f z = ((1 - w.re : ℝ) : ℂ) * z := by
      have : g z = w * z := by rw [hw]; field_simp
      have h2 : f z = z - g z := by simp [hgdef]
      rw [h2, this]; push_cast; rw [← hwr]; ring
    have hn : ‖f z‖ = 1 - w.re := by
      rw [hfz, norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    have hle : ‖f z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps z (hsub hz))
    have hre0 : w.re = 0 := by linarith
    have hw0 : w = 0 := by rw [hwr, hre0]; simp
    have : g z = 0 := by
      have h3 : g z = w * z := by rw [hw]; field_simp
      rw [h3, hw0, zero_mul]
    exact hne z (hsub hz) this
  refine mo3332_no_log_on_circle (fun z => G z - Complex.log (g z / z)) ?_ ?_
  · refine (hG.mono hsub).sub (ContinuousOn.clog ?_ hslit)
    exact (hg.mono hsub).div continuousOn_id hz0
  · intro z hz
    have hzne := hz0 z hz
    have hgz := hne z (hsub hz)
    rw [Complex.exp_sub, hexp z (hsub hz), Complex.exp_log (div_ne_zero hgz hzne)]
    field_simp

theorem OMA.solution : OMA.R_mo_3332_R1.H1 := by
  classical
  intro h hh
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have he : ∀ z : ℂ, z ∈ closedBall (0:ℂ) 1 →
      e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [e.norm_map]
  let F : closedBall (0:ℂ) 1 → ℂ :=
    fun z => e.symm (h ⟨e z, he z z.2⟩ : EuclideanSpace ℝ (Fin 2))
  have hF : Continuous F := by
    refine e.symm.continuous.comp (continuous_subtype_val.comp (hh.comp ?_))
    exact (e.continuous.comp continuous_subtype_val).subtype_mk _
  let f : ℂ → ℂ := fun z => if hz : z ∈ closedBall (0:ℂ) 1 then F ⟨z, hz⟩ else 0
  have hfF : (closedBall (0:ℂ) 1).domRestrict f = F := by
    funext z
    simp only [Set.domRestrict, f, dif_pos z.2]
  have hf : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict, hfF]; exact hF
  have hmaps : ∀ z ∈ closedBall (0:ℂ) 1, f z ∈ closedBall (0:ℂ) 1 := by
    intro z hz
    simp only [f, dif_pos hz, F]
    rw [mem_closedBall_zero_iff, e.symm.norm_map]
    exact mem_closedBall_zero_iff.mp (h ⟨e z, he z hz⟩).2
  obtain ⟨z, hz, hfz⟩ := mo3332_brouwer_complex f hf hmaps
  refine ⟨⟨e z, he z hz⟩, ?_⟩
  apply Subtype.ext
  simp only [f, dif_pos hz, F] at hfz
  have h4 := congrArg e hfz
  simpa using h4
