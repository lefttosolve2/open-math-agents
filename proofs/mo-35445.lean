import OMAStatements.S_mo_35445
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

open Filter
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

namespace OMA.SpectralBounds

open OMA.S_mo_35445

variable {n : ℕ}

private theorem eigen_iff_spectrum (A : Mat n) (z : ℂ) :
    eigen n A z ↔ z ∈ spectrum ℂ A := by
  rw [← AlgEquiv.spectrum_eq Matrix.toLinAlgEquiv' A,
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨v, ⟨i, hi⟩, hv⟩
    refine (Submodule.ne_bot_iff _).mpr ⟨v, Module.End.mem_eigenspace_iff.mpr (funext hv), ?_⟩
    exact fun h => hi (congrFun h i)
  · intro h
    obtain ⟨v, hv, hne⟩ := h.exists_hasEigenvector
    refine ⟨v, ?_, fun i => congrFun (Module.End.mem_eigenspace_iff.mp hv) i⟩
    by_contra! hzero
    exact hne (funext hzero)

private theorem spectrum_max [Nonempty (Fin n)] (A : Mat n) :
    ∃ z ∈ spectrum ℂ A, ‖z‖ = rho n A ∧ (↑‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ A := by
  obtain ⟨z, hz, hr⟩ :=
    spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty (spectrum.nonempty A)
  refine ⟨z, hz, ?_, hr⟩
  have bound : ∀ w ∈ spectrum ℂ A, ‖w‖ ≤ ‖z‖ := by
    intro w hw
    have h : (↑‖w‖₊ : ℝ≥0∞) ≤ ↑‖z‖₊ := hr.symm ▸
      le_iSup_of_le w (le_iSup_of_le hw le_rfl)
    exact ENNReal.coe_le_coe.mp h
  have hz' : ‖z‖ ∈ norm '' {w | eigen n A w} := ⟨z, (eigen_iff_spectrum A z).mpr hz, rfl⟩
  symm
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, hz'⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact bound w ((eigen_iff_spectrum A w).mp hw)
  · exact fun _ h => ⟨_, hz', h⟩

private theorem norm_le_rho [Nonempty (Fin n)] (A : Mat n) {w : ℂ}
    (hw : w ∈ spectrum ℂ A) : ‖w‖ ≤ rho n A := by
  obtain ⟨z, _, hz, hr⟩ := spectrum_max A
  have h : (↑‖w‖₊ : ℝ≥0∞) ≤ ↑‖z‖₊ := hr.symm ▸
    le_iSup_of_le w (le_iSup_of_le hw le_rfl)
  rw [← hz]
  exact ENNReal.coe_le_coe.mp h

private theorem norm_root_limit [Nonempty (Fin n)] (A : Mat n) :
    Tendsto (fun k : ℕ => ‖A ^ k‖ ^ (1 / (k : ℝ))) atTop (𝓝 (rho n A)) := by
  obtain ⟨z, _, hz, hr⟩ := spectrum_max A
  have h := (ENNReal.tendsto_toReal (hr ▸ ENNReal.coe_ne_top)).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A)
  rw [← hr, ENNReal.coe_toReal, coe_nnnorm, hz] at h
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    using h

private theorem norm_root_le (x : ℝ) (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k)
    {y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ k) : x ^ (1 / (k : ℝ)) ≤ y := by
  calc
    _ ≤ (y ^ k) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow hx h (by positivity)
    _ = y := by rw [one_div, Real.pow_rpow_inv_natCast hy hk.ne']

private theorem norm_le_frobenius [Nonempty (Fin n)] (A : Mat n) : rho n A ≤ ‖A‖ := by
  apply le_of_tendsto (norm_root_limit A)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact norm_root_le _ (norm_nonneg _) hk (norm_nonneg _) (norm_pow_le' A hk)

private theorem upper_eq (A : Mat n) (k : ℕ) :
    upper n A k = ‖A ^ k‖ ^ (1 / (k : ℝ)) := by
  rw [upper, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  rfl

private theorem rho_le_upper [Nonempty (Fin n)] (A : Mat n) {k : ℕ} (hk : 0 < k) :
    rho n A ≤ upper n A k := by
  obtain ⟨z, hz, hr, _⟩ := spectrum_max A
  have hzpow := (norm_le_rho (A ^ k) (spectrum.pow_mem_pow A k hz)).trans
    (norm_le_frobenius (A ^ k))
  rw [norm_pow] at hzpow
  rw [upper_eq, ← hr, ← Real.pow_rpow_inv_natCast (norm_nonneg z) hk.ne', ← one_div]
  exact Real.rpow_le_rpow (by positivity) hzpow (by positivity)

private theorem mem_roots_iff (A : Mat n) (z : ℂ) :
    z ∈ A.charpoly.roots ↔ z ∈ spectrum ℂ A :=
  (Polynomial.mem_roots A.charpoly_monic.ne_zero).trans
    Matrix.mem_spectrum_iff_isRoot_charpoly.symm

private theorem roots_card (A : Mat n) : A.charpoly.roots.card = n := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private theorem lower_le_rho [Nonempty (Fin n)] (A : Mat n) (hn : 0 < n)
    {k : ℕ} (hk : 0 < k) : lower n A k ≤ rho n A := by
  have hr : 0 ≤ rho n A := by
    obtain ⟨z, _, hz, _⟩ := spectrum_max A
    rw [← hz]
    exact norm_nonneg z
  have htrace : ‖(A ^ k).trace‖ ≤ (n : ℝ) * rho n A ^ k := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    refine (norm_multiset_sum_le _).trans ?_
    have h := Multiset.sum_map_le_sum_map (s := (A ^ k).charpoly.roots)
      norm (fun _ => rho n A ^ k) ?_
    · simpa [roots_card, nsmul_eq_mul] using h
    · intro w hw
      have hw' := (mem_roots_iff _ _).mp hw
      rw [spectrum.map_pow_of_pos (𝕜 := ℂ) A hk] at hw'
      obtain ⟨z, hz, rfl⟩ := hw'
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_rho A hz) _
  unfold lower
  apply norm_root_le _ (by positivity) hk hr
  change ‖(A ^ k).trace‖ / (n : ℝ) ≤ _
  exact (div_le_iff₀ (by exact_mod_cast hn)).mpr (by simpa [mul_comm] using htrace)

/-- Differences of two indices in a convergent subsequence align the unit-modulus powers. -/
private theorem normalized_power_limits {ι : Type*} [Finite ι] (u : ι → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
      ∀ i, Tendsto (fun j => u i ^ p j) atTop (𝓝 (if ‖u i‖ = 1 then 1 else 0)) := by
  let s : Set (ι → ℂ) := {v | ∀ i, v i ∈ Metric.closedBall (0 : ℂ) 1}
  have hs : IsCompact s := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hseq (j : ℕ) : (fun i => u i ^ j) ∈ s := by
    intro i
    simpa [Metric.mem_closedBall, dist_zero_right, norm_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (hu i) j
  obtain ⟨v, _, φ, hφ, hv⟩ := hs.tendsto_subseq hseq
  let p (j : ℕ) := φ (j + j) - φ j
  have hp : Tendsto p atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_sub_of_add_le (hφ.add_le_nat j j)) tendsto_id
  refine ⟨p, hp, fun i => ?_⟩
  split_ifs with hi
  · have h₁ : Tendsto (fun j => u i ^ φ j) atTop (𝓝 (v i)) :=
      tendsto_pi_nhds.mp hv i
    have h₂ : Tendsto (fun j => u i ^ φ (j + j)) atTop (𝓝 (v i)) :=
      h₁.comp (tendsto_atTop_mono (fun j : ℕ => Nat.le_add_right j j) tendsto_id)
    have hnorm : ‖v i‖ = 1 := tendsto_nhds_unique h₁.norm (by simp [norm_pow, hi])
    have hvne : v i ≠ 0 := by
      intro h
      simp [h] at hnorm
    have hdiv := h₂.div h₁ hvne
    rw [div_self hvne] at hdiv
    refine hdiv.congr fun j => ?_
    have hle : φ j ≤ φ (j + j) := hφ.monotone (Nat.le_add_right j j)
    have hne : u i ≠ 0 := by
      intro h
      simp [h] at hi
    apply (div_eq_iff (pow_ne_zero _ hne)).2
    rw [← pow_add, Nat.sub_add_cancel hle]
  · exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((hu i).lt_of_ne hi)).comp hp

/-- One root contributes at least three quarters to the real part of the normalized trace,
and the remaining roots together can subtract at most one quarter. -/
private theorem trace_large {k : ℕ} (A : Mat n) (r : ℝ) (hr : 0 < r)
    {z : ℂ} (hz : z ∈ (A ^ k).charpoly.roots)
    (hlarge : (3 / 4 : ℝ) < (z / (r : ℂ) ^ k).re)
    (hsmall : ∀ w ∈ (A ^ k).charpoly.roots,
      -(1 / (4 * (n : ℝ))) < (w / (r : ℂ) ^ k).re) :
    r ^ k / 2 ≤ ‖(A ^ k).trace‖ := by
  classical
  have hrk : 0 < r ^ k := pow_pos hr _
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast (roots_card (A ^ k) ▸ Multiset.card_pos_iff_exists_mem.mpr ⟨z, hz⟩ : 0 < n)
  simp only [← Complex.ofReal_pow, Complex.div_ofReal_re] at hlarge hsmall
  have hlarge' := (lt_div_iff₀ hrk).mp hlarge
  let s := (A ^ k).charpoly.roots.erase z
  have hcard : (s.card : ℝ) ≤ n := by
    exact_mod_cast (roots_card (A ^ k) ▸ Multiset.card_le_card (Multiset.erase_le z
      (A ^ k).charpoly.roots) : s.card ≤ n)
  have hsum : -(r ^ k / 4) ≤ (s.map Complex.re).sum := by
    have h := Multiset.sum_map_le_sum_map (s := s)
      (fun _ => -(1 / (4 * (n : ℝ))) * r ^ k) Complex.re
      (fun w hw => ((lt_div_iff₀ hrk).mp (hsmall w (Multiset.mem_of_mem_erase hw))).le)
    simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h
    refine le_trans ?_ h
    calc
      _ = (n : ℝ) * (-(1 / (4 * (n : ℝ))) * r ^ k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonpos_right hcard
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hrk.le)
  have htrace : (A ^ k).trace.re = z.re + (s.map Complex.re).sum := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    change Complex.reAddGroupHom _ = _
    rw [map_multiset_sum, ← Multiset.cons_erase hz, Multiset.map_cons, Multiset.sum_cons]
    rfl
  exact le_trans (by linarith) (Complex.re_le_norm _)

private theorem lower_approaches [Nonempty (Fin n)] (A : Mat n) (hn : 0 < n)
    (eps : ℝ) (heps : 0 < eps) : ∃ k : ℕ, 0 < k ∧ rho n A - eps < lower n A k := by
  classical
  obtain ⟨z, hz, hzr, _⟩ := spectrum_max A
  let r := rho n A
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 ≤ r := by
    change 0 ≤ rho n A
    rw [← hzr]
    exact norm_nonneg z
  by_cases hr0 : r = 0
  · have hl : 0 ≤ lower n A 1 := Real.rpow_nonneg (by positivity) _
    exact ⟨1, by decide, by change r - eps < _; linarith⟩
  have hrpos : 0 < r := hr.lt_of_ne (Ne.symm hr0)
  let I := A.charpoly.roots.toFinset
  have memSpectrum (i : I) : (i : ℂ) ∈ spectrum ℂ A :=
    (mem_roots_iff A i).mp (Multiset.mem_toFinset.mp i.property)
  let iz : I := ⟨z, Multiset.mem_toFinset.mpr ((mem_roots_iff _ _).mpr hz)⟩
  let u (i : I) : ℂ := (i : ℂ) / (r : ℂ)
  have norm_u (i : I) : ‖u i‖ = ‖(i : ℂ)‖ / r := by
    simp [u, abs_of_nonneg hr]
  obtain ⟨p, hp, hl⟩ := normalized_power_limits u
    (fun i => by rw [norm_u, div_le_one hrpos]; exact norm_le_rho A (memSpectrum i))
  have hre (i : I) :
      Tendsto (fun j => (u i ^ p j).re) atTop (𝓝 (if ‖u i‖ = 1 then 1 else 0)) := by
    have h := (Complex.reCLM.continuous.tendsto _).comp (hl i)
    by_cases hi : ‖u i‖ = 1 <;> simpa [hi, Function.comp_def] using h
  have hneg : -(1 / (4 * (n : ℝ))) < 0 := neg_neg_of_pos (by positivity)
  have hsmall : ∀ᶠ j in atTop, ∀ i : I, -(1 / (4 * (n : ℝ))) < (u i ^ p j).re :=
    eventually_all.mpr fun i => (hre i).eventually_const_lt (by split_ifs <;> linarith)
  have huz : ‖u iz‖ = 1 := by
    rw [norm_u]
    change ‖z‖ / r = 1
    rw [hzr, div_self hr0]
  have hlarge : ∀ᶠ j in atTop, (3 / 4 : ℝ) < (u iz ^ p j).re := by
    have h := hre iz
    rw [if_pos huz] at h
    exact h.eventually_const_lt (by norm_num)
  let c : ℝ := 1 / (2 * (n : ℝ))
  have hc : 0 < c := by positivity
  have hlimit : Tendsto (fun j => c ^ (1 / (p j : ℝ)) * r) atTop (𝓝 r) := by
    have hpow := (Real.continuousAt_const_rpow (b := 0) hc.ne').tendsto.comp
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hp)
    simpa [Function.comp_def] using hpow.mul_const r
  have hbound : ∀ᶠ j in atTop, r - eps < c ^ (1 / (p j : ℝ)) * r :=
    hlimit.eventually_const_lt (sub_lt_self _ heps)
  obtain ⟨j, hk, hs, hlz, hb⟩ := ((hp.eventually_gt_atTop 0).and
    (hsmall.and (hlarge.and hbound))).exists
  refine ⟨p j, hk, hb.trans_le ?_⟩
  have ht := trace_large A r hrpos
    ((mem_roots_iff _ _).mpr (spectrum.pow_mem_pow A (p j) hz))
    (by simpa [u, iz, div_pow] using hlz)
    (fun w hw => by
      have hw' := (mem_roots_iff _ _).mp hw
      rw [spectrum.map_pow_of_pos (𝕜 := ℂ) A hk] at hw'
      obtain ⟨v, hv, rfl⟩ := hw'
      let i : I := ⟨v, Multiset.mem_toFinset.mpr ((mem_roots_iff A v).mpr hv)⟩
      simpa [u, i, div_pow] using hs i)
  have hbase : c * r ^ p j ≤ ‖(A ^ p j).trace‖ / (n : ℝ) := by
    apply (le_div_iff₀ hn').mpr
    calc
      _ = r ^ p j / 2 := by dsimp [c]; field_simp
      _ ≤ _ := ht
  change _ ≤ (‖(A ^ p j).trace‖ / (n : ℝ)) ^ (1 / (p j : ℝ))
  calc
    _ = (c * r ^ p j) ^ (1 / (p j : ℝ)) := by
      rw [Real.mul_rpow hc.le (pow_nonneg hr _), one_div, Real.pow_rpow_inv_natCast hr hk.ne']
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hbase (by positivity)

end OMA.SpectralBounds

theorem OMA.solution : type_of% @OMA.S_mo_35445.main := by
  intro n A hn
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  open OMA.SpectralBounds in
  refine ⟨fun k hk => ⟨lower_le_rho A hn hk, rho_le_upper A hk⟩, ?_, lower_approaches A hn⟩
  simpa only [Function.comp_def, upper_eq] using
    (norm_root_limit A).comp (tendsto_atTop_mono (fun k : ℕ => Nat.le_succ k) tendsto_id)
