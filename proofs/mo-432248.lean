import OMAStatements.S_mo_432248

/-!
Lozio. A locally finite train of spikes with summable masses.
Each plateau forces an arbitrarily large contribution to the tested
square, eventually for all low cutoffs. The separated terms stay bounded.
-/

open MeasureTheory Set Topology Filter Metric OMA.S_mo_432248
open scoped ContDiff

namespace Lozio

lemma spike (ψ : ℝ → ℝ) (hc : Continuous ψ) (hp : ∀ x, 0 < ψ x) (n : ℕ) :
    ∃ (r A c : ℝ) (f : ℝ → ℝ),
      0 < r ∧ 0 < A ∧ 0 < c ∧
      ContDiff ℝ ∞ f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x : ℝ, x + 1 < n → f x = 0) ∧
      (∫ x, f x) ≤ 4 * (1/2:ℝ)^n ∧
      (∀ x ∈ Icc (n-r) (n+r), f x = A ∧ c ≤ ψ x) ∧
      (n:ℝ) ≤ 2*r*(c*(A/2)^2) := by
  let c := ψ n / 2
  have hc' : 0 < c := half_pos (hp _)
  have he : ∀ᶠ x in 𝓝 (n:ℝ), c < ψ x :=
    hc.continuousAt.eventually (lt_mem_nhds (half_lt_self (hp _)))
  obtain ⟨δ,hδ,hnear⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  let m := (1/2:ℝ)^n
  have hm : 0 < m := by unfold m; positivity
  let r := min (min δ (1/2)) (c*m^2 / (2*((n:ℝ)+1)))
  have hr : 0 < r := by unfold r; positivity
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  let A := m / r
  have hA : 0 < A := div_pos hm hr
  let b : ContDiffBump (n:ℝ) := ⟨r,2*r,hr,by linarith⟩
  let f := fun x => A * b x
  have hi : Integrable f := b.integrable.const_mul A
  refine ⟨r,A,c,f,hr,hA,hc',contDiff_const.mul b.contDiff,hi,
    fun _ => mul_nonneg hA.le b.nonneg,?_,?_,?_,?_⟩
  · intro x hx
    have hx' : b.rOut ≤ dist x (n:ℝ) := by
      change 2*r ≤ _
      rw [Real.dist_eq]
      linarith [neg_le_abs (x - (n:ℝ))]
    simp [f,b.zero_of_le_dist hx']
  · let S := Icc ((n:ℝ)-2*r) (n+2*r)
    have hz (x : ℝ) (hx : x ∉ S) : f x = 0 := by
      have h : b.rOut ≤ dist x (n:ℝ) := by
        change 2*r ≤ _
        rw [Real.dist_eq]
        by_contra! h
        obtain ⟨hl,hu⟩ := abs_lt.mp h
        exact hx ⟨by linarith, by linarith⟩
      simp [f,b.zero_of_le_dist h]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    have htop : volume S ≠ ⊤ := measure_Icc_lt_top.ne
    apply (setIntegral_mono_on hi.integrableOn (integrableOn_const (C := A) htop)
      measurableSet_Icc (fun _ _ => mul_le_of_le_one_right hA.le b.le_one)).trans
    rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,max_eq_left (by linarith)]
    change _ * (m / r) ≤ 4 * m
    field_simp
    ring_nf
    exact le_rfl
  · intro x hx
    have h : dist x (n:ℝ) ≤ r := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact ⟨by simp [f,b.one_of_mem_closedBall h], (show c < ψ x from
      hnear (show x ∈ closedBall (n:ℝ) δ from h.trans hrδ)).le⟩
  · have h : r ≤ c*m^2 / (2*((n:ℝ)+1)) := min_le_right _ _
    have ht := (le_div_iff₀ (by positivity)).mp h
    change (n:ℝ) ≤ 2*r*(c*(m/r/2)^2)
    field_simp
    nlinarith

lemma make_train (ψ : ℝ → ℝ) (hc : Continuous ψ) (hp : ∀ x, 0 < ψ x) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ Integrable u ∧ (∀ x, 0 ≤ u x) ∧
      ∀ n : ℕ, ∃ r A c : ℝ, 0 < r ∧ 0 < A ∧ 0 < c ∧
        (∀ x ∈ Icc (n-r) (n+r), A ≤ u x ∧ c ≤ ψ x) ∧
        (n:ℝ) ≤ 2*r*(c*(A/2)^2) := by
  choose r A c f hr hA hc' hd hi hpos hz hmass hplateau hlarge using spike ψ hc hp
  let u := fun x => ∑' n, f n x
  have trunc (x : ℝ) (N : ℕ) (hN : x+1 < N) : u x = ∑ n ∈ Finset.range N, f n x := by
    apply tsum_eq_sum
    intro n hn
    have h : N ≤ n := Nat.le_of_not_gt (mt Finset.mem_range.mpr hn)
    exact hz n x (hN.trans_le (by exact_mod_cast h))
  have hs (x : ℝ) : Summable (fun n => f n x) := by
    obtain ⟨N,hN⟩ := exists_nat_gt (x+1)
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    have h : N ≤ n := Nat.le_of_not_gt (mt Finset.mem_range.mpr hn)
    exact hz n x (hN.trans_le (by exact_mod_cast h))
  have hu : ContDiff ℝ ∞ u := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨N,hN⟩ := exists_nat_gt (x+1)
    have h : ContDiff ℝ ∞ (fun t => ∑ n ∈ Finset.range N, f n t) :=
      ContDiff.sum (fun i _ => hd i)
    apply h.contDiffAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show x < (N:ℝ)-1 by linarith)] with y hy
    exact trunc y N (by linarith)
  have nn (x : ℝ) : 0 ≤ u x := tsum_nonneg fun n => hpos n x
  refine ⟨u,hu,?_,nn,?_⟩
  · refine ⟨hu.continuous.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall nn)]
    have he (x : ℝ) : ENNReal.ofReal (u x) = ∑' n, ENNReal.ofReal (f n x) :=
      ENNReal.ofReal_tsum_of_nonneg (fun n => hpos n x) (hs x)
    simp_rw [he]
    rw [lintegral_tsum (fun n => ((hd n).continuous.measurable.ennreal_ofReal).aemeasurable)]
    have eg (n : ℕ) : ∫⁻ x, ENNReal.ofReal (f n x) =
        ENNReal.ofReal (∫ x, f n x) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Filter.Eventually.of_forall (hpos n))).symm
    have hnn (n : ℕ) : 0 ≤ ∫ x, f n x := integral_nonneg (hpos n)
    have hsum : Summable (fun n => ∫ x, f n x) :=
      Summable.of_nonneg_of_le hnn hmass
        ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 4)
    simp_rw [eg]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_lt_top
  · intro n
    refine ⟨r n, A n, c n, hr n, hA n, hc' n, ?_, hlarge n⟩
    intro x hx
    obtain ⟨ha,hc₁⟩ := hplateau n x hx
    exact ⟨ha ▸ (hs x).le_tsum n (fun i _ => hpos i x),hc₁⟩

lemma split_square (ψ : ℝ → ℝ) (D : Blocks)
    (hi : ∀ p q, Integrable (fun x => ψ x * D p x * D q x)) (n : ℕ) :
    Integrable (fun x => ψ x * (low D n x)^2) ∧
    (∫ x, ψ x * (low D n x)^2) = nearSum ψ D n + farSum ψ D n := by
  have he (x : ℝ) : ψ x * (low D n x)^2 =
      ∑ p ∈ Finset.range n, ∑ q ∈ Finset.range n, ψ x * D p x * D q x := by
    simp only [low, pow_two, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [he]
  have h (p : ℕ) : Integrable (fun x => ∑ q ∈ Finset.range n, ψ x * D p x * D q x) :=
    integrable_finsetSum _ (fun q _ => hi p q)
  refine ⟨integrable_finsetSum _ (fun p _ => h p), ?_⟩
  rw [integral_finsetSum _ (fun p _ => h p),nearSum,farSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_finsetSum _ (fun q _ => hi p q),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  split <;> simp

end Lozio

open Lozio in
theorem OMA.solution : type_of% @OMA.S_mo_432248.main := by
  intro ψ hc hp
  obtain ⟨u,hu,hi,hn,hs⟩ := make_train ψ hc hp
  refine ⟨u,hu,hi,hn,?_⟩
  rintro D hlim hprod ⟨B,hB⟩
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨n,hN⟩ := exists_nat_gt (M+B)
  obtain ⟨r,A,c,hr,hA,hc',hplat,hlarge⟩ := hs n
  let S := Icc ((n:ℝ)-r) (n+r)
  have he := Metric.tendstoUniformlyOn_iff.mp
    (hlim ((n:ℝ)-r) (n+r)) (A/2) (half_pos hA)
  filter_upwards [he] with N hclose
  obtain ⟨hI,hE⟩ := split_square ψ D hprod N
  have lower (x : ℝ) (hx : x ∈ S) : c*(A/2)^2 ≤ ψ x * (low D N x)^2 := by
    obtain ⟨h1,h2⟩ := hplat x hx
    have h3 := hclose x hx
    rw [Real.dist_eq, abs_lt] at h3
    have h4 : A/2 ≤ low D N x := by linarith
    have hpos := hp x
    gcongr
  have hbound := setIntegral_ge_of_const_le (μ := volume)
    measurableSet_Icc measure_Icc_lt_top.ne lower hI.integrableOn
  rw [smul_eq_mul,Real.volume_real_Icc, max_eq_left (by linarith),
    show (n:ℝ)+r-(n-r) = 2*r by ring] at hbound
  have htotal := hbound.trans (setIntegral_le_integral hI
    (Filter.Eventually.of_forall (fun x => mul_nonneg (hp x).le (sq_nonneg _))))
  rw [hE] at htotal
  have hb : farSum ψ D N ≤ B := hB (Set.mem_range_self N)
  linarith
