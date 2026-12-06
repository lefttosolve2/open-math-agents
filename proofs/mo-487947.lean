import OMAStatements.S_mo_487947
import Mathlib

namespace OMA.MO487947

open Filter Topology OMA.S_mo_487947

/-- The frequencies come in pairs `N k`, `N k + 1`. -/
def Nk (k : ℕ) : ℕ := 2 ^ ((2 * k + 1) ^ 2)

/-- The frequencies. -/
def lam (n : ℕ) : ℕ := Nk (n / 2) + n % 2

/-- The coefficients `+1, -1, +1, -1, ...`. -/
def a (n : ℕ) : ℂ := if n % 2 = 0 then 1 else -1

theorem lam_even (k : ℕ) : lam (2 * k) = Nk k := by
  unfold lam
  rw [Nat.mul_div_cancel_left k two_pos, Nat.mul_mod_right, add_zero]

theorem lam_odd (k : ℕ) : lam (2 * k + 1) = Nk k + 1 := by
  unfold lam
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  rw [h1, h2]

theorem a_even (k : ℕ) : a (2 * k) = 1 := by simp [a]

theorem a_odd (k : ℕ) : a (2 * k + 1) = -1 := by
  unfold a
  rw [if_neg (by omega)]

theorem norm_a (n : ℕ) : ‖a n‖ = 1 := by
  unfold a
  split_ifs <;> simp

theorem Nk_pos (k : ℕ) : 0 < Nk k := by
  unfold Nk
  positivity

theorem Nk_ge (k : ℕ) : 2 ^ k ≤ Nk k := by
  unfold Nk
  exact Nat.pow_le_pow_right two_pos (by nlinarith)

theorem lam_pos (n : ℕ) : 0 < lam n := by
  unfold lam
  have := Nk_pos (n / 2)
  omega

theorem lam_ge (n : ℕ) : 2 ^ (n ^ 2) ≤ lam n := by
  unfold lam Nk
  have h1 : n ≤ 2 * (n / 2) + 1 := by omega
  have h2 : 2 ^ (n ^ 2) ≤ 2 ^ ((2 * (n / 2) + 1) ^ 2) :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left h1 2)
  omega

theorem lam_strictMono : StrictMono lam := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [lam_even, lam_odd]
    omega
  · have h : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [h, lam_even, lam_odd]
    unfold Nk
    have h1 : 2 ^ ((2 * k + 1) ^ 2 + 1) ≤ 2 ^ ((2 * (k + 1) + 1) ^ 2) :=
      Nat.pow_le_pow_right two_pos (by nlinarith)
    have h2 : 1 < 2 ^ ((2 * k + 1) ^ 2) := Nat.one_lt_two_pow (by positivity)
    rw [pow_succ] at h1
    omega

theorem lam_root : Tendsto (fun n : ℕ => ((lam n : ℝ)) ^ (1 / (n : ℝ))) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : ((2:ℝ) ^ n) ^ n ≤ (lam n : ℝ) := by
    have h := lam_ge n
    rw [← pow_mul, ← sq]
    exact_mod_cast h
  have h2 : (((2:ℝ) ^ n) ^ n) ^ ((n:ℝ)⁻¹) = 2 ^ n :=
    Real.pow_rpow_inv_natCast (by positivity) (by omega)
  rw [one_div, ← h2]
  exact Real.rpow_le_rpow (by positivity) h1 (by positivity)

theorem geom_bound (m k : ℕ) (hm : 2 ^ k ≤ m) (δ : ℝ) (hδ : 0 ≤ δ) :
    (m : ℝ) ^ (-δ) ≤ ((2:ℝ) ^ (-δ)) ^ k := by
  have h1 : (2:ℝ) ^ k ≤ m := by exact_mod_cast hm
  calc (m:ℝ) ^ (-δ) ≤ ((2:ℝ) ^ k) ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = ((2:ℝ) ^ (-δ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]

theorem geom_summable (δ : ℝ) (hδ : 0 < δ) : Summable fun k : ℕ => ((2:ℝ) ^ (-δ)) ^ k :=
  summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))

/-- The terms of the Dirichlet series. -/
noncomputable def term (n : ℕ) (s : ℂ) : ℂ := a n * ((lam n : ℂ) ^ (-s))

/-- The paired terms. -/
noncomputable def pair (k : ℕ) (s : ℂ) : ℂ :=
  ((Nk k : ℕ) : ℂ) ^ (-s) - ((Nk k + 1 : ℕ) : ℂ) ^ (-s)

theorem pair_eq (k : ℕ) (s : ℂ) : pair k s = term (2 * k) s + term (2 * k + 1) s := by
  unfold pair term
  rw [a_even, a_odd, lam_even, lam_odd]
  ring

theorem summable_even (s : ℂ) (hs : 0 < s.re) : Summable fun k => term (2 * k) s := by
  refine Summable.of_norm_bounded (geom_summable s.re hs) fun k => ?_
  unfold term
  rw [a_even, lam_even, one_mul, Complex.norm_natCast_cpow_of_pos (Nk_pos k), Complex.neg_re]
  exact geom_bound (Nk k) k (Nk_ge k) s.re hs.le

theorem summable_odd (s : ℂ) (hs : 0 < s.re) : Summable fun k => term (2 * k + 1) s := by
  refine Summable.of_norm_bounded (geom_summable s.re hs) fun k => ?_
  unfold term
  rw [a_odd, lam_odd, norm_mul, norm_neg, norm_one, one_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _), Complex.neg_re]
  exact geom_bound (Nk k + 1) k ((Nk_ge k).trans (Nat.le_succ _)) s.re hs.le

theorem converge (s : ℂ) (hs : 0 < s.re) :
    Tendsto (partialSum a lam s) atTop (𝓝 (∑' k, pair k s)) := by
  have he := summable_even s hs
  have ho := summable_odd s hs
  have h := (HasSum.even_add_odd (f := fun n => term n s) he.hasSum ho.hasSum).tendsto_sum_nat
  have hsum : ∑' k, pair k s = ∑' k, term (2 * k) s + ∑' k, term (2 * k + 1) s := by
    have h1 : ∀ k, pair k s = term (2 * k) s + term (2 * k + 1) s := fun k => pair_eq k s
    simp only [h1]
    exact he.tsum_add ho
  rw [hsum]
  exact h

theorem diverge (s : ℂ) (hs : s.re < 0) :
    ¬ ∃ l, Tendsto (partialSum a lam s) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have h1 : Tendsto (fun N => partialSum a lam s (N + 1) - partialSum a lam s N) atTop
      (𝓝 (l - l)) := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  rw [sub_self] at h1
  have h2 : ∀ N, partialSum a lam s (N + 1) - partialSum a lam s N =
      a N * (lam N : ℂ) ^ (-s) := fun N => by
    unfold partialSum
    rw [Finset.sum_range_succ]
    ring
  simp only [h2] at h1
  have h3 := tendsto_zero_iff_norm_tendsto_zero.mp h1
  have h4 : ∀ N, 1 ≤ ‖a N * (lam N : ℂ) ^ (-s)‖ := fun N => by
    rw [norm_mul, norm_a, one_mul, Complex.norm_natCast_cpow_of_pos (lam_pos N), Complex.neg_re]
    exact Real.one_le_rpow (by exact_mod_cast lam_pos N) (by linarith)
  have h5 := ge_of_tendsto' h3 h4
  linarith

theorem pair_differentiable (k : ℕ) : Differentiable ℂ (pair k) := by
  unfold pair
  exact (differentiable_id.neg.const_cpow
    (Or.inl (Nat.cast_ne_zero.mpr (Nk_pos k).ne'))).sub
    (differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))))

theorem pair_bound (k : ℕ) (s : ℂ) (δ R : ℝ) (hδ : 0 < δ) (hs1 : -1 + δ ≤ s.re)
    (hs2 : ‖s‖ ≤ R) : ‖pair k s‖ ≤ R * ((2:ℝ) ^ (-δ)) ^ k := by
  have hN : (1:ℝ) ≤ Nk k := by exact_mod_cast Nk_pos k
  have hR : 0 ≤ R := (norm_nonneg s).trans hs2
  have hderiv : ∀ x ∈ Set.Ici (Nk k : ℝ), HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s))
      ((-s) * (x : ℂ) ^ (-s - 1)) (Set.Ici (Nk k : ℝ)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith) (Set.mem_Ici.mp hx)
    have h := ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s)
      (Complex.ofReal_mem_slitPlane.mpr hx0)).comp_ofReal
    have h' : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      simpa using h
    exact h'.hasDerivWithinAt
  have hbd : ∀ x ∈ Set.Ici (Nk k : ℝ),
      ‖(-s) * (x : ℂ) ^ (-s - 1)‖ ≤ R * (Nk k : ℝ) ^ (-δ) := by
    intro x hx
    have hxN : (Nk k : ℝ) ≤ x := hx
    have hx0 : 0 < x := by linarith
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    have h1 : x ^ (-s.re - 1) ≤ x ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : x ^ (-δ) ≤ (Nk k : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hxN (by linarith)
    exact mul_le_mul hs2 (h1.trans h2) (Real.rpow_nonneg hx0.le _) hR
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Ici _)
    (Set.self_mem_Ici) (show (Nk k : ℝ) + 1 ∈ Set.Ici (Nk k : ℝ) from by simp)
  have e1 : (((Nk k : ℝ) + 1 : ℝ) : ℂ) = ((Nk k + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  have e2 : (((Nk k : ℝ) : ℝ) : ℂ) = ((Nk k : ℕ) : ℂ) := by
    push_cast
    ring
  simp only [e1, e2, add_sub_cancel_left, norm_one, mul_one] at hmvt
  calc ‖pair k s‖ = ‖((Nk k + 1 : ℕ) : ℂ) ^ (-s) - ((Nk k : ℕ) : ℂ) ^ (-s)‖ := by
        unfold pair
        rw [norm_sub_rev]
    _ ≤ R * (Nk k : ℝ) ^ (-δ) := hmvt
    _ ≤ R * ((2:ℝ) ^ (-δ)) ^ k :=
        mul_le_mul_of_nonneg_left (geom_bound (Nk k) k (Nk_ge k) δ hδ.le) hR

theorem F_diff : DifferentiableOn ℂ (fun s => ∑' k, pair k s) {s : ℂ | -1 < s.re} := by
  intro s0 hs0
  have hs0' : -1 < s0.re := hs0
  have hδpos : 0 < (s0.re + 1) / 2 := by linarith
  have hVopen : IsOpen {s : ℂ | -1 + (s0.re + 1) / 2 < s.re ∧ ‖s‖ < ‖s0‖ + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hmem : s0 ∈ {s : ℂ | -1 + (s0.re + 1) / 2 < s.re ∧ ‖s‖ < ‖s0‖ + 1} :=
    ⟨by linarith, by linarith⟩
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm
    (u := fun k => (‖s0‖ + 1) * ((2:ℝ) ^ (-((s0.re + 1) / 2))) ^ k)
    (F := fun k s => pair k s)
    ((geom_summable _ hδpos).mul_left _)
    (fun k => (pair_differentiable k).differentiableOn) hVopen
    (fun k w hw => pair_bound k w _ (‖s0‖ + 1) hδpos hw.1.le hw.2.le)
  exact (hdiff.differentiableAt (hVopen.mem_nhds hmem)).differentiableWithinAt

end OMA.MO487947

open Filter Topology OMA.S_mo_487947 OMA.MO487947 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487947.main) := by
  intro hmain
  refine hmain a lam 0 lam_pos lam_strictMono lam_root (fun s hs => ⟨_, converge s hs⟩)
    (fun s hs => diverge s hs) ⟨{s : ℂ | -1 < s.re}, fun s => ∑' k, pair k s, ?_, ?_, ?_,
      F_diff, fun s hs => converge s hs⟩
  · exact isOpen_lt continuous_const Complex.continuous_re
  · exact (convex_halfSpace_re_gt (-1)).isConnected ⟨0, by simp⟩
  · refine ⟨fun s hs => ?_, fun h => ?_⟩
    · have h1 : (0:ℝ) < s.re := hs
      show -1 < s.re
      linarith
    · have h1 : ((-(1 / 2) : ℝ) : ℂ) ∈ {s : ℂ | -1 < s.re} := by
        show -1 < ((-(1 / 2) : ℝ) : ℂ).re
        rw [Complex.ofReal_re]
        norm_num
      have h2 : (0:ℝ) < ((-(1 / 2) : ℝ) : ℂ).re := h h1
      rw [Complex.ofReal_re] at h2
      norm_num at h2
