import FormalConjectures.ErdosProblems.«1047»
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace OMA.E1047

open Set Metric Polynomial

private noncomputable def P : ℂ[X] := X * (X ^ 5 - 1)
private lemma evalP (z : ℂ) : P.eval z = z * (z ^ 5 - 1) := by simp [P]
private lemma normP (z : ℂ) : ‖P.eval z‖ = ‖z‖ * ‖z ^ 5 - 1‖ := by rw [evalP, norm_mul]

private noncomputable def r : ℝ := (6 : ℝ) ^ (-(1 : ℝ) / 5)
private lemma r_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
private lemma r_pow : r ^ 5 = 1 / 6 := by unfold r; rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (6 : ℝ))]; norm_num [Real.rpow_neg_one]
private lemma r_lt1 : r < 1 := by_contra fun h => by have := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) (not_lt.1 h) 5; norm_num [r_pow] at this

private def S : Set ℂ := {z | ‖P.eval z‖ < 5 * r / 6}

private lemma avoids {z : ℂ} (hz : z ∈ S) : ‖z‖ ≠ r := fun he => by
  have h := norm_sub_norm_le (1 : ℂ) (z ^ 5); rw [norm_one, norm_pow, norm_sub_rev] at h
  rw [he, r_pow] at h; change ‖P.eval z‖ < 5 * r / 6 at hz; rw [normP, he] at hz
  linarith [mul_le_mul_of_nonneg_left h r_pos.le]

private lemma has_root {z : ℂ} (hz : z ∈ S) : ∃ w ∈ connectedComponentIn S z, P.eval w = 0 := by
  let T := connectedComponentIn S z; let D := ball (0 : ℂ) (5 * r / 6)
  have hD (w : ℂ) : P.eval w ∈ D ↔ w ∈ S := by change dist (P.eval w) 0 < _ ↔ ‖P.eval w‖ < _; rw [dist_zero_right]
  have hzT : z ∈ T := mem_connectedComponentIn hz
  have hopen : IsOpenMap P.eval := (AnalyticOnNhd.eval_polynomial P).is_constant_or_isOpenMap.resolve_left fun ⟨_, hc⟩ => by
    have := (hc 0).trans (hc 2).symm; norm_num [evalP] at this
  have hpre : IsPreconnected (closure T ∩ S) := isPreconnected_connectedComponentIn.subset_closure
    (fun _ ht => ⟨subset_closure ht, connectedComponentIn_subset _ _ ht⟩) inter_subset_left
  refine ((convex_ball (0 : ℂ) _).isPreconnected.subset_of_closure_inter_subset
    (hopen T (isOpen_lt P.continuous.norm continuous_const).connectedComponentIn) ⟨P.eval z, (hD z).2 hz, ⟨z, hzT, rfl⟩⟩ ?_) (mem_ball_self (by linarith [r_pos]))
  rw [P.isClosedMap_eval.closure_image_eq_of_continuous P.continuous]
  rintro _ ⟨⟨w, hw, rfl⟩, hwD⟩; exact ⟨w, hpre.subset_connectedComponentIn ⟨subset_closure hzT, hz⟩ inter_subset_right ⟨hw, (hD w).1 hwD⟩, rfl⟩

private lemma same_side {z w : ℂ} (hw : w ∈ connectedComponentIn S z) : ‖w‖ < r ↔ ‖z‖ < r := by
  let T := connectedComponentIn S z
  have hz : z ∈ T := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)
  have stay {a b : ℂ} (ha : a ∈ T) (hb : b ∈ T) (hlt : ‖a‖ < r) : ‖b‖ < r :=
    isPreconnected_connectedComponentIn.gt_of_ne continuous_norm.continuousOn (fun _ h => avoids (connectedComponentIn_subset _ _ h)) ⟨a, ha, hlt⟩ hb
  exact ⟨stay hw hz, stay hz hw⟩

private def R5 : Set ℂ := {z | z ^ 5 = 1}
private lemma R5_eq : R5 = (nthRootsFinset 5 (1 : ℂ) : Set ℂ) := by ext z; exact (mem_nthRootsFinset (by norm_num : 0 < 5) (1 : ℂ)).symm
private lemma R5_fin : R5.Finite := R5_eq ▸ Finset.finite_toSet _
private lemma norm5 {z : ℂ} (hz : z ^ 5 = 1) : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by norm_num)

private lemma same_outer {z w : ℂ} (hz : z ^ 5 = 1) (hw : w ^ 5 = 1) (hwT : w ∈ connectedComponentIn S z) : z = w := by
  let T := connectedComponentIn S z; have hzT : z ∈ T := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hwT⟩)
  have hslit v (hv : v ∈ T) : v ^ 5 ∈ Complex.slitPlane := by
    have hvS := connectedComponentIn_subset S z hv
    have hv' : r < ‖v‖ := lt_of_le_of_ne (le_of_not_gt fun hvlt => (not_lt_of_ge r_lt1.le) (norm5 hz ▸ (same_side hv).1 hvlt)) (avoids hvS).symm
    have hd : ‖v ^ 5 - 1‖ < 5 / 6 := by_contra fun h => by
      change ‖P.eval v‖ < 5 * r / 6 at hvS; rw [normP] at hvS
      linarith [mul_le_mul hv'.le (not_lt.1 h) (by norm_num : 0 ≤ (5 : ℝ) / 6) (norm_nonneg v)]
    simpa [show 1 + (v ^ 5 - 1) = v ^ 5 by ring] using Complex.mem_slitPlane_of_norm_lt_one (hd.trans (by norm_num))
  let fr (v : ℂ) := v ^ ((5 : ℂ)⁻¹); let dir (v : ℂ) := v / fr (v ^ 5)
  have hfr (v : ℂ) : (fr v) ^ 5 = v := by simp [fr]
  have hne v (hv : v ∈ T) : fr (v ^ 5) ≠ 0 := fun he => by
    have h := hfr (v ^ 5); simp only [he, zero_pow (by decide : (5 : ℕ) ≠ 0)] at h; exact Complex.slitPlane_ne_zero (hslit v hv) h.symm
  have hcont : ContinuousOn dir T := continuous_id.continuousOn.div (fun v hv =>
    ((continuousAt_cpow_const (hslit v hv)).comp' (f := fun x : ℂ => x ^ (5 : ℕ)) (by fun_prop)).continuousWithinAt) hne
  have hsub : dir '' T ⊆ R5 := by rintro _ ⟨v, hv, rfl⟩; change (v / fr (v ^ 5)) ^ 5 = 1; rw [div_pow, hfr]; exact div_self (Complex.slitPlane_ne_zero (hslit v hv))
  have hs : (dir '' T).Subsingleton := fun a ha b hb => by_contra fun hab =>
    (R5_fin.subset hsub).not_infinite ((isPreconnected_connectedComponentIn.image _ hcont).infinite_of_nontrivial ⟨a, ha, b, hb, hab⟩)
  simpa [dir, fr, hz, hw] using hs (mem_image_of_mem dir hzT) (mem_image_of_mem dir hwT)

private lemma root_S {z : ℂ} (hz : z ∈ insert 0 R5) : z ∈ S := by
  have h : P.eval z = 0 := (mem_insert_iff.1 hz).elim (fun h => by simp [h, evalP]) fun h => by change z ^ 5 = 1 at h; simp [evalP, h]
  change ‖P.eval z‖ < 5 * r / 6; rw [h, norm_zero]; linarith [r_pos]

private lemma crit_cl {ζ : ℂ} (hζ : ζ ^ 5 = 1) : (r : ℂ) * ζ ∈ closure (connectedComponentIn S 0) := by
  let ray (t : ℝ) : ℂ := (t : ℂ) * ζ
  have hc : Continuous ray := Complex.continuous_ofReal.mul_const ζ
  have hsub : ray '' Ico 0 r ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    have htp : t ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 (ht.2.trans r_lt1).le 5
    change ‖P.eval ((t : ℂ) * ζ)‖ < 5 * r / 6
    rw [normP, norm_mul, norm5 hζ, mul_one, mul_pow, hζ, mul_one]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.2 htp)]
    have hgap : 0 < (r - t) ^ 2 * (t ^ 4 + 2 * r * t ^ 3 + 3 * r ^ 2 * t ^ 2 + 4 * r ^ 3 * t + 5 * r ^ 4) := by
      have := r_pos; have := sub_pos.2 ht.2; have := ht.1; positivity
    have heq : 5 * r / 6 - (t - t ^ 6) = (r - t) ^ 2 * (t ^ 4 + 2 * r * t ^ 3 + 3 * r ^ 2 * t ^ 2 + 4 * r ^ 3 * t + 5 * r ^ 4) := by
      linear_combination (6 * t - 5 * r) * r_pow
    linarith
  exact closure_mono ((isPreconnected_Ico.image ray hc.continuousOn).subset_connectedComponentIn ⟨0, ⟨le_rfl, r_pos⟩, by simp [ray]⟩ hsub)
    (mem_closure_image hc.continuousAt (by rw [closure_Ico r_pos.ne]; exact right_mem_Icc.2 r_pos.le))

end OMA.E1047

open Set Polynomial OMA.E1047 in
theorem OMA.solution : type_of% @Erdos1047.erdos_1047.variants.referee := by
  rw [show 5 * (6 : ℝ) ^ (-(6 : ℝ) / 5) = 5 * r / 6 by
    rw [show -(6 : ℝ) / 5 = -(1 : ℝ) / 5 + (-1) by norm_num, Real.rpow_add (by norm_num : 0 < (6 : ℝ)), Real.rpow_neg_one]; unfold r; ring]
  change (Erdos1047.componentsIn S).ncard = 6 ∧ ∃ t ∈ Erdos1047.componentsIn S, ¬ Convex ℝ t
  refine ⟨?_, connectedComponentIn S 0, ⟨0, root_S (by simp), rfl⟩, ?_⟩
  · have himg : Erdos1047.componentsIn S = connectedComponentIn S '' insert 0 R5 := by
      ext T; refine ⟨fun ⟨z, hz, e⟩ => ?_, fun ⟨w, hw, e⟩ => ⟨w, root_S hw, e.symm⟩⟩
      obtain ⟨w, hw, hp⟩ := has_root hz; rw [evalP, mul_eq_zero, sub_eq_zero] at hp
      exact ⟨w, mem_insert_iff.2 hp, (connectedComponentIn_eq hw).symm.trans e.symm⟩
    have hinj : InjOn (connectedComponentIn S) (insert 0 R5) := fun z hz w hw he => by
      have hwT : w ∈ connectedComponentIn S z := he ▸ mem_connectedComponentIn (root_S hw)
      have hside := same_side hwT
      rcases mem_insert_iff.1 hz with rfl | hz <;> rcases mem_insert_iff.1 hw with rfl | hw
      · rfl
      · have := hside.2 (by simpa using r_pos); rw [norm5 hw] at this; linarith [r_lt1]
      · have := hside.1 (by simpa using r_pos); rw [norm5 hz] at this; linarith [r_lt1]
      · exact same_outer hz hw hwT
    rw [himg, hinj.ncard_image, ncard_insert_of_notMem (by simp [R5]) R5_fin, R5_eq, ncard_coe_finset,
      (Complex.isPrimitiveRoot_exp 5 (by norm_num)).card_nthRootsFinset]
  · let ζ : ℂ := Complex.exp ((↑(4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)
    have hζ : ζ ^ 5 = 1 := by dsimp [ζ]; rw [← Complex.exp_nat_mul]; convert Complex.exp_nat_mul_two_pi_mul_I 2 using 2; push_cast; ring
    let η : ℂ := (starRingEnd ℂ) ζ
    have hη : η ^ 5 = 1 := by change ((starRingEnd ℂ) ζ) ^ 5 = 1; rw [← map_pow, hζ, map_one]
    let c := Real.cos (Real.pi / 5)
    have hrec : ζ.re = -c := by dsimp [ζ, c]; rw [Complex.exp_ofReal_mul_I_re, show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
    have hc : (4 : ℝ) / 5 < c := by
      dsimp [c]; rw [Real.cos_pi_div_five]
      have : (11 : ℝ) / 5 < Real.sqrt 5 := by rw [Real.lt_sqrt] <;> norm_num
      linarith
    have hc6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hc.le 6; norm_num at hc6
    intro hconv
    have hmid := hconv.closure (crit_cl hζ) (crit_cl hη) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    have hmean : (1 / 2 : ℝ) • ((r : ℂ) * ζ) + (1 / 2 : ℝ) • ((r : ℂ) * η) = ((-(r * c) : ℝ) : ℂ) :=
      Complex.ext (by simp [η, Complex.mul_re, hrec]; ring) (by simp [η, Complex.mul_im])
    rw [hmean] at hmid
    have hmem := closure_minimal ((connectedComponentIn_subset S 0).trans fun _ hw => (show ‖P.eval _‖ < _ from hw).le)
      (isClosed_le P.continuous.norm continuous_const) hmid
    change ‖P.eval ((-(r * c) : ℝ) : ℂ)‖ ≤ 5 * r / 6 at hmem
    have hrc : 0 ≤ r * c := mul_nonneg r_pos.le (by linarith)
    rw [normP] at hmem
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmem
    rw [abs_neg, abs_of_nonneg hrc, show (-(r * c)) ^ 5 - 1 = -((r * c) ^ 5 + 1) by ring, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (r * c) ^ 5 + 1), mul_pow, r_pow] at hmem
    nlinarith only [mul_lt_mul_of_pos_left (show (5 : ℝ) / 6 < c * ((1 / 6) * c ^ 5 + 1) by nlinarith only [hc, hc6]) r_pos, hmem]
