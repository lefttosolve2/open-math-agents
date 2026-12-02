import OMAStatements.S_mo_199456
import Mathlib
namespace OMA.S_mo_199456
open Finset

noncomputable def G (n : ℕ) (s : Finset (Fin n)) : EuclideanSpace ℂ (Fin n) → ℂ :=
  fun z => ∏ j ∈ s, z j

lemma G_diff (n : ℕ) (s : Finset (Fin n)) : Differentiable ℂ (G n s) := by
  induction s using Finset.induction_on with
  | empty =>
    have : G n ∅ = fun _ => (1:ℂ) := by funext z; simp [G]
    rw [this]; exact differentiable_const (1:ℂ)
  | insert a s ha ih =>
    have : G n (insert a s) = fun z => z a * G n s z := by
      funext z; simp [G, Finset.prod_insert ha]
    rw [this]
    exact (((EuclideanSpace.proj a : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).differentiable)).mul ih

lemma pd_G (n : ℕ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
    pd n i (G n s) = G n (s.erase i) := by
  ext z
  unfold pd
  have h1 : HasDerivAt (fun t : ℂ => G n s (z + t • EuclideanSpace.single i (1:ℂ)))
      (fderiv ℂ (G n s) z (EuclideanSpace.single i 1)) 0 := by
    have h := ((G_diff n s) (z + (0:ℂ) • EuclideanSpace.single i (1:ℂ))).hasFDerivAt.comp_hasDerivAt (0:ℂ)
      (((hasDerivAt_id (0:ℂ)).smul_const (EuclideanSpace.single i (1:ℂ))).const_add z)
    simp only [one_smul, zero_smul, add_zero] at h
    exact h
  have hfun : (fun t : ℂ => G n s (z + t • EuclideanSpace.single i (1:ℂ)))
      = fun t => (z i + t) * G n (s.erase i) z := by
    funext t
    unfold G
    rw [← Finset.mul_prod_erase s _ hi]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro j hj
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [EuclideanSpace.single_apply, this]
  rw [hfun] at h1
  have h2 : HasDerivAt (fun t : ℂ => (z i + t) * G n (s.erase i) z) (G n (s.erase i) z) 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_add (z i)).mul_const (G n (s.erase i) z))
  exact (h1.unique h2)

lemma fold_G (n : ℕ) (t : Finset (Fin n)) : ∀ l : List (Fin n), l.Nodup →
    l.foldr (fun i h => (pd n i)^[if i ∈ t then 1 else 0] h) (G n t) = G n (t \ l.toFinset) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    have ha : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' := (List.nodup_cons.mp hl).2
    simp only [List.foldr_cons]
    rw [ih hl']
    by_cases hat : a ∈ t
    · simp only [hat, if_true, Function.iterate_one]
      have : a ∈ t \ l.toFinset := by simp [hat, ha]
      rw [pd_G n _ a this]
      congr 1
      ext x; simp; tauto
    · simp only [hat, if_false, Function.iterate_zero, id]
      congr 1
      ext x; simp; intro hx hxl hxa; subst hxa; exact hat hx

lemma mpd_G (n : ℕ) (t : Finset (Fin n)) :
    mpd n (fun i => if i ∈ t then 1 else 0) (G n t) 0 = 1 := by
  unfold mpd
  rw [fold_G n t _ (List.nodup_finRange n)]
  have : t \ (List.finRange n).toFinset = ∅ := by
    ext x; simp
  rw [this]; simp [G]

lemma supG_le (n : ℕ) (t : Finset (Fin n)) (B : ℝ)
    (hB : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, ‖G n t z‖ ≤ B) :
    sSup ((fun z => ‖G n t z‖) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) ≤ B := by
  apply csSup_le
  · exact ⟨_, ⟨0, by simp, rfl⟩⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hB z hz

lemma sq_sum_le (n : ℕ) (z : EuclideanSpace ℂ (Fin n))
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ∑ j, ‖z j‖ ^ 2 ≤ 1 := by
  have h := EuclideanSpace.norm_eq z
  have h2 : ‖z‖ ≤ 1 := by simpa using hz
  have h3 : ‖z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
  rw [← h3]
  nlinarith [norm_nonneg z]

lemma amgm (n : ℕ) (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n))
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖G n Finset.univ z‖ ≤ (1 / Real.sqrt n) ^ n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : n ≠ 0 := by omega
  have hs := sq_sum_le n z hz
  set w : ℝ := (n:ℝ)⁻¹ with hw
  have hwsum : ∑ _j : Fin n, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hw]
    exact mul_inv_cancel₀ hn'.ne'
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
    (fun _ => w) (fun j => ‖z j‖ ^ 2) (fun _ _ => by positivity) hwsum
    (fun j _ => by positivity)
  have hsum : ∑ j : Fin n, w * ‖z j‖ ^ 2 ≤ w := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ w by positivity)
    linarith
  have h' : ∏ j : Fin n, (‖z j‖ ^ 2) ^ w ≤ w := h.trans hsum
  have hp : (0:ℝ) ≤ ∏ j : Fin n, (‖z j‖ ^ 2) ^ w :=
    Finset.prod_nonneg (fun j _ => by positivity)
  have h4 : (∏ j : Fin n, (‖z j‖ ^ 2) ^ w) ^ n ≤ w ^ n := pow_le_pow_left₀ hp h' n
  have h5 : ∀ j : Fin n, ((‖z j‖ ^ 2) ^ w) ^ n = ‖z j‖ ^ 2 := by
    intro j
    rw [hw]
    exact Real.rpow_inv_natCast_pow (by positivity) hn0
  rw [← Finset.prod_pow] at h4
  simp only [h5] at h4
  have h6 : ‖G n Finset.univ z‖ ^ 2 ≤ ((1 / Real.sqrt n) ^ n) ^ 2 := by
    have e1 : ‖G n Finset.univ z‖ ^ 2 = ∏ j, ‖z j‖ ^ 2 := by
      unfold G; rw [norm_prod, Finset.prod_pow]
    have e2 : ((1 / Real.sqrt n) ^ n) ^ 2 = w ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, div_pow, Real.sq_sqrt hn'.le, one_pow, hw, one_div]
    rw [e1, e2]
    exact h4
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h6

theorem sol (n : ℕ) (hn : 1 ≤ n) (C : ℝ)
    (H : ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
      (∃ U : Set (EuclideanSpace ℂ (Fin n)), IsOpen U ∧
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ U ∧ DifferentiableOn ℂ f U) →
      ∀ α : Fin n → ℕ,
        ‖mpd n α f 0‖ / (∏ i, ((α i).factorial : ℝ)) ≤
          C ^ (∑ i, α i : ℕ) *
            sSup ((fun z => ‖f z‖) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1)) :
    Real.sqrt n ≤ C := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hdiff : ∀ t, ∃ U : Set (EuclideanSpace ℂ (Fin n)), IsOpen U ∧
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ U ∧ DifferentiableOn ℂ (G n t) U :=
    fun t => ⟨Set.univ, isOpen_univ, Set.subset_univ _, (G_diff n t).differentiableOn⟩
  -- C > 0
  let i0 : Fin n := ⟨0, hn⟩
  have H1 := H (G n {i0}) (hdiff _) (fun i => if i ∈ ({i0} : Finset (Fin n)) then 1 else 0)
  rw [mpd_G] at H1
  have hfac : ∏ i : Fin n, (((if i ∈ ({i0} : Finset (Fin n)) then 1 else 0 : ℕ)).factorial : ℝ) = 1 := by
    apply Finset.prod_eq_one; intro i _; split_ifs <;> simp
  have hsum : ∑ i : Fin n, (if i ∈ ({i0} : Finset (Fin n)) then 1 else 0 : ℕ) = 1 := by
    simp
  rw [hfac, hsum] at H1
  have hS1 : sSup ((fun z => ‖G n {i0} z‖) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) ≤ 1 := by
    apply supG_le
    intro z hz
    have h2 : ‖z‖ ≤ 1 := by simpa using hz
    have : ‖z i0‖ ≤ ‖z‖ := PiLp.norm_apply_le z i0
    simpa [G] using this.trans h2
  have hS0 : 0 ≤ sSup ((fun z => ‖G n {i0} z‖) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)
  have hCpos : 0 < C := by
    by_contra hc
    push_neg at hc
    simp only [pow_one, one_div, Nat.cast_one, div_one, norm_one] at H1
    nlinarith
  -- main
  have H2 := H (G n Finset.univ) (hdiff _) (fun i => if i ∈ (Finset.univ : Finset (Fin n)) then 1 else 0)
  rw [mpd_G] at H2
  simp only [Finset.mem_univ, if_true, Nat.factorial_one, Nat.cast_one, Finset.prod_const_one,
    div_one, norm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at H2
  have hS := supG_le n _ _ (amgm n hn)
  have hCn : 1 ≤ C ^ n * (1 / Real.sqrt n) ^ n :=
    H2.trans (mul_le_mul_of_nonneg_left hS (by positivity))
  rw [← mul_pow] at hCn
  have : 1 ≤ C * (1 / Real.sqrt n) := by
    by_contra hlt; push_neg at hlt
    have := pow_lt_one₀ (mul_nonneg hCpos.le (by positivity)) hlt (by omega : n ≠ 0)
    linarith
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  rw [mul_one_div, le_div_iff₀ hs] at this
  linarith

end OMA.S_mo_199456

theorem OMA.solution : type_of% @OMA.S_mo_199456.main := fun n hn C H => OMA.S_mo_199456.sol n hn C H
