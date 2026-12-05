import OMAReductions.R_wp_zauner_s_conjecture_R1

open Complex OMA.S_wp_zauner_s_conjecture
open scoped BigOperators ComplexConjugate

private lemma displace_char {d : ℕ} [NeZero d] (j k : ZMod d) (v : ZMod d → ℂ)
    (n : ZMod d) :
    displace d j k v n = ZMod.stdAddChar (j * (n - k)) * v (n - k) := by
  simp only [displace, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

private lemma char_conj {d : ℕ} [NeZero d] (x : ZMod d) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

private lemma covariance {d : ℕ} [NeZero d] (v : ZMod d → ℂ) (a b : ZMod d × ZMod d) :
    ‖herm d (displace d a.1 a.2 v) (displace d b.1 b.2 v)‖ =
      ‖herm d v (displace d (b.1 - a.1) (b.2 - a.2) v)‖ := by
  let phase := ZMod.stdAddChar (-(a.1 * (b.2 - a.2)))
  have hphase : ‖phase‖ = 1 := Circle.norm_coe _
  have eq : herm d (displace d a.1 a.2 v) (displace d b.1 b.2 v) =
      phase * herm d v (displace d (b.1 - a.1) (b.2 - a.2) v) := by
    simp only [herm, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight a.2) _ _ ?_
    intro n
    change _ = phase * (conj (v (n - a.2)) *
      displace d (b.1 - a.1) (b.2 - a.2) v (n - a.2))
    have e : n - a.2 - (b.2 - a.2) = n - b.2 := by abel
    simp only [displace_char, map_mul, char_conj, e, phase]
    calc
      _ = ZMod.stdAddChar (-(a.1 * (n - a.2)) + b.1 * (n - b.2)) *
            (conj (v (n - a.2)) * v (n - b.2)) := by
        rw [AddChar.map_add_eq_mul]
        ring
      _ = _ := by
        have ef : -(a.1 * (n-a.2)) + b.1 * (n-b.2) =
            -(a.1 * (b.2-a.2)) + (b.1-a.1)*(n-b.2) := by ring
        rw [ef, AddChar.map_add_eq_mul]
        ring
  rw [eq, norm_mul, hphase, one_mul]

private lemma sum_two (f : ZMod 2 → ℂ) : (∑ i, f i) = f 0 + f 1 := by
  exact Fin.sum_univ_two f

private lemma char_one_two : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one'' (by decide)]
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  convert Complex.exp_pi_mul_I using 1
  ring

private lemma two_fiducial : ∃ v : ZMod 2 → ℂ, herm 2 v v = 1 ∧
    ∀ c : ZMod 2 × ZMod 2, c ≠ (0, 0) →
      ‖herm 2 v (displace 2 c.1 c.2 v)‖ ^ 2 = 1 / ((2 : ℝ) + 1) := by
  let s : ℝ := Real.sqrt 3
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs3 : s < 3 := by nlinarith
  let u : ℝ := Real.sqrt ((3+s)/6)
  let w : ℝ := Real.sqrt ((3-s)/12)
  have hu : u ^ 2 = (3+s)/6 := Real.sq_sqrt (by linarith)
  have hw : w ^ 2 = (3-s)/12 := Real.sq_sqrt (by linarith)
  have huw : u ^ 2 * w ^ 2 = 1/12 := by rw [hu, hw]; nlinarith
  let v : ZMod 2 → ℂ := fun i => if i = 0 then (u : ℂ) else ⟨w, w⟩
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  have hcase : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  refine ⟨v, ?_, ?_⟩
  · rw [herm, sum_two]
    apply Complex.ext
    · simp [v, h1, Complex.mul_re]
      nlinarith [hu, hw]
    · simp [v, h1, Complex.mul_im]
  · rintro ⟨j,k⟩ hc
    rcases hcase j with rfl | rfl <;> rcases hcase k with rfl | rfl
    · exact (hc rfl).elim
    all_goals
      simp only [herm, sum_two, displace_char, zero_mul, mul_zero, one_mul, sub_zero,
        sub_self, h01, AddChar.map_zero_eq_one, char_one_two, v, if_true, if_neg h1,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    · calc
        _ = 4 * (u^2*w^2) := by ring
        _ = _ := by rw [huw]; norm_num
    · calc
        _ = (u^2-2*w^2)^2 := by ring
        _ = (s/3)^2 := by rw [hu,hw]; ring
        _ = _ := by nlinarith [hs]
    · calc
        _ = 4 * (u^2*w^2) := by ring
        _ = _ := by rw [huw]; norm_num

theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R1.H1 := by
  intro h d hd _
  have hsingle : ∃ v : ZMod d → ℂ, herm d v v = 1 ∧
      ∀ c : ZMod d × ZMod d, c ≠ (0, 0) →
        ‖herm d v (displace d c.1 c.2 v)‖ ^ 2 = 1 / ((d : ℝ) + 1) := by
    rcases eq_or_lt_of_le hd with rfl | hh
    · exact two_fiducial
    · exact h d hh
  obtain ⟨v, hv, hs⟩ := hsingle
  refine ⟨v, hv, fun a b hab => ?_⟩
  rw [covariance]
  exact hs (b.1 - a.1, b.2 - a.2) fun hh =>
    hab <| Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hh)).symm
      (sub_eq_zero.mp (congrArg Prod.snd hh)).symm
