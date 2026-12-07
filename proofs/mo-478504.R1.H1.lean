import OMAReductions.R_mo_478504_R1
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace CartanDisk478504

open Set Metric OMA.S_mo_478504

abbrev disk := ball (0 : ℂ) 1

noncomputable def shift (a z : ℂ) : ℂ := (z - a) / (1 - star a * z)

theorem no_pole {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - star a * z ≠ 0 := by
  have h : ‖star a * z‖ < 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact (lt_irrefl _ h)

theorem shift_analytic {a z : ℂ} (h : 1 - star a * z ≠ 0) : AnalyticAt ℂ (shift a) z := by
  exact (analyticAt_id.sub analyticAt_const).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) h

theorem disk_shift {a : ℂ} (ha : a ∈ disk) : MapsTo (shift a) disk disk := by
  intro z hz
  have ha₁ : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz₁ : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha₂ : Complex.normSq a < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a, sq_nonneg (1 - ‖a‖)]
  have hz₂ : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z, sq_nonneg (1 - ‖z‖)]
  have he : Complex.normSq (1 - star a * z) - Complex.normSq (z - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def]
    ring
  have hlt : Complex.normSq (z - a) < Complex.normSq (1 - star a * z) := by
    nlinarith [mul_pos (sub_pos.mpr ha₂) (sub_pos.mpr hz₂)]
  rw [mem_ball_zero_iff, shift, norm_div, div_lt_one (norm_pos_iff.mpr (no_pole ha₁ hz₁.le))]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hlt
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

theorem shift_inverse {a z : ℂ} (ha : a ∈ disk) (hz : z ∈ disk) : shift (-a) (shift a z) = z := by
  have hneg : -a ∈ disk := by simpa [mem_ball_zero_iff] using ha
  have hd := no_pole (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hz).le
  have hd' := no_pole (mem_ball_zero_iff.mp hneg)
    (mem_ball_zero_iff.mp (disk_shift ha hz)).le
  rw [shift, div_eq_iff hd']
  simp only [star_neg, neg_mul, sub_neg_eq_add, shift]
  apply mul_right_cancel₀ hd
  simp only [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd]
  ring

theorem extend_disk {f g : ℂ → ℂ} (hf : MapsTo f disk disk) (hg : MapsTo g disk disk)
    (af : AnalyticOnNhd ℂ f disk) (ag : AnalyticOnNhd ℂ g disk) (inv : LeftInvOn g f disk) :
    ∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ closure disk ⊆ U ∧
      AnalyticOnNhd ℂ F U ∧ EqOn F f disk := by
  let a := f 0
  have zeroD : (0 : ℂ) ∈ disk := by simp
  have ha : a ∈ disk := hf zeroD
  have hneg : -a ∈ disk := by simpa [mem_ball_zero_iff] using ha
  let p := shift a ∘ f
  let q := g ∘ shift (-a)
  have hp : MapsTo p disk disk := (disk_shift ha).comp hf
  have hq : MapsTo q disk disk := hg.comp (disk_shift hneg)
  have p_zero : p 0 = 0 := by simp [p, a, shift]
  have q_zero : q 0 = 0 := by simpa [q, a, shift] using inv zeroD
  have ap : AnalyticOnNhd ℂ p disk := by
    intro z hz
    exact (shift_analytic (no_pole (mem_ball_zero_iff.mp ha)
      (mem_ball_zero_iff.mp (hf hz)).le)).comp (af z hz)
  have aq : AnalyticOnNhd ℂ q disk := by
    intro z hz
    exact (ag _ (disk_shift hneg hz)).comp
      (shift_analytic (no_pole (mem_ball_zero_iff.mp hneg) (mem_ball_zero_iff.mp hz).le))
  have left : LeftInvOn q p disk := by
    intro z hz
    change g (shift (-a) (shift a (f z))) = z
    rw [shift_inverse ha (hf hz), inv hz]
  have hnorm (z : ℂ) (hz : z ∈ disk) : ‖p z‖ = ‖z‖ := by
    have h₁ := Complex.norm_le_norm_of_mapsTo_ball ap.differentiableOn
      (hp.mono_right ball_subset_closedBall) p_zero (mem_ball_zero_iff.mp hz)
    have h₂ := Complex.norm_le_norm_of_mapsTo_ball aq.differentiableOn
      (hq.mono_right ball_subset_closedBall) q_zero (mem_ball_zero_iff.mp (hp hz))
    rw [left hz] at h₂
    exact le_antisymm h₁ h₂
  let w : ℂ := 1 / 2
  have hw : w ∈ disk := by norm_num [w, mem_ball_zero_iff, norm_div]
  have hw₀ : w ≠ 0 := by norm_num [w]
  have hmax : ‖dslope p 0 w‖ = (1 : ℝ) / 1 := by
    rw [dslope_of_ne _ hw₀, slope_def_module, sub_zero, p_zero, sub_zero, norm_smul,
      norm_inv, hnorm w hw, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀), div_one]
  have hpClosed : MapsTo p disk (closedBall (p 0) 1) := by
    rw [p_zero]
    exact hp.mono_right ball_subset_closedBall
  obtain ⟨C, hC, hlin⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    ap.differentiableOn hpClosed ⟨w, hw, hmax⟩
  have hC₁ : ‖C‖ = 1 := by simpa using hC
  let U := {z : ℂ | 1 - star (-a) * (z * C) ≠ 0}
  let F (z : ℂ) := shift (-a) (z * C)
  refine ⟨U, F, ?_, ?_, ?_, ?_⟩
  · change IsOpen ((fun z : ℂ => 1 - star (-a) * (z * C)) ⁻¹' ({0} : Set ℂ)ᶜ)
    exact isClosed_singleton.isOpen_compl.preimage
      (continuous_const.sub (continuous_const.mul (continuous_id.mul continuous_const)))
  · intro z hz
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (closure_minimal ball_subset_closedBall
      isClosed_closedBall hz)
    exact no_pole (mem_ball_zero_iff.mp hneg) (by rwa [norm_mul, hC₁, mul_one])
  · intro z hz
    change AnalyticAt ℂ (shift (-a) ∘ fun w : ℂ => w * C) z
    have hmul : AnalyticAt ℂ (fun w : ℂ => w * C) z := analyticAt_id.mul analyticAt_const
    exact AnalyticAt.comp (f := fun w : ℂ => w * C) (x := z) (shift_analytic hz) hmul
  · intro z hz
    have he : p z = z * C := by simpa [p_zero, smul_eq_mul] using hlin hz
    change shift (-a) (z * C) = f z
    rw [← he]
    exact shift_inverse ha (hf hz)

theorem in_cartan_one {z : Fin 1 → ℂ} : z ∈ cartanDomain 1 ↔ z 0 ∈ disk := by
  rw [mem_ball_zero_iff]
  simp only [cartanDomain, mem_setOf_eq, cartanForm, Fin.sum_univ_one, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq, norm_mul]
  constructor
  · intro h
    nlinarith [h.2, norm_nonneg (z 0)]
  · intro hz
    have hs : ‖z 0‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z 0), sq_nonneg (1 - ‖z 0‖)]
    exact ⟨by nlinarith [sq_pos_of_pos (sub_pos.mpr hs)], hs⟩

end CartanDisk478504

open Set Metric OMA.S_mo_478504 CartanDisk478504

theorem OMA.solution : OMA.R_mo_478504_R1.H1 := by
  intro φ ⟨hφ, aφ, ψ, hψ, hInv, aψ⟩
  let incl (z : ℂ) : Fin 1 → ℂ := fun _ => z
  let eval (z : Fin 1 → ℂ) := z 0
  have eval_incl (z : ℂ) : eval (incl z) = z := rfl
  have incl_eval (z : Fin 1 → ℂ) : incl (eval z) = z := by
    funext j
    rw [Subsingleton.elim j 0]
  let f := eval ∘ φ ∘ incl
  let g := eval ∘ ψ ∘ incl
  have ai (z : ℂ) : AnalyticAt ℂ incl z := analyticAt_pi_iff.mpr (fun _ => analyticAt_id)
  have ae (z : Fin 1 → ℂ) : AnalyticAt ℂ eval z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z
  have inc (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : incl z ∈ cartanDomain 1 :=
    in_cartan_one.mpr hz
  have hleft : LeftInvOn g f (ball (0 : ℂ) 1) := by
    intro z hz
    change eval (ψ (incl (eval (φ (incl z))))) = z
    rw [incl_eval, hInv.1 (inc z hz), eval_incl]
  obtain ⟨U, F, hU, hclos, hF, hEq⟩ := extend_disk (f := f) (g := g)
    (fun z hz => in_cartan_one.mp (hφ (inc z hz)))
    (fun z hz => in_cartan_one.mp (hψ (inc z hz)))
    (fun z hz => (ae _).comp ((aφ _ (inc z hz)).comp (ai z)))
    (fun z hz => (ae _).comp ((aψ _ (inc z hz)).comp (ai z))) hleft
  have he : Continuous eval := continuous_apply 0
  refine ⟨eval ⁻¹' U, incl ∘ F ∘ eval, hU.preimage he, ?_, ?_, ?_⟩
  · intro z hz
    apply hclos
    exact (show MapsTo eval (cartanDomain 1) disk from fun _ hx => in_cartan_one.mp hx).closure he hz
  · intro z hz
    exact (ai _).comp ((hF _ hz).comp (ae z))
  · intro z hz
    change incl (F (eval z)) = φ z
    rw [hEq (in_cartan_one.mp hz)]
    change incl (eval (φ (incl (eval z)))) = φ z
    rw [incl_eval, incl_eval]
