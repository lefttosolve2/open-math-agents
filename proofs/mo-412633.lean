import OMAStatements.S_mo_412633
import Mathlib

namespace OMA.P412633
open Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K]

lemma tend_abs_lt {g : K → K} {b : K} (h : Tendsto g atTop (𝓝 b)) :
    ∀ᶠ x in atTop, |g x| < |b| + 1 :=
  (LinearOrderedAddCommGroup.tendsto_nhds.1 h 1 one_pos).mono fun x hx => by
    linarith [abs_sub_abs_le_abs_sub (g x) b]

lemma tend_abs_gt {g : K → K} {b : K} (hb : b ≠ 0) (h : Tendsto g atTop (𝓝 b)) :
    ∀ᶠ x in atTop, |b| / 2 < |g x| :=
  (LinearOrderedAddCommGroup.tendsto_nhds.1 h _ (half_pos (abs_pos.2 hb))).mono fun x hx => by
    linarith [abs_sub_abs_le_abs_sub b (g x), abs_sub_comm b (g x)]

end OMA.P412633

open Filter Topology OMA.P412633 in
theorem OMA.solution : type_of% @OMA.S_mo_412633.main := by
  intro K _ _ _ _ _ _ P hP hPadd D hDsub hDasym ψ hψ hbdd
  have hP0 : ∀ x > (0 : K), P x 0 = 1 := by
    intro x hx
    have h := hPadd x hx 0 0
    rw [add_zero] at h
    exact mul_left_cancel₀ (hP x hx 0).1.ne' (h.symm.trans (mul_one _).symm)
  have hPneg : ∀ x > (0 : K), ∀ s, P x (-s) * P x s = 1 := by
    intro x hx s; rw [← hPadd x hx, neg_add_cancel, hP0 x hx]
  have hpos : ∀ᶠ x in atTop, (0 : K) < x := eventually_gt_atTop 0
  have hPtop : ∀ s : ℚ, 0 < s → ∀ B : K, ∀ᶠ x in atTop, B < P x s := by
    intro s hs B
    set C : K := max B 1
    have hC1 : 1 ≤ C := le_max_right _ _
    have hnum : 0 < s.num := Rat.num_pos.2 hs
    filter_upwards [eventually_gt_atTop (C ^ s.den)] with x hx
    have hx1 : 1 ≤ x := by
      have : 1 ≤ C ^ s.den := one_le_pow₀ hC1
      linarith
    have hx0 : 0 < x := by linarith
    obtain ⟨hp, he⟩ := hP x hx0 s
    by_contra hle
    push_neg at hle
    have h1 : P x s ^ s.den ≤ C ^ s.den :=
      pow_le_pow_left₀ hp.le (hle.trans (le_max_left _ _)) _
    have h2 : x ≤ x ^ s.num := by simpa using zpow_le_zpow_right₀ hx1 hnum
    rw [he] at h1
    linarith
  -- s > 0 gives decay
  have L2 : ∀ f : K → K, ∀ s : ℚ, 0 < s → ∀ b : K,
      Tendsto (fun x => f x * P x s) atTop (𝓝 b) →
      (∀ᶠ x in atTop, |f x| < P x (-(s / 2))) ∧ ∀ ε > 0, ∀ᶠ x in atTop, |f x| < ε := by
    intro f s hs b hlim
    have hb1 := tend_abs_lt hlim
    have hkey : ∀ᶠ x in atTop, |f x| < P x (-(s / 2)) := by
      filter_upwards [hb1, hPtop (s / 2) (by positivity) (|b| + 1), hpos] with x h1 h2 hx
      have hu := (hP x hx (s / 2)).1
      have hsplit : P x s = P x (s / 2) * P x (s / 2) := by
        rw [← hPadd x hx]; congr 1; ring
      have hv := hPneg x hx (s / 2)
      rw [abs_mul, hsplit, abs_of_pos (mul_pos hu hu)] at h1
      have h3 : |f x| * P x (s / 2) * P x (s / 2) < 1 * P x (s / 2) := by nlinarith
      have h4 : |f x| * P x (s / 2) < 1 := lt_of_mul_lt_mul_right h3 hu.le
      have h5 : |f x| * P x (s / 2) < P x (-(s / 2)) * P x (s / 2) := by rw [hv]; exact h4
      exact lt_of_mul_lt_mul_right h5 hu.le
    refine ⟨hkey, fun ε hε => ?_⟩
    filter_upwards [hkey, hPtop (s / 2) (by positivity) (1 / ε), hpos] with x h1 h2 hx
    have hu := (hP x hx (s / 2)).1
    have hv := hPneg x hx (s / 2)
    have hv0 := (hP x hx (-(s / 2))).1
    have : P x (-(s / 2)) < ε := by
      have h3 : 1 < ε * P x (s / 2) := by
        rw [div_lt_iff₀ hε] at h2; linarith
      nlinarith
    linarith
  -- s < 0 impossible for bounded functions
  have L1 : ∀ f : K → K, ∀ M : K, (∀ᶠ x in atTop, |f x| ≤ M) → ∀ s : ℚ, s < 0 → ∀ b : K, b ≠ 0 →
      Tendsto (fun x => f x * P x s) atTop (𝓝 b) → False := by
    intro f M hM s hs b hb hlim
    have hb2 := tend_abs_gt hb hlim
    have hbpos : 0 < |b| := abs_pos.2 hb
    have hev := hPtop (-s) (by linarith) (2 * (|M| + 1) / |b|)
    obtain ⟨x, h1, h2, h3, hx⟩ := (hb2.and (hM.and (hev.and hpos))).exists
    have hw := (hP x hx s).1
    have hw' := (hP x hx (-s)).1
    have hinv : P x (-s) * P x s = 1 := hPneg x hx s
    rw [abs_mul, abs_of_pos hw] at h1
    rw [div_lt_iff₀ hbpos] at h3
    have hM0 : |f x| ≤ |M| := h2.trans (le_abs_self M)
    have h4 : |f x| * P x s ≤ |M| * P x s := mul_le_mul_of_nonneg_right hM0 hw.le
    have h5 : |b| / 2 * P x (-s) < |M| * P x s * P x (-s) := by nlinarith
    have h6 : |M| * P x s * P x (-s) = |M| := by rw [mul_assoc, mul_comm (P x s), hinv, mul_one]
    nlinarith [abs_nonneg M]
  obtain ⟨M, hM⟩ := hbdd
  by_cases hz : ∀ᶠ x in atTop, ψ x = 0
  · refine ⟨0, ?_, 1, one_pos, ?_⟩
    · exact tendsto_const_nhds.congr' (hz.mono fun x hx => hx.symm)
    · filter_upwards [hz, hpos] with x h1 h2
      rw [h1, sub_zero, abs_zero]; exact (hP x h2 (-1)).1
  obtain ⟨s, b, hb, hlim⟩ := hDasym ψ hψ hz
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact (L1 ψ M hM s hs b hb hlim).elim
  · have hψb : Tendsto ψ atTop (𝓝 b) :=
      hlim.congr' (hpos.mono fun x hx => by simp only [hP0 x hx, mul_one])
    refine ⟨b, hψb, ?_⟩
    by_cases hz' : ∀ᶠ x in atTop, ψ x - b = 0
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [hz', hpos] with x h1 h2
      rw [h1, abs_zero]; exact (hP x h2 (-1)).1
    obtain ⟨s', b', hb', hlim'⟩ := hDasym _ (hDsub ψ hψ b) hz'
    rcases lt_trichotomy s' 0 with hs' | rfl | hs'
    · exfalso
      refine L1 (fun x => ψ x - b) (M + |b|) ?_ s' hs' b' hb' hlim'
      filter_upwards [hM] with x hx
      calc |ψ x - b| ≤ |ψ x| + |b| := abs_sub _ _
        _ ≤ M + |b| := by linarith
    · exfalso
      have h1 : Tendsto (fun x => ψ x - b) atTop (𝓝 b') :=
        hlim'.congr' (hpos.mono fun x hx => by simp only [hP0 x hx, mul_one])
      have h2 := tend_abs_gt hb' h1
      have h3 := LinearOrderedAddCommGroup.tendsto_nhds.1 hψb (|b'| / 2) (by have := abs_pos.2 hb'; linarith)
      obtain ⟨x, hx2, hx3⟩ := (h2.and h3).exists
      linarith
    · exact ⟨s' / 2, by positivity, (L2 _ s' hs' b' hlim').1⟩
  · obtain ⟨h1, h2⟩ := L2 ψ s hs b hlim
    refine ⟨0, ?_, s / 2, by positivity, h1.mono fun x hx => by rwa [sub_zero]⟩
    exact LinearOrderedAddCommGroup.tendsto_nhds.2 fun ε hε => (h2 ε hε).mono fun x hx => by rwa [sub_zero]
