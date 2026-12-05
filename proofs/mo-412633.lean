import OMAStatements.S_mo_412633
import Mathlib
open Filter Topology
namespace PfClaim
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]
variable (P : K → ℚ → K) (h : ∀ x > 0, ∀ q, 0 < P x q ∧ (P x q) ^ q.den = x ^ q.num)
include h
private theorem grows {q : ℚ} (hq : 0 < q) : Tendsto (fun x => P x q) atTop atTop := by
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  lift q.num to ℕ using hn.le with n he
  have hn' : n ≠ 0 := by omega
  apply tendsto_atTop.2
  intro c
  filter_upwards [(tendsto_pow_atTop (α := K) hn').eventually_ge_atTop ((max c 0)^q.den), eventually_gt_atTop (0:K)] with x hx hpos
  have H := h x hpos q
  rw [← he, zpow_natCast] at H
  exact le_trans (le_max_left _ _) ((pow_le_pow_iff_left₀ (le_max_right _ _) H.1.le q.den_pos.ne').mp (hx.trans_eq H.2.symm))

private theorem negpow {x : K} (hx : 0 < x) (q : ℚ) : P x (-q) = (P x q)⁻¹ := by
  have H := h x hx (-q)
  have G := h x hx q
  apply (pow_left_inj₀ H.1.le (inv_nonneg.mpr G.1.le) q.den_pos.ne').mp
  simpa [inv_pow, G.2, Rat.neg_den, Rat.neg_num, zpow_neg] using H.2

private theorem atzero {q : ℚ} (hq : q < 0) : Tendsto (fun x => P x q) atTop (𝓝 0) := by
  have H := tendsto_inv_atTop_zero.comp (grows P h (neg_pos.mpr hq))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:K)] with x hx
  simpa [Function.comp_def] using (negpow P h hx (-q)).symm

private theorem powzero {x : K} (hx : 0 < x) : P x 0 = 1 := by simpa using (h x hx 0).2
end PfClaim

open PfClaim in
theorem OMA.solution : type_of% @OMA.S_mo_412633.main := by
  intro K _ _ _ _ _ _ P h hadd D sub cor ψ hd hb
  obtain ⟨M,hM⟩ := hb
  have lim : ∃ a : K, Tendsto ψ atTop (𝓝 a) := by
    by_cases hz : ∀ᶠ x in atTop, ψ x = 0
    · exact ⟨0, tendsto_const_nhds.congr' (hz.mono fun x hx => hx.symm)⟩
    obtain ⟨s,b,hb,L⟩ := cor ψ hd hz
    rcases lt_trichotomy s 0 with hs|rfl|hs
    · have Z := atzero P h hs
      have B : Tendsto (fun x => M * P x s) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := M)).mul Z
      have Z' : Tendsto (fun x => |ψ x * P x s|) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B (Eventually.of_forall fun _ => abs_nonneg _ )
        filter_upwards [hM,eventually_gt_atTop (0:K)] with x hx hp
        rw [abs_mul, abs_of_pos (h x hp s).1]; exact mul_le_mul_of_nonneg_right hx (h x hp s).1.le
      exact False.elim (hb (abs_eq_zero.mp (tendsto_nhds_unique L.abs Z')))
    · refine ⟨b,L.congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0:K)] with x hx
      simp [powzero P h hx]
    · refine ⟨0,(L.div_atTop (grows P h hs)).congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0:K)] with x hx
      simp [(h x hx s).1.ne']
  obtain ⟨a,La⟩ := lim
  refine ⟨a,La,?_⟩
  let f := fun x => ψ x - a
  have Z : Tendsto f atTop (𝓝 0) := by simpa [f] using La.sub (tendsto_const_nhds (x := a))
  by_cases hz : ∀ᶠ x in atTop, f x = 0
  · refine ⟨1,by norm_num,?_⟩
    filter_upwards [hz,eventually_gt_atTop (0:K)] with x hx hp
    change |f x| < _; simpa [hx] using (h x hp (-1)).1
  obtain ⟨s,b,hb,L⟩ := cor f (sub ψ hd a) hz
  have hs : 0 < s := by
    by_contra! hn
    rcases hn.lt_or_eq with hn|rfl
    · have H := Z.mul (atzero P h hn)
      exact hb (by simpa using tendsto_nhds_unique L H)
    · apply hb
      apply tendsto_nhds_unique _ Z
      apply L.congr'
      filter_upwards [eventually_gt_atTop (0:K)] with x hx
      simp [powzero P h hx]
  refine ⟨s/2, by positivity, ?_⟩
  have small := (L.div_atTop (grows P h (q := s/2) (by positivity))).abs.eventually_lt_const (by norm_num : |(0:K)| < 1)
  filter_upwards [small,eventually_gt_atTop (0:K)] with x hx hp
  change |f x| < _
  have G := h x hp (s/2)
  have eq := hadd x hp (s/2) (s/2)
  rw [show s/2+s/2=s by ring] at eq
  change |f x * P x s / P x (s/2)| < 1 at hx
  rw [eq, ← mul_assoc, mul_div_cancel_right₀ _ G.1.ne',abs_mul,abs_of_pos G.1] at hx
  rw [negpow P h hp,← one_div,lt_div_iff₀ G.1]; exact hx
