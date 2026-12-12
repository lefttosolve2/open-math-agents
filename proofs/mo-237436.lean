-- Upstream: statements/mo-237436.lean (declaration OMA.S_mo_237436.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_237436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237436.main := by
  intro R K G M V _ _ _ _ _ _ _ k I rho tau alpha phi chi i q j p red _ hiq hq hia hqphi hI hchi
    hj hjp hp htj htp hred hrt
  obtain ⟨s, hs⟩ := hq 1
  have hix : ∀ x, i x = x • i 1 := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
  have hjx : ∀ x, j x = x • j 1 := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
  have hdec : ∀ m, ∃ x, m = i x + q m • s := fun m => by
    obtain ⟨x, hx⟩ := (hiq (m - q m • s)).1
      (by rw [map_sub, map_smul, hs, smul_eq_mul, mul_one, sub_self])
    exact ⟨x, by rw [hx, sub_add_cancel]⟩
  have hred2 : ∀ v, ∃ x y, v = k x • red (i 1) + k y • red s := fun v => by
    obtain ⟨m, rfl⟩ := hred v
    obtain ⟨x, hx⟩ := hdec m
    refine ⟨x, q m, ?_⟩
    conv_lhs => rw [hx]
    rw [map_add, hix x, map_smulₛₗ, map_smulₛₗ]
  have hrv0 : ∀ g, tau g (red (i 1)) = k (alpha g) • red (i 1) := fun g => by
    rw [← hrt, hia, mul_one, hix (alpha g), map_smulₛₗ]
  have hpv0 : p (red (i 1)) = 0 := by
    by_contra h0
    obtain ⟨g, hgI, hg⟩ := hchi
    have ha : k (alpha g) = 1 := by
      have h1 := htp g (red (i 1))
      rw [hrv0, map_smul, smul_eq_mul] at h1
      have h2 := sub_eq_zero.2 h1
      rw [← sub_one_mul] at h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h0)
    obtain ⟨c, hc⟩ : rho g s - s ∈ Set.range i :=
      (hiq _).1 (by rw [map_sub, hqphi, hI g hgI, one_mul, hs, sub_self])
    have hv1 : tau g (red s) = red s + k c • red (i 1) := by
      rw [← hrt, ← map_smulₛₗ, ← hix, hc, map_sub]
      abel
    obtain ⟨x, y, hxy⟩ := hred2 (j 1)
    have hpj : p (j 1) = 0 := (hjp (j 1)).2 ⟨1, rfl⟩
    have e1 : tau g (j 1) = chi g • j 1 := by rw [htj, mul_one, hjx (chi g)]
    have e2 : tau g (j 1) = j 1 + (k y * k c) • red (i 1) := by
      rw [hxy, map_add, map_smul, map_smul, hrv0, ha, one_smul, hv1, smul_add, smul_smul]
      abel
    have e3 : (chi g - 1) • j 1 = (k y * k c) • red (i 1) := by
      rw [sub_smul, one_smul, ← e1, e2]
      abel
    have e4 := congrArg p e3
    rw [map_smul, map_smul, hpj, smul_zero, smul_eq_mul] at e4
    have hyc : k y * k c = 0 := (mul_eq_zero.1 e4.symm).resolve_right h0
    rw [hyc, zero_smul] at e3
    have h5 : j 1 = 0 := (smul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hg)
    exact one_ne_zero (hj (h5.trans (map_zero j).symm))
  obtain ⟨a, ha⟩ := (hjp _).1 hpv0
  obtain ⟨w, hw⟩ := hp 1
  obtain ⟨x0, y0, hxy0⟩ := hred2 w
  have hb : k y0 * p (red s) = 1 := by
    rw [← hw, hxy0, map_add, map_smul, map_smul, hpv0, smul_zero, zero_add, smul_eq_mul]
  have hb0 : p (red s) ≠ 0 := fun h => by
    rw [h, mul_zero] at hb
    exact zero_ne_one hb
  have hpred : ∀ m, p (red m) = p (red s) * k (q m) := fun m => by
    obtain ⟨x, hx⟩ := hdec m
    conv_lhs => rw [hx]
    rw [map_add, hix x, map_smulₛₗ, map_smulₛₗ, map_add, map_smul, map_smul, hpv0, smul_zero,
      zero_add, smul_eq_mul, mul_comm]
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨x, y, hxy⟩ := hred2 (j 1)
    rw [← ha, map_zero, smul_zero, zero_add] at hxy
    have h2 := congrArg p hxy
    rw [(hjp (j 1)).2 ⟨1, rfl⟩, map_smul, smul_eq_mul] at h2
    have hy : k y = 0 := (mul_eq_zero.1 h2.symm).resolve_right hb0
    rw [hy, zero_smul] at hxy
    exact one_ne_zero (hj (hxy.trans (map_zero j).symm))
  refine ⟨fun g => ?_, fun g => ?_, a, p (red s), ha0, hb0, fun x => ?_, hpred⟩
  · have h1 : j (chi g * a) = j (k (alpha g) * a) := by
      rw [← htj, ha, hrv0, ← ha, ← smul_eq_mul, map_smul]
    exact (mul_right_cancel₀ ha0 (hj h1)).symm
  · have h := htp g (red s)
    rw [← hrt, hpred (rho g s), hqphi, hs, mul_one] at h
    have h2 := sub_eq_zero.2 h
    rw [← mul_sub_one] at h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hb0)
  · rw [hix x, map_smulₛₗ, ← ha, ← map_smul, smul_eq_mul, mul_comm]
