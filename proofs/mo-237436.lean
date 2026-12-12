import OMAStatements.S_mo_237436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237436.main := by
  intro R K G M V _ _ _ _ _ _ _ k I rho tau alpha phi chi i q j p red hi_inj hiq hq_surj
    hrho_i hq_rho hphiI hchiI hj_inj hjp hp_surj htau_j hp_tau hred_surj hred
  obtain ⟨m1, hm1⟩ := hq_surj 1
  obtain ⟨g0, hg0I, hchi⟩ := hchiI
  have hi : ∀ x, i x = x • i 1 := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
  have hj : ∀ x, j x = x • j 1 := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
  have hrs : ∀ (r : R) (m : M), red (r • m) = k r • red m := fun r m => red.map_smulₛₗ r m
  have hD : ∀ m, ∃ x, m = q m • m1 + i x := by
    intro m
    obtain ⟨x, hx⟩ := (hiq (m - q m • m1)).1 (by simp [hm1])
    exact ⟨x, by rw [hx]; abel⟩
  have hredi : ∀ x, red (i x) = k x • red (i 1) := fun x => by rw [hi x, hrs]
  have hD' : ∀ m, ∃ x, red m = k (q m) • red m1 + k x • red (i 1) := by
    intro m
    obtain ⟨x, hx⟩ := hD m
    have := congrArg red hx
    rw [map_add, hrs, hredi] at this
    exact ⟨x, this⟩
  obtain ⟨c, hc⟩ := (hiq (rho g0 m1 - m1)).1 (by simp [hq_rho, hm1, hphiI g0 hg0I])
  have htv1 : tau g0 (red m1) = red m1 + k c • red (i 1) := by
    have e : rho g0 m1 = m1 + i c := by rw [hc]; abel
    rw [← hred, e, map_add, hredi]
  have htv0 : ∀ g, tau g (red (i 1)) = k (alpha g) • red (i 1) := by
    intro g
    rw [← hred, hrho_i, mul_one]
    exact hredi _
  obtain ⟨m, hm⟩ := hred_surj (j 1)
  obtain ⟨x, hx⟩ := hD' m
  rw [hm] at hx
  have key : chi g0 • j 1 = k (q m) • (red m1 + k c • red (i 1))
      + k x • (k (alpha g0) • red (i 1)) := by
    have e1 : tau g0 (j 1) = chi g0 • j 1 := by rw [htau_j, mul_one, ← hj]
    rw [← e1, hx, map_add, map_smul, map_smul, htv1, htv0]
  have h2 : (chi g0 - 1) • j 1
      = (k (q m) * k c + k x * (k (alpha g0) - 1)) • red (i 1) := by
    rw [sub_smul, one_smul, key]
    rw [hx]
    module
  have hne : chi g0 - 1 ≠ 0 := sub_ne_zero.mpr hchi
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = k (q m) * k c + k x * (k (alpha g0) - 1) := ⟨_, rfl⟩
  rw [← hμ] at h2
  have hw : j 1 = (μ / (chi g0 - 1)) • red (i 1) := by
    rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hl : μ / (chi g0 - 1) ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hw
    exact one_ne_zero (hj_inj (hw.trans (map_zero j).symm))
  obtain ⟨a, ha⟩ : ∃ a, a = (μ / (chi g0 - 1))⁻¹ := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by rw [ha]; exact inv_ne_zero hl
  have hv0 : red (i 1) = a • j 1 := by
    rw [hw, smul_smul, ha, inv_mul_cancel₀ hl, one_smul]
  have hj1 : j 1 ≠ 0 := fun h => one_ne_zero (hj_inj (h.trans (map_zero j).symm))
  have hv0ne : red (i 1) ≠ 0 := by
    rw [hv0]; exact smul_ne_zero ha0 hj1
  have hpj : ∀ y, p (j y) = 0 := fun y => (hjp _).2 ⟨y, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = p (red m1) := ⟨_, rfl⟩
  have hpm : ∀ m, p (red m) = b * k (q m) := by
    intro m
    obtain ⟨x, hx⟩ := hD' m
    rw [hx, map_add, map_smul, map_smul, hv0, map_smul, hpj, smul_zero, smul_zero, add_zero,
      smul_eq_mul, mul_comm, hbdef]
  have hb : b ≠ 0 := by
    intro hb0
    obtain ⟨v, hv⟩ := hp_surj 1
    obtain ⟨m, hm⟩ := hred_surj v
    rw [← hm, hpm, hb0, zero_mul] at hv
    exact zero_ne_one hv
  refine ⟨?_, ?_, a, b, ha0, hb, ?_, hpm⟩
  · intro g
    have e : tau g (red (i 1)) = chi g • red (i 1) := by
      rw [hv0, map_smul, htau_j, mul_one, hj (chi g), smul_comm]
    have : (k (alpha g) - chi g) • red (i 1) = 0 := by
      rw [sub_smul, ← htv0 g, e, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv0ne)
  · intro g
    have := hpm (rho g m1)
    rw [hred, hp_tau, hq_rho, hm1, mul_one, ← hbdef] at this
    exact mul_left_cancel₀ hb (this.symm.trans (mul_one b).symm)
  · intro x
    rw [hredi x, hv0, smul_smul, hj (a * k x), mul_comm]
