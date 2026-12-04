import OMAStatements.S_mo_435603
import Mathlib

open OMA.S_mo_435603

namespace OMA.X_mo_435603

open Filter Topology

def E : Forest → ℕ
  | .nil => 0
  | .cons k s => (2 * count k + 1) ^ 2 + E k + E s

theorem d1_add {u v : ℝ → ℝ} {x : ℝ} (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    deriv (fun z => u z + v z) x = deriv u x + deriv v x :=
  deriv_add hu.differentiableAt hv.differentiableAt

theorem d2_add {u v : ℝ → ℝ} {x : ℝ} (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    deriv (deriv (fun z => u z + v z)) x = deriv (deriv u) x + deriv (deriv v) x := by
  have h : deriv (fun z => u z + v z) =ᶠ[𝓝 x] fun z => deriv u z + deriv v z := by
    filter_upwards [hu.eventually_analyticAt, hv.eventually_analyticAt] with y h1 h2
    exact deriv_add h1.differentiableAt h2.differentiableAt
  rw [h.deriv_eq]
  exact deriv_add hu.deriv.differentiableAt hv.deriv.differentiableAt

theorem d1_mul {u v : ℝ → ℝ} {x : ℝ} (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    deriv (fun z => u z * v z) x = deriv u x * v x + u x * deriv v x :=
  deriv_mul hu.differentiableAt hv.differentiableAt

theorem d2_mul {u v : ℝ → ℝ} {x : ℝ} (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    deriv (deriv (fun z => u z * v z)) x =
      deriv (deriv u) x * v x + 2 * (deriv u x * deriv v x) + u x * deriv (deriv v) x := by
  have h : deriv (fun z => u z * v z) =ᶠ[𝓝 x] fun z => deriv u z * v z + u z * deriv v z := by
    filter_upwards [hu.eventually_analyticAt, hv.eventually_analyticAt] with y h1 h2
    exact deriv_mul h1.differentiableAt h2.differentiableAt
  rw [h.deriv_eq, d1_add (u := fun z => deriv u z * v z) (v := fun z => u z * deriv v z)
    (hu.deriv.mul hv) (hu.mul hv.deriv), d1_mul hu.deriv hv, d1_mul hu hv.deriv]
  ring

theorem key : ∀ f : Forest, AnalyticAt ℝ (branchSum f) 1 ∧ branchSum f 1 = width f ∧
    (width f : ℝ) + deriv (branchSum f) 1 = 2 * count f ∧
    (width f : ℝ) + 3 * deriv (branchSum f) 1 + deriv (deriv (branchSum f)) 1 =
      2 * count f + 2 * E f := by
  intro f
  induction f with
  | nil => simp [branchSum, width, count, E, analyticAt_const]
  | cons k s ihk ihs =>
    obtain ⟨ak, vk, d1k, d2k⟩ := ihk
    obtain ⟨as, vs, d1s, d2s⟩ := ihs
    set B := branchSum k
    let D : ℝ → ℝ := fun z => (width k : ℝ) + 1 + (-1) * (z * B z)
    have hzB : AnalyticAt ℝ (fun z => z * B z) 1 := analyticAt_id.mul ak
    have hD : AnalyticAt ℝ D 1 := analyticAt_const.add (analyticAt_const.mul hzB)
    have hD1 : D 1 = 1 := by simp [D, vk]
    have hDne : D 1 ≠ 0 := by rw [hD1]; norm_num
    let H : ℝ → ℝ := fun z => z * (D z)⁻¹
    have hH : AnalyticAt ℝ H 1 := analyticAt_id.mul (hD.inv hDne)
    have hfun : branchSum (Forest.cons k s) = fun z => H z + branchSum s z := rfl
    have hH1 : H 1 = 1 := by simp [H, hD1]
    -- derivatives of D
    have dD : deriv D = fun z => -1 * deriv (fun z => z * B z) z := by
      funext z
      simp only [D]
      rw [deriv_const_add', deriv_const_mul_field']
    have dD1 : deriv D 1 = -(B 1 + deriv B 1) := by
      rw [dD]; simp only
      rw [d1_mul (u := fun z => z) analyticAt_id ak]; simp
    have dD2 : deriv (deriv D) 1 = -(2 * deriv B 1 + deriv (deriv B) 1) := by
      rw [dD, deriv_const_mul_field']
      simp only
      rw [d2_mul (u := fun z => z) analyticAt_id ak]; simp
    -- H * D = id near 1
    have hHD : (fun z => H z * D z) =ᶠ[𝓝 1] fun z => z := by
      filter_upwards [hD.continuousAt.eventually_ne hDne] with y hy
      simp only [H]; field_simp
    have e1 : deriv (fun z => H z * D z) 1 = 1 := by rw [hHD.deriv_eq]; simp
    have e2 : deriv (deriv (fun z => H z * D z)) 1 = 0 := by
      rw [hHD.deriv.deriv_eq]; simp
    rw [d1_mul hH hD] at e1
    rw [d2_mul hH hD] at e2
    rw [hH1, hD1] at e1 e2
    rw [hfun, d1_add hH as, d2_add hH as]
    simp only [width, count, E]
    refine ⟨hH.add as, ?_, ?_, ?_⟩
    · rw [hH1, vs]; push_cast; ring
    · push_cast
      rw [dD1, vk] at e1
      linear_combination e1 + d1s + d1k
    · push_cast
      rw [dD1, vk] at e1
      rw [dD1, dD2, vk] at e2
      have hA : deriv B 1 = 2 * count k - width k := by linarith
      have hH' : deriv H 1 = 1 + 2 * count k := by rw [hA] at e1; linarith
      rw [hH', hA] at e2
      have hB2 : deriv (deriv B) 1 = 2 * count k + 2 * E k - width k - 3 * deriv B 1 := by linarith
      rw [hA] at hB2
      rw [hB2] at e2
      rw [hH']
      linear_combination e2 + d2s

theorem wsm (f : Forest) (hw : 0 < width f) :
    (width f : ℝ) * secondMoment f = 2 * count f + 2 * E f := by
  obtain ⟨af, vf, d1f, d2f⟩ := key f
  have hw' : (width f : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hG : deriv (returnGen f) = fun z => 1 / (width f : ℝ) * deriv (fun z => z * branchSum f z) z := by
    unfold returnGen; rw [deriv_const_mul_field']
  have g1 : deriv (returnGen f) 1 = 1 / (width f : ℝ) * (branchSum f 1 + deriv (branchSum f) 1) := by
    rw [hG]; simp only; rw [d1_mul (u := fun z => z) analyticAt_id af]; simp
  have g2 : deriv (deriv (returnGen f)) 1 =
      1 / (width f : ℝ) * (2 * deriv (branchSum f) 1 + deriv (deriv (branchSum f)) 1) := by
    rw [hG, deriv_const_mul_field']; simp only
    rw [d2_mul (u := fun z => z) analyticAt_id af]; simp
  unfold secondMoment
  rw [g1, g2, vf]
  field_simp
  linear_combination d2f

theorem Ebound : ∀ f : Forest, 3 * (E f : ℝ) ≤ 4 * (count f : ℝ) ^ 3 - count f := by
  intro f
  induction f with
  | nil => simp [E, count]
  | cons k s ihk ihs =>
    simp only [E, count]; push_cast
    have ha : (0 : ℝ) ≤ count k := by positivity
    have hb : (0 : ℝ) ≤ count s := by positivity
    nlinarith [mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg ha hb, ha, hb]

theorem Epath : ∀ m : ℕ, 3 * (E (path m) : ℝ) = 4 * (m : ℝ) ^ 3 - m ∧ count (path m) = m ∧ width (path m) = (if m = 0 then 0 else 1) := by
  intro m
  induction m with
  | zero => simp [E, path, count, width]
  | succ n ih =>
    obtain ⟨h1, h2, -⟩ := ih
    simp only [path, E, count, width, h2]
    refine ⟨?_, by simp, by simp⟩
    push_cast; simp only [E, Nat.cast_zero, add_zero]; nlinarith [h1]

end OMA.X_mo_435603

open OMA.X_mo_435603 in
theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  refine ⟨fun f hw => ?_, fun m hm => ?_⟩
  · rw [wsm f hw]; have := Ebound f; linarith
  · obtain ⟨h1, h2, h3⟩ := Epath m
    have hw : width (path m) = 1 := by rw [h3, if_neg hm.ne']
    have := wsm (path m) (by rw [hw]; norm_num)
    rw [hw, h2] at this
    simp only [Nat.cast_one, one_mul] at this
    rw [this]; linarith

