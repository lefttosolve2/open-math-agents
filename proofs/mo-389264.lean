import OMAStatements.S_mo_389264

open OMA.S_mo_389264 Matrix Filter
open scoped Topology

namespace NewtonCounter

noncomputable def rad (t : ℝ) : ℝ := Real.sqrt (1 + t^2)
noncomputable def grad (t : ℝ) : ℝ := t / rad t
noncomputable def curv (t : ℝ) : ℝ := 1 / (rad t)^3

lemma rad_pos (t : ℝ) : 0 < rad t := by
  unfold rad
  positivity

lemma rad_sq (t : ℝ) : (rad t)^2 = 1 + t^2 := by
  unfold rad
  exact Real.sq_sqrt (by positivity)

lemma rad_deriv (t : ℝ) : HasDerivAt rad (grad t) t := by
  have hp : 0 < 1 + t^2 := by positivity
  have hd := ((hasDerivAt_id t).pow 2).const_add (1 : ℝ)
  have hs := hd.sqrt hp.ne'
  change HasDerivAt rad ((2 * t ^ (2 - 1) * 1) / (2 * rad t)) t at hs
  have he : ((2 * t ^ (2 - 1) * 1) / (2 * rad t)) = grad t := by
    unfold grad
    field_simp [(rad_pos t).ne']
    ring
  rwa [he] at hs

lemma grad_deriv (t : ℝ) : HasDerivAt grad (curv t) t := by
  have hd := (hasDerivAt_id t).fun_div (rad_deriv t) (rad_pos t).ne'
  change HasDerivAt grad ((1 * rad t - t * grad t) / (rad t)^2) t at hd
  have he : (1 * rad t - t * grad t) / (rad t)^2 = curv t := by
    unfold curv grad
    field_simp [(rad_pos t).ne']
    nlinarith [rad_sq t]
  rwa [he] at hd

noncomputable def obj (x : Vec 2) : ℝ := rad (x 1)
def con (x : Vec 2) : Vec 1 := fun _ => x 0
noncomputable def gg (x : Vec 2) (p : Vec 1) : Vec 2 := ![p 0 + x 0, grad (x 1)]
noncomputable def hh (x : Vec 2) (_ : Vec 1) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![1, curv (x 1)]
noncomputable def jj (_ : Vec 2) : Matrix (Fin 1) (Fin 2) ℝ := fun _ => ![1, 0]

lemma obj_smooth : ContDiff ℝ 2 obj := by
  unfold obj rad
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply ContDiffAt.sqrt
  · exact (contDiff_const.add ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)).contDiffAt
  · positivity

lemma con_smooth : ContDiff ℝ 2 con := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_apply ℝ ℝ (0 : Fin 2)

lemma lag_eq (x : Vec 2) (p : Vec 1) :
    lagrangian obj con 1 x p = rad (x 1) + p 0 * x 0 + (1 / 2) * (x 0)^2 := by
  simp [lagrangian, obj, con]

lemma derivs : derivatives obj con 1 gg hh jj := by
  refine ⟨?_, ?_, ?_⟩
  · intro x p i
    have hd (a : ℝ) : HasDerivAt (fun t => a + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add a
    fin_cases i
    · simp [lag_eq, gg, shift, Function.update]
      have hd0 := (((hd (x 0)).const_mul (p 0)).const_add (rad (x 1))).add
        (((hd (x 0)).pow 2).const_mul (1 / 2))
      change HasDerivAt (fun t => rad (x 1) + p 0 * (x 0 + t) + (1 / 2) * (x 0 + t)^2)
        (p 0 * 1 + (1 / 2) * (2 * (x 0 + 0) ^ (2 - 1) * 1)) 0 at hd0
      have he : p 0 * 1 + (1 / 2) * (2 * (x 0 + 0) ^ (2 - 1) * 1) = p 0 + x 0 := by ring
      rw [he] at hd0
      simpa using hd0
    · simp [lag_eq, gg, shift, Function.update]
      simpa [Function.comp_def] using (rad_deriv (x 1 + 0)).comp 0 (hd (x 1))
  · intro x p i j
    fin_cases i <;> fin_cases j <;> simp [gg, hh, shift, Function.update]
    · simpa [add_assoc] using (hasDerivAt_id (0 : ℝ)).const_add (p 0 + x 0)
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · simpa [Function.comp_def] using (grad_deriv (x 1 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
  · intro x j i
    fin_cases i <;> simp [con, jj, shift, Function.update]
    · exact (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    · exact hasDerivAt_const _ _

lemma definite (x : Vec 2) (p : Vec 1) :
    (hh x p).PosDef ∧ (jj x * hh x p * (jj x).transpose).PosDef := by
  constructor
  · apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · simp
    · exact div_pos zero_lt_one (pow_pos (rad_pos _) _)
  · have he : jj x * hh x p * (jj x).transpose = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [jj, hh, Matrix.mul_apply, Fin.sum_univ_two]
    rw [he]
    exact Matrix.PosDef.one

lemma attained : ∃ x p, con x = 0 ∧ gg x p = 0 ∧ ∀ y, con y = 0 → obj x ≤ obj y := by
  refine ⟨0, 0, rfl, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [gg, grad]
  · intro y hy
    change rad 0 ≤ rad (y 1)
    unfold rad
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (y 1)]

lemma step {x y : Vec 2} {p : Vec 1} {a : ℝ}
    (hs : hh x p *ᵥ (y - x) = -a • gg x p) :
    y 1 = (1 - a * (1 + (x 1)^2)) * x 1 := by
  have hv := congrFun hs (1 : Fin 2)
  simp [hh, gg, Matrix.mulVec, dotProduct, Fin.sum_univ_two, curv, grad] at hv
  field_simp [(rad_pos (x 1)).ne'] at hv
  rw [rad_sq] at hv
  linarith only [hv]

lemma preserve {a r t : ℝ} (ha : 0 < a) (hr : 1 ≤ r) (har : 3 ≤ a * r)
    (ht : r ≤ |t|) : r ≤ |(1 - a * (1 + t^2)) * t| := by
  have ht1 : 1 ≤ |t| := hr.trans ht
  have hh1 : 3 ≤ a * |t| := har.trans (mul_le_mul_of_nonneg_left ht ha.le)
  have hh2 : a * |t| ≤ a * t^2 := by
    rw [← sq_abs t, pow_two]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg t) ht1) ha.le
  have hc : 1 ≤ a * (1 + t^2) - 1 := by linarith [hh1.trans hh2]
  rw [abs_mul, abs_of_nonpos (by linarith : 1 - a * (1 + t^2) ≤ 0)]
  exact ht.trans (le_mul_of_one_le_left (abs_nonneg t) (by linarith))

end NewtonCounter

open NewtonCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389264.main) := by
  intro h
  obtain ⟨a, ha, hall⟩ := h 2 1 obj con 1 (by norm_num) obj_smooth con_smooth gg hh jj derivs definite attained
  let r := max 1 (3 / a)
  have hr : 1 ≤ r := le_max_left _ _
  have har : 3 ≤ a * r := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).1 (le_max_right _ _)
  obtain ⟨x, p, hx, hp, hs, u, v, hu, huv, hmin, hxu, hpv⟩ := hall (fun _ => r) 0
  have hinv (k : ℕ) : r ≤ |x k 1| := by
    induction k with
    | zero => rw [hx]; exact le_abs_self r
    | succ k ih =>
      rw [step (hs k).1]
      exact preserve ha hr har ih
  have hcoord : Tendsto (fun k => x k 1) atTop (𝓝 (u 1)) :=
    ((continuous_apply (1 : Fin 2)).tendsto u).comp hxu
  have hlim : Tendsto (fun k => |x k 1|) atTop (𝓝 |u 1|) := hcoord.abs
  have hru : r ≤ |u 1| := ge_of_tendsto hlim (Eventually.of_forall hinv)
  have hg := congrFun huv (1 : Fin 2)
  have hzero : u 1 = 0 := by
    have hhg : u 1 / rad (u 1) = 0 := by simpa [gg, grad] using hg
    exact (div_eq_zero_iff.mp hhg).resolve_right (rad_pos (u 1)).ne'
  rw [hzero, abs_zero] at hru
  linarith
