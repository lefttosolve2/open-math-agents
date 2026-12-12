import OMAStatements.S_mo_426319
import Mathlib

/-!
# Both an information obstruction and a certified reconstruction procedure

Different lists of equal length can be moved near the same distinct
boundary directions by integral matrices of determinant one. Therefore
the input accuracy alone gives no uniform reconstruction. In the other
direction, an exact linear relation on a basis and error estimates on
the evaluations give a certified integral output.
-/

namespace OMA.S_mo_426319
open Complex Filter
open scoped Topology

lemma lim (c : ℕ) (hc : 0<c) (z : ℂ) :
    Tendsto (fun m => q (shifted c m z)) atTop (𝓝 (q (1/(c:ℂ)))) := by
  have e : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
  have a : Tendsto (fun m : ℕ => z*(m:ℂ)⁻¹ + 1) atTop (𝓝 1) := by
    simpa using (e.const_mul z).add_const (1:ℂ)
  have b : Tendsto (fun m : ℕ => c*(z*(m:ℂ)⁻¹ + 1)+(m:ℂ)⁻¹) atTop (𝓝 (c:ℂ)) := by
    simpa using (a.const_mul (c:ℂ)).add e
  have h : Tendsto (fun m => shifted c m z) atTop (𝓝 (1/(c:ℂ))) := by
    apply (a.div b (by exact_mod_cast hc.ne')).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have e1 : z*(m:ℂ)⁻¹ + 1 = (z+m) * (m:ℂ)⁻¹ := by rw [add_mul,mul_inv_cancel₀ hn]
    simp only [Pi.div_apply]
    rw [e1,show (c:ℂ)*((z+m)*((m:ℂ)⁻¹))+(m:ℂ)⁻¹ =
      (c*(z+m)+1) * (m:ℂ)⁻¹ by ring, mul_div_mul_right _ _ (inv_ne_zero hn)]
    rfl
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (h.const_mul (2 * Real.pi * I))

lemma normq (c : ℕ) : ‖q (1/(c:ℂ))‖ = 1 := by
  simp [q,Complex.norm_exp,div_eq_mul_inv,Complex.inv_re,Complex.inv_im]

lemma ambiguity (N k : ℕ) (hN : 0<N) (x y : Fin k → ℂ) (ε : ℝ) (he : 0<ε) :
    ∃ r : Fin k → ℂ, (∀ i, ‖r i‖ < 1) ∧ reports N x r ε ∧ reports N y r ε ∧
        ¬ ∃ recover : (Fin k → ℂ) → ℤ,
          (∀ w, reports N x w ε → recover w = -2) ∧
          (∀ w, reports N y w ε → recover w = 0) := by
  let c (i : Fin k) := N*(i.val+1)
  let v (i : Fin k) := q (1/(c i:ℂ))
  let d : ℝ := min (ε/2) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have dl : d ≤ 1/2 := min_le_right _ _
  have de : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let r (i : Fin k) := ((1-d:ℝ):ℂ) * v i
  have hv (i) : ‖v i‖ = 1 := normq _
  have hi (i) : ‖r i‖ < 1 := by
    unfold r
    rw [norm_mul,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith
  have good (a : Fin k → ℂ) : reports N a r ε := by
    have h (i : Fin k) : ∀ᶠ m in atTop, ‖q (shifted (c i) m (a i))-r i‖ < ε := by
      have hc : 0 < c i := Nat.mul_pos hN (by omega)
      have t : ‖v i-r i‖ < ε := by
        rw [show v i-r i = (d:ℂ) * v i by unfold r;push_cast;ring,
          norm_mul,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,mul_one]
        exact de
      exact ((lim _ hc (a i)).sub_const (r i)).norm.eventually (gt_mem_nhds t)
    exact (eventually_all.mpr h).exists
  refine ⟨r,hi,good x,good y,?_⟩
  rintro ⟨f,hx,hy⟩
  have := hx r (good x)
  have := hy r (good y)
  omega

end OMA.S_mo_426319

namespace OMA.S_mo_426319
open Finset

lemma recover (d k : ℕ) (A L : Fin d → ℂ) (F : Fin k → Fin d → ℂ)
    (b : ℂ) (w : Fin k → ℂ) (δ : Fin k → ℝ)
    (id : ∀ j, L j = b*A j + ∑ i, w i * F i j)
    (bound : (∑ i, ‖w i‖ * δ i) < 1/2)
    (x : Fin d → ℂ) (a : ℤ)
    (ha : (∑ j, A j * x j) = 1) (hl : (∑ j, L j * x j) = (a:ℂ))
    (err : ∀ i, ‖∑ j, F i j * x j‖ ≤ δ i) :
    ‖(a:ℂ)-b‖ < 1/2 ∧ ∀ m : ℤ, ‖(m:ℂ)-b‖ < 1/2 → m=a := by
  have e : (a:ℂ) - b = ∑ i, w i * ∑ j, F i j * x j := by
    rw [← hl]
    simp only [id,add_mul,sum_mul,mul_assoc,sum_add_distrib]
    rw [← mul_sum,ha,mul_one,add_sub_cancel_left,sum_comm]
    simp only [mul_sum]
  have h : ‖(a:ℂ)-b‖ < 1/2 := by
    rw [e]
    refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt ?_ bound)
    exact sum_le_sum fun i _ => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (err i) (norm_nonneg _))
  refine ⟨h,?_⟩
  intro m hm
  have v : ‖((m-a:ℤ):ℂ)‖ < 1 := by
    rw [Int.cast_sub]
    have z := norm_sub_le ((m:ℂ)-b) ((a:ℂ)-b)
    rw [sub_sub_sub_cancel_right] at z
    linarith
  rw [Complex.norm_intCast] at v
  have z : |m-a| < (1:ℤ) := by exact_mod_cast v
  obtain ⟨h1,h2⟩ := abs_lt.mp z
  omega

end OMA.S_mo_426319

open OMA.S_mo_426319

theorem OMA.solution : type_of% @OMA.S_mo_426319.main :=
  ⟨ambiguity, OMA.S_mo_426319.recover⟩
