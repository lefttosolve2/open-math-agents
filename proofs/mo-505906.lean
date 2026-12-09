import OMAStatements.S_mo_505906

open OMA.S_mo_505906 Real MeasureTheory

namespace OMA.P505906

lemma int_exp (k : ℤ) :
    ∫ y in (0 : ℝ)..2 * π, Complex.exp (Complex.I * ((k : ℂ) * (y : ℂ)))
      = if k = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    have hc : Complex.I * (k : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast hk
    have h : ∀ y : ℝ, Complex.exp (Complex.I * ((k : ℂ) * (y : ℂ)))
        = Complex.exp ((Complex.I * (k : ℂ)) * (y : ℂ)) := fun y => by rw [mul_assoc]
    simp_rw [h]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((Complex.I * (k : ℂ)) * ((2 * π : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    rw [h1]
    simp

lemma parseval1 (J : Finset ℤ) (d : ℤ → ℂ) :
    ∫ y in (0 : ℝ)..2 * π, ‖∑ j ∈ J, d j * Complex.exp (Complex.I * ((j : ℂ) * (y : ℂ)))‖ ^ 2
      = 2 * π * ∑ j ∈ J, ‖d j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have key : ∀ y : ℝ, ((‖∑ j ∈ J, d j * Complex.exp (Complex.I * ((j : ℂ) * (y : ℂ)))‖ ^ 2 : ℝ) : ℂ)
      = ∑ j' ∈ J, ∑ j ∈ J, (d j * (starRingEnd ℂ) (d j'))
          * Complex.exp (Complex.I * (((j - j' : ℤ) : ℂ) * (y : ℂ))) := by
    intro y
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    have : Complex.exp (-Complex.I * ((j' : ℂ) * (y : ℂ))) * Complex.exp (Complex.I * ((j : ℂ) * (y : ℂ)))
        = Complex.exp (Complex.I * (((j - j' : ℤ) : ℂ) * (y : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← this]; ring
  simp_rw [key]
  have hcont : ∀ (c : ℂ) (k : ℤ), Continuous fun y : ℝ =>
      c * Complex.exp (Complex.I * ((k : ℂ) * (y : ℂ))) := fun c k => by fun_prop
  rw [intervalIntegral.integral_finsetSum]
  · have h1 : ∀ j' ∈ J, ∫ y in (0 : ℝ)..2 * π, ∑ j ∈ J, (d j * (starRingEnd ℂ) (d j'))
          * Complex.exp (Complex.I * (((j - j' : ℤ) : ℂ) * (y : ℂ)))
        = ((2 * π * ‖d j'‖ ^ 2 : ℝ) : ℂ) := by
      intro j' hj'
      rw [intervalIntegral.integral_finsetSum]
      · have h2 : ∀ j ∈ J, ∫ y in (0 : ℝ)..2 * π, (d j * (starRingEnd ℂ) (d j'))
            * Complex.exp (Complex.I * (((j - j' : ℤ) : ℂ) * (y : ℂ)))
            = if j = j' then ((2 * π * ‖d j'‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro j _
          rw [intervalIntegral.integral_const_mul, int_exp]
          by_cases hj : j = j'
          · subst hj
            simp only [sub_self, if_true]
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; ring
          · have : j - j' ≠ 0 := sub_ne_zero.mpr hj
            simp [this, hj]
        rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', if_pos hj']
      · intro j _
        exact (hcont _ _).intervalIntegrable _ _
    rw [Finset.sum_congr rfl h1]
    push_cast
    rw [Finset.mul_sum]
  · intro j' _
    exact (continuous_finsetSum _ fun j _ => hcont _ _).intervalIntegrable _ _

lemma parseval_group {ι : Type*} [DecidableEq ι] (I : Finset ι) (f : ι → ℤ) (d : ι → ℂ) :
    ∫ y in (0 : ℝ)..2 * π, ‖∑ i ∈ I, d i * Complex.exp (Complex.I * ((f i : ℂ) * (y : ℂ)))‖ ^ 2
      = 2 * π * ∑ j ∈ I.image f, ‖∑ i ∈ I.filter (fun i => f i = j), d i‖ ^ 2 := by
  have h : ∀ y : ℝ, ∑ i ∈ I, d i * Complex.exp (Complex.I * ((f i : ℂ) * (y : ℂ)))
      = ∑ j ∈ I.image f, (∑ i ∈ I.filter (fun i => f i = j), d i)
          * Complex.exp (Complex.I * ((j : ℂ) * (y : ℂ))) := by
    intro y
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := I.image f)
      (fun i hi => Finset.mem_image_of_mem f hi)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [h]
  exact parseval1 _ (fun j => ∑ i ∈ I.filter (fun i => f i = j), d i)

lemma three_pt (F : ℝ → ℝ) (hF : StrictConvexOn ℝ Set.univ F) (k : ℝ) {x y z : ℝ}
    (hxy : x < y) (hyz : y < z) :
    F y + F (k - y) < ((z - y) / (z - x)) * (F x + F (k - x))
      + ((y - x) / (z - x)) * (F z + F (k - z)) := by
  have hzx : 0 < z - x := by linarith
  have ha : 0 < (z - y) / (z - x) := div_pos (by linarith) hzx
  have hb : 0 < (y - x) / (z - x) := div_pos (by linarith) hzx
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have h1 := hF.2 (Set.mem_univ x) (Set.mem_univ z) (by linarith : x ≠ z) ha hb hab
  have h2 := hF.2 (Set.mem_univ (k - x)) (Set.mem_univ (k - z)) (by linarith : k - x ≠ k - z) ha hb hab
  have hzx' : z - x ≠ 0 := hzx.ne'
  have e1 : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]; field_simp; ring
  have e2 : ((z - y) / (z - x)) • (k - x) + ((y - x) / (z - x)) • (k - z) = k - y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

lemma no_three (m : ℕ) (hm : Even m) (hm2 : 2 ≤ m) (k w : ℤ) {x y z : ℤ} (hxy : x < y) (hyz : y < z)
    (hx : |x| ^ m + |k - x| ^ m = w) (hy : |y| ^ m + |k - y| ^ m = w)
    (hz : |z| ^ m + |k - z| ^ m = w) : False := by
  have hsc : StrictConvexOn ℝ Set.univ (fun t : ℝ => t ^ m) :=
    hm.strictConvexOn_pow (by omega)
  have h := three_pt (fun t : ℝ => t ^ m) hsc (k : ℝ) (x := (x : ℝ)) (y := (y : ℝ)) (z := (z : ℝ))
    (by exact_mod_cast hxy) (by exact_mod_cast hyz)
  have cx : ((|x| ^ m + |k - x| ^ m : ℤ) : ℝ) = (x : ℝ) ^ m + ((k : ℝ) - x) ^ m := by
    rw [hm.pow_abs, hm.pow_abs]; push_cast; ring
  have cy : ((|y| ^ m + |k - y| ^ m : ℤ) : ℝ) = (y : ℝ) ^ m + ((k : ℝ) - y) ^ m := by
    rw [hm.pow_abs, hm.pow_abs]; push_cast; ring
  have cz : ((|z| ^ m + |k - z| ^ m : ℤ) : ℝ) = (z : ℝ) ^ m + ((k : ℝ) - z) ^ m := by
    rw [hm.pow_abs, hm.pow_abs]; push_cast; ring
  rw [hx] at cx
  rw [hy] at cy
  rw [hz] at cz
  rw [← cx, ← cy, ← cz] at h
  have hzx : (z : ℝ) - x ≠ 0 := by
    have : (x : ℝ) < z := by exact_mod_cast hxy.trans hyz
    linarith
  have : ((z : ℝ) - y) / (z - x) * (w : ℝ) + ((y : ℝ) - x) / (z - x) * (w : ℝ) = w := by
    field_simp; ring
  linarith

lemma no_three' (m : ℕ) (hm : Even m) (hm2 : 2 ≤ m) (k w : ℤ) {x y z : ℤ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : |x| ^ m + |k - x| ^ m = w) (hy : |y| ^ m + |k - y| ^ m = w)
    (hz : |z| ^ m + |k - z| ^ m = w) : False := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3 <;>
    first
    | exact no_three m hm hm2 k w (by omega) (by omega) hx hy hz
    | exact no_three m hm hm2 k w (by omega) (by omega) hx hz hy
    | exact no_three m hm hm2 k w (by omega) (by omega) hy hx hz
    | exact no_three m hm hm2 k w (by omega) (by omega) hy hz hx
    | exact no_three m hm hm2 k w (by omega) (by omega) hz hx hy
    | exact no_three m hm hm2 k w (by omega) (by omega) hz hy hx

lemma card_fiber (m : ℕ) (hm : Even m) (hm2 : 2 ≤ m) (k w : ℤ) (F : Finset (ℤ × ℤ))
    (hF : ∀ p ∈ F, p.1 + p.2 = k ∧ |p.1| ^ m + |p.2| ^ m = w) : F.card ≤ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hcon
  have e : ∀ s : ℤ × ℤ, s ∈ F → s.2 = k - s.1 := fun s hs => by have := (hF s hs).1; omega
  have hne : ∀ s t : ℤ × ℤ, s ∈ F → t ∈ F → s ≠ t → s.1 ≠ t.1 := by
    intro s t hs ht hst h1
    apply hst
    refine Prod.ext h1 ?_
    rw [e s hs, e t ht, h1]
  have key : ∀ s ∈ F, |s.1| ^ m + |k - s.1| ^ m = w := fun s hs => by
    have := (hF s hs).2
    rwa [e s hs] at this
  exact no_three' m hm hm2 k w (hne p q hp hq hpq) (hne p r hp hr hpr) (hne q r hq hr hqr)
    (key p hp) (key q hq) (key r hr)

def kap (p : ℤ × ℤ) : ℤ := p.1 + p.2

def om (m : ℕ) (p : ℤ × ℤ) : ℤ := |p.1| ^ m + |p.2| ^ m

lemma sq_sum_le_two {F : Finset (ℤ × ℤ)} (hc : F.card ≤ 2) (a : ℤ → ℂ) :
    ‖∑ p ∈ F, a p.1 * a p.2‖ ^ 2 ≤ 2 * ∑ p ∈ F, ‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2 := by
  calc ‖∑ p ∈ F, a p.1 * a p.2‖ ^ 2 ≤ (∑ p ∈ F, ‖a p.1 * a p.2‖) ^ 2 := by
        gcongr; exact norm_sum_le _ _
    _ ≤ F.card * ∑ p ∈ F, ‖a p.1 * a p.2‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 2 * ∑ p ∈ F, ‖a p.1 * a p.2‖ ^ 2 := by
        gcongr
        exact_mod_cast hc
    _ = 2 * ∑ p ∈ F, ‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2 := by
        simp only [norm_mul, mul_pow]

lemma sq_expand (m : ℕ) (S : Finset ℤ) (a : ℤ → ℂ) (x t : ℝ) :
    ‖∑ n ∈ S, a n * Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ) + ((|n| ^ m : ℤ) : ℂ) * (t : ℂ)))‖ ^ 4
      = ‖∑ p ∈ S ×ˢ S, (a p.1 * a p.2 * Complex.exp (Complex.I * ((kap p : ℂ) * (x : ℂ))))
          * Complex.exp (Complex.I * ((om m p : ℂ) * (t : ℂ)))‖ ^ 2 := by
  have h1 : ∀ z : ℂ, ‖z‖ ^ 4 = ‖z * z‖ ^ 2 := fun z => by rw [norm_mul]; ring
  rw [h1, Finset.sum_mul_sum, Finset.sum_product]
  congr 2
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
  have e : Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ) + ((|n| ^ m : ℤ) : ℂ) * (t : ℂ)))
      * Complex.exp (Complex.I * ((n' : ℂ) * (x : ℂ) + ((|n'| ^ m : ℤ) : ℂ) * (t : ℂ)))
      = Complex.exp (Complex.I * ((kap (n, n') : ℂ) * (x : ℂ)))
        * Complex.exp (Complex.I * ((om m (n, n') : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [kap, om]
    push_cast
    ring
  linear_combination (a n * a n') * e

lemma main_est (m : ℕ) (hm : Even m) (hm2 : 2 ≤ m) (S : Finset ℤ) (a : ℤ → ℂ) :
    ∫ x in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π,
        ‖∑ n ∈ S, a n * Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ)
            + ((|n| ^ m : ℤ) : ℂ) * (t : ℂ)))‖ ^ 4
      ≤ 8 * π ^ 2 * (∑ n ∈ S, ‖a n‖ ^ 2) ^ 2 := by
  classical
  simp_rw [sq_expand m S a]
  have step1 : ∀ x : ℝ, ∫ t in (0 : ℝ)..2 * π,
      ‖∑ p ∈ S ×ˢ S, (a p.1 * a p.2 * Complex.exp (Complex.I * ((kap p : ℂ) * (x : ℂ))))
          * Complex.exp (Complex.I * ((om m p : ℂ) * (t : ℂ)))‖ ^ 2
      = 2 * π * ∑ w ∈ (S ×ˢ S).image (om m), ‖∑ p ∈ (S ×ˢ S).filter (fun p => om m p = w),
          a p.1 * a p.2 * Complex.exp (Complex.I * ((kap p : ℂ) * (x : ℂ)))‖ ^ 2 :=
    fun x => parseval_group (S ×ˢ S) (om m)
      (fun p => a p.1 * a p.2 * Complex.exp (Complex.I * ((kap p : ℂ) * (x : ℂ))))
  simp_rw [step1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have step2 : ∀ w ∈ (S ×ˢ S).image (om m), ∫ x in (0 : ℝ)..2 * π,
        ‖∑ p ∈ (S ×ˢ S).filter (fun p => om m p = w),
          a p.1 * a p.2 * Complex.exp (Complex.I * ((kap p : ℂ) * (x : ℂ)))‖ ^ 2
        = 2 * π * ∑ k ∈ ((S ×ˢ S).filter (fun p => om m p = w)).image kap,
            ‖∑ p ∈ ((S ×ˢ S).filter (fun p => om m p = w)).filter (fun p => kap p = k),
              a p.1 * a p.2‖ ^ 2 :=
      fun w _ => parseval_group ((S ×ˢ S).filter (fun p => om m p = w)) kap
        (fun p => a p.1 * a p.2)
    rw [Finset.sum_congr rfl step2]
    have hb : ∀ w ∈ (S ×ˢ S).image (om m),
        ∑ k ∈ ((S ×ˢ S).filter (fun p => om m p = w)).image kap,
            ‖∑ p ∈ ((S ×ˢ S).filter (fun p => om m p = w)).filter (fun p => kap p = k),
              a p.1 * a p.2‖ ^ 2
        ≤ 2 * ∑ p ∈ (S ×ˢ S).filter (fun p => om m p = w), ‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2 := by
      intro w _
      calc _ ≤ ∑ k ∈ ((S ×ˢ S).filter (fun p => om m p = w)).image kap,
            2 * ∑ p ∈ ((S ×ˢ S).filter (fun p => om m p = w)).filter (fun p => kap p = k),
              ‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => sq_sum_le_two ?_ a
            refine card_fiber m hm hm2 k w _ fun p hp => ?_
            simp only [Finset.mem_filter] at hp
            exact ⟨hp.2, by simpa [om] using hp.1.2⟩
        _ = 2 * ∑ p ∈ (S ×ˢ S).filter (fun p => om m p = w), ‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_fiberwise_of_maps_to (g := kap)
              (t := ((S ×ˢ S).filter (fun p => om m p = w)).image kap)
              (fun p hp => Finset.mem_image_of_mem kap hp) _
    have hc : ∑ w ∈ (S ×ˢ S).image (om m),
        ∑ p ∈ (S ×ˢ S).filter (fun p => om m p = w), ‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2
        = (∑ n ∈ S, ‖a n‖ ^ 2) ^ 2 := by
      rw [Finset.sum_fiberwise_of_maps_to (g := om m) (t := (S ×ˢ S).image (om m))
        (fun p hp => Finset.mem_image_of_mem (om m) hp), Finset.sum_product, pow_two,
        Finset.sum_mul_sum]
    calc 2 * π * ∑ w ∈ (S ×ˢ S).image (om m), 2 * π * ∑ k ∈ ((S ×ˢ S).filter (fun p => om m p = w)).image kap,
            ‖∑ p ∈ ((S ×ˢ S).filter (fun p => om m p = w)).filter (fun p => kap p = k),
              a p.1 * a p.2‖ ^ 2
        ≤ 2 * π * ∑ w ∈ (S ×ˢ S).image (om m), 2 * π * (2 * ∑ p ∈ (S ×ˢ S).filter (fun p => om m p = w),
            ‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2) := by
          gcongr with w hw
          exact hb w hw
      _ = 8 * π ^ 2 * (∑ n ∈ S, ‖a n‖ ^ 2) ^ 2 := by
          rw [← hc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          ring
  · intro w _
    refine Continuous.intervalIntegrable ?_ _ _
    refine (continuous_finsetSum _ fun p _ => ?_).norm.pow 2
    fun_prop

end OMA.P505906

theorem OMA.solution : type_of% @OMA.S_mo_505906.main := by
  intro m hm hm2 S a
  exact OMA.P505906.main_est m hm hm2 S a
