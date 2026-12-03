import OMAStatements.S_mo_331764
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open scoped BigOperators

open OMA.S_mo_331764
namespace MM331764
lemma mm_bounds (x y : ℝ) : (minmod x y)^2 ≤ minmod x y*x ∧
    (minmod x y)^2 ≤ minmod x y*y := by
  unfold minmod
  split_ifs with hpos hneg
  · by_cases hxy : x ≤ y
    · rw [min_eq_left hxy]
      have hp := mul_nonneg hpos.1 (sub_nonneg.mpr hxy)
      constructor <;> nlinarith
    · have hyx : y ≤ x := le_of_not_ge hxy
      rw [min_eq_right hyx]
      have hp := mul_nonneg hpos.2 (sub_nonneg.mpr hyx)
      constructor <;> nlinarith
  · by_cases hxy : x ≤ y
    · rw [max_eq_right hxy]
      have hp := mul_nonneg (neg_nonneg.mpr hneg.2) (sub_nonneg.mpr hxy)
      constructor <;> nlinarith
    · have hyx : y ≤ x := le_of_not_ge hxy
      rw [max_eq_left hyx]
      have hp := mul_nonneg (neg_nonneg.mpr hneg.1) (sub_nonneg.mpr hyx)
      constructor <;> nlinarith
  · norm_num
lemma local_energy (a b p q c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : p^2 ≤ p*(b-a)) (hq : q^2 ≤ q*(b-a)) :
    (c*a+(1-c)*b+(c*(1-c)/2)*(p-q))^2 ≤
      c*a^2+(1-c)*b^2+c*(1-c)*(a*p-b*q) := by
  let g : ℝ := c*(1-c)
  let d : ℝ := b-a
  let V : ℝ := d^2-d*(c*q+(1-c)*p)
  have hc' : 0 ≤ 1-c := by linarith
  have hg : 0 ≤ g := mul_nonneg hc0 hc'
  have hlow : c*(d-q)^2+(1-c)*(d-p)^2 ≤ V := by
    have hpp := mul_le_mul_of_nonneg_left hp hc'
    have hqq := mul_le_mul_of_nonneg_left hq hc0
    dsimp [V,d]
    nlinarith
  have hs : g*(p-q)^2 ≤ c*(d-q)^2+(1-c)*(d-p)^2 := by
    have hh := sq_nonneg (c*(d-q)+(1-c)*(d-p))
    dsimp [g]
    nlinarith
  have hw : g*(p-q)^2 ≤ V := hs.trans hlow
  have hV : 0 ≤ V := (mul_nonneg hg (sq_nonneg (p-q))).trans hw
  have hg4 : 0 ≤ g/4 := div_nonneg hg (by norm_num)
  calc
    (c*a+(1-c)*b+(c*(1-c)/2)*(p-q))^2 =
        c*a^2+(1-c)*b^2+g*(a*p-b*q)-g*V+(g/4)*(g*(p-q)^2) := by
      dsimp [g,V,d]
      ring
    _ ≤ c*a^2+(1-c)*b^2+g*(a*p-b*q)-g*V+(g/4)*V :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hg4)
    _ ≤ c*a^2+(1-c)*b^2+c*(1-c)*(a*p-b*q) := by
      change _ ≤ c*a^2+(1-c)*b^2+g*(a*p-b*q)
      nlinarith [mul_nonneg hg hV]
lemma sum_sub_one (n : ℕ) (f : ZMod (n+1) → ℝ) :
    (∑ i, f (i-1)) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun i => rfl)
lemma whole : ∀ (n : ℕ) (c : ℝ), 0 ≤ c → c ≤ 1 → ∀ u : ZMod (n+1) → ℝ,
    (∑ i, (step c u i)^2) ≤ ∑ i, (u i)^2 := by
  intro n c hc0 hc1 u
  have hlocal (i : ZMod (n+1)) :
      (step c u i)^2 ≤ c*(u (i-1))^2+(1-c)*(u i)^2+
        c*(1-c)*(u (i-1)*slope u (i-1)-u i*slope u i) := by
    have hp : (slope u (i-1))^2 ≤ slope u (i-1)*jump u i := by
      simpa only [OMA.S_mo_331764.slope,sub_add_cancel] using (mm_bounds (jump u (i-1)) (jump u (i-1+1))).2
    have hq : (slope u i)^2 ≤ slope u i*jump u i := (mm_bounds (jump u i) (jump u (i+1))).1
    exact local_energy (u (i-1)) (u i) (slope u (i-1)) (slope u i) c hc0 hc1 hp hq
  calc
    (∑ i, (step c u i)^2) ≤ ∑ i, (c*(u (i-1))^2+(1-c)*(u i)^2+
        c*(1-c)*(u (i-1)*slope u (i-1)-u i*slope u i)) :=
      Finset.sum_le_sum (fun i hi => hlocal i)
    _ = ∑ i, (u i)^2 := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
      rw [sum_sub_one n (fun i => (u i)^2),sum_sub_one n (fun i => u i*slope u i)]
      ring
end MM331764

theorem OMA.solution : type_of% @OMA.S_mo_331764.main := by
  exact MM331764.whole
