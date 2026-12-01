import OMAStatements.S_mo_325199
import Mathlib
open Set

theorem OMA.solution : type_of% @OMA.S_mo_325199.main := by
  intro n f hf _ _
  have H (x y : EuclideanSpace ℝ (Fin n)) (a b : ℝ)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      f (a • x + b • y) ≤ a * f x + b * f y :=
    hf.2 (mem_univ x) (mem_univ y) ha hb hab
  constructor
  · intro hn c z hz
    change f z = c at hz
    refine mem_extremePoints.mpr ⟨hz.le, ?_⟩
    intro x hx y hy hseg
    change f x ≤ c at hx
    change f y ≤ c at hy
    rcases hseg with ⟨a,b,ha,hb,hab,rfl⟩
    by_cases hxy : x = y
    · subst y
      rw [← add_smul, hab, one_smul]
      exact ⟨rfl,rfl⟩
    exfalso
    apply hn x y hxy
    have lower (w p : EuclideanSpace ℝ (Fin n)) (t : ℝ)
        (ht : 0 < t) (ht' : t ≤ 1) (hp : f p ≤ c)
        (he : t • w + (1-t) • p = a • x + b • y) : c ≤ f w := by
      have hh := H w p t (1-t) ht.le (by linarith) (by ring)
      rw [he, hz] at hh
      by_contra! hl
      have h1 := mul_lt_mul_of_pos_left hl ht
      have h2 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1-t by linarith)
      nlinarith only [hh,h1,h2]
    have allEq : ∀ w ∈ segment ℝ x y, f w = c := by
      intro w hw
      apply le_antisymm ((hf.le_on_segment (mem_univ x) (mem_univ y) hw).trans (max_le hx hy))
      rcases hw with ⟨d,e,hd,he,hde,rfl⟩
      by_cases had : a ≤ d
      · have hd' : 0 < d := ha.trans_le had
        apply lower _ y (a/d) (div_pos ha hd') ((div_le_one hd').2 had) hy
        have hprod : a / d * d = a := div_mul_cancel₀ _ hd'.ne'
        have hother : a / d * e + (1-a/d) = b := by
          rw [show e = 1-d by linarith]
          nlinarith only [hprod,hab]
        rw [smul_add, smul_smul, smul_smul, hprod, add_assoc, ← add_smul, hother]
      · have hbe : b ≤ e := by linarith
        have he' : 0 < e := hb.trans_le hbe
        apply lower _ x (b/e) (div_pos hb he') ((div_le_one he').2 hbe) hx
        have hprod : b / e * e = b := div_mul_cancel₀ _ he'.ne'
        have hother : b / e * d + (1-b/e) = a := by
          rw [show d = 1-e by linarith]
          nlinarith only [hprod,hab]
        rw [smul_add, smul_smul, smul_smul, hprod, add_right_comm, ← add_smul, hother]
    intro w hw
    exact (allEq w hw).trans (allEq x (left_mem_segment ℝ x y)).symm
  · intro h x y hxy hc
    let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
    have hz : z ∈ openSegment ℝ x y := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hz' := hc z (openSegment_subset_segment ℝ x y hz)
    have he := mem_extremePoints.mp (h (f x) (show z ∈ {w | f w = f x} from hz'))
    have hy := hc y (right_mem_segment ℝ x y)
    obtain ⟨h1,h2⟩ := he.2 x (show f x ≤ f x from le_rfl) y (show f y ≤ f x from hy.le) hz
    exact hxy (h1.trans h2.symm)