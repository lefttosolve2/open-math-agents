import OMAStatements.S_mo_267828
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set Real OMA.S_mo_267828
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_267828.main := by
  intro E _ _ _ Ω μ K p convex pl gauss step limit
  have joint (n k : ℕ) : Joint Ω (K n k) := by
    induction k with
    | zero => exact gauss n
    | succ k ih =>
      intro x hx y hy z hz w hw a b ha hb ab
      have hxy := convex hx hy ha hb ab
      have hzw := convex hz hw ha hb ab
      have nn := fun x hx y hy => (step n k x hx y hy).1
      obtain ⟨_,i,e⟩ := step n k x hx z hz
      obtain ⟨_,j,f⟩ := step n k y hy w hw
      obtain ⟨_,l,g⟩ := step n k _ hxy _ hzw
      rw [e,f,g]
      apply pl _ _ _ a b ha hb ab i j l
      · intro t ht
        exact ⟨mul_nonneg (nn _ hx _ ht) (nn _ ht _ hz),
          mul_nonneg (nn _ hy _ ht) (nn _ ht _ hw),
          mul_nonneg (nn _ hxy _ ht) (nn _ ht _ hzw)⟩
      · intro r hr s hs
        rw [Real.mul_rpow (nn _ hx _ hr) (nn _ hr _ hz),
          Real.mul_rpow (nn _ hy _ hs) (nn _ hs _ hw), mul_mul_mul_comm]
        exact mul_le_mul (ih x hx y hy r hr s hs a b ha hb ab)
          (ih r hr s hs z hz w hw a b ha hb ab)
          (mul_nonneg (rpow_nonneg (nn _ hr _ hz) _) (rpow_nonneg (nn _ hs _ hw) _))
          (nn _ hxy _ (convex hr hs ha hb ab))
  refine ⟨joint,?_⟩
  rintro z hz c x ⟨hx,hcx⟩ y ⟨hy,hcy⟩ a b ha hb ab
  have hxy := convex hx hy ha hb ab
  refine ⟨hxy,le_trans (le_min hcx hcy) ?_⟩
  apply le_of_tendsto_of_tendsto' ((limit x hx z hz).min (limit y hy z hz)) (limit _ hxy z hz)
  intro n
  let m := min (K n n x z) (K n n y z)
  have hm : 0 ≤ m := le_min (step n n x hx z hz).1 (step n n y hy z hz).1
  have h := joint n n x hx y hy z hz z hz a b ha hb ab
  rw [← add_smul,ab,one_smul] at h
  have eq : m^a * m^b = m := by rw [← rpow_add' hm (by rw [ab]; exact one_ne_zero),ab,rpow_one]
  exact eq.ge.trans ((mul_le_mul (rpow_le_rpow hm (min_le_left _ _) ha)
    (rpow_le_rpow hm (min_le_right _ _) hb) (rpow_nonneg hm _)
    (rpow_nonneg (step n n x hx z hz).1 _)).trans h)
