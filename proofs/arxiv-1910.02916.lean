import OMAStatements.S_arxiv_1910_02916

namespace OMA.X_arxiv_1910_02916

open OMA.S_arxiv_1910_02916

private theorem gain_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    gain x y z ≤ max (2 * vol x y z + (vol x y z)^2 / 3) ((vol x y z)^2) := by
  let v := vol x y z
  let m := max (2 + v / 3) v
  have hys : 0 ≤ y ^ 2 := sq_nonneg _
  have hzc : 0 ≤ z ^ 3 := pow_nonneg hz _
  have hvx : 3 * x ≤ v := by dsimp [v, vol]; linarith
  have hvy : 3 * y ^ 2 ≤ v := by dsimp [v, vol]; linarith
  have hvz : z ^ 3 ≤ v := by dsimp [v, vol]; linarith
  have hm₁ : 2 + v / 3 ≤ m := le_max_left _ _
  have hm₂ : v ≤ m := le_max_right _ _
  have hx₁ : 2 + x ≤ m := by linarith
  have hy₁ : 4 / 3 * y + y^2 ≤ m := by
    by_cases h : y ≤ 1
    · linarith
    · have h' := mul_nonneg hy (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
      nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hx₁ (show 0 ≤ 3*x by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hy₁ (show 0 ≤ 3*y^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (hvz.trans hm₂) hzc
  have h : gain x y z ≤ m * v := by
    calc
      gain x y z = (2+x)*(3*x) + (4/3*y+y^2)*(3*y^2) + z^3*z^3 := by
        unfold gain
        ring
      _ ≤ m * (3*x) + m * (3*y^2) + m * z^3 := add_le_add (add_le_add h₁ h₂) h₃
      _ = m * v := by dsimp [v, vol]; ring
  have hv : 0 ≤ v := by dsimp [v, vol]; positivity
  have hm : m * v = max (2*v+v^2/3) (v^2) := by
    rcases le_total (2 + v/3) v with hv' | hv'
    · have hq := mul_le_mul_of_nonneg_right hv' hv
      have hq' : 2*v + v^2/3 ≤ v^2 := by nlinarith
      dsimp [m]
      rw [max_eq_right hv', max_eq_right hq']
      ring
    · have hq := mul_le_mul_of_nonneg_right hv' hv
      have hq' : v^2 ≤ 2*v+v^2/3 := by nlinarith
      dsimp [m]
      rw [max_eq_left hv', max_eq_left hq']
      ring
  exact h.trans_eq hm

private theorem lower_bound {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ feasibleVols δ) :
    min (Real.sqrt (9+3*δ)-3) (Real.sqrt δ) ≤ t := by
  obtain ⟨x,y,z,hx,hy,hz,hg,rfl⟩ := ht
  let v := vol x y z
  have hv : 0 ≤ v := by dsimp [v, vol]; positivity
  change min (Real.sqrt (9+3*δ)-3) (Real.sqrt δ) ≤ v
  by_contra! hs
  have hs₁ : v + 3 < Real.sqrt (9+3*δ) := by linarith [lt_of_lt_of_le hs (min_le_left _ _)]
  have hs₂ : v < Real.sqrt δ := lt_of_lt_of_le hs (min_le_right _ _)
  have h₁ := (sq_lt_sq₀ (by positivity : 0 ≤ v+3) (Real.sqrt_nonneg _)).mpr hs₁
  have h₂ := (sq_lt_sq₀ hv (Real.sqrt_nonneg _)).mpr hs₂
  rw [Real.sq_sqrt (by positivity)] at h₁
  rw [Real.sq_sqrt hδ.le] at h₂
  have h₁' : 2*v + v^2/3 < δ := by nlinarith
  exact (not_lt_of_ge (hg.trans (gain_le hx hy hz))) (max_lt h₁' h₂)

theorem result : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  let a := Real.sqrt (9+3*δ)-3
  let b := Real.sqrt δ
  let r := δ ^ ((1:ℝ)/6)
  have ha : 0 ≤ a := by
    show 0 ≤ Real.sqrt (9 + 3*δ) - 3
    have h := Real.sqrt_le_sqrt (show (9:ℝ) ≤ 9 + 3*δ by linarith)
    norm_num at h
    linarith
  have hga : gain (a/3) 0 0 = δ := by
    have h := Real.sq_sqrt (show 0 ≤ 9+3*δ by positivity)
    dsimp [gain, a]
    nlinarith
  have hva : vol (a/3) 0 0 = a := by unfold vol; ring
  have hr : 0 ≤ r := Real.rpow_nonneg hδ.le _
  have hgr : gain 0 0 r = δ := by
    have h : r ^ 6 = δ := by
      dsimp [r]
      rw [← Real.rpow_mul_natCast hδ.le]
      norm_num
    simpa [gain] using h
  have hvr : vol 0 0 r = b := by
    have h : r ^ 3 = b := by
      dsimp [r, b]
      rw [← Real.rpow_mul_natCast hδ.le, Real.sqrt_eq_rpow]
      norm_num
    simpa [vol] using h
  have hma : a ∈ feasibleVols δ := ⟨a/3, 0, 0, by positivity, le_rfl, le_rfl, hga.ge, hva.symm⟩
  have hmb : b ∈ feasibleVols δ := ⟨0, 0, r, le_rfl, le_rfl, hr, hgr.ge, hvr.symm⟩
  have hbound : BddBelow (feasibleVols δ) := ⟨min a b, fun _ ht => lower_bound hδ ht⟩
  refine ⟨?_, ⟨hga.ge, hva⟩, ⟨hgr.ge, hvr⟩⟩
  exact le_antisymm (le_min (csInf_le hbound hma) (csInf_le hbound hmb))
    (le_csInf ⟨a,hma⟩ fun _ ht => lower_bound hδ ht)

end OMA.X_arxiv_1910_02916

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := OMA.X_arxiv_1910_02916.result
