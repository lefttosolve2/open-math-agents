import OMAStatements.S_mo_103898

/-!
Lozio. Source https://mathoverflow.net/questions/103898 by Selim G.
Coordinate proof of the normal graph calculation in Left to Solve
note 1635560 by @alecdibble. Normal flow as in Bonsante–Seppi (7.1).
-/

open OMA.S_mo_103898 OMA.S_mo_103898.Chart Real
namespace Normal103898

lemma axis_zero (i : Fin 3) (z : Point) : axis i z 0 = z := by
  simp [axis]

variable (c : Chart) (z : Point)

lemma normal (hd : 0 < c.det z) (hq : c.Q z < 1) :
    0 < (c.N z).1 ∧ c.inner z (c.N z) (c.N z) = -1 ∧
    c.inner z (c.N z) (c.fx z,1,0) = 0 ∧ c.inner z (c.N z) (c.fy z,0,1) = 0 := by
  have hw : 0 < c.W z := sqrt_pos.mpr (sub_pos.mpr hq)
  have he : c.W z ^ 2 = 1 - c.Q z := sq_sqrt (sub_pos.mpr hq).le
  have hX : c.A z * c.X z + c.B z * c.Y z = c.fx z := by
    unfold X Y
    field_simp
    unfold det
    ring
  have hY : c.B z * c.X z + c.C z * c.Y z = c.fy z := by
    unfold X Y
    field_simp
    unfold det
    ring
  have ex : c.A z * (c.X z / c.W z) + c.B z * (c.Y z / c.W z) = c.fx z / c.W z := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hX]
  have ey : c.B z * (c.X z / c.W z) + c.C z * (c.Y z / c.W z) = c.fy z / c.W z := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hY]
  simp only [Chart.inner, N, ex, ey]
  refine ⟨by positivity, ?_, by ring, by ring⟩
  field_simp
  unfold Q at he
  linear_combination he

lemma term (i : Fin 3) (g : FieldFn) (hg : regular z g)
    (hq : c.Q z < 1) (hr : regular z c.Q) :
    partialD i z (fun p => g p / c.W p) =
      partialD i z g / c.W z + g z * partialD i z c.Q / (2 * c.W z ^ 3) := by
  have hp : 0 < 1 - (c.Q ∘ axis i z) 0 := by
    simpa only [Function.comp_apply, axis_zero] using sub_pos.mpr hq
  have hs := (((hr i).hasDerivAt).const_sub 1).sqrt hp.ne'
  have hu := ((hg i).hasDerivAt.div hs (sqrt_pos.mpr hp).ne').deriv
  unfold partialD
  change deriv ((g ∘ axis i z) / (fun r => √(1 - (c.Q ∘ axis i z) r))) 0 = _
  rw [hu]
  simp only [Function.comp_apply, axis_zero, W]
  have hw := sqrt_pos.mpr (sub_pos.mpr hq)
  field_simp
  ring

lemma div_formula (hd : 0 < c.det z) (hq : c.Q z < 1)
    (hj : regular z c.J) (hx : regular z (c.J * c.X))
    (hy : regular z (c.J * c.Y)) (hr : regular z c.Q) :
    c.divergence z c.N =
      (partialD 0 z c.J + partialD 1 z (c.J * c.X) + partialD 2 z (c.J * c.Y)) /
          (c.J z * c.W z) +
      (partialD 0 z c.Q + c.X z * partialD 1 z c.Q + c.Y z * partialD 2 z c.Q) /
          (2 * c.W z ^ 3) := by
  have hw : 0 < c.W z := sqrt_pos.mpr (sub_pos.mpr hq)
  have hJ : 0 < c.J z := sqrt_pos.mpr hd
  have eqX : (fun p => c.J p * (c.X p / c.W p)) =
      (fun p => (c.J * c.X) p / c.W p) := by ext; simp [mul_div_assoc]
  have eqY : (fun p => c.J p * (c.Y p / c.W p)) =
      (fun p => (c.J * c.Y) p / c.W p) := by ext; simp [mul_div_assoc]
  have eqT : (fun p => c.J p * (1 / c.W p)) =
      (fun p => c.J p / c.W p) := by ext; simp [div_eq_mul_inv]
  simp only [divergence, N, eqX, eqY, eqT]
  rw [term c z 0 _ hj hq hr, term c z 1 _ hx hq hr, term c z 2 _ hy hq hr]
  simp only [Pi.mul_apply]
  field_simp
  ring

end Normal103898

theorem OMA.solution : type_of% @OMA.S_mo_103898.main := by
  intro c x y z _ _ hd hq hj hx hy hr
  obtain ⟨h1,h2,h3,h4⟩ := Normal103898.normal c z hd hq
  exact ⟨h1,h2,h3,h4,Normal103898.div_formula c z hd hq hj hx hy hr⟩

