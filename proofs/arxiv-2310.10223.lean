import OMAStatements.S_arxiv_2310_10223

open OMA.S_arxiv_2310_10223

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := by
  intro a x z ha hx hz ha_eq hb_eq hc_eq
  have ha_mod : ∀ k : ℤ, a k = a (k % 12) := fun k => by
    have h := ha.zsmul (k / 12) (k % 12)
    rwa [smul_eq_mul, mul_comm, Int.emod_add_mul_ediv] at h
  have hx_mod : ∀ k : ℤ, x k = x (k % 12) := fun k => by
    have h := hx.zsmul (k / 12) (k % 12)
    rwa [smul_eq_mul, mul_comm, Int.emod_add_mul_ediv] at h
  have hz_mod : ∀ k : ℤ, z k = z (k % 3) := fun k => by
    have h := hz.zsmul (k / 3) (k % 3)
    rwa [smul_eq_mul, mul_comm, Int.emod_add_mul_ediv] at h
  have norm_a : ∀ i : ℤ,
      x ((i + 1) % 12) * x ((i + 6) % 12) =
        a ((i + 6) % 12) * x ((i + 3) % 12) + a ((i + 1) % 12) * z ((i + 2) % 3) +
          a ((i + 8) % 12) * x ((i + 4) % 12) + a ((i + 3) % 12) * a ((i + 11) % 12) := by
    intro i
    have h := ha_eq i
    rwa [ha_mod (i + 6), ha_mod (i + 1), ha_mod (i + 8), ha_mod (i + 3), ha_mod (i + 11),
      hx_mod (i + 1), hx_mod (i + 6), hx_mod (i + 3), hx_mod (i + 4), hz_mod (i + 2)] at h
  have norm_b : ∀ i : ℤ,
      x ((i + 1) % 12) * x ((i + 5) % 12) =
        x ((i + 3) % 12) * z ((i + 3) % 3) - a ((i + 3) % 12) * x ((i + 2) % 12) -
          a ((i + 10) % 12) * x ((i + 4) % 12) + a ((i + 1) % 12) * a ((i + 12) % 12) := by
    intro i
    have h := hb_eq i
    rwa [ha_mod (i + 3), ha_mod (i + 10), ha_mod (i + 1), ha_mod (i + 12),
      hx_mod (i + 1), hx_mod (i + 5), hx_mod (i + 3), hx_mod (i + 2), hx_mod (i + 4),
      hz_mod (i + 3)] at h
  have norm_c : ∀ i : ℤ,
      z ((i + 1) % 3) * z ((i + 2) % 3) =
        x ((i + 3) % 12) * x ((i + 9) % 12) + x ((i + 6) % 12) * x ((i + 12) % 12) +
          a ((i + 2) % 12) * a ((i + 8) % 12) + a ((i + 5) % 12) * a ((i + 11) % 12) := by
    intro i
    have h := hc_eq i
    rwa [hz_mod (i + 1), hz_mod (i + 2), hx_mod (i + 3), hx_mod (i + 9), hx_mod (i + 6),
      hx_mod (i + 12), ha_mod (i + 2), ha_mod (i + 8), ha_mod (i + 5), ha_mod (i + 11)] at h
  have hb0 := norm_b 0; norm_num at hb0
  have hbm1 := norm_b (-1); norm_num at hbm1
  have hbm2 := norm_b (-2); norm_num at hbm2
  have ham1 := norm_a (-1); norm_num at ham1
  have ha10 := norm_a 10; norm_num at ha10
  have h1 : y a x z 2 * y a x z 3 =
      x 1 * x 4 * (a 5 * x 2 + a 7 * x 3 + a 2 * a 10) +
        a 12 * x 3 * (a 4 * x 1 + a 1 * a 9) +
        a 12 * x 2 * (a 6 * x 3 + a 8 * x 4 + a 3 * a 11) := by
    simp only [y]
    norm_num
    rw [ha_mod 12, hz_mod 3, ha_mod 10, ha_mod 9]
    norm_num
    linear_combination
      -(x 2 * z 2 - a 2 * x 1 - a 9 * x 3) * hb0 -
      (x 1 * x 5 - a 1 * a 0) * hbm1 +
      x 1 * x 4 * ham1 -
      a 0 * x 4 * hbm2 +
      a 0 * x 3 * ha10 -
      a 0 * a 11 * hb0
  refine ⟨h1, ?_⟩
  have hb2 := norm_b 2; norm_num at hb2
  have hb3 := norm_b 3; norm_num at hb3
  have hc0 := norm_c 0; norm_num at hc0
  have hc2 := norm_c 2; norm_num at hc2
  have ha8 := norm_a 8; norm_num at ha8
  have ha3 := norm_a 3; norm_num at ha3
  have ha5 := norm_a 5; norm_num at ha5
  have ha7 := norm_a 7; norm_num at ha7
  have ha2 := norm_a 2; norm_num at ha2
  have ha11 := norm_a 11; norm_num at ha11
  have ha6 := norm_a 6; norm_num at ha6
  simp only [u]
  norm_num
  rw [ha_mod 12, ha_mod 14]
  norm_num
  linear_combination
    -(x 9 * hb0 -
    x 11 * hb2 -
    z 0 * hc0 +
    z 2 * hc2 -
    a 3 * ha8 -
    a 10 * ha3 +
    a 5 * ha10 +
    a 0 * ha5 +
    x 0 * hb3 -
    x 8 * hbm1 +
    a 2 * ha7 +
    a 9 * ha2 -
    a 6 * ha11 -
    a 1 * ha6)
