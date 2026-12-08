import OMAStatements.S_arxiv_2006_04195

open OMA.S_arxiv_2006_04195

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04195.main := by
  intro n hn
  let x : ℝ := n
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  let y := x - 2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  let a := x * (3 * (x - 1) * (2 * x^2 - x + 1))
  let b := (2*x^2 - x - 1) * (3*x^2 - x + 2)
  let c := x * ((x + 1) * (2*x^2 - x - 1))
  have ha : 0 < a := by
    have h : a = x * (6*y^3 + 27*y^2 + 42*y + 21) := by
      dsimp [a,y]; ring
    rw [h]
    positivity
  have hb : 0 < b := by
    have h : b = 6*y^4 + 43*y^3 + 116*y^2 + 139*y + 60 := by
      dsimp [b,y]; ring
    rw [h]
    positivity
  have hc : 0 < c := by
    have h : c = x * (2*y^3 + 13*y^2 + 26*y + 15) := by
      dsimp [c,y]; ring
    rw [h]
    positivity
  let d := b^2 - a*c
  have hd : 0 < d := by
    have h : d = 24*y^8 + 336*y^7 + 2074*y^6 + 7372*y^5 +
        16476*y^4 + 23632*y^3 + 21142*y^2 + 10716*y + 2340 := by
      dsimp [d,a,b,c,y]; ring
    rw [h]
    positivity
  let s := Real.sqrt d
  have hs : 0 < s := Real.sqrt_pos.2 hd
  have hsq : s^2 = b^2 - a*c := Real.sq_sqrt hd.le
  have hac : 0 < a*c := mul_pos ha hc
  have hsb : s < b := by nlinarith [sq_nonneg (b-s)]
  let u := (b-s)/a
  let v := (b+s)/a
  have hu : 0 < u := div_pos (sub_pos.mpr hsb) ha
  have huv : u < v := by
    dsimp [u,v]
    apply (div_lt_div_iff_of_pos_right ha).2
    linarith
  have hroot (t : ℝ) (ht : (a*t-b)^2 = s^2) : P n t = 0 := by
    have hpoly : a * (a*t^2 - 2*b*t + c) = 0 := by
      calc
        a * (a*t^2 - 2*b*t + c) = (a*t-b)^2 - (b^2-a*c) := by ring
        _ = 0 := by rw [ht, hsq]; ring
    have hz : a*t^2 - 2*b*t + c = 0 := (mul_eq_zero.mp hpoly).resolve_left ha.ne'
    have he : x * P n t = a*t^2 - 2*b*t+c := by
      unfold P
      change x * (3 * (x - 1) * (2*x^2 - x + 1) * t^2 -
        2 * (2*x^2-x-1) * ((3*x^2-x+2)/x) * t +
        (x+1)*(2*x^2-x-1)) = a*t^2 - 2*b*t+c
      dsimp [a,b,c]
      field_simp [hx0.ne']
      <;> ring
    exact (mul_eq_zero.mp (he.trans hz)).resolve_left hx0.ne'
  refine ⟨u,v,hu,huv,hroot u ?_,hroot v ?_⟩
  · have h : a*u = b-s := by
      dsimp [u]
      field_simp [ha.ne']
    rw [h]
    ring
  · have h : a*v = b+s := by
      dsimp [v]
      field_simp [ha.ne']
    rw [h]
    ring
