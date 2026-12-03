import OMAStatements.S_arxiv_2605_05010

open OMA.S_arxiv_2605_05010

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t h hx hy
    have hn := (hx.pow 2).add (hy.pow 2)
    have hd := ((hx.const_mul 2).mul hy).const_add 1
    convert hn.div hd h using 1 <;> first | rfl | (ext u; ring) | (simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; field_simp [*]; ring)
  · intro x y t h hx hy
    have hn := ((hx.pow 2).add (hy.pow 2)).pow 2
    have hd := ((hx.const_mul 4).mul hy).const_add 1
    convert hn.div hd h using 1 <;> first | rfl | (ext u; ring) | (simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; field_simp [*]; ring)
  · intro x y t h hx hy
    have hn := (((hx.pow 2).add (hy.pow 2)).sub ((hx.pow 4).const_mul 4)).add ((hx.pow 6).const_mul 4)
    have hd := (((hx.pow 2).const_mul 3).const_add (-1)).pow 3
    have hd₀ : (-1 + 3 * x t ^ 2) ^ 3 ≠ 0 := pow_ne_zero _ h
    convert hn.div hd hd₀ using 1 <;> first | rfl | (ext u; ring) | (simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; field_simp [*]; ring)
  · intro x y t _ hx hy
    have hn := (((hx.pow 2).add (hy.pow 2)).add ((hx.pow 4).const_mul 4)).add ((hx.pow 6).const_mul 4)
    have hd := (((hx.pow 2).const_mul 3).const_add 1).pow 3
    have hd₀ : (1 + 3 * x t ^ 2) ^ 3 ≠ 0 := by positivity
    convert hn.div hd hd₀ using 1 <;> first | rfl | (ext u; ring) | (simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; field_simp [*]; ring)
  · intro A B C D ω hD _ x y t _ hx hy
    have ha := (((hx.const_mul D).add (hy.const_mul A)).pow 2).const_mul 4
    have hb := (((hx.const_mul C).sub (hy.const_mul B)).const_mul (8 * D))
    have hc := (hy.pow 2).mul_const (ω ^ 2)
    convert (ha.add hb).add hc using 1 <;> first | rfl | (ext u; ring) | (simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; field_simp [*]; ring)
