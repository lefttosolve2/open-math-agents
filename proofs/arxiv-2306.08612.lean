import OMAStatements.S_arxiv_2306_08612

open Polynomial OMA.S_arxiv_2306_08612

private theorem expandShape {K : Type} [Field K] (μ a b c d : K) :
    shapeAt μ (C a*X+C b) (C c*X+C d) =
      C (norm μ a c)*X^2 + C (2*(a*b-μ*c*d))*X+C (b^2-μ*d^2) := by
  simp only [shapeAt, OMA.S_arxiv_2306_08612.norm, map_mul, map_sub, map_pow, map_ofNat]
  ring

private theorem expandPosition {K : Type} [Field K] (q : Standard K) (a c s : K) :
    positionAt q (C a*X+C (q.μ*c*s)) (C c*X+C (a*s)) =
      position ⟨q.h*cubeFirst q.μ a c+q.k*cubeSecond q.μ a c,
        s*(q.μ*q.h*cubeSecond q.μ a c+q.k*cubeFirst q.μ a c), q.μ*s^2⟩ := by
  simp only [positionAt, position, cubeFirst, cubeSecond, map_add, map_mul, map_pow, map_ofNat]
  ring

private theorem coeffPositionTop {K : Type} [Field K] (p : Standard K) :
    (position p).coeff 3 = p.h := by
  simp only [position, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private theorem coeffPositionBottom {K : Type} [Field K] (p : Standard K) :
    (position p).coeff 0 = p.μ*p.k := by
  simp only [position, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_08612.main := by
  intro K _ htwo p q hp hq
  constructor
  · rintro ⟨a,b,c,d,l, hdet, hl0, hs, hf⟩
    rw [expandShape] at hs
    have hl : l = norm q.μ a c := by
      have h := congrArg (fun f : K[X] => f.coeff 2) hs
      norm_num only [shape, mul_sub, coeff_add, coeff_sub, coeff_C_mul,
        coeff_X_pow, coeff_X, coeff_C] at h
      simpa using h.symm
    have hab : a*b-q.μ*c*d = 0 := by
      have h := congrArg (fun f : K[X] => f.coeff 1) hs
      norm_num only [shape, mul_sub, coeff_add, coeff_sub, coeff_C_mul,
        coeff_X_pow, coeff_X, coeff_C] at h
      simp only [if_true, if_false, mul_one, mul_zero, add_zero, sub_zero] at h
      have hh : 2*(a*b-q.μ*c*d) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hh).resolve_left htwo
    have hbd : b^2-q.μ*d^2 = -(l*p.μ) := by
      have h := congrArg (fun f : K[X] => f.coeff 0) hs
      norm_num only [shape, mul_sub, coeff_add, coeff_sub, coeff_C_mul,
        coeff_X_pow, coeff_X, coeff_C] at h
      simpa using h
    let s := (a*d-b*c)/l
    have hls : l*s = a*d-b*c := by
      dsimp [s]
      field_simp
    have hb : b = q.μ*c*s := by
      apply mul_left_cancel₀ hl0
      calc
        l*b = q.μ*c*(a*d-b*c) := by
          dsimp [OMA.S_arxiv_2306_08612.norm] at hl
          linear_combination b*hl + a*hab
        _ = l*(q.μ*c*s) := by rw [← hls]; ring
    have hd : d = a*s := by
      apply mul_left_cancel₀ hl0
      calc
        l*d = a*(a*d-b*c) := by
          dsimp [OMA.S_arxiv_2306_08612.norm] at hl
          linear_combination d*hl + c*hab
        _ = l*(a*s) := by rw [← hls]; ring
    have hm : p.μ = q.μ*s^2 := by
      apply mul_left_cancel₀ hl0
      calc
        l*p.μ = -(b^2-q.μ*d^2) := by rw [hbd, neg_neg]
        _ = l*(q.μ*s^2) := by rw [hb, hd, hl]; unfold OMA.S_arxiv_2306_08612.norm; ring
    rw [hb, hd, expandPosition] at hf
    refine ⟨s,a,c,hm,hl ▸ hl0,?_,?_⟩
    · have h := congrArg (fun f : K[X] => f.coeff 3) hf
      simpa only [coeff_C_mul, coeffPositionTop, ← hl] using h.symm
    · have h := congrArg (fun f : K[X] => f.coeff 0) hf
      have hh : (q.μ*s^2) *
          (s*(q.μ*q.h*cubeSecond q.μ a c+q.k*cubeFirst q.μ a c)) =
            l*(p.μ*p.k) := by simpa only [coeff_C_mul, coeffPositionBottom] using h
      rw [← hl]
      apply mul_left_cancel₀ hp.1
      rw [← hm] at hh
      linear_combination -hh
  · rintro ⟨s,a,c,hm,hn,hh,hk⟩
    have hs : s ≠ 0 := by
      intro h
      exact hp.1 (by simp [hm, h])
    refine ⟨a,q.μ*c*s,c,a*s,norm q.μ a c,?_,hn,?_,?_⟩
    · have h : a*(a*s)-q.μ*c*s*c = norm q.μ a c*s := by
        unfold OMA.S_arxiv_2306_08612.norm
        ring
      rw [h]
      exact mul_ne_zero hn hs
    · rw [expandShape, hm]
      simp only [shape, OMA.S_arxiv_2306_08612.norm, map_sub, map_mul, map_pow, map_ofNat]
      ring
    · rw [expandPosition, ← hh, ← hk, ← hm]
      simp only [position, map_mul]
      ring
