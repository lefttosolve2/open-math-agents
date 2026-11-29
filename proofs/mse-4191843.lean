import OMAStatements.S_mse_4191843

open OMA.S_mse_4191843

private theorem rotateDistance (p q : Point) : sqDist (rotate p) (rotate q) = sqDist p q := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold sqDist rotate
  change (-p.1/2-s*p.2/2-(-q.1/2-s*q.2/2))^2+
    (s*p.1/2-p.2/2-(s*q.1/2-q.2/2))^2 = (p.1-q.1)^2+(p.2-q.2)^2
  linear_combination ((p.1-q.1)^2+(p.2-q.2)^2)/4 * hs

private theorem reflectDistance (p q : Point) : sqDist (reflect p) (reflect q) = sqDist p q := by
  unfold sqDist reflect
  ring

private theorem seed : ∃ p : Point, sqDist p incenter = inradius^2 ∧ sqDist p circumcenter = 1 := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hlo : (17:ℝ)/10 < s := by nlinarith
  have hhi : s < (7:ℝ)/4 := by nlinarith
  let i := 2-s
  let r := s-3/2
  let a := -1/2-i
  let b := s/2
  let d := a^2+b^2
  have hd : 0 < d := by dsimp [d,a,b,i]; positivity
  have hmin : (1-r)^2 < d := by dsimp [d,a,b,i,r]; nlinarith only [hs,hlo,hhi]
  have hmax : d < (1+r)^2 := by dsimp [d,a,b,i,r]; nlinarith only [hs,hlo,hhi]
  let u := (d+r^2-1)/(2*d)
  have he : 0 ≤ r^2/d-u^2 := by
    have e : r^2/d-u^2 = (((1+r)^2-d)*(d-(1-r)^2))/(4*d^2) := by
      dsimp only [u]
      field_simp [hd.ne'] <;> ring
    rw [e]
    positivity
  let v := Real.sqrt (r^2/d-u^2)
  have hv : v^2 = r^2/d-u^2 := Real.sq_sqrt he
  have hm : d*(u^2+v^2) = r^2 := by
    rw [hv]
    field_simp [hd.ne'] <;> ring
  have hu : 2*d*u = d+r^2-1 := by
    dsimp only [u]
    field_simp [hd.ne']
  refine ⟨(i+u*a-v*b,u*b+v*a), ?_, ?_⟩
  · change (i+u*a-v*b-i)^2+(u*b+v*a-0)^2 = r^2
    calc
      _ = d*(u^2+v^2) := by dsimp only [d]; ring
      _ = r^2 := hm
  · change (i+u*a-v*b-(-1/2))^2+(u*b+v*a-b)^2 = 1
    have ha : i-(-1/2) = -a := by dsimp only [a]; ring
    calc
      _ = (u*a-v*b-a)^2+(u*b+v*a-b)^2 := by
        have heq : i+u*a-v*b-(-1/2) = u*a-v*b-a := by linarith only [ha]
        rw [heq]
      _ = d*(u^2+v^2)-2*d*u+d := by dsimp only [d]; ring
      _ = 1 := by rw [hm, hu]; ring

theorem OMA.solution : type_of% @OMA.S_mse_4191843.main := by
  obtain ⟨p,h₁,h₂⟩ := seed
  refine ⟨p,?_⟩
  intro f hf
  have hr : rotate (0,0) = (0,0) := by simp [rotate]
  have hs : reflect (0,0) = (0,0) := by simp [reflect]
  have hpR (q : Point) : sqDist (rotate q) (0,0) = sqDist q (0,0) := by
    rw [← hr, rotateDistance, hr]
  have hpS (q : Point) : sqDist (reflect q) (0,0) = sqDist q (0,0) := by
    rw [← hs, reflectDistance, hs]
  simp only [symmetries,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Function.comp_def, rotateDistance, reflectDistance, hpR,hpS,h₁,h₂]