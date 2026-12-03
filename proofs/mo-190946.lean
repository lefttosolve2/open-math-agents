import OMAStatements.S_mo_190946

-- Problem: mo-190946 (statement written in this run, statements/mo-190946.lean)
-- Credit: @julianibarz

namespace Equipartitions
open OMA.S_mo_190946

-- A perimeter-halving cut of an equilateral triangle either keeps a corner
-- or keeps the complement of a corner, with the ending vertex listed once.
lemma area_triangle (a b c : Point) :
    area [a,b,c] = (cross a b + cross b c + cross c a) / 2 := by
  simp [area, vertex, Finset.sum_range_succ]

lemma area_quad (a b c d : Point) :
    area [a,b,c,d] = (cross a b + cross b c + cross c d + cross d a) / 2 := by
  simp [area, vertex, Finset.sum_range_succ]

lemma triangle_cut_length (a b c : Point) (d : ℝ)
    (ha : distance a b = d) (hb : distance b c = d) (hc : distance c a = d)
    (i : ℕ) (t : ℝ) (hi : i < 3) :
    arclength [a,b,c] (i,t) = (i + t) * d := by
  interval_cases i <;>
    norm_num [arclength, edge, vertex, Finset.sum_range_succ, ha, hb, hc] <;> ring

lemma triangle_perim (a b c : Point) (d : ℝ)
    (ha : distance a b = d) (hb : distance b c = d) (hc : distance c a = d) :
    perimeter [a,b,c] = 3*d := by
  simp [perimeter, edge, vertex, Finset.sum_range_succ, ha, hb, hc]
  ring

lemma triangle_cut_abs (a b c : Point) {d : ℝ}
    (hd : 0 < d)
    (ha : distance a b = d) (hb : distance b c = d) (hc : distance c a = d)
    {i j : ℕ} {t u : ℝ} (h : Bisects [a,b,c] (i,t) (j,u)) :
    |(j : ℝ) + u - (i + t)| = 3/2 := by
  rcases h with ⟨hi, hj, h⟩
  rw [triangle_cut_length a b c d ha hb hc j u hj.1,
      triangle_cut_length a b c d ha hb hc i t hi.1,
      triangle_perim a b c d ha hb hc] at h
  rw [← sub_mul, abs_mul, abs_of_pos hd] at h
  apply (mul_right_cancel₀ hd.ne')
  linarith

lemma area_corner (a b c : Point) (t u : ℝ) :
    area [interpolate a b t, b, interpolate b c u] =
      (1-t)*u * area [a,b,c] := by
  simp only [area_triangle, interpolate, cross]
  ring

lemma area_complement (a b c : Point) (t u : ℝ) :
    area [interpolate a b t, b, c, interpolate c a u] =
      (1-t*(1-u)) * area [a,b,c] := by
  simp only [area_triangle, area_quad, interpolate, cross]
  ring

lemma area_complement_zero (a b c : Point) (t : ℝ) :
    area [interpolate a b t, b, c] = (1-t) * area [a,b,c] := by
  simp only [area_triangle, interpolate, cross]
  ring

lemma interpolate_zero (a b : Point) : interpolate a b 0 = a := by
  simp [interpolate]

lemma area_cycle (a b c : Point) :
    area [b,c,a] = area [a,b,c] := by
  simp only [area_triangle]
  ring

lemma area_cycle' (a b c : Point) :
    area [c,a,b] = area [a,b,c] :=
  (area_cycle b c a).trans (area_cycle a b c)

lemma corner_bound {S t u : ℝ} (hS : 0 < S) (h : u = t + 1/2) :
    (1-t)*u*S ≤ 9/16*S ∧ ((1-t)*u*S = 9/16*S → t = 1/4 ∧ u = 3/4) := by
  have hprod : (1-t)*u = 9/16 - (t-1/4)^2 := by
    rw [h]
    ring
  rw [hprod]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (t-1/4)]) hS.le
  · intro he
    have he' : 9/16 - (t-1/4)^2 = (9:ℝ)/16 := mul_right_cancel₀ hS.ne' he
    have he'' : (t-1/4)^2 = 0 := by linarith
    have ht : t-1/4 = 0 := by simpa using he''
    constructor <;> linarith

lemma complement_bound {S t u : ℝ} (hS : 0 < S)
    (hu : 0 ≤ u) (ht : t ≤ 1) (h : t = u + 1/2) :
    (1-t*(1-u))*S < 9/16*S := by
  apply mul_lt_mul_of_pos_right _ hS
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) hu]

noncomputable def corner (a b c : Point) : Polygon :=
  [interpolate a b (1/4), b, interpolate b c (3/4)]

lemma corner_result {a b c : Point} {t u : ℝ}
    (hS : 0 < area [a,b,c]) (h : u = t + 1/2) :
    let Q := [interpolate a b t, b, interpolate b c u]
    area Q ≤ 9/16*area [a,b,c] ∧
      (area Q = 9/16*area [a,b,c] → Q = corner a b c) := by
  dsimp only
  rw [area_corner]
  obtain ⟨hle, heq⟩ := corner_bound hS h
  refine ⟨hle, fun he => ?_⟩
  obtain ⟨rfl, rfl⟩ := heq he
  rfl

lemma equilateral_bounds (a b c : Point) {d : ℝ}
    (hd : 0 < d) (ha : distance a b = d) (hb : distance b c = d) (hc : distance c a = d)
    (hS : 0 < area [a,b,c]) {Q : Polygon} (hQ : Step [a,b,c] Q) :
    area Q ≤ 9/16*area [a,b,c] ∧
      (area Q = 9/16*area [a,b,c] →
        Q = corner a b c ∨ Q = corner b c a ∨ Q = corner c a b) := by
  rcases hQ with ⟨⟨i,t⟩, ⟨j,u⟩, h, rfl⟩
  have habs := triangle_cut_abs a b c hd ha hb hc h
  rcases h.1 with ⟨hi, ht, ht'⟩
  rcases h.2.1 with ⟨hj, hu, hu'⟩
  change i < 3 at hi
  change j < 3 at hj
  change 0 ≤ t at ht
  change t < 1 at ht'
  change 0 ≤ u at hu
  change u < 1 at hu'
  have hS' : 0 < area [b,c,a] := by rwa [area_cycle a b c]
  have hS'' : 0 < area [c,a,b] := by rwa [area_cycle' a b c]
  -- The same-edge cases are impossible. The other six cases depend on
  -- which edge comes next in the cyclic order.
  interval_cases i <;> interval_cases j <;> norm_num at habs
  all_goals try
    exfalso
    have hlt : |u-t| < (3:ℝ)/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 + u - t)] at habs
    have htu : u = t + 1/2 := by linarith
    have hu0 : u ≠ 0 := by linarith
    have hbound := corner_result hS htu
    norm_num [piece, endpoint, vertex, hu0]
    exact ⟨hbound.1, fun he => Or.inl (hbound.2 he)⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ 2 + u - t)] at habs
    have htu : t = u + 1/2 := by linarith
    have hbound := complement_bound hS hu ht'.le htu
    by_cases hu0 : u = 0
    · subst u
      norm_num [piece, endpoint, vertex, interpolate_zero]
      rw [area_complement_zero]
      exact ⟨by simpa using hbound.le, fun he => (hbound.ne (by simpa using he)).elim⟩
    · norm_num [piece, endpoint, vertex, List.range_succ, hu0]
      rw [area_complement]
      exact ⟨hbound.le, fun he => (hbound.ne he).elim⟩
  · rw [abs_of_nonpos (by linarith : u - (1 + t) ≤ 0)] at habs
    have htu : t = u + 1/2 := by linarith
    have hbound := complement_bound hS' hu ht'.le htu
    rw [area_cycle a b c] at hbound
    by_cases hu0 : u = 0
    · subst u
      norm_num [piece, endpoint, vertex]
      rw [show interpolate a b 0 = a by simp [interpolate], area_complement_zero,
        area_cycle a b c]
      exact ⟨by simpa using hbound.le, fun he => hbound.ne (by simpa using he) |>.elim⟩
    · norm_num [piece, endpoint, vertex, List.range_succ, hu0]
      rw [area_complement, area_cycle a b c]
      exact ⟨hbound.le, fun he => (hbound.ne he).elim⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ 2 + u - (1 + t))] at habs
    have htu : u = t + 1/2 := by linarith
    have hu0 : u ≠ 0 := by linarith
    have hbound := corner_result hS' htu
    rw [area_cycle a b c] at hbound
    norm_num [piece, endpoint, vertex, hu0]
    exact ⟨hbound.1, fun he => Or.inr (Or.inl (hbound.2 he))⟩
  · rw [abs_of_nonpos (by linarith : u - (2 + t) ≤ 0)] at habs
    have htu : u = t + 1/2 := by linarith
    have hu0 : u ≠ 0 := by linarith
    have hbound := corner_result hS'' htu
    rw [area_cycle' a b c] at hbound
    norm_num [piece, endpoint, vertex, hu0]
    exact ⟨hbound.1, fun he => Or.inr (Or.inr (hbound.2 he))⟩
  · rw [abs_of_nonpos (by linarith : 1 + u - (2 + t) ≤ 0)] at habs
    have htu : t = u + 1/2 := by linarith
    have hbound := complement_bound hS'' hu ht'.le htu
    rw [area_cycle' a b c] at hbound
    by_cases hu0 : u = 0
    · subst u
      norm_num [piece, endpoint, vertex]
      rw [show interpolate b c 0 = b by simp [interpolate], area_complement_zero,
        area_cycle' a b c]
      exact ⟨by simpa using hbound.le, fun he => hbound.ne (by simpa using he) |>.elim⟩
    · norm_num [piece, endpoint, vertex, List.range_succ, hu0]
      rw [area_complement, area_cycle' a b c]
      exact ⟨hbound.le, fun he => (hbound.ne he).elim⟩

lemma corner_area (a b c : Point) : area (corner a b c) = 9/16 * area [a,b,c] := by
  rw [corner, area_corner]
  ring

lemma corner_step (a b c : Point) {d : ℝ}
    (hd : 0 < d) (ha : distance a b = d) (hb : distance b c = d) (hc : distance c a = d) :
    Step [a,b,c] (corner a b c) := by
  refine ⟨(0,1/4), (1,3/4), ⟨?_, ?_, ?_⟩, ?_⟩
  · norm_num [valid]
  · norm_num [valid]
  · rw [triangle_cut_length a b c d ha hb hc 0 _ (by omega),
      triangle_cut_length a b c d ha hb hc 1 _ (by omega),
      triangle_perim a b c d ha hb hc]
    rw [abs_of_nonneg (by push_cast; linarith)]
    push_cast
    linarith
  · norm_num [corner, piece, endpoint, vertex]

lemma scaled_distance (o a b : Point) :
    distance (interpolate o a (3/4)) (interpolate o b (3/4)) = (3/4) * distance a b := by
  unfold distance
  calc
    _ = Real.sqrt ((3/4)^2 * ((b.1-a.1)^2 + (b.2-a.2)^2)) := by
      congr 1
      simp only [interpolate]
      ring
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/4)]

lemma reverse_interpolate (a b : Point) :
    interpolate a b (1/4) = interpolate b a (3/4) := by
  apply Prod.ext <;> simp only [interpolate] <;> ring

def Equilateral (P : Polygon) : Prop :=
  ∃ a b c : Point, ∃ d : ℝ, P = [a,b,c] ∧ 0 < d ∧
    distance a b = d ∧ distance b c = d ∧ distance c a = d ∧ 0 < area P

lemma corner_equilateral (a b c : Point) {d : ℝ}
    (hd : 0 < d) (ha : distance a b = d) (hb : distance b c = d) (hc : distance c a = d)
    (hS : 0 < area [a,b,c]) : Equilateral (corner a b c) := by
  have self : interpolate b b (3/4) = b := by
    apply Prod.ext <;> simp only [interpolate] <;> ring
  refine ⟨interpolate a b (1/4), b, interpolate b c (3/4), (3/4)*d, rfl, by positivity,
    ?_, ?_, ?_, ?_⟩
  · rw [reverse_interpolate]
    simpa [self, ha] using scaled_distance b a b
  · simpa [self, hb] using scaled_distance b b c
  · rw [reverse_interpolate, scaled_distance, hc]
  · rw [corner_area]
    positivity

lemma equilateral_greedy {P : Polygon} (hP : Equilateral P) : ∃ G, GreedyStep P G := by
  obtain ⟨a,b,c,d,rfl,hd,ha,hb,hc,hS⟩ := hP
  refine ⟨corner a b c, corner_step a b c hd ha hb hc, fun Q hQ => ?_⟩
  rw [corner_area]
  exact (equilateral_bounds a b c hd ha hb hc hS hQ).1

lemma equilateral_step_bound {P Q : Polygon} (hP : Equilateral P) (hQ : Step P Q) :
    area Q ≤ 9/16 * area P := by
  obtain ⟨a,b,c,d,rfl,hd,ha,hb,hc,hS⟩ := hP
  exact (equilateral_bounds a b c hd ha hb hc hS hQ).1

lemma equilateral_greedy_shape {P G : Polygon} (hP : Equilateral P) (hG : GreedyStep P G) :
    Equilateral G ∧ area G = 9/16 * area P := by
  obtain ⟨a,b,c,d,rfl,hd,ha,hb,hc,hS⟩ := hP
  obtain ⟨hle,hshape⟩ := equilateral_bounds a b c hd ha hb hc hS hG.1
  have he : area G = 9/16 * area [a,b,c] := by
    apply le_antisymm hle
    rw [← corner_area]
    exact hG.2 _ (corner_step a b c hd ha hb hc)
  refine ⟨?_, he⟩
  rcases hshape he with rfl | rfl | rfl
  · exact corner_equilateral a b c hd ha hb hc hS
  · exact corner_equilateral b c a hd hb hc ha (by rwa [area_cycle a b c])
  · exact corner_equilateral c a b hd hc ha hb (by rwa [area_cycle' a b c])

lemma vertex_cut_area (a b c : Point) (u : ℝ) :
    area [b,c,interpolate c a u] = u * area [a,b,c] := by
  simp only [area_triangle, cross, interpolate]
  ring

lemma equilateral_example :
    ∃ P Q R : Polygon, ConvexPolygon P ∧ Equilateral P ∧ Step P Q ∧ Step Q R ∧
      (81/256:ℝ) * area P < area R := by
  let s : ℝ := Real.sqrt 3
  let A : Point := (0,0)
  let B : Point := (2,0)
  let C : Point := (1,s)
  -- First cut from A to the midpoint M of BC. Then cut from B to MA.
  let M : Point := (3/2,s/2)
  let u : ℝ := (s+1)/(2*s)
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by
    by_contra! h
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h)]
  have hslt : s < 2 := by
    by_contra! h
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h)]
  have hu : 0 < u := by dsimp [u]; positivity
  have hult : u < 1 := (div_lt_iff₀ (by positivity : 0 < 2*s)).2 (by linarith)
  have hus : u*s = (s+1)/2 := by
    dsimp [u]
    field_simp
  have sqrt_four : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAB : distance A B = 2 := by norm_num [distance, A, B, sqrt_four]
  have hBC : distance B C = 2 := by norm_num [distance, B, C, hs2, sqrt_four]
  have hCA : distance C A = 2 := by norm_num [distance, A, C, hs2, sqrt_four]
  have hBM : distance B M = 1 := by
    calc
      _ = Real.sqrt 1 := by
        unfold distance
        congr 1
        change (3/2-2)^2+(s/2-0)^2 = (1:ℝ)
        nlinarith
      _ = 1 := Real.sqrt_one
  have hMA : distance M A = s := by
    calc
      _ = Real.sqrt (s^2) := by
        unfold distance
        congr 1
        change (0-3/2)^2+(0-s/2)^2 = s^2
        nlinarith
      _ = s := Real.sqrt_sq hs.le
  have hmid : interpolate B C (1/2) = M := by
    apply Prod.ext <;> simp only [interpolate, B, C, M] <;> ring
  have harea : area [A,B,C] = s := by
    simp only [area_triangle, cross, A, B, C]
    ring
  have harea' : area [A,B,M] = s/2 := by
    simp only [area_triangle, cross, A, B, M]
    ring
  refine ⟨[A,B,C], [A,B,M], [B,M,interpolate M A u], ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num [A,B,C], harea ▸ hs, ?_⟩
    intro i j k hij hjk hk
    change k < 3 at hk
    have hi : i < 1 := by omega
    have hj : j = 1 := by omega
    have hk' : k = 2 := by omega
    interval_cases i
    subst j
    subst k
    change 0 ≤ orient A B C
    simp [orient, cross, A, B, C, hs.le]
  · exact ⟨A,B,C,2,rfl,by norm_num,hAB,hBC,hCA,harea ▸ hs⟩
  · refine ⟨(0,0), (1,1/2), ⟨?_, ?_, ?_⟩, ?_⟩
    · norm_num [valid]
    · norm_num [valid]
    · rw [triangle_cut_length A B C 2 hAB hBC hCA 0 _ (by omega),
        triangle_cut_length A B C 2 hAB hBC hCA 1 _ (by omega),
        triangle_perim A B C 2 hAB hBC hCA]
      norm_num
    · norm_num [piece, endpoint, vertex, interpolate_zero, hmid]
  · refine ⟨(1,0), (2,u), ⟨?_, ?_, ?_⟩, ?_⟩
    · norm_num [valid]
    · exact ⟨by norm_num, hu.le, hult⟩
    · norm_num [arclength, perimeter, edge, vertex, Finset.sum_range_succ, hAB, hBM, hMA, hus]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · norm_num [piece, endpoint, vertex, interpolate_zero, hu.ne']
  · rw [vertex_cut_area, harea, harea']
    linarith

end Equipartitions

theorem OMA.solution : type_of% @OMA.S_mo_190946.main := by
  open OMA.S_mo_190946 Equipartitions in
  obtain ⟨P,Q,R,hconv,hP,hPQ,hQR,hR⟩ := equilateral_example
  obtain ⟨G,hG⟩ := equilateral_greedy hP
  obtain ⟨H,hH⟩ := equilateral_greedy (equilateral_greedy_shape hP hG).1
  refine ⟨P,Q,R,hconv,hPQ,hQR,⟨G,H,hG,hH⟩,?_⟩
  intro G' H' hG' hH'
  obtain ⟨hshape, harea⟩ := equilateral_greedy_shape hP hG'
  have hbound := equilateral_step_bound hshape hH'.1
  rw [harea] at hbound
  linarith
