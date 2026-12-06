import OMAStatements.S_mo_384904
namespace OMA.Reu
noncomputable def s3 : ℝ := Real.sqrt 3
lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s3_pos : 0 < s3 := Real.sqrt_pos.2 (by norm_num)
lemma s3_gt : 1.7 < s3 := by nlinarith [s3_sq, s3_pos]
lemma s3_lt : s3 < 1.8 := by nlinarith [s3_sq, s3_pos]

lemma cone_bounds (c t : ℝ) (h0 : c^2+t^2 = 1)
  (a : s3/2*c + t/2 ≥ 1/2) (a' : s3/2*c - t/2 ≥ 1/2) :
  4/5 ≤ c ∧ c ≤ 1 ∧ -1/2 ≤ t ∧ t ≤ 1/2 ∧ s3/2*c - t/2 ≤ 1 ∧ s3/2*c + t/2 ≤ 1 := by
  have hs := s3_sq; have hs0 := s3_pos; have hl := s3_lt
  have hsc : s3 * c ≥ 1 := by linarith
  have cpos : 0 < c := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0.le hc]
  have e1 : (s3*c)^2 = 3*c^2 := by rw [mul_pow, hs]
  have ht1 : t ≤ 1/2 := by nlinarith
  have ht2 : -1/2 ≤ t := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  refine ⟨by nlinarith, hc1, ht2, ht1, ?_, ?_⟩
  · nlinarith [sq_nonneg (s3/2 - c), sq_nonneg (t + 1/2)]
  · nlinarith [sq_nonneg (s3/2 - c), sq_nonneg (t - 1/2)]

lemma PL (c0 t0 c1 t1 : ℝ) (h0 : c0^2+t0^2 = 1) (h1 : c1^2+t1^2 = 1)
  (a0 : s3/2*c0 + t0/2 ≥ 1/2) (a0' : s3/2*c0 - t0/2 ≥ 1/2)
  (a1 : s3/2*c1 + t1/2 ≥ 1/2) (a1' : s3/2*c1 - t1/2 ≥ 1/2)
  (h : -(s3/2)*c0 + t0/2 - (-1/2*(c0*c1+t0*t1) + s3/2*(t0*c1 - c0*t1)) ≤ -1/2) :
  t1 ≤ t0 := by
  have hs := s3_sq; have hs0 := s3_pos; have hg := s3_gt
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := cone_bounds c0 t0 h0 a0 a0'
  obtain ⟨d1, d2, d3, d4, -, -⟩ := cone_bounds c1 t1 h1 a1 a1'
  set S := t0*c1 - c0*t1 with hS
  set C := c0*c1 + t0*t1 with hC
  have hSC : S^2 + C^2 = 1 := by rw [hS, hC]; linear_combination (c1^2 + t1^2) * h0 + h1
  have hcc : c0*c1 ≥ 16/25 := by
    have := mul_le_mul b1 d1 (by norm_num) (by linarith); linarith
  have htt : t0*t1 ≥ -1/4 := by
    have e1 := mul_nonneg (by linarith : (0:ℝ) ≤ t0 + 1/2) (by linarith : (0:ℝ) ≤ t1 + 1/2)
    have e2 := mul_nonneg (by linarith : (0:ℝ) ≤ 1/2 - t0) (by linarith : (0:ℝ) ≤ 1/2 - t1)
    nlinarith only [e1, e2]
  have hCp : C ≥ 0 := by rw [hC]; linarith
  have hS2 : S^2 ≤ 1 := by nlinarith only [hSC, sq_nonneg C]
  have hS1 : S ≥ -1 := by nlinarith only [hS2]
  have hmain : s3 * S ≥ C - 1 := by linarith
  have hSnn : S ≥ 0 := by
    by_contra hneg
    push Not at hneg
    have m := mul_le_mul_of_nonneg_right hmain (by linarith : (0:ℝ) ≤ 1 + C)
    have : s3 * (1 + C) + S > 0 := by nlinarith only [mul_nonneg hs0.le hCp, hg, hS1]
    nlinarith only [m, hSC, mul_pos_of_neg_of_neg hneg (by linarith : -(s3 * (1 + C) + S) < 0)]
  have key : S * (c0 + c1) = (t0 - t1) * (c1 * (c0 + c1) + t1 * (t0 + t1)) := by
    rw [hS]; linear_combination t1 * h1 - t1 * h0
  have br : c1 * (c0 + c1) + t1 * (t0 + t1) > 0 := by
    nlinarith only [hcc, htt, mul_le_mul d1 d1 (by norm_num) (by linarith), sq_nonneg t1]
  by_contra hlt; push Not at hlt
  nlinarith only [key, mul_pos (by linarith : (0:ℝ) < t1 - t0) br, mul_nonneg hSnn (by linarith : (0:ℝ) ≤ c0 + c1)]

noncomputable def vx : Fin 3 → ℝ := ![0, -1/2, 1/2]
noncomputable def vy : Fin 3 → ℝ := ![s3/3, -s3/6, -s3/6]

lemma arc_ct (c0 t0 c1 t1 c2 t2 : ℝ) (h0 : c0^2+t0^2 = 1) (h1 : c1^2+t1^2 = 1) (h2 : c2^2+t2^2 = 1)
  (a0 : s3/2*c0 + t0/2 ≥ 1/2) (a0' : s3/2*c0 - t0/2 ≥ 1/2)
  (a1 : s3/2*c1 + t1/2 ≥ 1/2) (a1' : s3/2*c1 - t1/2 ≥ 1/2)
  (a2 : s3/2*c2 + t2/2 ≥ 1/2) (a2' : s3/2*c2 - t2/2 ≥ 1/2)
  (h01 : -(s3/2)*c0 + t0/2 - (-1/2*(c0*c1+t0*t1) + s3/2*(t0*c1 - c0*t1)) ≤ -1/2)
  (h12 : -(s3/2)*c1 + t1/2 - (-1/2*(c1*c2+t1*t2) + s3/2*(t1*c2 - c1*t2)) ≤ -1/2)
  (h02 : -(s3/2)*c0 + (-t0)/2 - (-1/2*(c0*c2+(-t0)*(-t2)) + s3/2*((-t0)*c2 - c0*(-t2))) ≤ -1/2) :
  False := by
  have p1 := PL c0 t0 c1 t1 h0 h1 a0 a0' a1 a1' h01
  have p2 := PL c1 t1 c2 t2 h1 h2 a1 a1' a2 a2' h12
  have p3 := PL c0 (-t0) c2 (-t2) (by linear_combination h0) (by linear_combination h2)
    (by linarith) (by linarith) (by linarith) (by linarith) h02
  have e1 : t1 = t0 := by linarith
  have e2 : t2 = t0 := by linarith
  obtain ⟨b1, b2, -⟩ := cone_bounds c0 t0 h0 a0 a0'
  obtain ⟨d1, -⟩ := cone_bounds c1 t1 h1 a1 a1'
  obtain ⟨f1, -⟩ := cone_bounds c2 t2 h2 a2 a2'
  rw [e1] at h1; rw [e2] at h2
  have ec : c1 = c0 := by nlinarith
  have ec2 : c2 = c0 := by nlinarith
  rw [e1, ec] at h01; rw [e2, ec2] at h02
  have hs := s3_sq; have hl := s3_lt
  have q1 : -(s3/2)*c0 + t0/2 + 1/2 ≤ -1/2 := by linear_combination h01 - (1/2) * h0
  have q2 : -(s3/2)*c0 - t0/2 + 1/2 ≤ -1/2 := by linear_combination h02 - (1/2) * h0
  nlinarith

lemma arc_final (x0 y0 x1 y1 x2 y2 : ℝ) (u0 : x0^2+y0^2 = 1) (u1 : x1^2+y1^2 = 1) (u2 : x2^2+y2^2 = 1)
  (m01 : x0 * (vx 0 - vx 1) + y0 * (vy 0 - vy 1) ≥ 1/2)
  (m02 : x0 * (vx 0 - vx 2) + y0 * (vy 0 - vy 2) ≥ 1/2)
  (m10 : x1 * (vx 1 - vx 0) + y1 * (vy 1 - vy 0) ≥ 1/2)
  (m12 : x1 * (vx 1 - vx 2) + y1 * (vy 1 - vy 2) ≥ 1/2)
  (m20 : x2 * (vx 2 - vx 0) + y2 * (vy 2 - vy 0) ≥ 1/2)
  (m21 : x2 * (vx 2 - vx 1) + y2 * (vy 2 - vy 1) ≥ 1/2)
  (k01 : x0 * (vx 1 - x1 - vx 0) + y0 * (vy 1 - y1 - vy 0) ≤ -1/2)
  (k12 : x1 * (vx 2 - x2 - vx 1) + y1 * (vy 2 - y2 - vy 1) ≤ -1/2)
  (k02 : x0 * (vx 2 - x2 - vx 0) + y0 * (vy 2 - y2 - vy 0) ≤ -1/2) : False := by
  have hs := s3_sq
  simp only [vx, vy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at *
  obtain ⟨c1, t1, rfl, rfl⟩ : ∃ c t, x1 = -s3/2*c + t/2 ∧ y1 = -c/2 - s3/2*t :=
    ⟨-s3/2*x1 - y1/2, x1/2 - s3/2*y1, by linear_combination (-x1/4)*hs, by linear_combination (-y1/4)*hs⟩
  obtain ⟨c2, t2, rfl, rfl⟩ : ∃ c t, x2 = s3/2*c + t/2 ∧ y2 = -c/2 + s3/2*t :=
    ⟨s3/2*x2 - y2/2, x2/2 + s3/2*y2, by linear_combination (-x2/4)*hs, by linear_combination (-y2/4)*hs⟩
  exact arc_ct y0 (-x0) c1 t1 c2 t2 (by linear_combination u0)
    (by linear_combination u1 - (c1^2/4 + t1^2/4) * hs)
    (by linear_combination u2 - (c2^2/4 + t2^2/4) * hs)
    (by linear_combination m02) (by linear_combination m01)
    (by linear_combination m10 + (t1/4) * hs) (by linear_combination m12)
    (by linear_combination m21) (by linear_combination m20 - (t2/4) * hs)
    (by linear_combination k01) (by linear_combination k12 - (c1*c2/4 + t1*t2/4) * hs)
    (by linear_combination k02)


lemma fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

lemma vx0 : vx 0 = 0 := rfl
lemma vx1 : vx 1 = -1/2 := rfl
lemma vx2 : vx 2 = 1/2 := rfl
lemma vy0 : vy 0 = s3/3 := rfl
lemma vy1 : vy 1 = -s3/6 := rfl
lemma vy2 : vy 2 = -s3/6 := rfl

lemma tri (i j : Fin 3) (h : i ≠ j) : (vx i - vx j)^2 + (vy i - vy j)^2 = 1 := by
  have hs := s3_sq
  obtain rfl | rfl | rfl := fin3 i <;> obtain rfl | rfl | rfl := fin3 j <;> simp only [vx0, vx1, vx2, vy0, vy1, vy2] <;> simp at h <;> nlinarith

lemma dotv (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (vx a - vx c) * (vx b - vx c) + (vy a - vy c) * (vy b - vy c) = 1/2 := by
  have hs := s3_sq
  obtain rfl | rfl | rfl := fin3 a <;> obtain rfl | rfl | rfl := fin3 b <;> obtain rfl | rfl | rfl := fin3 c <;> simp only [vx0, vx1, vx2, vy0, vy1, vy2] <;> simp at hab hac hbc <;> nlinarith

def KK (y0 y1 : ℝ) : Prop := ∀ k : Fin 3, (y0 - vx k)^2 + (y1 - vy k)^2 ≤ 1

def inC (j : Fin 3) (u0 u1 : ℝ) : Prop :=
  ∀ m : Fin 3, m ≠ j → u0 * (vx m - vx j) + u1 * (vy m - vy j) ≥ 1/2

lemma third (j k : Fin 3) (h : j ≠ k) : ∃ l : Fin 3, l ≠ j ∧ l ≠ k ∧ ∀ m : Fin 3, m = j ∨ m = k ∨ m = l := by
  fin_cases j <;> fin_cases k <;> simp at h ⊢ <;> decide

/-- generic cone lower bound -/
lemma coneLB_g (a0 a1 b0 b1 d0 d1 u0 u1 : ℝ)
    (ha : a0^2 + a1^2 = 1) (hb : b0^2 + b1^2 = 1) (hab : a0*b0 + a1*b1 = 1/2)
    (hu : u0^2 + u1^2 = 1) (hp : u0*a0 + u1*a1 ≥ 1/2) (hq : u0*b0 + u1*b1 ≥ 1/2)
    (hda : 2*(d0*a0 + d1*a1) ≥ d0^2 + d1^2) (hdb : 2*(d0*b0 + d1*b1) ≥ d0^2 + d1^2) :
    u0*d0 + u1*d1 ≥ (d0^2 + d1^2)/3 := by
  set p := u0*a0 + u1*a1
  set q := u0*b0 + u1*b1
  have key : (u0*d0 + u1*d1) * (3/4) = (p - q/2) * (d0*a0 + d1*a1) + (q - p/2) * (d0*b0 + d1*b1) := by
    have e : (u0*d0 + u1*d1) * ((a0^2+a1^2)*(b0^2+b1^2) - (a0*b0+a1*b1)^2)
      = p*(d0*a0+d1*a1)*(b0^2+b1^2) - p*(d0*b0+d1*b1)*(a0*b0+a1*b1)
        - q*(d0*a0+d1*a1)*(a0*b0+a1*b1) + q*(d0*b0+d1*b1)*(a0^2+a1^2) := by
      simp only [p, q]; ring
    rw [ha, hb, hab] at e; linarith
  have hq1 : q ≤ 1 := by nlinarith [sq_nonneg (u0*b1 - u1*b0), sq_nonneg (q - 1)]
  have hp1 : p ≤ 1 := by nlinarith [sq_nonneg (u0*a1 - u1*a0), sq_nonneg (p - 1)]
  have h1 : (p - q/2) * (d0*a0 + d1*a1) ≥ (p - q/2) * ((d0^2+d1^2)/2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (q - p/2) * (d0*b0 + d1*b1) ≥ (q - p/2) * ((d0^2+d1^2)/2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [sq_nonneg d0, sq_nonneg d1]

/-- generic edge lemma -/
lemma edge_g (a0 a1 b0 b1 u0 u1 : ℝ)
    (ha : a0^2 + a1^2 = 1) (hb : b0^2 + b1^2 = 1) (hab : a0*b0 + a1*b1 = 1/2)
    (hu : u0^2 + u1^2 = 1) (hp : u0*a0 + u1*a1 = 1/2) (hq : u0*b0 + u1*b1 ≥ 1/2) :
    u0 = b0 ∧ u1 = b1 := by
  set r0 := u0 - b0
  set r1 := u1 - b1
  have hr1 : r0*a0 + r1*a1 = 0 := by simp only [r0, r1]; linarith
  set s := r0*b0 + r1*b1
  have hs : s ≥ -1/2 := by simp only [s, r0, r1]; nlinarith
  have hn : r0^2 + r1^2 = -2*s := by simp only [s, r0, r1]; nlinarith
  have g : (r0^2 + r1^2) * ((a0^2+a1^2)*(b0^2+b1^2) - (a0*b0+a1*b1)^2)
      = (r0*a0+r1*a1)^2*(b0^2+b1^2) - 2*(r0*a0+r1*a1)*s*(a0*b0+a1*b1) + s^2*(a0^2+a1^2) := by
    simp only [s]; ring
  rw [ha, hb, hab, hr1] at g
  have hs0 : s = 0 := by nlinarith
  have : r0^2 + r1^2 = 0 := by rw [hn, hs0]; ring
  have h0 : r0 = 0 := by nlinarith [sq_nonneg r0, sq_nonneg r1]
  have h1 : r1 = 0 := by nlinarith [sq_nonneg r0, sq_nonneg r1]
  constructor <;> [linarith; linarith]

lemma ub_g (u0 u1 d0 d1 : ℝ) (hu : u0^2 + u1^2 = 1) (hd : d0^2 + d1^2 ≤ 1) : u0*d0 + u1*d1 ≤ 1 := by
  nlinarith [sq_nonneg (u0*d1 - u1*d0), sq_nonneg (u0*d0 + u1*d1 - 1)]

lemma coneLB (j : Fin 3) (u0 u1 y0 y1 : ℝ) (hu : u0^2 + u1^2 = 1) (hc : inC j u0 u1)
    (hy : KK y0 y1) :
    u0*(y0 - vx j) + u1*(y1 - vy j) ≥ ((y0 - vx j)^2 + (y1 - vy j)^2)/3 := by
  obtain ⟨m, n, hmj, hnj, hmn⟩ : ∃ m n : Fin 3, m ≠ j ∧ n ≠ j ∧ m ≠ n := by
    fin_cases j
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have tm := tri m j hmj
  have tn := tri n j hnj
  have dmn := dotv m n j hmn hmj hnj
  have ym := hy m
  have yn := hy n
  exact coneLB_g (vx m - vx j) (vy m - vy j) (vx n - vx j) (vy n - vy j) _ _ u0 u1 tm tn dmn hu
    (by linarith [hc m hmj]) (by linarith [hc n hnj]) (by nlinarith) (by nlinarith)

lemma six (a b : ℝ) (h : a^2 - a*b + b^2 = 3/4) :
    (a ≥ 1/2 ∧ b ≥ 1/2) ∨ (b ≥ 1/2 ∧ b - a ≥ 1/2) ∨ (b - a ≥ 1/2 ∧ -a ≥ 1/2) ∨
    (-a ≥ 1/2 ∧ -b ≥ 1/2) ∨ (-b ≥ 1/2 ∧ a - b ≥ 1/2) ∨ (a - b ≥ 1/2 ∧ a ≥ 1/2) := by
  by_contra hc
  simp only [not_or, not_and_or, not_le] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;>
    nlinarith

lemma cover (u0 u1 : ℝ) (hu : u0^2 + u1^2 = 1) : ∃ j, inC j u0 u1 ∨ inC j (-u0) (-u1) := by
  have hs := s3_sq
  have hab : u0^2 - u0*(u0/2 + s3/2*u1) + (u0/2 + s3/2*u1)^2 = 3/4 := by nlinarith
  rcases six _ _ hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨1, Or.inl ?_⟩; intro m hm; obtain rfl | rfl | rfl := fin3 m <;> simp only [vx0, vx1, vx2, vy0, vy1, vy2] <;> simp at hm <;> linarith
  · refine ⟨0, Or.inr ?_⟩; intro m hm; obtain rfl | rfl | rfl := fin3 m <;> simp only [vx0, vx1, vx2, vy0, vy1, vy2] <;> simp at hm <;> linarith
  · refine ⟨2, Or.inl ?_⟩; intro m hm; obtain rfl | rfl | rfl := fin3 m <;> simp only [vx0, vx1, vx2, vy0, vy1, vy2] <;> simp at hm <;> linarith
  · refine ⟨1, Or.inr ?_⟩; intro m hm; obtain rfl | rfl | rfl := fin3 m <;> simp only [vx0, vx1, vx2, vy0, vy1, vy2] <;> simp at hm <;> linarith
  · refine ⟨0, Or.inl ?_⟩; intro m hm; obtain rfl | rfl | rfl := fin3 m <;> simp only [vx0, vx1, vx2, vy0, vy1, vy2] <;> simp at hm <;> linarith
  · refine ⟨2, Or.inr ?_⟩; intro m hm; obtain rfl | rfl | rfl := fin3 m <;> simp only [vx0, vx1, vx2, vy0, vy1, vy2] <;> simp at hm <;> linarith


abbrev E := EuclideanSpace ℝ (Fin 2)

lemma KK_V (j : Fin 3) : KK (vx j) (vy j) := by
  intro k
  by_cases h : k = j
  · subst h; simp
  · exact le_of_eq (tri j k (Ne.symm h))

lemma KK_Vu (j : Fin 3) (u0 u1 : ℝ) (hu : u0^2 + u1^2 = 1) (hc : inC j u0 u1) :
    KK (vx j + u0) (vy j + u1) := by
  intro k
  by_cases h : k = j
  · subst h; nlinarith
  · have t := tri j k (Ne.symm h)
    have := hc k h
    nlinarith

lemma width1 (u0 u1 x0 x1 y0 y1 : ℝ) (hu : u0^2 + u1^2 = 1) (hx : KK x0 x1) (hy : KK y0 y1) :
    u0*(y0 - x0) + u1*(y1 - x1) ≤ 1 := by
  obtain ⟨j, hj | hj⟩ := cover u0 u1 hu
  · have h1 := coneLB j u0 u1 x0 x1 hu hj hx
    have h2 := ub_g u0 u1 (y0 - vx j) (y1 - vy j) hu (hy j)
    nlinarith [sq_nonneg (x0 - vx j), sq_nonneg (x1 - vy j)]
  · have hu' : (-u0)^2 + (-u1)^2 = 1 := by nlinarith
    have h1 := coneLB j (-u0) (-u1) y0 y1 hu' hj hy
    have h2 := ub_g (-u0) (-u1) (x0 - vx j) (x1 - vy j) hu' (hx j)
    nlinarith [sq_nonneg (y0 - vx j), sq_nonneg (y1 - vy j)]

def wide (P : Set E) : Prop :=
  ∀ u0 u1 : ℝ, u0^2 + u1^2 = 1 → ∃ a ∈ P, ∃ b ∈ P, u0*(b 0 - a 0) + u1*(b 1 - a 1) ≥ 1/2

def inKP (P : Set E) : Prop := ∀ x ∈ P, KK (x 0) (x 1)

def Bt (P : Set E) (j : Fin 3) : Prop :=
  (∃ p ∈ P, p 0 = vx j ∧ p 1 = vy j) ∧ ∃ w0 w1 : ℝ, w0^2 + w1^2 = 1 ∧ inC j w0 w1 ∧
    ∀ x ∈ P, w0*(x 0 - vx j) + w1*(x 1 - vy j) ≤ 1/2

def At (P : Set E) (k : Fin 3) : Prop :=
  ∃ u0 u1 : ℝ, u0^2 + u1^2 = 1 ∧ inC k u0 u1 ∧ (∃ p ∈ P, p 0 = vx k + u0 ∧ p 1 = vy k + u1) ∧
    ∀ x ∈ P, u0*(x 0 - vx k) + u1*(x 1 - vy k) ≥ 1/2

lemma edge_idx (j k : Fin 3) (hkj : k ≠ j) (u0 u1 : ℝ) (hu : u0^2 + u1^2 = 1) (hc : inC j u0 u1)
    (hle : u0*(vx k - vx j) + u1*(vy k - vy j) ≤ 1/2) :
    ∃ l, l ≠ j ∧ l ≠ k ∧ u0 = vx l - vx j ∧ u1 = vy l - vy j := by
  obtain ⟨l, hlj, hlk, -⟩ := third j k (Ne.symm hkj)
  have := edge_g (vx k - vx j) (vy k - vy j) (vx l - vx j) (vy l - vy j) u0 u1
    (tri k j hkj) (tri l j hlj) (dotv k l j (Ne.symm hlk) hkj hlj) hu
    (le_antisymm hle (hc k hkj)) (hc l hlj)
  exact ⟨l, hlj, hlk, this.1, this.2⟩

lemma CL (P : Set E) (hK : inKP P) (hw : wide P) (k : Fin 3) (w0 w1 c : ℝ)
    (hu : w0^2 + w1^2 = 1)
    (hP : ∀ x ∈ P, w0 * x 0 + w1 * x 1 ≤ c) (hV : w0 * vx k + w1 * vy k ≥ c)
    (hKc : ∀ y0 y1, KK y0 y1 → w0*y0 + w1*y1 ≥ c - 1/2) :
    At P k ∨ ∃ j, j ≠ k ∧ Bt P j := by
  obtain ⟨a, ha, b, hb, hab⟩ := hw w0 w1 hu
  have hbP := hP b hb
  obtain ⟨j, hj | hj⟩ := cover w0 w1 hu
  · have hVj := hKc _ _ (KK_V j)
    have hc := coneLB j w0 w1 _ _ hu hj (hK a ha)
    have e0 : a 0 = vx j := by nlinarith [sq_nonneg (a 0 - vx j), sq_nonneg (a 1 - vy j)]
    have e1 : a 1 = vy j := by nlinarith [sq_nonneg (a 0 - vx j), sq_nonneg (a 1 - vy j)]
    by_cases hjk : j = k
    · subst hjk; exfalso; rw [e0, e1] at hab; linarith
    · right
      refine ⟨j, hjk, ⟨a, ha, e0, e1⟩, w0, w1, hu, hj, fun x hx => ?_⟩
      have := hP x hx; linarith
  · have hu' : (-w0)^2 + (-w1)^2 = 1 := by nlinarith
    have hVj := hKc _ _ (KK_Vu j (-w0) (-w1) hu' hj)
    have hd := hK a ha j
    have e : (a 0 - vx j + w0)^2 + (a 1 - vy j + w1)^2 ≤ 0 := by nlinarith
    have e0 : a 0 = vx j + -w0 := by nlinarith [sq_nonneg (a 0 - vx j + w0), sq_nonneg (a 1 - vy j + w1)]
    have e1 : a 1 = vy j + -w1 := by nlinarith [sq_nonneg (a 0 - vx j + w0), sq_nonneg (a 1 - vy j + w1)]
    have hbound : ∀ x ∈ P, (-w0)*(x 0 - vx j) + (-w1)*(x 1 - vy j) ≥ 1/2 := by
      intro x hx; have := hP x hx; nlinarith
    by_cases hjk : j = k
    · subst hjk; left
      exact ⟨-w0, -w1, hu', hj, ⟨a, ha, e0, e1⟩, hbound⟩
    · right
      have hle : (-w0)*(vx k - vx j) + (-w1)*(vy k - vy j) ≤ 1/2 := by
        rw [e0, e1] at hab; nlinarith
      obtain ⟨l, hlj, hlk, E0, E1⟩ := edge_idx j k (Ne.symm hjk) (-w0) (-w1) hu' hj hle
      refine ⟨l, hlk, ⟨a, ha, by rw [e0, E0]; ring, by rw [e1, E1]; ring⟩,
        vx j - vx l, vy j - vy l, tri j l (Ne.symm hlj), ?_, ?_⟩
      · intro m hm
        by_cases hmj : m = j
        · subst hmj; have := tri m l (Ne.symm hlj); nlinarith
        · have := dotv j m l (Ne.symm hmj) (Ne.symm hlj) hm; linarith
      · intro x hx
        have h1 := hbound x hx
        rw [E0, E1] at h1
        have t := tri j l (Ne.symm hlj)
        nlinarith

lemma BBg (A0 A1 B0 B1 L0 L1 : ℝ) (hAB : (A0-B0)^2 + (A1-B1)^2 = 1)
    (hAL : (A0-L0)^2 + (A1-L1)^2 = 1) (hBL : (B0-L0)^2 + (B1-L1)^2 = 1)
    (P : Set E) (hL : ∀ x ∈ P, (x 0 - L0)^2 + (x 1 - L1)^2 ≤ 1) (hw : wide P)
    (hB : ∃ p ∈ P, p 0 = B0 ∧ p 1 = B1) (hA : ∃ p ∈ P, p 0 = A0 ∧ p 1 = A1)
    (a0 a1 : ℝ) (ha : a0^2 + a1^2 = 1) (haB : a0*(B0-A0) + a1*(B1-A1) ≥ 1/2)
    (haL : a0*(L0-A0) + a1*(L1-A1) ≥ 1/2) (hPa : ∀ x ∈ P, a0*(x 0 - A0) + a1*(x 1 - A1) ≤ 1/2)
    (b0 b1 : ℝ) (hb : b0^2 + b1^2 = 1) (hbA : b0*(A0-B0) + b1*(A1-B1) ≥ 1/2)
    (hbL : b0*(L0-B0) + b1*(L1-B1) ≥ 1/2) (hPb : ∀ x ∈ P, b0*(x 0 - B0) + b1*(x 1 - B1) ≤ 1/2) :
    False := by
  have hs := s3_sq; have hs0 := s3_pos; have hsl := s3_lt
  obtain ⟨p, hp, hp0, hp1⟩ := hB
  obtain ⟨q, hq, hq0, hq1⟩ := hA
  have h1 := hPa p hp
  have h2 := hPb q hq
  rw [hp0, hp1] at h1
  rw [hq0, hq1] at h2
  obtain ⟨ea0, ea1⟩ := edge_g (B0-A0) (B1-A1) (L0-A0) (L1-A1) a0 a1 (by linear_combination hAB)
    (by linear_combination hAL) (by linear_combination (hAB + hAL - hBL)/2) ha
    (le_antisymm h1 haB) haL
  obtain ⟨eb0, eb1⟩ := edge_g (A0-B0) (A1-B1) (L0-B0) (L1-B1) b0 b1 (by linear_combination hAB)
    (by linear_combination hBL) (by linear_combination (hAB + hBL - hAL)/2) hb
    (le_antisymm h2 hbA) hbL
  have hN : ((A0+B0-2*L0)/s3)^2 + ((A1+B1-2*L1)/s3)^2 = 1 := by
    rw [div_pow, div_pow, hs]; field_simp
    linear_combination 2*hAL + 2*hBL - hAB
  obtain ⟨x, hx, y, hy, hxy⟩ := hw _ _ hN
  have hx1 := hPa x hx
  have hx2 := hPb x hx
  rw [ea0, ea1] at hx1
  rw [eb0, eb1] at hx2
  have lo : (A0+B0-2*L0)*(x 0 - L0) + (A1+B1-2*L1)*(x 1 - L1) ≥ 1 := by
    have id : (A0+B0-2*L0)*(x 0 - L0) + (A1+B1-2*L1)*(x 1 - L1) = 2
      - ((L0-A0)*(x 0 - A0) + (L1-A1)*(x 1 - A1)) - ((L0-B0)*(x 0 - B0) + (L1-B1)*(x 1 - B1))
      + ((A0-L0)^2 + (A1-L1)^2 - 1) + ((B0-L0)^2 + (B1-L1)^2 - 1) := by ring
    rw [id, hAL, hBL]; linarith
  have hyL := hL y hy
  have sq3 : (A0+B0-2*L0)^2 + (A1+B1-2*L1)^2 = 3 := by
    linear_combination 2*hAL + 2*hBL - hAB
  have up : (A0+B0-2*L0)*(y 0 - L0) + (A1+B1-2*L1)*(y 1 - L1) ≤ s3 := by
    have lag : ((A0+B0-2*L0)*(y 0 - L0) + (A1+B1-2*L1)*(y 1 - L1))^2
      + ((A0+B0-2*L0)*(y 1 - L1) - (A1+B1-2*L1)*(y 0 - L0))^2
      = ((A0+B0-2*L0)^2 + (A1+B1-2*L1)^2) * ((y 0 - L0)^2 + (y 1 - L1)^2) := by ring
    rw [sq3] at lag
    have h3 : ((A0+B0-2*L0)*(y 0 - L0) + (A1+B1-2*L1)*(y 1 - L1))^2 ≤ s3^2 := by
      rw [hs]; nlinarith only [lag, hyL, sq_nonneg ((A0+B0-2*L0)*(y 1 - L1) - (A1+B1-2*L1)*(y 0 - L0))]
    exact abs_le_of_sq_le_sq' h3 hs0.le |>.2
  have e : (A0+B0-2*L0)/s3*(y 0 - x 0) + (A1+B1-2*L1)/s3*(y 1 - x 1)
      = ((A0+B0-2*L0)*(y 0 - L0) + (A1+B1-2*L1)*(y 1 - L1)
        - ((A0+B0-2*L0)*(x 0 - L0) + (A1+B1-2*L1)*(x 1 - L1))) / s3 := by
    field_simp; ring
  rw [e, ge_iff_le, le_div_iff₀ hs0] at hxy
  linarith

lemma BB (P : Set E) (hK : inKP P) (hw : wide P) (j j' : Fin 3) (hne : j ≠ j')
    (h1 : Bt P j) (h2 : Bt P j') : False := by
  obtain ⟨l, hlj, hlj', -⟩ := third j j' hne
  obtain ⟨hpj, w0, w1, hu, hc, hb⟩ := h1
  obtain ⟨hpj', v0, v1, hv, hc', hb'⟩ := h2
  exact BBg (vx j) (vy j) (vx j') (vy j') (vx l) (vy l) (tri j j' hne) (tri j l (Ne.symm hlj))
    (tri j' l (Ne.symm hlj')) P (fun x hx => hK x hx l) hw hpj' hpj w0 w1 hu
    (hc j' (Ne.symm hne)) (hc l hlj) hb v0 v1 hv (hc' j hne) (hc' l hlj') hb'

lemma AB (P : Set E) (j : Fin 3) (h1 : At P j) (h2 : Bt P j) : False := by
  obtain ⟨u0, u1, -, -, -, hb⟩ := h1
  obtain ⟨⟨p, hp, e0, e1⟩, -⟩ := h2
  have := hb p hp
  rw [e0, e1] at this; linarith

lemma AAA (P : Set E) (h0 : At P 0) (h1 : At P 1) (h2 : At P 2) : False := by
  obtain ⟨a0, a1, ha, hca, ⟨p, hp, p0, p1⟩, hba⟩ := h0
  obtain ⟨b0, b1, hb, hcb, ⟨q, hq, q0, q1⟩, hbb⟩ := h1
  obtain ⟨c0, c1, hc, hcc, ⟨r, hr, r0, r1⟩, hbc⟩ := h2
  have k01 := hba q hq
  have k12 := hbb r hr
  have k02 := hba r hr
  rw [q0, q1] at k01
  rw [r0, r1] at k12 k02
  have m01 := hca 1 (by decide)
  have m02 := hca 2 (by decide)
  have m10 := hcb 0 (by decide)
  have m12 := hcb 2 (by decide)
  have m20 := hcc 0 (by decide)
  have m21 := hcc 1 (by decide)
  exact arc_final (-a0) (-a1) (-b0) (-b1) (-c0) (-c1) (by linear_combination ha)
    (by linear_combination hb) (by linear_combination hc)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

lemma trapped (P : Set E) (hK : inKP P) (hw : wide P)
    (h : ∀ k : Fin 3, At P k ∨ ∃ j, j ≠ k ∧ Bt P j) : False := by
  by_cases a0 : At P 0
  · by_cases a1 : At P 1
    · by_cases a2 : At P 2
      · exact AAA P a0 a1 a2
      · rcases h 2 with h2 | ⟨j, -, hj⟩
        · exact a2 h2
        · rcases h j with h' | ⟨j', hj', hj''⟩
          · exact AB P j h' hj
          · exact BB P hK hw j j' (Ne.symm hj') hj hj''
    · rcases h 1 with h2 | ⟨j, -, hj⟩
      · exact a1 h2
      · rcases h j with h' | ⟨j', hj', hj''⟩
        · exact AB P j h' hj
        · exact BB P hK hw j j' (Ne.symm hj') hj hj''
  · rcases h 0 with h2 | ⟨j, -, hj⟩
    · exact a0 h2
    · rcases h j with h' | ⟨j', hj', hj''⟩
      · exact AB P j h' hj
      · exact BB P hK hw j j' (Ne.symm hj') hj hj''


open OMA.S_mo_384904 in
lemma inner2 (u x : E) : inner ℝ u x = u 0 * x 0 + u 1 * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma normsq (u : E) : ‖u‖^2 = u 0 ^2 + u 1 ^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]

lemma sphere_iff (u : E) : u ∈ Metric.sphere (0:E) 1 ↔ u 0 ^2 + u 1 ^2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← normsq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [norm_nonneg u, sq_nonneg (‖u‖ - 1), sq_nonneg (‖u‖ + 1)]

noncomputable def vec (a b : ℝ) : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

lemma vec0 (a b : ℝ) : vec a b 0 = a := rfl
lemma vec1 (a b : ℝ) : vec a b 1 = b := rfl

lemma vec_sphere (a b : ℝ) (h : a^2 + b^2 = 1) : vec a b ∈ Metric.sphere (0:E) 1 := by
  rw [sphere_iff, vec0, vec1]; exact h

lemma coord (f : E →ₗ[ℝ] ℝ) (x : E) : f x = f (vec 1 0) * x 0 + f (vec 0 1) * x 1 := by
  have : x = x 0 • vec 1 0 + x 1 • vec 0 1 := by
    ext i; fin_cases i <;> simp [vec]
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring


open OMA.S_mo_384904

lemma dw_attain (P : Set E) (hP : IsCompact P) (hne : P.Nonempty) (u : E) :
    ∃ a ∈ P, ∃ b ∈ P, directionalWidth P u = inner ℝ u b - inner ℝ u a ∧
      ∀ x ∈ P, inner ℝ u a ≤ inner ℝ u x ∧ inner ℝ u x ≤ inner ℝ u b := by
  have hc : ContinuousOn (fun x => inner ℝ u x) P := (continuous_const.inner continuous_id).continuousOn
  obtain ⟨a, ha, hamin⟩ := hP.exists_isMinOn hne hc
  obtain ⟨b, hb, hbmax⟩ := hP.exists_isMaxOn hne hc
  refine ⟨a, ha, b, hb, ?_, fun x hx => ⟨hamin hx, hbmax hx⟩⟩
  unfold directionalWidth
  have h1 : IsGreatest ((fun x => inner ℝ u x) '' P) (inner ℝ u b) :=
    ⟨⟨b, hb, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hbmax hx⟩
  have h2 : IsLeast ((fun x => inner ℝ u x) '' P) (inner ℝ u a) :=
    ⟨⟨a, ha, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hamin hx⟩
  rw [h1.csSup_eq, h2.csInf_eq]

lemma lw_dir (P : Set E) (h : (1/2:ℝ) ≤ leastWidth P) (u : E) (hu : u ∈ Metric.sphere (0:E) 1) :
    (1/2:ℝ) ≤ directionalWidth P u := by
  unfold leastWidth at h
  by_cases hb : BddBelow (directionalWidth P '' Metric.sphere (0:E) 1)
  · exact h.trans (csInf_le hb ⟨u, hu, rfl⟩)
  · rw [Real.sInf_of_not_bddBelow hb] at h; norm_num at h

lemma lw_ne (P : Set E) (h : (1/2:ℝ) ≤ leastWidth P) : P.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have := lw_dir P h (vec 1 0) (vec_sphere 1 0 (by norm_num))
  rw [hne] at this
  simp [directionalWidth] at this
  norm_num at this

lemma lw_wide (P : Set E) (hP : IsCompact P) (h : (1/2:ℝ) ≤ leastWidth P) : wide P := by
  intro u0 u1 hu
  obtain ⟨a, ha, b, hb, hw, -⟩ := dw_attain P hP (lw_ne P h) (vec u0 u1)
  have := lw_dir P h _ (vec_sphere u0 u1 hu)
  rw [hw, inner2, inner2, vec0, vec1] at this
  exact ⟨a, ha, b, hb, by linarith⟩

lemma int_ne (P : Set E) (hc : Convex ℝ P) (hw : wide P) : (interior P).Nonempty := by
  obtain ⟨a, ha, -, -, -⟩ := hw 1 0 (by norm_num)
  rw [hc.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  have hd : (affineSpan ℝ P).direction ≠ ⊤ := by
    rw [Ne, AffineSubspace.direction_eq_top_iff_of_nonempty ⟨a, subset_affineSpan ℝ P ha⟩]
    exact hne
  obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hd)
  set p := f (vec 1 0)
  set q := f (vec 0 1)
  have hpq : p^2 + q^2 ≠ 0 := by
    intro h0
    have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    apply hf0; ext x; rw [coord f x]; simp [p, q] at hp hq ⊢; rw [hp, hq]; ring
  have hpos : 0 < p^2 + q^2 := lt_of_le_of_ne (by positivity) (Ne.symm hpq)
  set n := Real.sqrt (p^2 + q^2)
  have hn : 0 < n := Real.sqrt_pos.2 hpos
  have hn2 : n^2 = p^2 + q^2 := Real.sq_sqrt hpos.le
  obtain ⟨x, hx, y, hy, hxy⟩ := hw (p/n) (q/n) (by rw [div_pow, div_pow, ← add_div, hn2, div_self hpq])
  have hmem : y -ᵥ x ∈ (affineSpan ℝ P).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hy) (subset_affineSpan ℝ P hx)
  have h0 : f (y -ᵥ x) = 0 := hfk hmem
  rw [coord f] at h0
  simp only [vsub_eq_sub, PiLp.sub_apply] at h0
  have : p/n * (y 0 - x 0) + q/n * (y 1 - x 1) = 0 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    simp only [p, q]; rw [h0, zero_div]
  linarith


lemma sub_cl (P : Set E) (hc : Convex ℝ P) (hw : wide P) :
    P ⊆ closure (interior P) := by
  rw [hc.closure_interior_eq_closure_of_nonempty_interior (int_ne P hc hw)]
  exact subset_closure

lemma sep (P Q : Set E) (hP : IsCompact P) (hPc : Convex ℝ P) (hPw : wide P)
    (hQ : IsCompact Q) (hQc : Convex ℝ Q) (hQw : wide Q)
    (hd : Disjoint (interior P) (interior Q)) :
    ∃ w0 w1 c : ℝ, w0^2 + w1^2 = 1 ∧ (∀ x ∈ P, w0 * x 0 + w1 * x 1 ≤ c) ∧
      ∀ x ∈ Q, w0 * x 0 + w1 * x 1 ≥ c := by
  obtain ⟨f, u, hfP, hfQ⟩ := geometric_hahn_banach_open_open hPc.interior isOpen_interior
    hQc.interior isOpen_interior hd
  have cP : ∀ x ∈ P, f x ≤ u := by
    intro x hx
    have : closure (interior P) ⊆ {x | f x ≤ u} :=
      closure_minimal (fun y hy => (hfP y hy).le) (isClosed_le f.continuous continuous_const)
    exact this (sub_cl P hPc hPw hx)
  have cQ : ∀ x ∈ Q, u ≤ f x := by
    intro x hx
    have : closure (interior Q) ⊆ {x | u ≤ f x} :=
      closure_minimal (fun y hy => (hfQ y hy).le) (isClosed_le continuous_const f.continuous)
    exact this (sub_cl Q hQc hQw hx)
  have hco : ∀ x, f x = f (vec 1 0) * x 0 + f (vec 0 1) * x 1 := fun x => coord (f : E →ₗ[ℝ] ℝ) x
  set p := f (vec 1 0)
  set q := f (vec 0 1)
  obtain ⟨a, ha⟩ := int_ne P hPc hPw
  obtain ⟨b, hb⟩ := int_ne Q hQc hQw
  have h1 := hfP a ha
  have h2 := hfQ b hb
  have hpq : p^2 + q^2 ≠ 0 := by
    intro h0
    have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    rw [hco, hp, hq] at h1 h2; linarith
  have hpos : 0 < p^2 + q^2 := lt_of_le_of_ne (by positivity) (Ne.symm hpq)
  set n := Real.sqrt (p^2 + q^2)
  have hn : 0 < n := Real.sqrt_pos.2 hpos
  have hn2 : n^2 = p^2 + q^2 := Real.sq_sqrt hpos.le
  refine ⟨p/n, q/n, u/n, by rw [div_pow, div_pow, ← add_div, hn2, div_self hpq], ?_, ?_⟩
  · intro x hx
    have := cP x hx; rw [hco] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right this hn.le
  · intro x hx
    have := cQ x hx; rw [hco] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ge_iff_le]
    exact div_le_div_of_nonneg_right this hn.le

noncomputable def VV (k : Fin 3) : E := vec (vx k) (vy k)

noncomputable def KS : Set E := ⋂ k, Metric.closedBall (VV k) 1

lemma memKS (x : E) : x ∈ KS ↔ KK (x 0) (x 1) := by
  simp only [KS, Set.mem_iInter, Metric.mem_closedBall, KK]
  refine forall_congr' fun k => ?_
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_one]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs, VV, vec0, vec1]

lemma KS_compact : IsCompact KS :=
  (isCompact_closedBall (VV 0) 1).of_isClosed_subset
    (isClosed_iInter fun _ => Metric.isClosed_closedBall) (Set.iInter_subset _ 0)

lemma KS_convex : Convex ℝ KS := convex_iInter fun _ => convex_closedBall _ _

lemma KS_lw : leastWidth KS = 1 := by
  have hdw : ∀ u ∈ Metric.sphere (0:E) 1, directionalWidth KS u = 1 := by
    intro u hu
    rw [sphere_iff] at hu
    obtain ⟨a, ha, b, hb, hw, hab⟩ := dw_attain KS KS_compact ⟨VV 0, (memKS _).2 (KK_V 0)⟩ u
    rw [hw, inner2, inner2]
    have up := width1 (u 0) (u 1) (a 0) (a 1) (b 0) (b 1) hu ((memKS a).1 ha) ((memKS b).1 hb)
    obtain ⟨j, hj | hj⟩ := cover (u 0) (u 1) hu
    · have m1 := hab (VV j) ((memKS _).2 (KK_V j))
      have m2 := hab (vec (vx j + u 0) (vy j + u 1)) ((memKS _).2 (KK_Vu j _ _ hu hj))
      simp only [inner2, VV, vec0, vec1] at m1 m2
      nlinarith [m1.1, m2.2]
    · have hu' : (-u 0)^2 + (-u 1)^2 = 1 := by nlinarith
      have m1 := hab (VV j) ((memKS _).2 (KK_V j))
      have m2 := hab (vec (vx j + -u 0) (vy j + -u 1)) ((memKS _).2 (KK_Vu j _ _ hu' hj))
      simp only [inner2, VV, vec0, vec1] at m1 m2
      nlinarith [m1.2, m2.1]
  have hne : (Metric.sphere (0:E) 1).Nonempty := ⟨_, vec_sphere 1 0 (by norm_num)⟩
  have himg : directionalWidth KS '' Metric.sphere (0:E) 1 = {1} := by
    ext t; simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hdw u hu
    · rintro rfl; obtain ⟨u, hu⟩ := hne; exact ⟨u, hu, hdw u hu⟩
  unfold leastWidth; rw [himg, csInf_singleton]

end OMA.Reu

open OMA.Reu in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384904.main) := by
  intro h
  obtain ⟨P, hPc, hU, hD, hW⟩ := h KS KS_compact KS_convex KS_lw
  have wideP : ∀ i, wide (P i) := fun i => lw_wide (P i) (hPc i).1 (hW i)
  have inK : ∀ i, inKP (P i) := fun i x hx => (memKS x).1 (hU ▸ Set.mem_iUnion.2 ⟨i, hx⟩)
  have hV : ∀ k : Fin 3, ∃ i, VV k ∈ P i := by
    intro k
    have : VV k ∈ KS := (memKS _).2 (KK_V k)
    rw [← hU] at this
    exact Set.mem_iUnion.1 this
  choose g hg using hV
  obtain ⟨i0, hi0⟩ : ∃ i0, ∀ k, g k ≠ i0 := by
    by_contra hc
    push Not at hc
    have hs : Function.Surjective g := fun i => hc i
    have := Fintype.card_le_of_surjective g hs
    simp at this
  apply trapped (P i0) (inK i0) (wideP i0)
  intro k
  obtain ⟨w0, w1, c, hu, hP, hQ⟩ := sep (P i0) (P (g k)) (hPc i0).1 (hPc i0).2 (wideP i0)
    (hPc (g k)).1 (hPc (g k)).2 (wideP (g k)) (hD (Ne.symm (hi0 k)))
  apply CL (P i0) (inK i0) (wideP i0) k w0 w1 c hu hP
  · have := hQ (VV k) (hg k); simpa [VV, vec0, vec1] using this
  · intro y0 y1 hy
    obtain ⟨a, ha, b, hb, hab⟩ := wideP (g k) w0 w1 hu
    have h1 := hQ a ha
    have h2 := width1 w0 w1 y0 y1 (b 0) (b 1) hu hy (inK _ b hb)
    linarith
