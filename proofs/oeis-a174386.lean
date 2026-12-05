import OMAStatements.S_oeis_a174386

/- The integer coordinates below are divided by √2. The starting layout is
   Geoffrey H. Morley's 16:34AD2of5, Squaring.net A16, p. 54. Three of its tiles were
   removed and the cavity retiled with six triangles by exact cover. -/
namespace A174386Witness
open OMA.S_oeis_a174386
private abbrev T := ℤ × ℤ × ℤ × ℤ
private abbrev X (t : T) : ℝ := t.1
private abbrev Y (t : T) : ℝ := t.2.1
private abbrev U (t : T) : ℝ := t.2.2.1
private abbrev V (t : T) : ℝ := t.2.2.2
private noncomputable def c := Real.sqrt 2 / 2
private lemma cp : 0 < c := by unfold c; positivity
private lemma csq : c ^ 2 = 1 / 2 := by
  unfold c
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num
private lemma boardSide : Real.sqrt 578 = 34*c := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (le_of_lt (mul_pos (by norm_num) cp))).2
  nlinarith [csq]
private noncomputable def dir (t : T) : ℂ := ⟨U t, V t⟩
private noncomputable def leg (t : T) : ℝ := c * ‖dir t‖
private noncomputable def angle (t : T) : ℝ := (dir t).arg
private noncomputable def vertex (t : T) : ℝ × ℝ := (c * X t,c * Y t)
private def sqI (t : T) : ℤ := t.2.2.1^2+t.2.2.2^2
private lemma leg_sq (t : T) : (leg t)^2 = (sqI t : ℝ)/2 := by
  rw [leg, mul_pow, csq, Complex.sq_norm, dir, Complex.normSq_mk]
  simp only [sqI,Int.cast_add,Int.cast_pow]
  ring
private lemma point (t : T) (a b : ℝ) :
    triPoint (vertex t) (leg t) (angle t) a b =
    (c*(X t + a*U t-b*V t), c*(Y t+a*V t+b*U t)) := by
  have hc := Complex.norm_mul_cos_arg (dir t)
  have hs := Complex.norm_mul_sin_arg (dir t)
  change ‖dir t‖ * Real.cos (angle t) = U t at hc
  change ‖dir t‖ * Real.sin (angle t) = V t at hs
  apply Prod.ext <;> dsimp only [triPoint,vertex,leg,Prod.fst,Prod.snd]
  · linear_combination c*a*hc - c*b*hs
  · linear_combination c*a*hs + c*b*hc
private def Hit (t : T) (x y : ℝ) : Prop :=
  0 ≤ U t*(x-X t)+V t*(y-Y t) ∧
  0 ≤ -V t*(x-X t)+U t*(y-Y t) ∧
  (U t*(x-X t)+V t*(y-Y t))+(-V t*(x-X t)+U t*(y-Y t)) ≤ U t^2+V t^2
private lemma hit_mem (t : T) (x y : ℝ) (hd : 0 < U t^2+V t^2) (h : Hit t x y) :
  (c*x,c*y) ∈ isoRightTri (vertex t) (leg t) (angle t) := by
  obtain ⟨ha,hb,hab⟩ := h
  refine ⟨_,_,div_nonneg ha hd.le, div_nonneg hb hd.le, ?_, ?_⟩
  · rw [← add_div, div_le_one hd]
    exact hab
  · rw [point]
    apply Prod.ext <;> dsimp only [Prod.fst, Prod.snd] <;> field_simp [ne_of_gt hd] <;> ring
private def z0 (t : T) (p q : ℤ) := p*t.1+q*t.2.1
private def z1 (t : T) (p q : ℤ) := z0 t p q+p*t.2.2.1+q*t.2.2.2
private def z2 (t : T) (p q : ℤ) := z0 t p q-p*t.2.2.2+q*t.2.2.1
private abbrev Bound (t : T) (p q m : ℤ) : Prop :=
  z0 t p q ≤ m ∧ z1 t p q ≤ m ∧ z2 t p q ≤ m
private abbrev Below (t : T) (p q m : ℤ) : Prop :=
  z0 t p q < m ∨ z1 t p q < m ∨ z2 t p q < m
private abbrev xx (t : T) (a b : ℝ) := X t+a*U t-b*V t
private abbrev yy (t : T) (a b : ℝ) := Y t+a*V t+b*U t
private lemma projection (t : T) (p q : ℤ) (a b : ℝ) :
  (p:ℝ)*xx t a b + (q:ℝ)*yy t a b =
  (1-a-b)*(z0 t p q : ℝ)+a*(z1 t p q : ℝ)+b*(z2 t p q : ℝ) := by
  simp only [xx,yy,X,Y,U,V,z0,z1,z2,Int.cast_add,Int.cast_sub,Int.cast_mul]
  ring
private lemma upperB (t : T) (p q m : ℤ) (a b : ℝ)
    (h : Bound t p q m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    (p:ℝ)*xx t a b + (q:ℝ)*yy t a b ≤ (m:ℝ) := by
  obtain ⟨h0,h1,h2⟩ := h
  have h0' : (z0 t p q : ℝ) ≤ m := by exact_mod_cast h0
  have h1' : (z1 t p q : ℝ) ≤ m := by exact_mod_cast h1
  have h2' : (z2 t p q : ℝ) ≤ m := by exact_mod_cast h2
  rw [projection]
  nlinarith only [mul_le_mul_of_nonneg_left h0' (show 0 ≤ 1-a-b by linarith),
    mul_le_mul_of_nonneg_left h1' ha, mul_le_mul_of_nonneg_left h2' hb]
private lemma upperS (t : T) (p q m : ℤ) (a b : ℝ)
    (h : Bound t p q m) (hlt : Below t p q m)
    (ha : 0 < a) (hb : 0 < b) (hs : a+b < 1) :
    (p:ℝ)*xx t a b + (q:ℝ)*yy t a b < (m:ℝ) := by
  obtain ⟨h0,h1,h2⟩ := h
  have hw : 0 < 1-a-b := by linarith
  have h0' : (z0 t p q : ℝ) ≤ m := by exact_mod_cast h0
  have h1' : (z1 t p q : ℝ) ≤ m := by exact_mod_cast h1
  have h2' : (z2 t p q : ℝ) ≤ m := by exact_mod_cast h2
  have a0 := mul_le_mul_of_nonneg_left h0' hw.le
  have a1 := mul_le_mul_of_nonneg_left h1' ha.le
  have a2 := mul_le_mul_of_nonneg_left h2' hb.le
  rw [projection]
  rcases hlt with hh|hh|hh
  · have lt : (z0 t p q : ℝ) < m := by exact_mod_cast hh
    nlinarith only [mul_lt_mul_of_pos_left lt hw, a1, a2]
  · have lt : (z1 t p q : ℝ) < m := by exact_mod_cast hh
    nlinarith only [a0, mul_lt_mul_of_pos_left lt ha, a2]
  · have lt : (z2 t p q : ℝ) < m := by exact_mod_cast hh
    nlinarith only [a0, a1, mul_lt_mul_of_pos_left lt hb]
private def tile : Fin 19 → T := ![
  (0, 18, 0, -18),
  (17, 17, -17, -17),
  (34, 14, -14, 0),
  (18, 16, 2, -2),
  (20, 18, 0, -4),
  (27, 21, -7, -7),
  (24, 24, 10, -10),
  (17, 17, 1, -1),
  (18, 18, 0, -2),
  (8, 26, -8, 8),
  (8, 18, 0, 8),
  (12, 22, -4, 4),
  (27, 21, -3, 3),
  (18, 18, 0, 10),
  (24, 18, 0, 6),
  (23, 23, -5, 5),
  (12, 34, -12, 0),
  (18, 28, -6, 6),
  (23, 23, 11, 11)]
private def sep : Fin 19 → Fin 19 → ℤ × ℤ × ℤ := ![
  ![(0, 0, 0), (1, -1, 0), (1, 0, 18), (1, 0, 18), (1, 0, 18), (1, 0, 18), (1, 0, 18), (1, -1, 0), (1, 0, 18), (0, 1, 18), (0, 1, 18), (0, 1, 18), (1, 0, 18), (0, 1, 18), (1, 0, 18), (1, 0, 18), (0, 1, 18), (0, 1, 18), (0, 1, 18)],
  ![(-1, 1, 0), (0, 0, 0), (1, 1, 34), (1, 1, 34), (1, 1, 34), (1, 1, 34), (1, 1, 34), (1, 1, 34), (1, 1, 34), (0, 1, 17), (0, 1, 17), (0, 1, 17), (0, 1, 17), (0, 1, 17), (0, 1, 17), (0, 1, 17), (0, 1, 17), (0, 1, 17), (0, 1, 17)],
  ![(-1, 0, -20), (-1, -1, -34), (0, 0, 0), (-1, 0, -20), (0, 1, 14), (0, 1, 14), (0, 1, 14), (-1, 0, -20), (-1, 0, -20), (-1, 0, -20), (-1, 0, -20), (-1, 0, -20), (0, 1, 14), (-1, 0, -20), (0, 1, 14), (0, 1, 14), (-1, 0, -20), (-1, 0, -20), (0, 1, 14)],
  ![(-1, 0, -18), (-1, -1, -34), (1, 0, 20), (0, 0, 0), (1, 0, 20), (1, 0, 20), (1, 0, 20), (-1, 0, -18), (-1, 1, -2), (-1, 0, -18), (-1, 0, -18), (-1, 0, -18), (1, 0, 20), (-1, 0, -18), (0, 1, 18), (0, 1, 18), (-1, 0, -18), (-1, 0, -18), (0, 1, 18)],
  ![(-1, 0, -20), (-1, -1, -34), (0, -1, -14), (-1, 0, -20), (0, 0, 0), (1, -1, 6), (1, 0, 24), (-1, 0, -20), (-1, 0, -20), (-1, 0, -20), (-1, 0, -20), (-1, 0, -20), (1, 0, 24), (-1, 0, -20), (0, 1, 18), (0, 1, 18), (-1, 0, -20), (-1, 0, -20), (0, 1, 18)],
  ![(-1, 0, -20), (-1, -1, -34), (0, -1, -14), (-1, 0, -20), (-1, 1, -6), (0, 0, 0), (1, 1, 48), (-1, 0, -20), (-1, 0, -20), (-1, 0, -20), (-1, 0, -20), (-1, 0, -20), (-1, 1, -6), (-1, 0, -20), (-1, 1, -6), (-1, 1, -6), (-1, 0, -20), (-1, 0, -20), (0, 1, 21)],
  ![(-1, 0, -24), (-1, -1, -48), (0, -1, -14), (-1, 0, -24), (-1, 0, -24), (-1, -1, -48), (0, 0, 0), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, -1, -48), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 1, 0)],
  ![(-1, 1, 0), (-1, -1, -34), (1, 0, 18), (1, 0, 18), (1, 0, 18), (1, 0, 18), (1, 0, 18), (0, 0, 0), (1, 0, 18), (-1, 0, -17), (-1, 0, -17), (-1, 0, -17), (1, 0, 18), (0, 1, 18), (1, 0, 18), (1, 0, 18), (-1, 0, -17), (0, 1, 18), (0, 1, 18)],
  ![(-1, 0, -18), (-1, -1, -34), (1, 0, 20), (1, -1, 2), (1, 0, 20), (1, 0, 20), (1, 0, 20), (-1, 0, -18), (0, 0, 0), (-1, 0, -18), (-1, 0, -18), (-1, 0, -18), (1, 0, 20), (-1, 0, -18), (0, 1, 18), (0, 1, 18), (-1, 0, -18), (-1, 0, -18), (0, 1, 18)],
  ![(0, -1, -18), (0, -1, -18), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (0, 0, 0), (1, -1, -18), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 1, 34), (1, 0, 8), (1, 0, 8)],
  ![(0, -1, -18), (0, -1, -18), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (-1, 1, 18), (0, 0, 0), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 0, 8), (1, 1, 34), (1, 0, 8), (1, 0, 8)],
  ![(0, -1, -18), (0, -1, -18), (1, 0, 12), (1, 0, 12), (1, 0, 12), (1, 0, 12), (1, 0, 12), (1, 0, 12), (1, 0, 12), (-1, 0, -8), (-1, 0, -8), (0, 0, 0), (1, 0, 12), (1, -1, -10), (1, 0, 12), (1, 0, 12), (1, 1, 34), (1, 0, 12), (1, 0, 12)],
  ![(-1, 0, -24), (0, -1, -18), (0, -1, -18), (-1, 0, -24), (-1, 0, -24), (1, -1, 6), (1, 1, 48), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (0, 0, 0), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 0, -24), (-1, 1, 0)],
  ![(0, -1, -18), (0, -1, -18), (1, 0, 18), (1, 0, 18), (1, 0, 18), (1, 0, 18), (1, 0, 18), (0, -1, -18), (1, 0, 18), (-1, 0, -8), (-1, 0, -8), (-1, 1, 10), (1, 0, 18), (0, 0, 0), (1, 0, 18), (1, 0, 18), (-1, 1, 10), (-1, 1, 10), (1, 1, 46)],
  ![(-1, 0, -18), (0, -1, -18), (0, -1, -18), (0, -1, -18), (0, -1, -18), (1, -1, 6), (1, 0, 24), (-1, 0, -18), (0, -1, -18), (-1, 0, -18), (-1, 0, -18), (-1, 0, -18), (1, 0, 24), (-1, 0, -18), (0, 0, 0), (-1, 1, 0), (-1, 0, -18), (-1, 0, -18), (-1, 1, 0)],
  ![(-1, 0, -18), (0, -1, -18), (0, -1, -18), (0, -1, -18), (0, -1, -18), (1, -1, 0), (1, 0, 23), (-1, 0, -18), (0, -1, -18), (-1, 0, -18), (-1, 0, -18), (-1, 0, -18), (1, 0, 23), (-1, 0, -18), (1, -1, 0), (0, 0, 0), (-1, 0, -18), (-1, 0, -18), (1, 1, 46)],
  ![(0, -1, -22), (0, -1, -22), (1, 0, 12), (1, 0, 12), (1, 0, 12), (1, 0, 12), (1, 0, 12), (1, 0, 12), (1, 0, 12), (-1, -1, -34), (-1, -1, -34), (-1, -1, -34), (1, 0, 12), (1, -1, -10), (1, 0, 12), (1, 0, 12), (0, 0, 0), (1, 0, 12), (1, 0, 12)],
  ![(0, -1, -22), (0, -1, -22), (1, 0, 18), (1, 0, 18), (1, 0, 18), (1, 0, 18), (1, 0, 18), (0, -1, -22), (1, 0, 18), (-1, 0, -12), (-1, 0, -12), (-1, 0, -12), (1, 0, 18), (1, -1, -10), (1, 0, 18), (1, 0, 18), (-1, 0, -12), (0, 0, 0), (1, 1, 46)],
  ![(0, -1, -23), (0, -1, -23), (0, -1, -23), (0, -1, -23), (0, -1, -23), (0, -1, -23), (1, -1, 0), (0, -1, -23), (0, -1, -23), (-1, 0, -12), (-1, 0, -12), (-1, 0, -12), (1, -1, 0), (-1, -1, -46), (1, -1, 0), (-1, -1, -46), (-1, 0, -12), (-1, -1, -46), (0, 0, 0)]]
set_option maxRecDepth 12000 in
private lemma separated : ∀ i j : Fin 19, i ≠ j →
    let d := sep i j
    Bound (tile i) d.1 d.2.1 d.2.2 ∧ Below (tile i) d.1 d.2.1 d.2.2 ∧
    Bound (tile j) (-d.1) (-d.2.1) (-d.2.2) := by decide +kernel
private lemma bounded : ∀ i : Fin 19, Bound (tile i) 1 0 34 ∧
    Bound (tile i) (-1) 0 0 ∧ Bound (tile i) 0 1 34 ∧ Bound (tile i) 0 (-1) 0 := by decide +kernel
private lemma separatedOpen (i j : Fin 19) (hij : i ≠ j) :
  Disjoint (isoRightTriInterior (vertex (tile i)) (leg (tile i)) (angle (tile i)))
           (isoRightTriInterior (vertex (tile j)) (leg (tile j)) (angle (tile j))) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨a,b,ha,hb,hs,hz⟩ ⟨e,f,he,hf,hg,hw⟩
  rw [point] at hz hw
  obtain ⟨eqx,eqy⟩ := Prod.mk.inj (hz.symm.trans hw)
  have ex := mul_left_cancel₀ cp.ne' eqx
  have ey := mul_left_cancel₀ cp.ne' eqy
  change xx (tile i) a b = xx (tile j) e f at ex
  change yy (tile i) a b = yy (tile j) e f at ey
  let d := sep i j
  obtain ⟨hi,hi',hj⟩ := separated i j hij
  have left := upperS (tile i) d.1 d.2.1 d.2.2 a b hi hi' ha hb hs
  have right := upperB (tile j) (-d.1) (-d.2.1) (-d.2.2) e f hj he.le hf.le hg.le
  simp only [Int.cast_neg] at right
  rw [ex,ey] at left
  linarith only [left,right]
private lemma contained (i : Fin 19) :
    isoRightTri (vertex (tile i)) (leg (tile i)) (angle (tile i)) ⊆ areaSquare 578 := by
  rintro z ⟨a,b,ha,hb,hs,rfl⟩
  rw [point]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bounded i
  have h1 := upperB (tile i) 1 0 34 a b h₁ ha hb hs
  have h2 := upperB (tile i) (-1) 0 0 a b h₂ ha hb hs
  have h3 := upperB (tile i) 0 1 34 a b h₃ ha hb hs
  have h4 := upperB (tile i) 0 (-1) 0 a b h₄ ha hb hs
  norm_num at h1 h2 h3 h4
  change (0 ≤ c*xx (tile i) a b ∧ c*xx (tile i) a b ≤ Real.sqrt 578) ∧
    (0 ≤ c*yy (tile i) a b ∧ c*yy (tile i) a b ≤ Real.sqrt 578)
  rw [boardSide, mul_comm 34 c]
  exact ⟨⟨mul_nonneg cp.le (by linarith only [h2]), mul_le_mul_of_nonneg_left (by dsimp [xx]; linarith only [h1]) cp.le⟩,
    ⟨mul_nonneg cp.le (by linarith only [h4]), mul_le_mul_of_nonneg_left (by dsimp [yy]; linarith only [h3]) cp.le⟩⟩
private lemma lengths : ∀ i : Fin 19, 0 < sqI (tile i) ∧
    ∃ m : Fin 35, 0 < m.val ∧ (sqI (tile i) = 4*(m.val:ℤ)^2 ∨ sqI (tile i) = 2*(m.val:ℤ)^2) := by decide +kernel
private lemma valid (i : Fin 19) : ValidTileLeg (leg (tile i)) := by
  obtain ⟨hp,m,hm,h⟩ := lengths i
  have hq := leg_sq (tile i)
  have hn : 0 < (sqI (tile i) : ℝ) := by exact_mod_cast hp
  have hn' : 0 ≤ leg (tile i) := mul_nonneg cp.le (norm_nonneg _)
  refine ⟨by nlinarith, m.val, hm, ?_⟩
  rcases h with h|h
  · left; rw [h] at hq; push_cast at hq; linarith
  · right; rw [h] at hq; push_cast at hq; linarith
private lemma distinct : Function.Injective (fun i : Fin 19 => leg (tile i)) := by
  have hd : ∀ i j : Fin 19, sqI (tile i) = sqI (tile j) → i = j := by decide +kernel
  intro i j h
  apply hd i j
  have hi := leg_sq (tile i)
  change leg (tile i) = leg (tile j) at h
  rw [h] at hi
  have hj := leg_sq (tile j)
  exact_mod_cast (show (sqI (tile i) : ℝ) = sqI (tile j) by linarith only [hi,hj])
set_option maxHeartbeats 2800000 in
private lemma cover (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 34) (hy0 : 0 ≤ y) (hy1 : y ≤ 34) : ∃ i : Fin 19, Hit (tile i) x y := by
  by_cases bx0 : x ≤ 8
  · by_cases by0 : y ≤ (1 * x + 0)
    · refine ⟨1, ?_⟩
      rw [show tile (1 : Fin 19) = ((17, 17, -17, -17) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by1 : y ≤ (0 * x + 18)
    · refine ⟨0, ?_⟩
      rw [show tile (0 : Fin 19) = ((0, 18, 0, -18) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by2 : y ≤ (1 * x + 18)
    · refine ⟨10, ?_⟩
      rw [show tile (10 : Fin 19) = ((8, 18, 0, 8) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by3 : y ≤ ((-1) * x + 34)
    · refine ⟨9, ?_⟩
      rw [show tile (9 : Fin 19) = ((8, 26, -8, 8) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨16, ?_⟩
    rw [show tile (16 : Fin 19) = ((12, 34, -12, 0) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases bx1 : x ≤ 12
  · by_cases by0 : y ≤ (1 * x + 0)
    · refine ⟨1, ?_⟩
      rw [show tile (1 : Fin 19) = ((17, 17, -17, -17) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by1 : y ≤ (0 * x + 18)
    · refine ⟨0, ?_⟩
      rw [show tile (0 : Fin 19) = ((0, 18, 0, -18) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by2 : y ≤ (1 * x + 10)
    · refine ⟨13, ?_⟩
      rw [show tile (13 : Fin 19) = ((18, 18, 0, 10) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by3 : y ≤ ((-1) * x + 34)
    · refine ⟨11, ?_⟩
      rw [show tile (11 : Fin 19) = ((12, 22, -4, 4) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨16, ?_⟩
    rw [show tile (16 : Fin 19) = ((12, 34, -12, 0) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases bx2 : x ≤ 17
  · by_cases by0 : y ≤ (1 * x + 0)
    · refine ⟨1, ?_⟩
      rw [show tile (1 : Fin 19) = ((17, 17, -17, -17) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by1 : y ≤ (0 * x + 18)
    · refine ⟨0, ?_⟩
      rw [show tile (0 : Fin 19) = ((0, 18, 0, -18) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by2 : y ≤ (1 * x + 10)
    · refine ⟨13, ?_⟩
      rw [show tile (13 : Fin 19) = ((18, 18, 0, 10) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by3 : y ≤ ((-1) * x + 46)
    · refine ⟨17, ?_⟩
      rw [show tile (17 : Fin 19) = ((18, 28, -6, 6) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨18, ?_⟩
    rw [show tile (18 : Fin 19) = ((23, 23, 11, 11) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases bx3 : x ≤ 18
  · by_cases by0 : y ≤ ((-1) * x + 34)
    · refine ⟨1, ?_⟩
      rw [show tile (1 : Fin 19) = ((17, 17, -17, -17) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by1 : y ≤ (1 * x + 0)
    · refine ⟨7, ?_⟩
      rw [show tile (7 : Fin 19) = ((17, 17, 1, -1) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_one]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by2 : y ≤ (0 * x + 18)
    · refine ⟨0, ?_⟩
      rw [show tile (0 : Fin 19) = ((0, 18, 0, -18) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by3 : y ≤ (1 * x + 10)
    · refine ⟨13, ?_⟩
      rw [show tile (13 : Fin 19) = ((18, 18, 0, 10) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by4 : y ≤ ((-1) * x + 46)
    · refine ⟨17, ?_⟩
      rw [show tile (17 : Fin 19) = ((18, 28, -6, 6) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨18, ?_⟩
    rw [show tile (18 : Fin 19) = ((23, 23, 11, 11) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases bx4 : x ≤ 20
  · by_cases by0 : y ≤ ((-1) * x + 34)
    · refine ⟨1, ?_⟩
      rw [show tile (1 : Fin 19) = ((17, 17, -17, -17) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by1 : y ≤ (1 * x + (-2))
    · refine ⟨3, ?_⟩
      rw [show tile (3 : Fin 19) = ((18, 16, 2, -2) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by2 : y ≤ (0 * x + 18)
    · refine ⟨8, ?_⟩
      rw [show tile (8 : Fin 19) = ((18, 18, 0, -2) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by3 : y ≤ (1 * x + 0)
    · refine ⟨14, ?_⟩
      rw [show tile (14 : Fin 19) = ((24, 18, 0, 6) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by4 : y ≤ ((-1) * x + 46)
    · refine ⟨15, ?_⟩
      rw [show tile (15 : Fin 19) = ((23, 23, -5, 5) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨18, ?_⟩
    rw [show tile (18 : Fin 19) = ((23, 23, 11, 11) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases bx5 : x ≤ 23
  · by_cases by0 : y ≤ ((-1) * x + 34)
    · refine ⟨1, ?_⟩
      rw [show tile (1 : Fin 19) = ((17, 17, -17, -17) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by1 : y ≤ (0 * x + 14)
    · refine ⟨2, ?_⟩
      rw [show tile (2 : Fin 19) = ((34, 14, -14, 0) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by2 : y ≤ (1 * x + (-6))
    · refine ⟨5, ?_⟩
      rw [show tile (5 : Fin 19) = ((27, 21, -7, -7) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by3 : y ≤ (0 * x + 18)
    · refine ⟨4, ?_⟩
      rw [show tile (4 : Fin 19) = ((20, 18, 0, -4) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by4 : y ≤ (1 * x + 0)
    · refine ⟨14, ?_⟩
      rw [show tile (14 : Fin 19) = ((24, 18, 0, 6) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by5 : y ≤ ((-1) * x + 46)
    · refine ⟨15, ?_⟩
      rw [show tile (15 : Fin 19) = ((23, 23, -5, 5) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨18, ?_⟩
    rw [show tile (18 : Fin 19) = ((23, 23, 11, 11) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases bx6 : x ≤ 24
  · by_cases by0 : y ≤ ((-1) * x + 34)
    · refine ⟨1, ?_⟩
      rw [show tile (1 : Fin 19) = ((17, 17, -17, -17) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by1 : y ≤ (0 * x + 14)
    · refine ⟨2, ?_⟩
      rw [show tile (2 : Fin 19) = ((34, 14, -14, 0) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by2 : y ≤ (1 * x + (-6))
    · refine ⟨5, ?_⟩
      rw [show tile (5 : Fin 19) = ((27, 21, -7, -7) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by3 : y ≤ (0 * x + 18)
    · refine ⟨4, ?_⟩
      rw [show tile (4 : Fin 19) = ((20, 18, 0, -4) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by4 : y ≤ (1 * x + 0)
    · refine ⟨14, ?_⟩
      rw [show tile (14 : Fin 19) = ((24, 18, 0, 6) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨18, ?_⟩
    rw [show tile (18 : Fin 19) = ((23, 23, 11, 11) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases bx7 : x ≤ 27
  · by_cases by0 : y ≤ ((-1) * x + 34)
    · refine ⟨1, ?_⟩
      rw [show tile (1 : Fin 19) = ((17, 17, -17, -17) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by1 : y ≤ (0 * x + 14)
    · refine ⟨2, ?_⟩
      rw [show tile (2 : Fin 19) = ((34, 14, -14, 0) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by2 : y ≤ (1 * x + (-6))
    · refine ⟨5, ?_⟩
      rw [show tile (5 : Fin 19) = ((27, 21, -7, -7) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by3 : y ≤ ((-1) * x + 48)
    · refine ⟨12, ?_⟩
      rw [show tile (12 : Fin 19) = ((27, 21, -3, 3) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    by_cases by4 : y ≤ (1 * x + 0)
    · refine ⟨6, ?_⟩
      rw [show tile (6 : Fin 19) = ((24, 24, 10, -10) : T) by decide]
      simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨18, ?_⟩
    rw [show tile (18 : Fin 19) = ((23, 23, 11, 11) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases by0 : y ≤ ((-1) * x + 34)
  · refine ⟨1, ?_⟩
    rw [show tile (1 : Fin 19) = ((17, 17, -17, -17) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases by1 : y ≤ (0 * x + 14)
  · refine ⟨2, ?_⟩
    rw [show tile (2 : Fin 19) = ((34, 14, -14, 0) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases by2 : y ≤ ((-1) * x + 48)
  · refine ⟨5, ?_⟩
    rw [show tile (5 : Fin 19) = ((27, 21, -7, -7) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  by_cases by3 : y ≤ (1 * x + 0)
  · refine ⟨6, ?_⟩
    rw [show tile (6 : Fin 19) = ((24, 24, 10, -10) : T) by decide]
    simp only [Hit,X,Y,U,V,Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨18, ?_⟩
  rw [show tile (18 : Fin 19) = ((23, 23, 11, 11) : T) by decide]
  simp only [Hit,X,Y,U,V,Int.cast_ofNat]
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma witness : IsPerfectIRTS 19 578 (fun i => vertex (tile i))
    (fun i => leg (tile i)) (fun i => angle (tile i)) := by
  refine ⟨by decide, valid, distinct, Set.Subset.antisymm (Set.iUnion_subset contained) ?_, separatedOpen⟩
  rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy,hy'⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x ≤ Real.sqrt 578 at hx'
  change y ≤ Real.sqrt 578 at hy'
  rw [boardSide] at hx' hy'
  obtain ⟨i,hi⟩ := cover (x/c) (y/c) (div_nonneg hx cp.le) ((div_le_iff₀ cp).2 hx')
    (div_nonneg hy cp.le) ((div_le_iff₀ cp).2 hy')
  have hp := (lengths i).1
  have hr : 0 < U (tile i)^2 + V (tile i)^2 := by exact_mod_cast hp
  have hmem := hit_mem (tile i) _ _ hr hi
  rw [mul_div_cancel₀ x cp.ne',mul_div_cancel₀ y cp.ne'] at hmem
  exact Set.mem_iUnion.mpr ⟨i,hmem⟩
theorem bound19 : minArea 19 ≤ 578 := by
  apply Nat.sInf_le
  exact ⟨_, _, _, witness⟩
end A174386Witness

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a174386.main) := by
  intro h
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h19,_⟩
  have hbound := A174386Witness.bound19
  omega
