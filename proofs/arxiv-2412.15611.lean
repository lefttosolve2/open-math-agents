import OMAStatements.S_arxiv_2412_15611

open OMA.S_arxiv_2412_15611
open scoped BigOperators

private def sqNorm (x : Vec) : ℝ := x ⬝ᵥ x

private lemma sqNorm_nonneg (x : Vec) : 0 ≤ sqNorm x := by
  unfold sqNorm dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma sqNorm_add (x y : Vec) :
    sqNorm (x + y) = sqNorm x + 2 * (x ⬝ᵥ y) + sqNorm y := by
  simp only [sqNorm, add_dotProduct, dotProduct_add, dotProduct_comm y x]
  ring

private lemma sqNorm_sub (x y : Vec) :
    sqNorm (x - y) = sqNorm x - 2 * (x ⬝ᵥ y) + sqNorm y := by
  simp only [sqNorm, sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
  ring

private lemma sqNorm_smul (t : ℝ) (v : Vec) : sqNorm (t • v) = t ^ 2 * sqNorm v := by
  simp only [sqNorm, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Incoming velocity is `u0`. The impulse at the first face produces
`u1`, and successive impulses produce `u2`, `u3`, and finally `u0`. -/
private structure VelocityCycle (a b c d : Vec) where
  u0 : Vec
  u1 : Vec
  u2 : Vec
  u3 : Vec
  t0 : ℝ
  t1 : ℝ
  t2 : ℝ
  t3 : ℝ
  t0_pos : 0 < t0
  t1_pos : 0 < t1
  t2_pos : 0 < t2
  t3_pos : 0 < t3
  speed : ℝ
  speed_pos : 0 < speed
  speed0 : sqNorm u0 = speed
  speed1 : sqNorm u1 = speed
  speed2 : sqNorm u2 = speed
  speed3 : sqNorm u3 = speed
  step0 : u1 = u0 + a
  step1 : u2 = u1 + b
  step2 : u3 = u2 + c
  step3 : u0 = u3 + d
  close : t0 • u0 + t1 • u1 + t2 • u2 + t3 • u3 = 0

namespace VelocityCycle

variable {a b c d : Vec}

private def rotate (h : VelocityCycle a b c d) : VelocityCycle b c d a where
  u0 := h.u1
  u1 := h.u2
  u2 := h.u3
  u3 := h.u0
  t0 := h.t1
  t1 := h.t2
  t2 := h.t3
  t3 := h.t0
  t0_pos := h.t1_pos
  t1_pos := h.t2_pos
  t2_pos := h.t3_pos
  t3_pos := h.t0_pos
  speed := h.speed
  speed_pos := h.speed_pos
  speed0 := h.speed1
  speed1 := h.speed2
  speed2 := h.speed3
  speed3 := h.speed0
  step0 := h.step1
  step1 := h.step2
  step2 := h.step3
  step3 := h.step0
  close := by rw [← h.close]; abel

private def reverse (h : VelocityCycle a b c d) : VelocityCycle a d c b where
  u0 := -h.u1
  u1 := -h.u0
  u2 := -h.u3
  u3 := -h.u2
  t0 := h.t1
  t1 := h.t0
  t2 := h.t3
  t3 := h.t2
  t0_pos := h.t1_pos
  t1_pos := h.t0_pos
  t2_pos := h.t3_pos
  t3_pos := h.t2_pos
  speed := h.speed
  speed_pos := h.speed_pos
  speed0 := by simpa only [sqNorm, neg_dotProduct_neg] using h.speed1
  speed1 := by simpa only [sqNorm, neg_dotProduct_neg] using h.speed0
  speed2 := by simpa only [sqNorm, neg_dotProduct_neg] using h.speed3
  speed3 := by simpa only [sqNorm, neg_dotProduct_neg] using h.speed2
  step0 := by rw [h.step0]; abel
  step1 := by rw [h.step3]; abel
  step2 := by rw [h.step2]; abel
  step3 := by rw [h.step1]; abel
  close := by
    have hz := congrArg Neg.neg h.close
    simp only [neg_add, neg_zero] at hz
    rw [← hz]
    simp only [smul_neg, ← neg_smul]
    abel

private lemma balance (h : VelocityCycle a b c d) (w : Vec) :
    h.t0 * (w ⬝ᵥ h.u0) + h.t1 * (w ⬝ᵥ h.u1) +
      h.t2 * (w ⬝ᵥ h.u2) + h.t3 * (w ⬝ᵥ h.u3) = 0 := by
  simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] using
    congrArg (fun v => w ⬝ᵥ v) h.close

private lemma firstProjection (h : VelocityCycle a b c d) :
    a ⬝ᵥ h.u0 = -sqNorm a / 2 := by
  have hnorm := h.speed1
  rw [h.step0, sqNorm_add, h.speed0, dotProduct_comm h.u0 a] at hnorm
  linarith only [hnorm]

private lemma firstDuration (h : VelocityCycle a b c d) : h.t0 ≤ h.t1 + h.t2 + h.t3 := by
  have lb (v : Vec) (hs : sqNorm v = h.speed) : -h.speed ≤ h.u0 ⬝ᵥ v := by
    have hpos := sqNorm_nonneg (h.u0 + v)
    rw [sqNorm_add, h.speed0, hs] at hpos
    linarith only [hpos]
  have hh := h.balance h.u0
  have hspeed : h.u0 ⬝ᵥ h.u0 = h.speed := h.speed0
  rw [hspeed] at hh
  have hb : h.t0 * h.speed ≤ (h.t1 + h.t2 + h.t3) * h.speed := by
    linarith only [hh, mul_le_mul_of_nonneg_left (lb h.u1 h.speed1) h.t1_pos.le,
      mul_le_mul_of_nonneg_left (lb h.u2 h.speed2) h.t2_pos.le,
      mul_le_mul_of_nonneg_left (lb h.u3 h.speed3) h.t3_pos.le]
  exact le_of_mul_le_mul_right hb h.speed_pos

/-- Two positive dot products with the same face are incompatible when one
of those faces is opposite it in the cyclic order. -/
private lemma shared (h : VelocityCycle a b c d)
    (hab : 0 < a ⬝ᵥ b) (hac : 0 < a ⬝ᵥ c) : False := by
  have hh := h.balance a
  rw [h.step2, h.step1, h.step0] at hh
  simp only [dotProduct_add, h.firstProjection] at hh
  rw [show a ⬝ᵥ a = sqNorm a from rfl] at hh
  nlinarith only [hh, mul_nonneg (sub_nonneg.mpr h.firstDuration) (sqNorm_nonneg a),
    mul_pos h.t2_pos hab, mul_pos h.t3_pos (add_pos hab hac)]

private lemma mid_dot_left (x y : Vec) (hs : sqNorm x = sqNorm y) :
    ((1 / 2 : ℝ) • (x + y)) ⬝ᵥ x = sqNorm ((1 / 2 : ℝ) • (x + y)) := by
  simp only [sqNorm_smul, sqNorm_add, smul_dotProduct, add_dotProduct, smul_eq_mul,
    dotProduct_comm y x]
  change (1 / 2 : ℝ) * (sqNorm x + _) = _
  linarith only [hs]

private lemma mid_dot_peak (x y z : Vec)
    (hxy : sqNorm x = sqNorm y) (hxz : sqNorm x = sqNorm z) :
    ((1 / 2 : ℝ) • (x + z)) ⬝ᵥ y =
      sqNorm ((1 / 2 : ℝ) • (x + z)) + ((y - x) ⬝ᵥ (z - y)) / 2 := by
  simp only [sqNorm_smul, sqNorm_add, smul_dotProduct, add_dotProduct,
    dotProduct_sub, sub_dotProduct, smul_eq_mul, dotProduct_comm z y]
  rw [show y ⬝ᵥ y = sqNorm y from rfl]
  linarith only [hxy, hxz]

/-- If two opposite pairs in the tetrahedron both have positive dot product,
neither pair can be adjacent in a valid cyclic order. -/
private lemma disjoint (h : VelocityCycle a b c d)
    (hab : 0 < a ⬝ᵥ b) (hcd : 0 < c ⬝ᵥ d) : False := by
  let z : Vec := (1 / 2 : ℝ) • (h.u0 + h.u2)
  have h02 : sqNorm h.u0 = sqNorm h.u2 := h.speed0.trans h.speed2.symm
  have h01 : sqNorm h.u0 = sqNorm h.u1 := h.speed0.trans h.speed1.symm
  have h23 : sqNorm h.u2 = sqNorm h.u3 := h.speed2.trans h.speed3.symm
  have hz0 : z ⬝ᵥ h.u0 = sqNorm z := mid_dot_left _ _ h02
  have hz2 : z ⬝ᵥ h.u2 = sqNorm z := by
    simpa only [z, add_comm h.u2 h.u0] using mid_dot_left h.u2 h.u0 h02.symm
  have hz1 : z ⬝ᵥ h.u1 = sqNorm z + (a ⬝ᵥ b) / 2 := by
    have ha : h.u1 - h.u0 = a := by rw [h.step0]; abel
    have hb : h.u2 - h.u1 = b := by rw [h.step1]; abel
    simpa only [z, ha, hb] using mid_dot_peak h.u0 h.u1 h.u2 h01 h02
  have hz3 : z ⬝ᵥ h.u3 = sqNorm z + (c ⬝ᵥ d) / 2 := by
    have hc : h.u3 - h.u2 = c := by rw [h.step2]; abel
    have hd : h.u0 - h.u3 = d := by rw [h.step3]; abel
    simpa only [z, add_comm h.u2 h.u0, hc, hd] using
      mid_dot_peak h.u2 h.u3 h.u0 h23 h02.symm
  have hh := h.balance z
  rw [hz0, hz1, hz2, hz3] at hh
  have hpos := sqNorm_nonneg z
  nlinarith only [hh, mul_nonneg h.t0_pos.le hpos, mul_nonneg h.t1_pos.le hpos,
    mul_nonneg h.t2_pos.le hpos, mul_nonneg h.t3_pos.le hpos,
    mul_pos h.t1_pos hab, mul_pos h.t3_pos hcd]

/-- Interchanging two consecutive reflections of positive normal dot product
cannot give another valid cycle. -/
private lemma swap (h : VelocityCycle a b c d) (g : VelocityCycle b a c d)
    (hab : 0 < a ⬝ᵥ b) : False := by
  let w : Vec := g.u0 - h.u0
  have he : g.u0 = h.u0 + w := by dsimp only [w]; abel
  have hae : w ⬝ᵥ a = -(a ⬝ᵥ b) := by
    have ha := g.rotate.firstProjection
    change a ⬝ᵥ g.u1 = _ at ha
    rw [g.step0, dotProduct_add] at ha
    simp only [w, sub_dotProduct, dotProduct_comm g.u0 a, dotProduct_comm h.u0 a]
    linarith only [ha, h.firstProjection]
  have hbe : w ⬝ᵥ b = a ⬝ᵥ b := by
    have hb := h.rotate.firstProjection
    change b ⬝ᵥ h.u1 = _ at hb
    rw [h.step0, dotProduct_add, dotProduct_comm b a] at hb
    simp only [w, sub_dotProduct, dotProduct_comm g.u0 b, dotProduct_comm h.u0 b]
    linarith only [hb, g.firstProjection]
  have hce : w ⬝ᵥ c = 0 := by
    have h0 := h.rotate.rotate.firstProjection
    have g0 := g.rotate.rotate.firstProjection
    change c ⬝ᵥ h.u2 = _ at h0
    change c ⬝ᵥ g.u2 = _ at g0
    rw [h.step1, h.step0] at h0
    rw [g.step1, g.step0] at g0
    simp only [dotProduct_add] at h0 g0
    simp only [w, sub_dotProduct, dotProduct_comm g.u0 c, dotProduct_comm h.u0 c]
    linarith only [h0, g0]
  have hh := h.balance w
  rw [h.step2, h.step1, h.step0] at hh
  simp only [dotProduct_add, hae, hbe, hce, add_zero] at hh
  have hg := g.balance w
  rw [g.step2, g.step1, g.step0] at hg
  simp only [dotProduct_add, hae, hbe, hce, add_zero] at hg
  have he' : w ⬝ᵥ g.u0 = w ⬝ᵥ h.u0 + sqNorm w := by
    rw [he, dotProduct_add]
    rfl
  have hs := sqNorm_nonneg w
  have hT : 0 < h.t0 + h.t1 + h.t2 + h.t3 := by
    linarith only [h.t0_pos, h.t1_pos, h.t2_pos, h.t3_pos]
  have gT : 0 < g.t0 + g.t1 + g.t2 + g.t3 := by
    linarith only [g.t0_pos, g.t1_pos, g.t2_pos, g.t3_pos]
  have hp : 0 < w ⬝ᵥ h.u0 := by
    by_contra! hn
    nlinarith only [hh, mul_pos h.t1_pos hab, mul_nonpos_of_nonneg_of_nonpos hT.le hn]
  have gp : 0 ≤ w ⬝ᵥ g.u0 := by linarith only [hp, he', hs]
  nlinarith only [hg, mul_pos g.t1_pos hab, mul_nonneg gT.le gp]

end VelocityCycle

private lemma order_inj (o : Fin 3) : Function.Injective (orders o) := by
  fin_cases o <;> decide

private lemma normal_vertex (P : Pyramid) (i j : Fin 4) :
    P.normal i ⬝ᵥ P.vertex j = (if i = j then 1 else 0) - P.offset i := by
  linarith only [P.atVertex i j]

private lemma velocityCycle (P : Pyramid) (o : Fin 3) (h : HasCycle P o) :
    Nonempty (VelocityCycle
      (P.normal (orders o 0)) (P.normal (orders o 1))
      (P.normal (orders o 2)) (P.normal (orders o 3))) := by
  obtain ⟨x, v, t, u, h⟩ := h
  have move i := (h i).2.2.2.1
  have speed i := (h i).2.2.2.2.1
  have upos i := (h i).2.2.2.2.2.1
  have tpos i := (h i).2.2.1
  have hit i := (h i).2.2.2.2.2.2
  let n i := P.normal (orders o i)
  have htotal : ∑ i, u i • n i = 0 := by
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one]
    change u 0 • n 0 + (u 1 • n 1 + (u 2 • n 2 + (u 3 • n 3 + 0))) = 0
    rw [show u 0 • n 0 = v 0 - v 3 from (hit 0).symm,
      show u 1 • n 1 = v 1 - v 0 from (hit 1).symm,
      show u 2 • n 2 = v 2 - v 1 from (hit 2).symm,
      show u 3 • n 3 = v 3 - v 2 from (hit 3).symm]
    abel
  have hcommon (i : Fin 4) : u i = ∑ j, u j * P.offset (orders o j) := by
    have hu := congrArg (fun w => w ⬝ᵥ P.vertex (orders o i)) htotal
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
      n, normal_vertex, (order_inj o).eq_iff, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hu
    linarith only [hu]
  have hsame (i : Fin 4) : u i = u 0 := (hcommon i).trans (hcommon 0).symm
  let scale : ℝ := (u 0)⁻¹
  let w (i : Fin 4) : Vec := scale • v i
  have wstep (i : Fin 4) : w i - w (i - 1) = n i := by
    rw [show w i - w (i - 1) = scale • (v i - v (i - 1)) from (smul_sub ..).symm,
      hit i, hsame i, smul_smul, show scale * u 0 = 1 from inv_mul_cancel₀ (upos 0).ne',
      one_smul]
  have wspeed i : sqNorm (w i) = scale ^ 2 := by
    change sqNorm (scale • v i) = _
    rw [sqNorm_smul, show sqNorm (v i) = 1 from speed i, mul_one]
  have hclose : t 3 • v 3 + t 0 • v 0 + t 1 • v 1 + t 2 • v 2 = 0 := by
    rw [show t 0 • v 0 = x 1 - x 0 from eq_sub_of_add_eq' (move 0).symm,
      show t 1 • v 1 = x 2 - x 1 from eq_sub_of_add_eq' (move 1).symm,
      show t 2 • v 2 = x 3 - x 2 from eq_sub_of_add_eq' (move 2).symm,
      show t 3 • v 3 = x 0 - x 3 from eq_sub_of_add_eq' (move 3).symm]
    abel
  refine ⟨{ u0 := w 3, u1 := w 0, u2 := w 1, u3 := w 2
            t0 := t 3, t1 := t 0, t2 := t 1, t3 := t 2
            t0_pos := tpos 3, t1_pos := tpos 0, t2_pos := tpos 1, t3_pos := tpos 2
            speed := scale ^ 2, speed_pos := sq_pos_of_pos (inv_pos.mpr (upos 0))
            speed0 := wspeed 3, speed1 := wspeed 0, speed2 := wspeed 1, speed3 := wspeed 2
            step0 := eq_add_of_sub_eq' (wstep 0)
            step1 := eq_add_of_sub_eq' (wstep 1)
            step2 := eq_add_of_sub_eq' (wstep 2)
            step3 := eq_add_of_sub_eq' (wstep 3)
            close := ?_ }⟩
  have hz := congrArg (fun a : Vec => scale • a) hclose
  simp only [smul_add, smul_zero, smul_smul, w] at hz ⊢
  simpa only [mul_comm scale] using hz

private def faceInOrder (o : Fin 3) (i : Fin 4) (rev : Bool) (j : Fin 4) : Fin 4 :=
  orders o (if rev then i - j else i + j)

private lemma velocityCycleAt (P : Pyramid) (o : Fin 3) (h : HasCycle P o)
    (i : Fin 4) (rev : Bool) :
    Nonempty (VelocityCycle
      (P.normal (faceInOrder o i rev 0)) (P.normal (faceInOrder o i rev 1))
      (P.normal (faceInOrder o i rev 2)) (P.normal (faceInOrder o i rev 3))) := by
  obtain ⟨v⟩ := velocityCycle P o h
  cases rev <;> fin_cases i
  · exact ⟨v⟩
  · exact ⟨v.rotate⟩
  · exact ⟨v.rotate.rotate⟩
  · exact ⟨v.rotate.rotate.rotate⟩
  · exact ⟨v.reverse⟩
  · exact ⟨v.rotate.reverse⟩
  · exact ⟨v.rotate.rotate.reverse⟩
  · exact ⟨v.rotate.rotate.rotate.reverse⟩

/-- Index of the unordered pair of distinct faces in `facePairs`. -/
private def pairIndex : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

private def pairSign (p : Fin 6 → Bool) (i j : Fin 4) : Prop :=
  p (pairIndex i j) = true

/-- The three geometric restrictions applied to the finite list of orders. -/
private def Restrictions (p : Fin 6 → Bool) (c : Fin 3 → Bool) : Prop :=
  (∀ o i rev, c o = true →
    ¬ (pairSign p (faceInOrder o i rev 0) (faceInOrder o i rev 1) ∧
       pairSign p (faceInOrder o i rev 0) (faceInOrder o i rev 2))) ∧
  (∀ o i, c o = true →
    ¬ (pairSign p (faceInOrder o i false 0) (faceInOrder o i false 1) ∧
       pairSign p (faceInOrder o i false 2) (faceInOrder o i false 3))) ∧
  (c 0 = true → c 1 = true → p 0 = false ∧ p 5 = false) ∧
  (c 0 = true → c 2 = true → p 2 = false ∧ p 3 = false) ∧
  (c 1 = true → c 2 = true → p 1 = false ∧ p 4 = false)

private instance (p : Fin 6 → Bool) (i j : Fin 4) : Decidable (pairSign p i j) :=
  inferInstanceAs (Decidable (p (pairIndex i j) = true))

private instance (p : Fin 6 → Bool) (c : Fin 3 → Bool) : Decidable (Restrictions p c) := by
  unfold Restrictions
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem finite_bound :
    ∀ (p : Fin 6 → Bool) (c : Fin 3 → Bool), Restrictions p c →
      (Finset.univ.filter fun o => c o = true).card ≤
        3 - (Finset.univ.filter fun e => p e = true).card := by
  decide

private noncomputable def signs (P : Pyramid) (e : Fin 6) : Bool := by
  classical
  exact decide (0 < P.normal (facePairs e).1 ⬝ᵥ P.normal (facePairs e).2)

private lemma signs_true (P : Pyramid) (e : Fin 6) :
    signs P e = true ↔ 0 < P.normal (facePairs e).1 ⬝ᵥ P.normal (facePairs e).2 := by
  classical
  simp [signs]

private lemma pair_sign (P : Pyramid) (i j : Fin 4) (hne : i ≠ j) :
    pairSign (signs P) i j ↔ 0 < P.normal i ⬝ᵥ P.normal j := by
  unfold pairSign
  rw [signs_true]
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | rfl
    | exact Iff.of_eq (congrArg (fun x : ℝ => 0 < x) (dotProduct_comm _ _))

private lemma faceInOrder_ne (o : Fin 3) (i : Fin 4) (rev : Bool)
    {j k : Fin 4} (h : j ≠ k) :
    faceInOrder o i rev j ≠ faceInOrder o i rev k := by
  apply (order_inj o).ne
  cases rev <;> simpa using h

private lemma signs_false (P : Pyramid) (e : Fin 6)
    (h : ¬ 0 < P.normal (facePairs e).1 ⬝ᵥ P.normal (facePairs e).2) :
    signs P e = false := by
  cases he : signs P e
  · rfl
  · exact (h ((signs_true P e).mp he)).elim

private theorem restrictions (P : Pyramid) (c : Fin 3 → Bool)
    (hc : ∀ o, c o = true ↔ HasCycle P o) : Restrictions (signs P) c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro o i rev ho ⟨h01, h02⟩
    obtain ⟨v⟩ := velocityCycleAt P o ((hc o).mp ho) i rev
    exact v.shared
      ((pair_sign P _ _ (faceInOrder_ne o i rev (by decide : (0 : Fin 4) ≠ 1))).mp h01)
      ((pair_sign P _ _ (faceInOrder_ne o i rev (by decide : (0 : Fin 4) ≠ 2))).mp h02)
  · intro o i ho ⟨h01, h23⟩
    obtain ⟨v⟩ := velocityCycleAt P o ((hc o).mp ho) i false
    exact v.disjoint
      ((pair_sign P _ _ (faceInOrder_ne o i false (by decide : (0 : Fin 4) ≠ 1))).mp h01)
      ((pair_sign P _ _ (faceInOrder_ne o i false (by decide : (2 : Fin 4) ≠ 3))).mp h23)
  · intro h0 h1
    have hc0 := (hc 0).mp h0
    have hc1 := (hc 1).mp h1
    constructor
    · apply signs_false
      obtain ⟨v⟩ := velocityCycleAt P 0 hc0 0 false
      obtain ⟨w⟩ := velocityCycleAt P 1 hc1 1 true
      exact v.swap w
    · apply signs_false
      obtain ⟨v⟩ := velocityCycleAt P 0 hc0 2 false
      obtain ⟨w⟩ := velocityCycleAt P 1 hc1 2 false
      exact v.swap w
  · intro h0 h2
    have hc0 := (hc 0).mp h0
    have hc2 := (hc 2).mp h2
    constructor
    · apply signs_false
      obtain ⟨v⟩ := velocityCycleAt P 0 hc0 0 true
      obtain ⟨w⟩ := velocityCycleAt P 2 hc2 3 false
      exact v.swap w
    · apply signs_false
      obtain ⟨v⟩ := velocityCycleAt P 0 hc0 1 false
      obtain ⟨w⟩ := velocityCycleAt P 2 hc2 1 false
      exact v.swap w
  · intro h1 h2
    have hc1 := (hc 1).mp h1
    have hc2 := (hc 2).mp h2
    constructor
    · apply signs_false
      obtain ⟨v⟩ := velocityCycleAt P 1 hc1 0 true
      obtain ⟨w⟩ := velocityCycleAt P 2 hc2 1 true
      exact v.swap w
    · apply signs_false
      obtain ⟨v⟩ := velocityCycleAt P 1 hc1 1 false
      obtain ⟨w⟩ := velocityCycleAt P 2 hc2 3 true
      exact v.swap w

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_15611.main := by
  classical
  intro P
  let c (o : Fin 3) : Bool := decide (HasCycle P o)
  have hc (o : Fin 3) : c o = true ↔ HasCycle P o := by simp [c]
  have h0 : (Finset.univ.filter fun o => c o = true).card = cycleCount P := by
    unfold cycleCount
    congr 1
    ext o
    simp [hc]
  have h1 : (Finset.univ.filter fun e => signs P e = true).card = obtuseCount P := by
    unfold obtuseCount
    congr 1
    ext e
    simp [signs_true]
  simpa only [h0, h1] using finite_bound (signs P) c (restrictions P c hc)

