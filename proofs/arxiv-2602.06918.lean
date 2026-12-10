import OMAStatements.S_arxiv_2602_06918

open OMA.S_arxiv_2602_06918 Set

noncomputable def pC (a b : ℝ) : CDF where
  toFun z := min (min (z.1 : ℝ) z.2) (max 0 (a*((z.1 : ℝ)+z.2)+b))
  continuous_toFun := by fun_prop

theorem pCl (a b : ℝ) (x : UnitI) : pC a b (left,x) = 0 ∧ pC a b (x,left) = 0 := by
  change min (min 0 (x:ℝ)) _ = 0 ∧ min (min (x:ℝ) 0) _ = 0
  simp [min_eq_left x.2.1, min_eq_right x.2.1]

theorem pCr {a b : ℝ} (ha : a ≤ 1) (hb : 1-2*a ≤ b) (x : UnitI) : pC a b (right,x) = x.1 ∧ pC a b (x,right) = x.1 := by
  change min (min 1 (x:ℝ)) (max 0 (a*(1+x)+b)) = _ ∧ min (min (x:ℝ) 1) (max 0 (a*(x+1)+b)) = _
  have h : (x:ℝ) ≤ a*(1+x)+b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr x.2.2)]
  simp [min_eq_left x.2.2, min_eq_right x.2.2, min_eq_left (h.trans (le_max_right _ _)), add_comm (x:ℝ) 1]

lemma mSup {a b c d A B C D : ℝ} (h : b+c ≤ a+d) (H : B+C ≤ A+D)
    (hx : B-A ≤ b-a) (hy : c-a ≤ C-A) (hx' : D-C ≤ d-c) (hy' : d-b ≤ D-B) :
    min b B + min c C ≤ min a A + min d D := by
  have hb := min_le_left b B
  have hB := min_le_right b B
  have hc := min_le_left c C
  have hC := min_le_right c C
  rcases le_total a A with h₁|h₁ <;> rcases le_total d D with h₂|h₂ <;>
    simp only [min_eq_left, *, min_eq_right] <;> linarith

lemma mzR (x i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    max 0 (x+i) + max 0 (x+j) ≤ max 0 x + max 0 (x+i+j) := by
  have h1 := le_max_left (0:ℝ) x
  have h2 := le_max_right (0:ℝ) x
  have h3 := le_max_left (0:ℝ) (x+i+j)
  have h4 := le_max_right (0:ℝ) (x+i+j)
  rcases le_total 0 (x+i) with h|h <;> rcases le_total 0 (x+j) with k|k <;>
    simp only [min_eq_left, max_eq_left, max_eq_right, *] <;> linarith

structure GP (f : ℝ → ℝ → ℝ) : Prop where
  dx : ∀ x X y, x ≤ X → f X y - f x y ∈ Icc 0 (X-x)
  dy : ∀ x y Y, y ≤ Y → f x Y - f x y ∈ Icc 0 (Y-y)
  rect : ∀ x X y Y, x ≤ X → y ≤ Y → f X y + f x Y ≤ f x y + f X Y

lemma mIB {a b c d s : ℝ} (h : b-a ∈ Icc 0 s) (k : d-c ∈ Icc 0 s) : min b d - min a c ∈ Icc 0 s :=
  ⟨sub_nonneg.mpr (min_le_min (by linarith [h.1]) (by linarith [k.1])), by
    have hh : min b d ≤ min (a+s) (c+s) := min_le_min (by linarith [h.2]) (by linarith [k.2])
    linarith [min_add_add_right a c s]⟩

lemma GP.capX {f : ℝ → ℝ → ℝ} (h : GP f) : GP (fun x y => min x (f x y)) :=
  ⟨fun x X y hx => mIB ⟨sub_nonneg.mpr hx, le_rfl⟩ (h.dx x X y hx),
   fun x y Y hy => mIB (by constructor <;> linarith) (h.dy x y Y hy),
   fun x X y Y hx hy => mSup (by linarith) (h.rect _ _ _ _ hx hy) (h.dx _ _ _ hx).2
     (by linarith [(h.dy x y Y hy).1]) (h.dx _ _ _ hx).2 (by linarith [(h.dy X y Y hy).1])⟩

lemma GP.swap {f : ℝ → ℝ → ℝ} (h : GP f) : GP (fun x y => f y x) :=
  ⟨fun x X y hx => h.dy y x X hx, fun x y Y hy => h.dx y Y x hy,
   fun x X y Y hx hy => by linarith [h.rect y Y x X hy hx]⟩

lemma ppI {u v t : ℝ} (hu : u ≤ v) (ht : v-u ≤ t) : max 0 v - max 0 u ∈ Icc 0 t := by
  refine ⟨sub_nonneg.mpr (max_le_max_left _ hu), ?_⟩
  have h₀ := le_max_left (0:ℝ) u
  have h₁ := le_max_right (0:ℝ) u
  rcases le_total 0 v with hv|hv <;> simp only [max_eq_left, max_eq_right, *] <;> linarith

theorem cMono {l w : ℝ} (hw : 0 < w) : Monotone (clip l w) := by
  intro x y h; change (x:ℝ) ≤ y at h; change min (1:ℝ) _ ≤ min 1 _
  exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right (sub_le_sub_right h _) hw.le))

theorem cLo {l w : ℝ} (hw : 0 < w) {x : UnitI} (hx : (x:ℝ) ≤ l) : clip l w x = left := Subtype.ext <| by
  change min 1 (max 0 ((↑x-l)/w)) = 0
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le), min_eq_right zero_le_one]

theorem cHi {l w : ℝ} (hw : 0 < w) {x : UnitI} (hx : l+w ≤ (x:ℝ)) : clip l w x = right := Subtype.ext <| by
  change min 1 (max 0 ((↑x-l)/w)) = 1
  exact min_eq_left (le_trans ((le_div_iff₀ hw).2 (by linarith)) (le_max_right _ _))

theorem cIn {l w : ℝ} (hw : 0 < w) {x : UnitI} (h1 : l ≤ (x:ℝ)) (h2 : (x:ℝ) ≤ l+w) : w*(clip l w x : ℝ) = x-l := by
  change w*min 1 (max 0 ((↑x-l)/w)) = _
  rw [max_eq_right (div_nonneg (sub_nonneg.mpr h1) hw.le), min_eq_right ((div_le_iff₀ hw).2 (by linarith))]
  field_simp

theorem cDec {r : ℝ} (hr : 0 < r) (hs : r < 1/2) (x : UnitI) :
    r*(low r x : ℝ)+(1-2*r)*(mid r x : ℝ)+r*(high r x : ℝ) = x := by
  unfold low mid high
  have hw : 0 < 1-2*r := by linarith
  by_cases hx : (x:ℝ) ≤ r
  · rw [cIn hr x.2.1 (by linarith), cLo hw hx, cLo hr (by linarith : (x:ℝ) ≤ 1-r)]; simp [left]
  · by_cases hy : (x:ℝ) ≤ 1-r
    · rw [cHi hr (by linarith : 0+r ≤ (x:ℝ)), cIn hw (by linarith) (by linarith), cLo hr hy]; simp [left, right]
    · rw [cHi hr (by linarith : 0+r ≤ (x:ℝ)), cHi hw (by linarith : r+(1-2*r) ≤ (x:ℝ)), cIn hr (by linarith : 1-r ≤ (x:ℝ)) (by linarith [x.2.2])]; simp [right]; ring

theorem cEnd {r : ℝ} (hr : 0 < r) (hs : r < 1/2) :
    low r left = left ∧ mid r left = left ∧ high r left = left ∧
    low r right = right ∧ mid r right = right ∧ high r right = right := by
  refine ⟨cLo hr ?_, cLo (by linarith) ?_, cLo hr ?_, cHi hr ?_, cHi (by linarith) ?_, cHi hr ?_⟩ <;>
    simp only [left, right] <;> linarith

lemma pCC {a b : ℝ} (ha : 0 ≤ a) (hA : a ≤ 1) (hb : 1-2*a ≤ b) : Copula (pC a b) := by
  refine ⟨pCl a b, pCr hA hb, fun x X y Y hx hy => ?_⟩
  have ag : GP (fun x y => max 0 (a*(x+y)+b)) :=
    ⟨fun x X y h => ppI (by nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]) (by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr h)]),
     fun x y Y h => ppI (by nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]) (by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr h)]),
     fun x X y Y hx hy => by
       have H := mzR (a*(x+y)+b) (a*(X-x)) (a*(Y-y)) (mul_nonneg ha (sub_nonneg.mpr hx)) (mul_nonneg ha (sub_nonneg.mpr hy))
       rw [show a*(x+y)+b+a*(X-x) = a*(X+y)+b by ring, show a*(x+y)+b+a*(Y-y) = a*(x+Y)+b by ring,
         show a*(X+y)+b+a*(Y-y) = a*(X+Y)+b by ring] at H
       exact H⟩
  simpa only [pC, ContinuousMap.coe_mk, min_assoc] using ag.swap.capX.swap.capX.rect x.1 X.1 y.1 Y.1 hx hy

theorem tCop {r a : ℝ} (hr : 0 < r) (hs : r < 1/2) (ha : 0 ≤ a) (ha' : a ≤ r) {F : CDF} (hf : Copula F) :
    Copula (transform r a F) := by
  rcases cEnd hr hs with ⟨l,m,h,L,M,H⟩
  refine ⟨fun x => ?_, fun x => ?_, fun x y z w hxy hzw => ?_⟩
  · simp [transform, l, m, h, (hf.1 _).1, (hf.1 _).2]
  · simp only [transform, ContinuousMap.coe_mk, L, M, H, (hf.2.1 _).1, (hf.2.1 _).2]
    constructor <;> linarith [cDec hr hs x]
  · have mL : Monotone (low r) := cMono hr
    have mM : Monotone (mid r) := cMono (by linarith)
    have mH : Monotone (high r) := cMono hr
    have aux (f g : UnitI → UnitI) (u : Monotone f) (v : Monotone g) (k : ℝ) (hk : 0 ≤ k) :=
      mul_le_mul_of_nonneg_left (hf.2.2 _ _ _ _ (u hxy) (v hzw)) hk
    simp only [transform, ContinuousMap.coe_mk]
    linarith [aux _ _ mL mL (r-a) (by linarith), aux _ _ mH mH (r-a) (by linarith),
      aux _ _ mM mM (1-2*r) (by linarith), aux _ _ mL mH a ha, aux _ _ mH mL a ha]

theorem cCls : IsClosed {F : CDF | Copula F} := by
  change IsClosed {F : CDF | _ ∧ _ ∧ _}
  simp only [setOf_and, setOf_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter | intro i | apply isClosed_eq | apply isClosed_le
  all_goals fun_prop

theorem cCvx : Convex ℝ {F : CDF | Copula F} := by
  intro F hF G hG a b ha hb hab
  refine ⟨fun x => by simp [(hF.1 x).1, (hF.1 x).2, (hG.1 x).1, (hG.1 x).2],
    fun x => by simp [(hF.2.1 x).1, (hF.2.1 x).2, (hG.2.1 x).1, (hG.2.1 x).2, ← add_mul, hab],
    fun x y z w hxy hzw => by
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hF.2.2 x y z w hxy hzw) ha, mul_le_mul_of_nonneg_left (hG.2.2 x y z w hxy hzw) hb]⟩

theorem t1 {r : ℝ} (hr : 0 < r) (hs : r < 1/2) {F G : CDF} (hf : Copula F) (hg : Copula G) (x y : UnitI) :
    transform r (r/2) F (x,y) - transform r (r/2) G (x,y) ≤ (1-r)*dist F G := by
  have B (u v : UnitI) (k : ℝ) (hk : 0 ≤ k) : k*(F (u,v)-G (u,v)) ≤ k*dist F G :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f:=F) (g:=G) (u,v))) hk
  have bM := B (mid r x) (mid r y) (1-2*r) (by linarith)
  have bL := B (low r x) (low r y) (r/2) (by linarith)
  have bLH := B (low r x) (high r y) (r/2) (by linarith)
  have bH := B (high r x) (high r y) (r/2) (by linarith)
  have bHL := B (high r x) (low r y) (r/2) (by linarith)
  by_cases hx : (x:ℝ) ≤ 1-r
  · have e : high r x = left := cLo hr hx
    simp only [transform, ContinuousMap.coe_mk, e, (hf.1 _).1, (hg.1 _).1]; linarith
  · have e : low r x = right := cHi hr (by linarith)
    simp only [transform, ContinuousMap.coe_mk, e, (hf.2.1 _).1, (hg.2.1 _).1]; linarith

theorem exInv {r : ℝ} (hr : 0 < r) (hs : r < 1/2) : ∃ F : CDF, Copula F ∧ transform r (r/2) F = F := by
  let S : Set CDF := {F | Copula F}
  letI : IsClosed S := cCls
  letI : Nonempty S := ⟨⟨_, pCC (a:=1) (b:=0) zero_le_one le_rfl (by norm_num)⟩⟩
  let T : S → S := fun F => ⟨transform r (r/2) F, tCop hr hs (by linarith) (by linarith) F.2⟩
  have ctr {F G : CDF} (hf : Copula F) (hg : Copula G) : dist (transform r (r/2) F) (transform r (r/2) G) ≤ (1-r)*dist F G := by
    apply (ContinuousMap.dist_le (mul_nonneg (by linarith) dist_nonneg)).2
    rintro ⟨x,y⟩
    rw [Real.dist_eq, abs_le]
    have h := t1 hr hs hg hf x y
    rw [dist_comm G F] at h
    exact ⟨by linarith, t1 hr hs hf hg x y⟩
  have hT : ContractingWith ⟨1-r, by linarith⟩ T :=
    ⟨show 1-r < (1:ℝ) by linarith, LipschitzWith.of_dist_le_mul fun F G => ctr F.2 G.2⟩
  exact ⟨(hT.fixedPoint T).1, (hT.fixedPoint T).2, congrArg Subtype.val hT.fixedPoint_isFixedPt⟩

lemma pD0 {a t : ℝ} (ha : 0 ≤ a) (x : UnitI) (hx : (x:ℝ) ≤ t) : pC a (-(2*a*t)) (x,x) = 0 := by
  change min (min (x:ℝ) x) (max 0 _) = 0
  rw [min_self, max_eq_left (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hx)]), min_eq_right x.2.1]

lemma pDp {a t : ℝ} (ha : 0 < a) (x : UnitI) (hx : t < (x:ℝ)) (hx' : 0 < (x:ℝ)) : 0 < pC a (-(2*a*t)) (x,x) := by
  change 0 < min (min (x:ℝ) x) (max 0 _)
  exact lt_min (lt_min hx' hx') (lt_max_of_lt_right (by nlinarith [mul_pos ha (sub_pos.mpr hx)]))

lemma pInd {a : ℝ} (ha : 0 < a) (t : ℕ → UnitI) (ht : StrictMono t) :
    LinearIndependent ℝ (fun i => pC a (-(2*a*(t i : ℝ)))) := by
  classical
  rw [linearIndependent_iff']
  intro s g h i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    let x := t (i+1)
    have hx : (t i : ℝ) < (x : ℝ) := ht (Nat.lt_succ_self i)
    have he := congrArg (fun F : CDF => F (x,x)) h
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply] at he
    rw [Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_right (ne_of_gt (pDp ha x hx (lt_of_le_of_lt (t i).2.1 hx)))
    · intro j hj hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j hlt hj, zero_mul]
      · rw [pD0 ha.le x (ht.monotone (Nat.succ_le_of_lt hgt)), mul_zero]
    · exact fun hn => False.elim (hn hi)

lemma saLp {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((2:ℝ)^p⁻¹ / 2)*(u+v) ≤ (u^p+v^p)^p⁻¹ := by
  have H := (convexOn_rpow hp).2 hu hv (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at H
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) H (inv_nonneg.mpr (by linarith : 0 ≤ p))
  rw [Real.rpow_rpow_inv (by positivity) (by linarith)] at H'
  calc
    _ = (2:ℝ)^p⁻¹ * ((1/2:ℝ)*u+(1/2:ℝ)*v) := by ring
    _ ≤ (2:ℝ)^p⁻¹ * ((1/2:ℝ)*u^p+(1/2:ℝ)*v^p)^p⁻¹ := mul_le_mul_of_nonneg_left H' (by positivity)
    _ = _ := by rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring

lemma cLp {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) : u ≤ (u^p+v^p)^p⁻¹ := by
  calc u = (u^p)^p⁻¹ := (Real.rpow_rpow_inv hu (by linarith)).symm
       _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith [Real.rpow_nonneg hv p]) (by positivity)

lemma pLip {p : ℝ} (hp : 1 ≤ p) (b : ℝ) : Lip p (pC ((2:ℝ)^p⁻¹ / 2) b) := by
  intro x y
  let a := (2:ℝ)^p⁻¹ / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let d := lp p x y
  have h1 : |(x.1:ℝ)-y.1| ≤ d := cLp hp (abs_nonneg _) (abs_nonneg _)
  have h2 : |(x.2:ℝ)-y.2| ≤ d := by dsimp [d, OMA.S_arxiv_2602_06918.lp]; rw [add_comm]; exact cLp hp (abs_nonneg _) (abs_nonneg _)
  have h3 : |(a*((x.1:ℝ)+x.2)+b) - (a*((y.1:ℝ)+y.2)+b)| ≤ d := by
    rw [show (a*((x.1:ℝ)+x.2)+b) - (a*((y.1:ℝ)+y.2)+b) = a*(((x.1:ℝ)-y.1)+((x.2:ℝ)-y.2)) by ring, abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha).trans (saLp hp (abs_nonneg _) (abs_nonneg _))
  change |min (min _ _) (max 0 (a*_+b)) - min (min _ _) (max 0 (a*_+b))| ≤ d
  rw [abs_sub_le_iff] at h1 h2 h3 ⊢
  grind

lemma shSp (p : ℝ) (hp : 1 ≤ p) : Spaceable (sharpClass p) := by
  let s := (2:ℝ)^p⁻¹
  have h1 : 1 < s := Real.one_lt_rpow (by norm_num) (inv_pos.mpr (by linarith))
  have h2 : s ≤ 2 := by
    calc s ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (inv_le_one_of_one_le₀ hp)
         _ = _ := Real.rpow_one _
  let d := (s-1)/16
  have hd : 0 < d := by dsimp [d]; linarith
  have hD : 5*d ≤ 1 := by dsimp [d]; linarith
  let x : UnitI := ⟨4*d, by constructor <;> linarith⟩
  let y : UnitI := ⟨5*d, by constructor <;> linarith⟩
  let fn (n : ℕ) : ℝ := 4*d-(4*d-3*d)/((n:ℝ)+1)
  have hle (n : ℕ) : 3*d ≤ fn n := by
    dsimp [fn]; rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ 4*d-3*d by linarith) (Nat.cast_nonneg (α := ℝ) n)]
  have hge (n : ℕ) : fn n ≤ 4*d := by
    dsimp [fn]; linarith [div_nonneg (show 0 ≤ 4*d-3*d by linarith) (show 0 ≤ (n:ℝ)+1 by positivity)]
  let t : ℕ → UnitI := fun n => ⟨fn n, (by linarith : 0 ≤ 3*d).trans (hle n), (hge n).trans (by linarith)⟩
  have ht : StrictMono t := fun i j hij => by
    change fn i < fn j
    exact sub_lt_sub_left (div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith [show (i:ℝ) < j by exact_mod_cast hij])) _
  let F : ℕ → CDF := fun n => pC (s/2) (-(2*(s/2)*(t n : ℝ)))
  have hF : LinearIndependent ℝ F := pInd (a:=s/2) (by linarith) t ht
  have HF (n : ℕ) : Copula (F n) ∧ Lip p (F n) ∧ F n (y,y)-F n (x,x) = s*((y:ℝ)-x) := by
    have hl := hle n; have hu := hge n
    have hst : s*(t n:ℝ) ≤ s-1 := by
      have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ s by linarith)
      have h' := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 4*d by linarith)
      dsimp [d] at h h'; linarith
    refine ⟨pCC (by linarith) (by linarith) (by linarith), pLip hp _, ?_⟩
    have ev (z : UnitI) (hz : 4*d ≤ (z:ℝ)) (hZ : (z:ℝ) ≤ 5*d) : F n (z,z) = s*((z:ℝ)-t n) := by
      change min (min (z:ℝ) z) (max 0 _) = _
      rw [min_self, show s/2*((z:ℝ)+z)+ -(2*(s/2)*(t n:ℝ)) = s*((z:ℝ)-t n) by ring,
        max_eq_right (mul_nonneg (by linarith) (by linarith)), min_eq_right]
      calc s*((z:ℝ)-t n) ≤ 2*((z:ℝ)-t n) := mul_le_mul_of_nonneg_right h2 (by linarith)
           _ ≤ _ := by linarith
    rw [ev x le_rfl (by dsimp [x, y]; linarith), ev y (by dsimp [x, y]; linarith) le_rfl]
    change s*((y:ℝ)-t n)-s*((x:ℝ)-t n) = s*((y:ℝ)-x); ring
  have lCls : IsClosed {G : CDF | Lip p G} := by
    simp only [Lip, setOf_forall]
    apply isClosed_iInter; intro x; apply isClosed_iInter; intro y; exact isClosed_le (by fun_prop) continuous_const
  have lCvx : Convex ℝ {G : CDF | Lip p G} := fun G h K k a b ha hb hab u v => by
    have h1 := h u v; have h2 := k u v
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [show a*G u+b*K u-(a*G v+b*K v) = a*(G u-G v)+b*(K u-K v) by ring]
    calc _ ≤ _ := abs_add_le _ _
         _ = a*|G u-G v|+b*|K u-K v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
         _ ≤ a*lp p u v+b*lp p u v := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
         _ = _ := by rw [← add_mul, hab, one_mul]
  let c := s * ((y:ℝ)-x)
  let E := {G : CDF | G (y,y)-G (x,x) = c}
  have hE : IsClosed E := isClosed_eq (by fun_prop) continuous_const
  have kE : Convex ℝ E := fun f hf g hg a b _ _ hab => by
    change f (y,y)-f (x,x) = c at hf
    change g (y,y)-g (x,x) = c at hg
    change (a • f + b • g) (y,y)-(a • f + b • g) (x,x) = c
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    linear_combination a*hf + b*hg + c*hab
  refine ⟨{G | Copula G} ∩ ({G | Lip p G} ∩ E), cCls.inter (lCls.inter hE), cCvx.inter (lCvx.inter kE), fun G h => ?_, F, hF, HF⟩
  have hxy : x < y := show 4*d < 5*d by linarith
  have hpos : 0 < (y:ℝ)-x := sub_pos.mpr hxy
  have h22 : G (y, y) - G (x, x) = (2:ℝ)^p⁻¹ * ((y:ℝ) - x) := h.2.2
  refine ⟨h.1, h.2.1, fun q hq hL => ?_, fun hL => ?_⟩
  · have H := hL (y,y) (x,x)
    have lpD : lp q (y,y) (x,x) = (2:ℝ)^q⁻¹ * |(y:ℝ)-x| := by
      unfold OMA.S_arxiv_2602_06918.lp; rw [← two_mul, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ (by linarith), Real.rpow_one]
    rw [h22, lpD, abs_of_pos hpos, abs_of_pos (mul_pos (by positivity) hpos)] at H
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (inv_lt_inv₀ (by linarith) (by linarith) |>.2 hq)) hpos)
  · have H := hL (y,y) (x,x)
    simp only [h22, abs_of_pos hpos, max_self, abs_of_pos (mul_pos (by positivity : 0 < (2:ℝ)^p⁻¹) hpos)] at H
    dsimp [s] at h1
    nlinarith [mul_pos (sub_pos.mpr h1) hpos]

noncomputable def mB (F : CDF) : Set CDF :=
  {G | Copula G ∧ ∀ x y : Square, x.1 ≤ y.1 → x.2 ≤ y.2 →
    rectangleMass x y F / 2 ≤ rectangleMass x y G ∧ rectangleMass x y G ≤ 2 * rectangleMass x y F}

noncomputable def cPt (r : ℝ) (hr : 0 < r) (hs : r < 1/2) (n : ℕ) : UnitI :=
  ⟨r^n, pow_nonneg hr.le _, pow_le_one₀ hr.le (by linarith)⟩

lemma tCr {r a : ℝ} (hr : 0 < r) (hs : r < 1/2) {F : CDF} (hF : Copula F) (n : ℕ) :
    let z := cPt r hr hs; transform r a F (z (n+1), z (n+1)) = (r-a)*F (z n, z n) := by
  let z := cPt r hr hs
  have hz : (z (n+1):ℝ) ≤ r := by change r^(n+1) ≤ r; rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right (z n).2.2 hr.le, show (z n:ℝ)=r^n by rfl]
  have hl : low r (z (n+1)) = z n := Subtype.ext <| by
    have h := cIn (l:=0) hr (z (n+1)).2.1 (by linarith : (z (n+1):ℝ) ≤ 0+r)
    change r*(low r (z (n+1)):ℝ) = r^(n+1)-0 at h; rw [pow_succ] at h; change _ = r^n; nlinarith
  have hm : mid r (z (n+1)) = left := cLo (by linarith) hz
  have hh : high r (z (n+1)) = left := cLo hr (by linarith)
  change (r-a)*F (low r (z (n+1)),low r (z (n+1))) + a*F (low r (z (n+1)),high r (z (n+1))) + (1-2*r)*F (mid r (z (n+1)),mid r (z (n+1))) + a*F (high r (z (n+1)),low r (z (n+1))) + (r-a)*F (high r (z (n+1)),high r (z (n+1))) = _
  rw [hl, hm, hh, (hF.1 _).2, (hF.1 _).1, (hF.1 _).1]; ring

noncomputable def cR (x y : Square) (F : CDF) (u v : UnitI → UnitI) := rectangleMass (u x.1, v x.2) (u y.1, v y.2) F

lemma tR (r a : ℝ) (x y : Square) (F : CDF) :
    rectangleMass x y (transform r a F) =
      (r-a)*cR x y F (low r) (low r) + a*cR x y F (low r) (high r) + (1-2*r)*cR x y F (mid r) (mid r) + a*cR x y F (high r) (low r) + (r-a)*cR x y F (high r) (high r) := by
  dsimp [rectangleMass, transform, cR]; ring

lemma oVal {r : ℝ} (hr : 0 < r) (hs : r < 1/2) {F : CDF} (hf : Copula F) (hfix : transform r (r/2) F = F)
    {G : ℕ → CDF} (hc : ∀ n, Copula (G n)) (h0 : G 0 = transform r (r/4) F) (hstep : ∀ n, G (n+1) = transform r (r/2) (G n)) :
    let z := cPt r hr hs; ∀ k n, G n (z k, z k) = (r/2)^k * (if n < k then (3/2 : ℝ) else 1) := by
  intro z
  have hz : z 0 = right := Subtype.ext rfl
  have h1 (g : CDF) (h : Copula g) : g (z 0, z 0) = 1 := by rw [hz, (h.2.1 _).1]; rfl
  have hF (k : ℕ) : F (z k, z k) = (r/2)^k := by
    induction k with
    | zero => simpa using h1 F hf
    | succ k ih => calc F (z (k+1), z (k+1)) = transform r (r/2) F (z (k+1), z (k+1)) := by rw [hfix]
                        _ = _ := tCr hr hs hf k
                        _ = _ := by rw [ih, pow_succ]; ring
  intro k
  induction k with
  | zero => intro n; simpa using h1 (G n) (hc n)
  | succ k ih =>
    intro n
    cases n with
    | zero => rw [h0, tCr hr hs hf]; change (r-r/4)*F (z k, z k) = _; rw [hF, pow_succ, if_pos (Nat.zero_lt_succ _)]; ring
    | succ n => rw [hstep, tCr hr hs (hc n)]; change (r-r/2)*G n (z k, z k) = _; rw [ih, pow_succ]; simp only [Nat.succ_lt_succ_iff]; ring

noncomputable def vOrb (r : ℝ) (F : CDF) : ℕ → CDF
  | 0 => transform r (r/4) F
  | n+1 => transform r (r/2) (vOrb r F n)

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06918.main := by
  refine ⟨?_, shSp⟩
  intro r hr hs
  obtain ⟨F, hf, hfix⟩ := exInv hr hs
  have mL : Monotone (low r) := cMono hr
  have mM : Monotone (mid r) := cMono (by linarith)
  have mH : Monotone (high r) := cMono hr
  have bSt {G : CDF} (hG : G ∈ mB F) : transform r (r/2) G ∈ mB F := by
    refine ⟨tCop hr hs (by linarith) (by linarith) hG.1, fun x y hx hy => ?_⟩
    have B (u v : UnitI → UnitI) (hu : Monotone u) (hv : Monotone v) : cR x y F u v / 2 ≤ cR x y G u v ∧ cR x y G u v ≤ 2 * cR x y F u v := hG.2 _ _ (hu hx) (hv hy)
    have M (w : ℝ) (hw : 0 ≤ w) (u v : UnitI → UnitI) (hu : Monotone u) (hv : Monotone v) :=
      And.intro (mul_le_mul_of_nonneg_left (B u v hu hv).1 hw) (mul_le_mul_of_nonneg_left (B u v hu hv).2 hw)
    rw [← hfix, tR, tR]
    constructor <;> linarith only [(M (r/2) (by linarith) _ _ mL mL).1, (M (r/2) (by linarith) _ _ mL mH).1,
      (M (1-2*r) (by linarith) _ _ mM mM).1, (M (r/2) (by linarith) _ _ mH mL).1, (M (r/2) (by linarith) _ _ mH mH).1,
      (M (r/2) (by linarith) _ _ mL mL).2, (M (r/2) (by linarith) _ _ mL mH).2, (M (1-2*r) (by linarith) _ _ mM mM).2,
      (M (r/2) (by linarith) _ _ mH mL).2, (M (r/2) (by linarith) _ _ mH mH).2]
  have bIn : transform r (r/4) F ∈ mB F := by
    refine ⟨tCop hr hs (by linarith) (by linarith) hf, fun x y hx hy => ?_⟩
    have N (u v : UnitI → UnitI) (hu : Monotone u) (hv : Monotone v) : 0 ≤ cR x y F u v := by
      have H := hf.2.2 _ _ _ _ (hu hx) (hv hy)
      change 0 ≤ F (u y.1, v y.2) + F (u x.1, v x.2) - F (u x.1, v y.2) - F (u y.1, v x.2)
      linarith
    have R (u v : UnitI → UnitI) (hu : Monotone u) (hv : Monotone v) := mul_nonneg hr.le (N u v hu hv)
    have E := congrArg (rectangleMass x y) hfix
    rw [tR] at E; rw [tR, ← E]
    constructor <;> linarith only [R _ _ mL mL, R _ _ mL mH, R _ _ mH mL, R _ _ mH mH, mul_nonneg (show 0 ≤ 1-2*r by linarith) (N _ _ mM mM)]
  have hm (n : ℕ) : vOrb r F n ∈ mB F := by
    induction n with
    | zero => exact bIn
    | succ n ih => exact bSt ih
  have rc (x y : Square) : Continuous (rectangleMass x y) := by
    change Continuous (fun G : CDF => G y + G x - G (x.1,y.2) - G (y.1,x.2)); fun_prop
  have mBC : IsClosed (mB F) := by
    change IsClosed ({G : CDF | Copula G} ∩ {G | ∀ x y : Square, x.1 ≤ y.1 → x.2 ≤ y.2 → rectangleMass x y F / 2 ≤ rectangleMass x y G ∧ rectangleMass x y G ≤ 2 * rectangleMass x y F})
    apply cCls.inter; simp only [setOf_forall]
    repeat apply isClosed_iInter; intro
    exact (isClosed_le continuous_const (rc _ _)).inter (isClosed_le (rc _ _) continuous_const)
  have mBV : Convex ℝ (mB F) := fun G hG H hH a b ha hb hab =>
    ⟨cCvx hG.1 hH.1 ha hb hab, fun x y hx hy => by
      have h₁ := hG.2 x y hx hy; have h₂ := hH.2 x y hx hy
      simp only [map_add, map_smul, smul_eq_mul]
      exact ⟨by calc _ = a*(rectangleMass x y F/2) + b*(rectangleMass x y F/2) := by rw [← add_mul, hab, one_mul]
                    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb),
             by calc _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
                    _ = _ := by rw [← add_mul, hab, one_mul]⟩⟩
  have oInd : LinearIndependent ℝ (vOrb r F) := by
    classical
    rw [linearIndependent_iff']
    intro s g h i hi
    let z := cPt r hr hs
    have H (k : ℕ) : ∑ j ∈ s, g j * (if j < k then (3/2:ℝ) else 1) = 0 := by
      have h' := congrArg (fun f : CDF => f (z k, z k)) h
      simp only [ContinuousMap.sum_apply, ContinuousMap.zero_apply, ContinuousMap.smul_apply, smul_eq_mul] at h'
      have E := oVal hr hs hf hfix (fun n => (hm n).1) rfl (fun _ => rfl)
      change ∀ k n, vOrb r F n (z k, z k) = _ at E
      simp only [E, mul_left_comm (g _) ((r/2)^k), ← Finset.mul_sum] at h'
      exact (mul_eq_zero.mp h').resolve_left (by positivity)
    have hd := sub_eq_zero.mpr ((H (i+1)).trans (H i).symm)
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at hd
    · simp at hd; linarith
    · intro j hj hji
      have e : j < i+1 ↔ j < i := by omega
      simp [e]
    · exact fun hn => False.elim (hn hi)
  refine ⟨F, hf, hfix, mB F, mBC, mBV, fun G hG => ⟨hG.1, congrArg _ ?_⟩, vOrb r F, oInd, hm⟩
  ext x
  constructor <;> intro h t ht
  all_goals
    let l : Square := (lower x.1 t ht, lower x.2 t ht)
    let u : Square := (upper x.1 t ht, upper x.2 t ht)
    have hlu (w : UnitI) : lower w t ht ≤ upper w t ht := by
      change max 0 (_-t) ≤ min 1 (_+t); have := w.2.1; have := w.2.2; grind
    have H := hG.2 l u (hlu _) (hlu _)
    specialize h t ht
    change 0 < rectangleMass l u _ at h ⊢
    linarith [H.1, H.2]
