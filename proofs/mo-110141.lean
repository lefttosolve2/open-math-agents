import OMAStatements.S_mo_110141

open OMA.S_mo_110141

noncomputable section

private theorem bcomm (x y : Space) : B x y = B y x := by
  unfold B
  ring

private theorem badd (x y z : Space) : B (x + y) z = B x z + B y z := by
  simp [B, Pi.add_apply]
  ring

private theorem bsmul (t : ℝ) (x y : Space) : B (t • x) y = t * B x y := by
  simp [B, Pi.smul_apply]
  ring

private theorem bsub (x y z : Space) : B (x - y) z = B x z - B y z := by
  simp [B, Pi.sub_apply]
  ring

private theorem baddr (x y z : Space) : B x (y + z) = B x y + B x z := by
  rw [bcomm x, badd, bcomm y, bcomm z]

private theorem bsubr (x y z : Space) : B x (y - z) = B x y - B x z := by
  rw [bcomm x, bsub, bcomm y, bcomm z]

private theorem bsmulr (t : ℝ) (x y : Space) : B x (t • y) = t * B x y := by
  rw [bcomm x, bsmul, bcomm y]

private theorem bneg (x y : Space) : B (-x) y = -B x y := by
  simp [B, Pi.neg_apply]
  ring

private theorem bnegr (x y : Space) : B x (-y) = -B x y := by
  rw [bcomm x, bneg, bcomm y]

private def reflectAt (v x : Space) : Space :=
  x - (2 * B x v / B v v) • v

private theorem reflect_involutive (v : Space) (hv : B v v ≠ 0) :
    Function.Involutive (reflectAt v) := by
  intro x
  unfold reflectAt
  rw [bsub, bsmul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

private def lorentzReflection (v : Space) (hv : B v v ≠ 0) : Space ≃ₗ[ℝ] Space where
  toFun := reflectAt v
  invFun := reflectAt v
  left_inv := reflect_involutive v hv
  right_inv := reflect_involutive v hv
  map_add' x y := by
    unfold reflectAt
    rw [badd]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  map_smul' r x := by
    unfold reflectAt
    rw [bsmul]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem refl_apply (v : Space) (hv : B v v ≠ 0) (x : Space) :
    lorentzReflection v hv x = reflectAt v x := rfl

private theorem refl_b (v : Space) (hv : B v v ≠ 0) (x y : Space) :
    B (lorentzReflection v hv x) (lorentzReflection v hv y) = B x y := by
  simp only [refl_apply, reflectAt, bsub, bsubr, bsmul, bsmulr]
  rw [bcomm v y]
  field_simp
  ring

private theorem refl_fixed (v : Space) (hv : B v v ≠ 0) (x : Space) (hx : B x v = 0) :
    lorentzReflection v hv x = x := by simp [refl_apply, reflectAt, hx]

private theorem refl_own (v : Space) (hv : B v v ≠ 0) : lorentzReflection v hv v = -v := by
  have heq : 2 * B v v / B v v = 2 := by field_simp [hv]
  rw [refl_apply, reflectAt, heq]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

private theorem align (a b : Space) (h : B a a = B b b) (hn : B b b ≠ 0) :
    ∃ T : Space ≃ₗ[ℝ] Space, (∀ x y, B (T x) (T y) = B x y) ∧ T a = b ∧
      ∀ x, B x a = 0 → B x b = 0 → T x = x := by
  by_cases hd : B (a - b) (a - b) = 0
  · have hs : B (a + b) (a + b) ≠ 0 := by
      intro hn'
      simp only [bsub, bsubr, badd, baddr, bcomm b a] at hd hn'
      apply hn
      linarith
    refine ⟨(lorentzReflection (a + b) hs).trans (lorentzReflection b hn), ?_, ?_, ?_⟩
    · intro x y
      simp only [LinearEquiv.trans_apply, refl_b]
    · have hc : 2 * B a (a + b) / B (a + b) (a + b) = 1 := by
        apply (div_eq_iff hs).2
        simp only [baddr, badd, bcomm b a]
        linarith
      have ha : lorentzReflection (a + b) hs a = -b := by
        simp [refl_apply, reflectAt, hc]
      rw [LinearEquiv.trans_apply, ha, map_neg, refl_own, neg_neg]
    · intro x hx hy
      have hx' : B x (a + b) = 0 := by rw [baddr, hx, hy, add_zero]
      rw [LinearEquiv.trans_apply, refl_fixed _ _ _ hx', refl_fixed _ _ _ hy]
  · refine ⟨lorentzReflection (a - b) hd, refl_b _ _, ?_, ?_⟩
    · have hc : 2 * B a (a - b) / B (a - b) (a - b) = 1 := by
        apply (div_eq_iff hd).2
        simp only [bsub, bsubr, bcomm b a]
        linarith
      simp [refl_apply, reflectAt, hc]
    · intro x hx hy
      exact refl_fixed _ _ _ (by simp [bsubr, hx, hy])

private theorem bsum_tangent (a b c : Space) (h : Triple a b c) :
    Future (a + b + c) ∧ B (a + b + c) (a + b + c) = -3 := by
  rcases h with ⟨ha, hb, hc, ⟨hab, hab', _⟩, ⟨hac, hac', _⟩, ⟨hbc, hbc', _⟩⟩
  have ht : B (a + b + c) (a + b + c) = -3 := by
    simp only [DiskNormal] at ha hb hc
    simp only [badd, baddr, ha, hb, hc, bcomm b a, bcomm c a, bcomm c b,
      hab', hac', hbc']
    norm_num
  exact ⟨⟨by
    simp only [Future, Pi.add_apply] at hab hac hbc ⊢
    linarith [hab.1, hac.1, hbc.1], by rw [ht]; norm_num⟩, ht⟩

private theorem future_nonzero_time (x : Space) (hx : Future x) (hz : x 0 = 0) : x = 0 := by
  have hc := hx.2
  unfold B at hc
  rw [hz, mul_zero, neg_zero, zero_add] at hc
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
  have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  ext i
  fin_cases i <;> assumption

private theorem timelike_test (t x : Space) (ht : Future t) (ht' : B t t < 0)
    (hx : B x x ≤ 0) : Future x ↔ B t x ≤ 0 := by
  have ht0 : 0 < t 0 := by
    refine lt_of_le_of_ne ht.1 (Ne.symm ?_)
    intro ht0
    rw [future_nonzero_time t ht ht0] at ht'
    norm_num [B] at ht'
  have forward (y : Space) (hy : Future y) (hyn : y ≠ 0) : B t y < 0 := by
    have hy0 : 0 < y 0 := lt_of_le_of_ne hy.1 (Ne.symm (fun h =>
      hyn (future_nonzero_time y hy h)))
    let ts := t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2
    let ys := y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
    let p := t 1 * y 1 + t 2 * y 2 + t 3 * y 3
    have hc : p ^ 2 ≤ ts * ys := by
      dsimp [p, ts, ys]
      nlinarith [sq_nonneg (t 1 * y 2 - t 2 * y 1),
        sq_nonneg (t 1 * y 3 - t 3 * y 1), sq_nonneg (t 2 * y 3 - t 3 * y 2)]
    have hb : ts < (t 0)^2 := by dsimp [ts]; unfold B at ht'; nlinarith
    have hd : ys ≤ (y 0)^2 := by have h := hy.2; dsimp [ys]; unfold B at h; nlinarith
    have hts : 0 ≤ ts := by dsimp [ts]; positivity
    have hyy : 0 < (y 0)^2 := by positivity
    have hp : p^2 < (t 0 * y 0)^2 := by
      calc
        p^2 ≤ ts * ys := hc
        _ ≤ ts * (y 0)^2 := mul_le_mul_of_nonneg_left hd hts
        _ < (t 0)^2 * (y 0)^2 := mul_lt_mul_of_pos_right hb hyy
        _ = (t 0 * y 0)^2 := by ring
    have hp' : p < t 0 * y 0 := by
      by_contra! hc'
      exact (not_le_of_gt hp) (pow_le_pow_left₀ (mul_nonneg ht0.le hy0.le) hc' 2)
    unfold B
    dsimp [p] at hp'
    linarith
  constructor
  · intro h
    by_cases hn : x = 0
    · subst x
      simp [B]
    · exact (forward x h hn).le
  · intro h
    refine ⟨?_, hx⟩
    by_contra! h0
    have hnx : Future (-x) := by
      exact ⟨by simpa using h0.le, by rw [bneg, bnegr, neg_neg]; exact hx⟩
    have hne : -x ≠ 0 := by
      simpa using (show x ≠ 0 by intro he; simp [he] at h0)
    have hn := forward (-x) hnx hne
    rw [bnegr] at hn
    linarith

private theorem recover_plane (p : Space) (hp : DiskNormal p) (hn : B p north < 0) :
    ∃ x y r : ℝ, 0 < r ∧ p = planeDisk x y r := by
  have ht : 0 < p 0 - p 3 := by
    simp [B, north] at hn
    linarith
  let r := 1 / (p 0 - p 3)
  have hr : 0 < r := by dsimp [r]; positivity
  have hri : r * (p 0 - p 3) = 1 := by dsimp [r]; field_simp
  have hnorm : (p 1)^2 + (p 2)^2 - 1 = (p 0 - p 3) * (p 0 + p 3) := by
    unfold DiskNormal B at hp
    nlinarith
  have hs : (r * p 1)^2 + (r * p 2)^2 - r^2 = r * (p 0 + p 3) := by
    calc
      _ = r^2 * ((p 1)^2 + (p 2)^2 - 1) := by ring
      _ = (r * (p 0 - p 3)) * (r * (p 0 + p 3)) := by rw [hnorm]; ring
      _ = _ := by rw [hri, one_mul]
  refine ⟨r * p 1, r * p 2, r, hr, ?_⟩
  ext i
  fin_cases i
  · change p 0 = (((r * p 1)^2 + (r * p 2)^2 - r^2) + 1) / (2*r)
    apply (eq_div_iff (by positivity)).2
    rw [hs]
    nlinarith [hri]
  · change p 1 = r * p 1 / r
    field_simp
  · change p 2 = r * p 2 / r
    field_simp
  · change p 3 = (((r * p 1)^2 + (r * p 2)^2 - r^2) - 1) / (2*r)
    apply (eq_div_iff (by positivity)).2
    rw [hs]
    nlinarith [hri]

private theorem bzero (x : Space) : B 0 x = 0 := by simp [B]
private theorem bzeror (x : Space) : B x 0 = 0 := by simp [B]

private theorem bsum {ι : Type} (s : Finset ι) (x : ι → Space) (z : Space) :
    B (∑ i ∈ s, x i) z = ∑ i ∈ s, B (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bzero]
  | insert a s ha ih => simp [Finset.sum_insert, ha, badd, ih]

private theorem annihilator (v : Fin 4 → Space)
    (hq : ∀ i, B (v i) (v i) ≠ 0)
    (hb : ∀ i j, i ≠ j → B (v i) (v j) = 0)
    (x : Space) (hx : ∀ i, B (v i) x = 0) : x = 0 := by
  have hind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : ∑ j, g j * B (v j) (v i) = 0 := by
      simpa only [bsum, bsmul, bzero] using congrArg (fun t => B t (v i)) hg
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hb j i hj, mul_zero])
      (by simp)] at hi
    exact (mul_eq_zero.mp hi).resolve_right (hq i)
  have ht : Submodule.span ℝ (Set.range v) = ⊤ :=
    hind.span_eq_top_of_card_eq_finrank (by exact (Module.finrank_pi ℝ).symm)
  have hall (y : Space) : B y x = 0 := by
    have hy : y ∈ Submodule.span ℝ (Set.range v) := by rw [ht]; trivial
    exact Submodule.span_induction (R := ℝ) (s := Set.range v) (p := fun z _ => B z x = 0)
      (fun _ ⟨i, hi⟩ => hi ▸ hx i) (bzero _)
      (fun a b _ _ ha hb' => by rw [badd, ha, hb', add_zero])
      (fun r a _ ha => by rw [bsmul, ha, mul_zero]) hy
  ext i
  have hi := hall (Pi.single i (1 : ℝ))
  fin_cases i <;> simpa [B, Pi.single_apply] using hi

private theorem wheel_radii (a b c d hub outer : Space)
    (h : WheelRelations a b c d hub outer) :
    B a north + B c north = B b north + B d north := by
  rcases h with ⟨ha,hb,hc,hd,hh,ho,hab,hbc,hcd,hda,hac,hbd,hha,hhb,hhc,hhd,
    hoa,hob,hoc,hod,hho⟩
  simp only [DiskNormal] at ha hb hc hd hh ho
  let v : Fin 4 → Space := fun i =>
    if i.val = 0 then hub + outer else if i.val = 1 then hub - outer else if i.val = 2 then a - c else b - d
  let x := a + c - (b + d)
  have hq : ∀ i, B (v i) (v i) ≠ 0 := by
    intro i
    fin_cases i <;>
      norm_num [v, badd, baddr, bsub, bsubr, hh, ho, ha, hb, hc, hd,
        bcomm outer hub, bcomm c a, bcomm d b] <;>
      linarith
  have hab' := (bcomm b a).trans hab
  have hbc' := (bcomm c b).trans hbc
  have hcd' := (bcomm d c).trans hcd
  have hda' := (bcomm a d).trans hda
  have hb' : ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [v, badd, baddr, bsub, bsubr, hh, ho, ha, hb, hc, hd,
        hab, hbc, hcd, hda, hab', hbc', hcd', hda', hha, hhb, hhc, hhd, hoa, hob, hoc, hod,
        bcomm outer hub, bcomm a hub, bcomm b hub, bcomm c hub, bcomm d hub,
        bcomm a outer, bcomm b outer, bcomm c outer, bcomm d outer] <;>
      first | contradiction | ring
  have hx : ∀ i, B (v i) x = 0 := by
    intro i
    fin_cases i <;>
      norm_num [v, x, badd, baddr, bsub, bsubr, hh, ho, ha, hb, hc, hd,
        hab, hbc, hcd, hda, hab', hbc', hcd', hda', hha, hhb, hhc, hhd, hoa, hob, hoc, hod,
        bcomm c a, bcomm d b]
  have he := annihilator v hq hb' x hx
  have he' := congrArg (fun y => B y north) he
  simpa only [x, bsub, badd, bzero, sub_eq_zero] using he'

private def u₁ (a b c : Space) : Space := a + b + c
private def u₂ (a b : Space) : Space := a - b
private def u₃ (a b c : Space) : Space := a + b - (2 : ℝ) • c

private theorem frame (a b c : Space) (h : Triple a b c) :
    B (u₁ a b c) (u₁ a b c) = -3 ∧ B (u₂ a b) (u₂ a b) = 4 ∧
      B (u₃ a b c) (u₃ a b c) = 12 ∧
      B (u₁ a b c) (u₂ a b) = 0 ∧ B (u₁ a b c) (u₃ a b c) = 0 ∧
      B (u₂ a b) (u₃ a b c) = 0 := by
  rcases h with ⟨ha, hb, hc, ⟨_, hab, _⟩, ⟨_, hac, _⟩, ⟨_, hbc, _⟩⟩
  simp only [DiskNormal] at ha hb hc
  simp only [u₁, u₂, u₃, badd, baddr, bsub, bsubr, bsmul, bsmulr,
    bcomm b a, bcomm c a, bcomm c b, ha, hb, hc, hab, hac, hbc]
  norm_num

private theorem map_frame (a b c a' b' c' : Space)
    (h : Triple a b c) (h' : Triple a' b' c') :
    ∃ T : Space ≃ₗ[ℝ] Space,
      (∀ x y, B (T x) (T y) = B x y) ∧ T a = a' ∧ T b = b' ∧ T c = c' := by
  obtain ⟨q1, q2, q3, b12, b13, b23⟩ := frame a b c h
  obtain ⟨q1', q2', q3', b12', b13', b23'⟩ := frame a' b' c' h'
  obtain ⟨A, hA, hA1, _⟩ := align (u₁ a b c) (u₁ a' b' c') (by rw [q1, q1'])
    (by rw [q1']; norm_num)
  obtain ⟨D, hD, hD2, hfD⟩ := align (A (u₂ a b)) (u₂ a' b')
    (by rw [hA, q2, q2']) (by rw [q2']; norm_num)
  let P := A.trans D
  have hP (x y : Space) : B (P x) (P y) = B x y := by
    simp only [P, LinearEquiv.trans_apply, hD, hA]
  have hP1 : P (u₁ a b c) = u₁ a' b' c' := by
    change D (A (u₁ a b c)) = _
    rw [hA1]
    exact hfD _ (by rw [← hA1, hA, b12]) b12'
  have hP2 : P (u₂ a b) = u₂ a' b' := hD2
  obtain ⟨E, hE, hE3, hfE⟩ := align (P (u₃ a b c)) (u₃ a' b' c')
    (by rw [hP, q3, q3']) (by rw [q3']; norm_num)
  let T := P.trans E
  have hT1 : T (u₁ a b c) = u₁ a' b' c' := by
    change E (P (u₁ a b c)) = _
    rw [hP1]
    exact hfE _ (by rw [← hP1, hP, b13]) b13'
  have hT2 : T (u₂ a b) = u₂ a' b' := by
    change E (P (u₂ a b)) = _
    rw [hP2]
    exact hfE _ (by rw [← hP2, hP, b23]) b23'
  have hT3 : T (u₃ a b c) = u₃ a' b' c' := hE3
  refine ⟨T, fun x y => by simp only [T, LinearEquiv.trans_apply, hE, hP], ?_, ?_, ?_⟩
  all_goals
    ext i
    have e1 := congr_fun hT1 i
    have e2 := congr_fun hT2 i
    have e3 := congr_fun hT3 i
    simp only [u₁, u₂, u₃, map_add, map_sub, map_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3
    linarith

private theorem future_of_matched_timelike (T : Space ≃ₗ[ℝ] Space)
    (h : ∀ x y, B (T x) (T y) = B x y)
    (t : Space) (ht : Future t) (ht' : B t t < 0) (htT : Future (T t)) :
    ∀ x, Future (T x) ↔ Future x := by
  intro x
  by_cases hx : B x x ≤ 0
  · have hxT : B (T x) (T x) ≤ 0 := by rwa [h]
    rw [timelike_test _ _ htT (by rwa [h]) hxT, timelike_test _ _ ht ht' hx, h]
  · have hxT : ¬ B (T x) (T x) ≤ 0 := by rwa [h]
    simp only [Future, hx, hxT, and_false]

private theorem disk_inner (x y r u v s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    B (planeDisk x y r) (planeDisk u v s) =
      (r^2 + s^2 - DistanceSq (x, y) (u, v)) / (2*r*s) := by
  simp [B, planeDisk, DistanceSq, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

private theorem disk_dist_of_tangent (x y r u v s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (h : Tangent (planeDisk x y r) (planeDisk u v s)) :
    DistanceSq (x,y) (u,v) = (r+s)^2 := by
  have he := h.2.1
  rw [disk_inner _ _ _ _ _ _ hr hs] at he
  have he' := (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hr) hs)).1 he
  nlinarith

private theorem orthogonal_north_ne (w : Space) (x₀ y₀ r₀ x₁ y₁ r₁ x₂ y₂ r₂ : ℝ)
    (hw : DiskNormal w) (hp₀ : 0 < r₀) (hp₁ : 0 < r₁) (hp₂ : 0 < r₂)
    (hT : Triple (planeDisk x₀ y₀ r₀) (planeDisk x₁ y₁ r₁) (planeDisk x₂ y₂ r₂))
    (h₀ : B w (planeDisk x₀ y₀ r₀) = 0) (h₁ : B w (planeDisk x₁ y₁ r₁) = 0)
    (h₂ : B w (planeDisk x₂ y₂ r₂) = 0) : B w north ≠ 0 := by
  intro hN
  have hw3 : w 3 = w 0 := by
    simp [B, north] at hN
    linarith
  have line (x y r : ℝ) (hr : 0 < r) (he : B w (planeDisk x y r) = 0) :
      w 1*x + w 2*y = w 0 := by
    simp [B, planeDisk, hw3] at he
    field_simp at he
    nlinarith
  have l₀ := line x₀ y₀ r₀ hp₀ h₀
  have l₁ := line x₁ y₁ r₁ hp₁ h₁
  have l₂ := line x₂ y₂ r₂ hp₂ h₂
  have ht₀₁ := disk_dist_of_tangent _ _ _ _ _ _ hp₀.ne' hp₁.ne' hT.2.2.2.1
  have ht₀₂ := disk_dist_of_tangent _ _ _ _ _ _ hp₀.ne' hp₂.ne' hT.2.2.2.2.1
  have ht₁₂ := disk_dist_of_tangent _ _ _ _ _ _ hp₁.ne' hp₂.ne' hT.2.2.2.2.2
  let det := (x₁ - x₀)*(y₂ - y₀) - (x₂ - x₀)*(y₁ - y₀)
  have hd : det ≠ 0 := by
    have heron : 4*det^2 =
        2*(DistanceSq (x₀,y₀) (x₁,y₁)*DistanceSq (x₀,y₀) (x₂,y₂) +
           DistanceSq (x₀,y₀) (x₁,y₁)*DistanceSq (x₁,y₁) (x₂,y₂) +
           DistanceSq (x₀,y₀) (x₂,y₂)*DistanceSq (x₁,y₁) (x₂,y₂)) -
        (DistanceSq (x₀,y₀) (x₁,y₁)^2 + DistanceSq (x₀,y₀) (x₂,y₂)^2 +
          DistanceSq (x₁,y₁) (x₂,y₂)^2) := by unfold det DistanceSq; ring
    rw [ht₀₁, ht₀₂, ht₁₂] at heron
    have hpos : 0 < 16*r₀*r₁*r₂*(r₀+r₁+r₂) := by positivity
    have he : 4*det^2 = 16*r₀*r₁*r₂*(r₀+r₁+r₂) := by rw [heron]; ring
    intro hn
    rw [hn] at he
    nlinarith
  have hw1 : w 1 = 0 := (mul_eq_zero.mp (show w 1 * det = 0 by
    dsimp [det]
    linear_combination (y₂ - y₀) * (l₁ - l₀) - (y₁ - y₀) * (l₂ - l₀))).resolve_right hd
  have hw2 : w 2 = 0 := (mul_eq_zero.mp (show w 2 * det = 0 by
    dsimp [det]
    linear_combination (x₁ - x₀) * (l₂ - l₀) - (x₂ - x₀) * (l₁ - l₀))).resolve_right hd
  simp [DiskNormal, B, hw1, hw2, hw3] at hw

private theorem north_causal (x : Space) (hx : Future x) : B x north ≤ 0 := by
  have hsq := hx.2
  unfold B at hsq
  have ht := hx.1
  simp [B, north]
  by_contra! h
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), mul_pos (sub_pos.mpr h) (by linarith :
    0 < x 3 + x 0)]

private theorem positive_sq_eq (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (h : x^2 = y^2) : x = y := by nlinarith

private theorem wheel :
    ¬ ∃ r : Fin 4 → ℝ, (∀ i, 0 < r i) ∧
      DistanceSq (centres 0) (centres 1) = (r 0 + r 1)^2 ∧
      DistanceSq (centres 1) (centres 2) = (r 1 + r 2)^2 ∧
      DistanceSq (centres 2) (centres 3) = (r 2 + r 3)^2 ∧
      DistanceSq (centres 3) (centres 0) = (r 3 + r 0)^2 := by
  rintro ⟨r, h, h01, h12, h23, h30⟩
  have e01 : r 0 + r 1 = 3 :=
    positive_sq_eq _ _ (add_pos (h 0) (h 1)) (by norm_num) (by
      norm_num [DistanceSq, centres] at h01 ⊢; linarith)
  have e12 : r 1 + r 2 = 2 :=
    positive_sq_eq _ _ (add_pos (h 1) (h 2)) (by norm_num) (by
      change ((3 - 3)^2 + (0 - 2)^2 : ℝ) = (r 1 + r 2)^2 at h12
      norm_num at h12 ⊢
      exact h12.symm)
  have e23 : r 2 + r 3 = 3 :=
    positive_sq_eq _ _ (add_pos (h 2) (h 3)) (by norm_num) (by
      change ((3 - 0)^2 + (2 - 2)^2 : ℝ) = (r 2 + r 3)^2 at h23
      norm_num at h23 ⊢
      exact h23.symm)
  have e30 : r 3 + r 0 = 2 :=
    positive_sq_eq _ _ (add_pos (h 3) (h 0)) (by norm_num) (by
      change ((0 - 0)^2 + (2 - 0)^2 : ℝ) = (r 3 + r 0)^2 at h30
      norm_num at h30 ⊢
      exact h30.symm)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_110141.main := by
  refine ⟨wheel, wheel_radii, ?_⟩
  intro a b c outer x₀ y₀ r₀ x₁ y₁ r₁ x₂ y₂ r₂ ha houter h₀ h₁ h₂ hp₀ hp₁ hp₂ ht
  obtain ⟨A, hA, ha₀, ha₁, ha₂⟩ := map_frame _ _ _ _ _ _ ha ht
  have hp : DiskNormal (A outer) := by simpa only [DiskNormal, hA] using houter
  have hq₀ : B (A outer) (planeDisk x₀ y₀ r₀) = 0 := by rw [← ha₀, hA]; exact h₀
  have hq₁ : B (A outer) (planeDisk x₁ y₁ r₁) = 0 := by rw [← ha₁, hA]; exact h₁
  have hq₂ : B (A outer) (planeDisk x₂ y₂ r₂) = 0 := by rw [← ha₂, hA]; exact h₂
  have hn := orthogonal_north_ne _ _ _ _ _ _ _ _ _ _ hp hp₀ hp₁ hp₂ ht hq₀ hq₁ hq₂
  have finish (T : Space ≃ₗ[ℝ] Space)
      (hs : ∀ x y, B (T x) (T y) = B x y)
      (h₀' : T a = planeDisk x₀ y₀ r₀) (h₁' : T b = planeDisk x₁ y₁ r₁)
      (h₂' : T c = planeDisk x₂ y₂ r₂) (ho : 0 < B (T outer) north) :
      IsTransport T ∧ T a = planeDisk x₀ y₀ r₀ ∧ T b = planeDisk x₁ y₁ r₁ ∧
        T c = planeDisk x₂ y₂ r₂ ∧ 0 < B (T outer) north ∧
        ∀ p, DiskNormal p → (Apart p outer ∨ Tangent p outer) →
          ∃ x y r : ℝ, 0 < r ∧ T p = planeDisk x y r := by
    have htT : T (a+b+c) = planeDisk x₀ y₀ r₀ + planeDisk x₁ y₁ r₁ + planeDisk x₂ y₂ r₂ := by
      simp only [map_add, h₀', h₁', h₂']
    have hbefore := bsum_tangent _ _ _ ha
    have hafter := bsum_tangent _ _ _ ht
    have hf : ∀ p, Future (T p) ↔ Future p :=
      future_of_matched_timelike T hs (a+b+c) hbefore.1 (by rw [hbefore.2]; norm_num)
        (htT.symm ▸ hafter.1)
    refine ⟨⟨hs, hf⟩, h₀', h₁', h₂', ho, ?_⟩
    intro p hunit hp
    have hcausal : Future (p+outer) := hp.elim (·.1) (·.1)
    have hsum := north_causal _ ((hf _).2 hcausal)
    rw [map_add, badd] at hsum
    exact recover_plane (T p) (by unfold DiskNormal at *; rwa [hs]) (by linarith)
  by_cases hpos : 0 < B (A outer) north
  · exact ⟨A, finish A hA ha₀ ha₁ ha₂ hpos⟩
  · have hv : B (A outer) (A outer) ≠ 0 := by unfold DiskNormal at hp; rw [hp]; norm_num
    let R := lorentzReflection (A outer) hv
    refine ⟨A.trans R, finish _ (fun x y => by simp only [R, LinearEquiv.trans_apply, refl_b, hA])
      ?_ ?_ ?_ ?_⟩
    · simp only [LinearEquiv.trans_apply, ha₀, R]
      exact refl_fixed _ _ _ (by rw [bcomm]; exact hq₀)
    · simp only [LinearEquiv.trans_apply, ha₁, R]
      exact refl_fixed _ _ _ (by rw [bcomm]; exact hq₁)
    · simp only [LinearEquiv.trans_apply, ha₂, R]
      exact refl_fixed _ _ _ (by rw [bcomm]; exact hq₂)
    · simp only [LinearEquiv.trans_apply, R, refl_own, bneg]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hn)
