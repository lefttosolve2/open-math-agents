import OMAStatements.S_mo_204471
noncomputable section
open OMA.S_mo_204471 Set Metric MeasureTheory Filter Topology
variable {n : ℕ} {x y z : ℝ → V n} {r a b c : ℝ} {u v w d e : V n}

private theorem tp : 0 < T := by unfold T; positivity

private def Arc (r a : ℝ) (u v d : V n) :=
  ∃ f : ℝ → V n, Continuous f ∧ (∀ t ∈ Icc 0 a, ‖f t‖ = r) ∧
    f 0 = u ∧ f a = v ∧ (∫ t in (0:ℝ)..a, f t) = d

private theorem appendArc (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : ℝ → V n) (cf : Continuous f) (nf : ∀ t ∈ Icc 0 a, ‖f t‖ = r)
    (f0 : f 0 = u) (fa : f a = v) (fi : (∫ t in (0:ℝ)..a, f t) = d)
    (hg : Arc r b v w e) :
    ∃ h : ℝ → V n, Continuous h ∧ (∀ t ∈ Icc 0 (a+b), ‖h t‖ = r) ∧
      h 0 = u ∧ h (a+b) = w ∧ (∫ t in (0:ℝ)..(a+b), h t) = d+e ∧ EqOn h f (Icc 0 a) := by
  obtain ⟨g,cg,ng,g0,gb,gi⟩ := hg
  let k := fun t => g (t-a)
  have ck : Continuous k := cg.comp (continuous_id.sub continuous_const)
  let h := fun t => if t ≤ a then f t else k t
  have eq : f a = k a := by simp [k,fa,g0]
  have ch : Continuous h := cf.if_le ck continuous_id continuous_const (by
    intro t ht; change t = a at ht; exact ht.symm ▸ eq)
  have left (t) (ht : t ≤ a) : h t = f t := if_pos ht
  have right (t) (ht : a ≤ t) : h t = g (t-a) := by
    rcases ht.eq_or_lt with h'|h'
    · subst t; rw [left _ le_rfl]; exact eq
    exact if_neg (not_le.mpr h')
  refine ⟨h,ch,?_,(left _ ha).trans f0,?_,?_,fun t ht => left t ht.2⟩
  · intro t ht
    rcases le_total t a with l|l
    · rw [left _ l]; exact nf t ⟨ht.1,l⟩
    rw [right _ l]; exact ng _ ⟨by linarith,by linarith [ht.2]⟩
  · rw [right _ (by linarith),add_sub_cancel_left,gb]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ch.intervalIntegrable 0 a) (ch.intervalIntegrable a (a+b))]
  have l : EqOn h f (uIcc 0 a) := by rw [uIcc_of_le ha]; exact fun t ht => left t ht.2
  have m : EqOn h k (uIcc a (a+b)) := by
    rw [uIcc_of_le (by linarith : a ≤ a+b)]; exact fun t ht => right t ht.1
  rw [intervalIntegral.integral_congr l, intervalIntegral.integral_congr m,fi]
  unfold k
  rw [intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_left,gi]

private theorem turn (hn : 1 < n) (ha : 0 < a) (hu : ‖u‖ = r) (hv : ‖v‖ = r) :
    ∃ d, Arc r a u v d := by
  have h := isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (R := ℝ) (M := V n) (by simpa [V] using hn))
    0 (hu ▸ norm_nonneg u : 0 ≤ r)
  have j := h.joinedIn u (by simpa using hu) v (by simpa using hv)
  let f := fun t : ℝ => j.somePath.extend (t/a)
  refine ⟨_,f,j.somePath.continuous_extend.comp (continuous_id.div_const a),?_,?_,?_,rfl⟩
  · intro t ht
    have ht' : t/a ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 ha.le,(div_le_one ha).mpr ht.2⟩
    unfold f
    rw [Path.extend_apply _ ht']
    simpa using j.somePath_mem ⟨_,ht'⟩
  · simp [f]
  · simp [f,ha.ne']

private theorem splice (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Arc r a u v d) (hg : Arc r b v w e) : Arc r (a+b) u w (d+e) := by
  obtain ⟨f,cf,nf,f0,fa,fi⟩ := hf
  obtain ⟨h,ch,nh,h0,he,hi,_⟩ := appendArc ha hb f cf nf f0 fa fi hg
  exact ⟨h,ch,nh,h0,he,hi⟩

private theorem opp (hf : Arc r a u v d) : Arc r a (-u) (-v) (-d) := by
  obtain ⟨f,cf,nf,f0,fa,fi⟩ := hf
  exact ⟨fun t => -f t,cf.neg,fun t ht => by simp [nf t ht],
    by simp [f0],by simp [fa],by rw [intervalIntegral.integral_neg,fi]⟩

private theorem straight (a : ℝ) (hu : ‖u‖ = r) : Arc r a u u (a • u) :=
  ⟨fun _ => u, continuous_const,fun _ _ => hu,rfl,rfl,by simp⟩

-- Spend exactly the travel time at the chord velocity. Use the slack
-- for two connecting paths followed by their negatives, cancelling drift.
private theorem edge (hn : 1 < n) (ha : 0 < a) (hu : ‖u‖ = r)
    (hd : ‖d‖ < r*a ∨ d = 0 ∧ r = 0) : Arc r a u u d := by
  rcases hd with h|⟨rfl,rfl⟩
  · have hr : 0 < r := pos_of_mul_pos_left ((norm_nonneg _).trans_lt h) ha.le
    let b := ‖d‖ / r
    have hb : 0 ≤ b := div_nonneg (norm_nonneg _) hr.le
    have lt : b < a := (div_lt_iff₀ hr).mpr (by linarith)
    obtain ⟨v,hv,eq⟩ : ∃ v : V n, ‖v‖ = r ∧ b • v = d := by
      by_cases h0 : d = 0
      · exact ⟨u,hu,by simp [b,h0]⟩
      have bp : 0 < b := div_pos (norm_pos_iff.mpr h0) hr
      refine ⟨b⁻¹ • d,?_,smul_inv_smul₀ bp.ne' _⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr bp),inv_mul_eq_div,
        div_eq_iff bp.ne',mul_comm,show b = ‖d‖ / r from rfl,div_mul_cancel₀ _ hr.ne']
    let c := (a-b)/4
    have hc : 0 < c := by unfold c; linarith
    obtain ⟨p,hp⟩ := turn hn hc hu hv
    obtain ⟨q,hq⟩ := turn hn hc hv (show ‖-u‖ = r by simpa)
    have h1 := splice hc.le hb hp (straight b hv)
    have h2 := splice (by linarith : 0 ≤ c+b) hc.le h1 hq
    have h3 := splice (by linarith : 0 ≤ c+b+c) hc.le h2 (opp hp)
    have h4 := splice (by linarith : 0 ≤ c+b+c+c) hc.le h3 (opp hq)
    rw [neg_neg,show c+b+c+c+c = a by unfold c; ring,eq,
        show p+d+q+ -p+ -q = d by abel] at h4
    exact h4
  · have := norm_eq_zero.mp hu
    subst u
    simpa using straight a (norm_zero (E := V n))

variable {N : ℕ} {p : ℕ → V n}
private theorem mp (h : 0 < N) : 0 < mesh N := div_pos tp (by positivity)
private theorem endTime (h : 0 < N) : time N N = T := by
  unfold time mesh; exact mul_div_cancel₀ _ (by positivity)
private theorem step (N i : ℕ) : time N (i+1) = time N i + mesh N := by
  unfold time; push_cast; ring
private theorem tm (h : 0 < N) : Monotone (time N) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (mp h).le
private theorem tz (N : ℕ) : time N 0 = 0 := by simp [time]

-- Accumulate velocity segments while preserving all earlier node integrals.
private theorem chain (h : 0 < N) (hu : ‖u‖ = r)
    (edges : ∀ i < N, Arc r (mesh N) u u (p (i+1) - p i)) (k : ℕ) (hk : k ≤ N) :
    ∃ f : ℝ → V n, Continuous f ∧ (∀ t ∈ Icc 0 (time N k), ‖f t‖ = r) ∧
      f 0 = u ∧ f (time N k) = u ∧
      ∀ i ≤ k, (∫ t in (0:ℝ)..time N i, f t) = p i - p 0 := by
  induction k with
  | zero =>
    exact ⟨fun _ => u,continuous_const,fun _ _ => hu,rfl,rfl,fun i hi => by
      simp [Nat.eq_zero_of_le_zero hi,tz]⟩
  | succ k ih =>
    obtain ⟨f,cf,nf,f0,fe,fi⟩ := ih (by omega)
    have ha : 0 ≤ time N k := (tz N).symm.le.trans (tm h (Nat.zero_le k))
    obtain ⟨g,cg,ng,g0,ge,gi,gl⟩ :=
      appendArc ha (mp h).le f cf nf f0 fe (fi k le_rfl) (edges k hk)
    rw [step]
    refine ⟨g,cg,ng,g0,ge,fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl|lt
    · rw [step,gi]; abel
    have l : i ≤ k := by omega
    rw [← fi i l]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ((tz N).symm.le.trans (tm h (Nat.zero_le i)))]
    exact gl.mono (Icc_subset_Icc_right (tm h l))

private theorem realize (hn : 1 < n) (hx : Loop 1 x) (hr : 0 ≤ r) (h : 0 < N)
    (hp : Nodes x r N p) : ∃ z, Realizes r N p z := by
  let l := (N : ℝ)⁻¹
  have hl : 0 < l := by unfold l; positivity
  have hl' : l ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h)
  let q := fun i => (1-l) • p i
  let u := r • deriv x 0
  have hu : ‖u‖ = r := by simp [u,norm_smul,abs_of_nonneg hr,hx.2.2]
  have edges (i) (hi : i < N) : Arc r (mesh N) u u (q (i+1) - q i) := by
    apply edge hn (mp h) hu
    have a := hp.2.2 i hi
    rw [dist_eq_norm] at a
    rcases hr.eq_or_lt with eq|lt
    · right
      rw [← eq,zero_mul] at a
      exact ⟨by unfold q; rw [sub_eq_zero.mp (norm_le_zero_iff.mp a),sub_self],eq.symm⟩
    left
    unfold q
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl')]
    exact (mul_le_mul_of_nonneg_left a (by linarith)).trans_lt
      (mul_lt_of_lt_one_left (mul_pos lt (mp h)) (by linarith))
  obtain ⟨f,cf,nf,f0,fe,fi⟩ := chain h hu edges N le_rfl
  rw [endTime h] at nf fe
  let : Fact (0 < T) := ⟨tp⟩
  let g := fun t : ℝ => AddCircle.liftIco T 0 f (t : AddCircle T)
  have cg : Continuous g :=
    (AddCircle.liftIco_continuous (p := T) (a := 0) (f := f)
      (by rw [zero_add,f0,fe]) cf.continuousOn).comp (by fun_prop : Continuous fun t : ℝ => (t : AddCircle T))
  have pg : Function.Periodic g T := by
    intro t; simp [g]
  have ge : EqOn g f (Icc 0 T) := by
    intro t ht
    rcases ht.2.eq_or_lt with eq|lt
    · have e0 : g 0 = f 0 := AddCircle.liftIco_coe_apply ⟨le_rfl,by simpa using tp⟩
      subst t; simpa [e0,fe,f0] using pg 0
    exact AddCircle.liftIco_coe_apply ⟨ht.1,by simpa using lt⟩
  have gi (i) (hi : i ≤ N) : (∫ t in (0:ℝ)..time N i, g t) = q i - q 0 := by
    rw [← fi i hi]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ((tz N).symm.le.trans (tm h (Nat.zero_le i)))]
    exact ge.mono (Icc_subset_Icc_right ((tm h hi).trans (endTime h).le))
  have gz := gi N le_rfl
  rw [endTime h,show q N = q 0 by simp [q,hp.1],sub_self] at gz
  let z := fun b => (∫ t in (0:ℝ)..b, g t) + q 0
  have dz (t) : HasDerivAt z (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 t)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).add_const _
  refine ⟨z,⟨?_,fun t => (dz t).differentiableAt,fun t => ?_⟩,fun i hi => ?_⟩
  · intro t
    unfold z
    rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 t)
      (cg.intervalIntegrable t (t+T)),pg.intervalIntegral_add_eq t 0,zero_add,gz,add_zero]
  · obtain ⟨b,hb,eq⟩ := pg.exists_mem_Ico tp t 0
    rw [zero_add] at hb
    rw [(dz t).deriv,eq,ge (Ico_subset_Icc_self hb),nf b (Ico_subset_Icc_self hb)]
  · unfold z; rw [gi i hi,sub_add_cancel]

private def Slow (r : ℝ) (y : ℝ → V n) : Prop :=
  Function.Periodic y T ∧ ∀ u v, dist (y u) (y v) ≤ r * dist u v

private theorem slow (hy : Loop r y) : Slow r y := by
  have hr := (norm_nonneg _).trans (hy.2.2 0).le
  have l : LipschitzWith ⟨r,hr⟩ y := lipschitzWith_of_nnnorm_deriv_le hy.2.1 fun t => by
    change ‖deriv y t‖ ≤ r
    exact (hy.2.2 t).le
  exact ⟨hy.1,l.dist_le_mul⟩

private theorem short (hy : Slow r y) (hr : r ≤ 1) (u v : ℝ) :
    dist (y u) (y v) ≤ dist u v :=
  (hy.2 u v).trans (mul_le_of_le_one_left dist_nonneg hr)

private theorem cont (hy : Slow r y) (hr : r ≤ 1) : Continuous y := by
  have l : LipschitzWith 1 y := LipschitzWith.of_dist_le_mul fun u v => by
    simpa using short hy hr u v
  exact l.continuous

private theorem bound (hy : Slow r y) (hr : r ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖y t‖ ≤ ‖y 0‖ + T := by
  have h := short hy hr t 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at h
  have h' := dist_triangle (y t) (y 0) 0
  rw [dist_zero_right, dist_zero_right] at h'
  linarith [ht.2]

private theorem sample (hy : Slow r y) (b : ‖y 0‖ ≤ box x) (h : 0 < N) :
    Nodes x r N (fun i => y (time N i)) := by
  refine ⟨by dsimp only; rw [endTime h,tz]; simpa using hy.1 0,by dsimp only; rwa [tz],fun i hi => ?_⟩
  apply (hy.2 _ _).trans
  rw [step,Real.dist_eq,add_sub_cancel_left,abs_of_pos (mp h)]

private theorem fit (x : ℝ → V n) (hr : 0 ≤ r) (h : 0 < N) :
    ∃ p, Fit x r N p := by
  let S := score x N '' {p | Nodes x r N p}
  have hz : Nodes x r N (fun _ => 0) := by
    have := tp
    refine ⟨rfl,by simp only [norm_zero]; unfold box; positivity,fun i hi => ?_⟩
    rw [dist_self]; exact mul_nonneg hr (mp h).le
  have ne : S.Nonempty := ⟨_,(fun _ => 0),hz,rfl⟩
  have bd : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨q,_,rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mp h).le (sq_nonneg _)
  obtain ⟨_,⟨p,hp,rfl⟩,lt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S) (mp h))
  exact ⟨p,hp,fun q hq => lt.le.trans (add_le_add_left (csInf_le bd ⟨q,hq,rfl⟩) _)⟩

private theorem nb (hp : Nodes x r N p) (hr : r ≤ 1) (h : 0 < N)
    (i) (hi : i ≤ N) : ‖p i‖ ≤ B x := by
  have aux (k) (hk : k ≤ N) : ‖p k‖ ≤ box x + time N k := by
    induction k with
    | zero => simpa [tz] using hp.2.1
    | succ k ih =>
      have a := (hp.2.2 k hk).trans (mul_le_of_le_one_left (mp h).le hr)
      have b := dist_triangle (p (k+1)) (p k) 0
      rw [dist_zero_right,dist_zero_right] at b
      rw [step]; linarith [ih (by omega)]
  exact (aux i hi).trans (add_le_add_right ((tm h hi).trans (endTime h).le) _)

-- Compare the integral with the sampled objective, allowing node shrinkage.
private theorem quad (hx : Loop 1 x) (hy : Slow r y) (hr : r ≤ 1)
    (by0 : ‖y 0‖ ≤ box x) (h : 0 < N) (hp : Nodes x r N p)
    (near : ∀ i ≤ N, dist (y (time N i)) (p i) ≤ (N : ℝ)⁻¹ * B x) :
    |cost x y - score x N p| ≤ T * (K x * mesh N) := by
  let f := fun t => dist (x t) (y t) ^ 2
  have cf : Continuous f := (hx.2.1.continuous.dist (cont hy hr)).pow 2
  have bx (t) (ht : t ∈ Icc 0 T) : ‖x t‖ ≤ B x := by
    unfold B box; linarith [bound (slow hx) le_rfl t ht,tp,norm_nonneg (x 0)]
  have hm := mp h
  have localErr (i) (hi : i < N) :
      |(∫ t in time N i..time N (i+1), f t) -
        mesh N * dist (x (time N i)) (p i)^2| ≤ mesh N * (K x * mesh N) := by
    let a := time N i
    let b := time N (i+1)
    let D := dist (x a) (p i)
    have ab : b - a = mesh N := by unfold b a; rw [step,add_sub_cancel_left]
    have ha : 0 ≤ a := (tz N).symm.le.trans (tm h (Nat.zero_le i))
    have hb : b ≤ T := (tm h hi).trans (endTime h).le
    have hab : a ≤ b := by linarith
    have bd (t) (ht : t ∈ Icc a b) : |f t - D^2| ≤ K x * mesh N := by
      have ht' : t ∈ Icc 0 T := ⟨ha.trans ht.1,ht.2.trans hb⟩
      have ha' : a ∈ Icc 0 T := ⟨ha,hab.trans hb⟩
      have dt : dist t a ≤ mesh N := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
      have xx := (short (slow hx) le_rfl t a).trans dt
      have yy := (short hy hr t a).trans dt
      have yp : dist (y a) (p i) ≤ (N:ℝ)⁻¹ * B x := near i hi.le
      have e : (N:ℝ)⁻¹ * B x = B x / T * mesh N := by
        have ht0 := tp.ne'
        unfold mesh; field_simp
      rw [e] at yp
      have l : |dist (x t) (y t) - D| ≤ (2 + B x / T) * mesh N := by
        unfold D
        rw [abs_sub_le_iff]
        constructor <;> linarith [dist_triangle (y t) (y a) (p i),
          dist_triangle4 (x t) (x a) (p i) (y t),dist_triangle4 (x a) (x t) (y t) (p i),
          dist_comm (x t) (x a),dist_comm (p i) (y t)]
      have m : dist (x t) (y t) + D ≤ 4 * B x := by
        have by' : ‖y t‖ ≤ B x := (bound hy hr t ht').trans (add_le_add_left by0 _)
        unfold D
        linarith [bx t ht',bx a ha',nb hp hr h i hi.le,dist_le_norm_add_norm (x t) (y t),
          dist_le_norm_add_norm (x a) (p i)]
      unfold f K
      rw [mul_assoc,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact mul_le_mul m l (abs_nonneg _) ((add_nonneg dist_nonneg dist_nonneg).trans m)
    have eq : (∫ _ : ℝ in a..b, D^2) = mesh N * D^2 := by
      rw [intervalIntegral.integral_const,ab,smul_eq_mul]
    change |(∫ t in a..b, f t) - mesh N * D^2| ≤ _
    rw [← eq,← intervalIntegral.integral_sub (cf.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b),← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := K x * mesh N)
      (f := fun t => f t - D^2) (a := a) (b := b) (by
        rw [uIoc_of_le hab]; intro t ht; rw [Real.norm_eq_abs]; exact bd t (Ioc_subset_Icc_self ht))).trans
    rw [ab,abs_of_pos hm,mul_comm]
  have eq := intervalIntegral.sum_integral_adjacent_intervals (a := time N) (n := N)
    (μ := volume) (fun i _ => cf.intervalIntegrable _ _)
  rw [tz,endTime h] at eq
  change |(∫ t in (0:ℝ)..T, f t) - score x N p| ≤ _
  unfold score
  rw [← eq,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i hi => localErr i (Finset.mem_range.mp hi))).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc]
  exact le_of_eq (congrArg (· * (K x * mesh N)) (endTime h))

private theorem initial (hp : Nodes x r N p) (h : 0 < N) (hz : Realizes r N p z) :
    ‖z 0‖ ≤ box x := by
  have e := hz.2 0 (Nat.zero_le N)
  rw [tz] at e
  have l : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h)
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1 - (N:ℝ)⁻¹)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))).trans hp.2.1

private theorem approx (hx : Loop 1 x) (hr : r ≤ 1) (h : 0 < N)
    (hp : Fit x r N p) (hz : Realizes r N p z)
    (hy : Slow r y) (by0 : ‖y 0‖ ≤ box x) : cost x z ≤ cost x y + err x N := by
  have q := sample hy by0 h
  have l := quad hx (slow hz.1) hr (initial hp.1 h hz) h hp.1 (by
    intro i hi
    rw [hz.2 i hi,dist_comm,dist_eq_norm,
      show p i - (1 - (N:ℝ)⁻¹) • p i = (N:ℝ)⁻¹ • p i by rw [sub_smul,one_smul,sub_sub_cancel],
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (N:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (nb hp.1 hr h i hi) (by positivity))
  have m := quad hx hy hr by0 h q (by
    intro i hi
    simp only [dist_self]
    have := tp
    unfold B box; positivity)
  unfold err
  linarith [(abs_le.mp l).2,(abs_le.mp m).1,hp.2 _ q]

-- Beyond the artificial starting radius even the stationary relaxed
-- competitor wins. This removes the radius from the comparison theorem.
private theorem allApprox (hx : Loop 1 x) (hr0 : 0 ≤ r) (hr : r ≤ 1) (h : 0 < N)
    (hp : Fit x r N p) (hz : Realizes r N p z)
    (hy : Slow r y) : cost x z ≤ cost x y + err x N := by
  by_cases b : ‖y 0‖ ≤ box x
  · exact approx hx hr h hp hz hy b
  have zero : Slow r (fun _ : ℝ => (0 : V n)) :=
    ⟨fun _ => rfl, fun _ _ => by rw [dist_self]; exact mul_nonneg hr0 dist_nonneg⟩
  apply (approx hx hr h hp hz zero (by have := tp; rw [norm_zero]; unfold box; positivity)).trans
  apply add_le_add_left
  apply intervalIntegral.integral_mono_on tp.le
    ((hx.2.1.continuous.dist continuous_const).pow 2 |>.intervalIntegrable _ _)
    ((hx.2.1.continuous.dist (cont hy hr)).pow 2 |>.intervalIntegrable _ _)
  intro t ht
  apply pow_le_pow_left₀ dist_nonneg _ 2
  have e := short hy hr 0 t
  rw [dist_comm (0:ℝ),Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at e
  have m := dist_triangle4 (y 0) (y t) (x t) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (y t)] at m
  rw [dist_zero_right]
  unfold box at b
  linarith [bound (slow hx) le_rfl t ht,ht.2]

private def mid (y z : ℝ → V n) := fun t => (2:ℝ)⁻¹ • (y t + z t)
private theorem middle (hy : Slow r y) (hz : Slow r z) : Slow r (mid y z) := by
  refine ⟨fun t => by simp [mid,hy.1 t,hz.1 t],fun t s => ?_⟩
  unfold mid
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith [dist_add_add_le (y t) (z t) (y s) (z s),hy.2 t s,hz.2 t s]

private theorem identityCost (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    4 * cost x (mid y z) + cost y z = 2 * (cost x y + cost x z) := by
  have cm : Continuous (mid y z) := (hy.add hz).const_smul ((2:ℝ)⁻¹)
  unfold cost
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (f := fun t => 4 * dist (x t) (mid y z t)^2)
      (g := fun t => dist (y t) (z t)^2) (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_add (f := fun t => dist (x t) (y t)^2)
      (g := fun t => dist (x t) (z t)^2) (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _),← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have e := parallelogram_law_with_norm_mul ℝ (x t - y t) (x t - z t)
  rw [show x t - y t + (x t - z t) = (2:ℝ) • (x t - mid y z t) by
        unfold mid; module,
      show x t - y t - (x t - z t) = z t - y t by abel,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),norm_sub_rev (z t)] at e
  simp only [dist_eq_norm]
  linarith

private theorem gap (hy : Slow r y) (hz : Slow r z) (hr : r ≤ 1)
    (t ε : ℝ) (h : ε ≤ dist (y t) (z t)) :
    (∫ s in (0:ℝ)..T, (max 0 (ε - 2 * |s|))^2) ≤ cost y z := by
  let f := fun s => dist (y s) (z s)^2
  have pf : Function.Periodic f T := fun s => by simp [f,hy.1 s,hz.1 s]
  have cf : Continuous f := ((cont hy hr).dist (cont hz hr)).pow 2
  have e : (∫ s in (0:ℝ)..T, f (s+t)) = cost y z := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm T t,
      pf.intervalIntegral_add_eq t 0,zero_add]; rfl
  rw [← e]
  apply intervalIntegral.integral_mono_on tp.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((cf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
  intro s hs
  apply pow_le_pow_left₀ (le_max_left _ _)
  apply max_le dist_nonneg
  change ε - 2 * |s| ≤ dist (y (s+t)) (z (s+t))
  have a := short hy hr (s+t) t
  have b := short hz hr (s+t) t
  rw [Real.dist_eq,add_sub_cancel_right] at a b
  linarith [dist_triangle4 (y t) (y (s+t)) (z (s+t)) (z t),dist_comm (y t) (y (s+t))]

private theorem errLim (x : ℝ → V n) : Tendsto (err x) atTop (𝓝 0) := by
  unfold err mesh
  simpa only [mul_zero] using (tendsto_const_div_atTop_nhds_zero_nat T).const_mul (2*T*K x+1)

private theorem thPos (ε : ℝ) (he : 0 < ε) : 0 < threshold ε := by
  have := tp
  unfold threshold
  positivity

private theorem stable (hx : Continuous x) (hr : r ≤ 1) (ε : ℝ) (he : 0 < ε) :
    let δ := threshold ε
    ∀ y z : ℝ → V n, Slow r y → Slow r z →
      (∀ w, Slow r w → cost x y ≤ cost x w + δ) →
      (∀ w, Slow r w → cost x z ≤ cost x w + δ) →
      ∀ t, dist (y t) (z t) < ε := by
  let f := fun s : ℝ => (max 0 (ε - 2 * |s|))^2
  let a := min T (ε/4)
  have ha : 0 ≤ a := le_min tp.le (by positivity)
  have cf : Continuous f := by unfold f; fun_prop
  have l : 8 * threshold ε ≤ ∫ s in (0:ℝ)..T, f s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 a)
      (cf.intervalIntegrable a T)]
    have right : 0 ≤ ∫ s in a..T, f s :=
      intervalIntegral.integral_nonneg (min_le_left _ _) (fun _ _ => sq_nonneg _)
    apply le_add_of_le_of_nonneg _ right
    have e : 8 * threshold ε = ∫ _ : ℝ in (0:ℝ)..a, (ε/2)^2 := by
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
      unfold threshold a; ring
    rw [e]
    apply intervalIntegral.integral_mono_on ha (continuous_const.intervalIntegrable _ _)
      (cf.intervalIntegrable _ _)
    intro t ht
    apply pow_le_pow_left₀ (by positivity : 0 ≤ ε/2)
    apply le_max_of_le_right
    rw [abs_of_nonneg ht.1]
    linarith [ht.2,show a ≤ ε/4 from min_le_right _ _]
  intro δ y z hy hz ay az t
  by_contra! bad
  have b : 8 * δ ≤ cost y z := l.trans (gap hy hz hr t ε bad)
  have dp : 0 < δ := thPos ε he
  linarith [identityCost hx (cont hy hr) (cont hz hr), ay _ (middle hy hz),az _ (middle hy hz)]

-- Stability forces every sequence of approximate fits to have a limit.
-- Dominated convergence transfers the inequalities to the relaxed problem.
private theorem convergence (hx : Loop 1 x) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (P : ℕ → ℕ → V n) (Z : ℕ → ℝ → V n)
    (good : ∀ N > 0, Fit x r N (P N) ∧ Realizes r N (P N) (Z N)) :
    ∃ y : ℝ → V n, Slow r y ∧ ∀ w, Slow r w → cost x y ≤ cost x w := by
  have az (N) (h : 0 < N) {w} (hw : Slow r w) := allApprox hx hr0 hr h (good N h).1 (good N h).2 hw
  have sz (N) (h : 0 < N) := slow (good N h).2.1
  have lim (t : ℝ) : ∃ u, Tendsto (fun i => Z i t) atTop (𝓝 u) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε he
    have hd := thPos ε he
    have st := stable hx.2.1.continuous hr ε he
    obtain ⟨k,hk⟩ := eventually_atTop.1 (((errLim x).eventually (gt_mem_nhds hd)).and
      (eventually_gt_atTop (0:ℕ)))
    refine ⟨k, fun i hi j hj => st _ _ (sz i (hk i hi).2) (sz j (hk j hj).2) ?_ ?_ t⟩
    · exact fun w hw => (az i (hk i hi).2 hw).trans (add_le_add_right (hk i hi).1.le _)
    · exact fun w hw => (az j (hk j hj).2 hw).trans (add_le_add_right (hk j hj).1.le _)
  choose y ly using lim
  have sy : Slow r y := by
    constructor
    · intro t
      exact tendsto_nhds_unique (ly (t+T)) ((ly t).congr' (by
        filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi using ((sz i hi).1 t).symm))
    intro t s
    apply le_of_tendsto ((ly t).dist (ly s))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi using (sz i hi).2 t s
  have lc : Tendsto (fun i => cost x (Z i)) atTop (𝓝 (cost x y)) := by
    unfold cost
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun i t => dist (x t) (Z i t)^2) (fun _ => (‖x 0‖ + T + B x)^2)
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
      exact ((hx.2.1.continuous.dist (cont (sz i hi) hr)).pow 2).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
      apply ae_of_all
      intro t ht
      rw [uIoc_of_le tp.le] at ht
      have h := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ dist_nonneg
      unfold B
      linarith [bound (slow hx) le_rfl t h,bound (sz i hi) hr t h,
        initial (good i hi).1.1 hi (good i hi).2,dist_le_norm_add_norm (x t) (Z i t)]
    · exact continuous_const.intervalIntegrable _ _
    · exact ae_of_all _ fun t _ => (tendsto_const_nhds.dist (ly t)).pow 2
  refine ⟨y,sy,fun w hw => ?_⟩
  have h := tendsto_const_nhds (x := cost x w) |>.add (errLim x)
  rw [add_zero] at h
  exact le_of_tendsto_of_tendsto lc h (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi using az i hi hw)

private theorem dimension (hx : Loop 1 x) : 1 < n := by
  by_contra! hn
  have ne (t : ℝ) : deriv x t ≠ 0 := norm_ne_zero_iff.mp (by rw [hx.2.2]; norm_num)
  by_cases h : n = 0
  · subst n
    exact ne 0 (PiLp.ext fun i => Fin.elim0 i)
  let i : Fin n := ⟨0,by omega⟩
  let L : V n →L[ℝ] ℝ := EuclideanSpace.proj i
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr tp.le)
    (L.continuous.comp hx.2.1.continuous).continuousOn
  have lm : IsLocalMax (L ∘ x) a := by
    apply Eventually.of_forall
    intro t
    obtain ⟨s,hs,eq⟩ := hx.1.exists_mem_Ico tp t 0
    rw [zero_add] at hs
    change L (x t) ≤ L (x a)
    rw [eq]; exact ha (Ico_subset_Icc_self hs)
  have eql := lm.hasDerivAt_eq_zero
    (L.hasFDerivAt.comp_hasDerivAt a (hx.2.1 a).hasDerivAt)
  apply ne a
  apply PiLp.ext
  intro j
  have : j = i := Fin.ext (by omega)
  subst j
  exact eql

private theorem readClose (hr : r ≤ 1) (h : 0 < N) (hz : Realizes r N p z)
    (t) (ht : t ∈ Icc 0 T) : dist (readNode N p t) (z t) ≤ mesh N := by
  let i := ⌊t / mesh N⌋₊
  have hm := mp h
  have hi : time N i ≤ t := (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg ht.1 hm.le))
  have hi' : t < time N i + mesh N := by
    have a := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one (t / mesh N))
    rwa [add_mul,one_mul] at a
  have li : i ≤ N := by
    have a := hi.trans (ht.2.trans (endTime h).symm.le)
    unfold time at a
    exact_mod_cast (le_of_mul_le_mul_right a hm)
  unfold readNode
  rw [← hz.2 i li]
  apply (short (slow hz.1) hr _ _).trans
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hi)]
  linarith

private theorem uniqueMin (hx : Continuous x) (hr : r ≤ 1)
    (hy : Slow r y) (hz : Slow r z)
    (ay : ∀ w, Slow r w → cost x y ≤ cost x w)
    (az : ∀ w, Slow r w → cost x z ≤ cost x w) : y = z := by
  funext t
  by_contra h
  have hd := thPos _ (dist_pos.mpr h)
  have st := stable hx hr _ (dist_pos.mpr h)
  exact (lt_irrefl _ (st y z hy hz
    (fun w hw => (ay w hw).trans (le_add_of_nonneg_right hd.le))
    (fun w hw => (az w hw).trans (le_add_of_nonneg_right hd.le)) t))

private theorem tangentTest (hy : Function.Periodic y T) : Tangents r y ↔ Loop r y := by
  constructor
  · intro a
    have b (t) : ∃ v, ‖v‖ = r ∧ HasDerivAt y v t := by
      simpa only [hasDerivAt_iff_tendsto_slope_zero] using a t
    refine ⟨hy,fun t => ?_,fun t => ?_⟩
    · obtain ⟨_,_,d⟩ := b t
      exact d.differentiableAt
    obtain ⟨_,e,d⟩ := b t
    rwa [d.deriv]
  exact fun a t => ⟨_,a.2.2 t,hasDerivAt_iff_tendsto_slope_zero.mp (a.2.1 t).hasDerivAt⟩

theorem OMA.solution : type_of% @OMA.S_mo_204471.main := by
  classical
  intro n s x hs hx
  let r := 1 - s / T
  have hr : r ≤ 1 := sub_le_self _ (div_nonneg hs.1 tp.le)
  have hr0 : 0 ≤ r := sub_nonneg.mpr ((div_le_one tp).mpr hs.2)
  have fits (N : ℕ) (h : 0 < N) := fit x hr0 h
  have build (N : ℕ) (h : 0 < N) (p) (hp : Fit x r N p) :=
    realize (dimension hx) hx hr0 h hp.1
  choose! P hp using fits
  choose! Z hz using fun N h => build N h (P N) (hp N h)
  obtain ⟨y,hy,ay⟩ := convergence hx hr0 hr P Z (fun N h => ⟨hp N h,hz N h⟩)
  have best (w) (hw : Loop r w) := ay w (slow hw)
  have exactOpt (w) : Optimal x r w ↔ w = y ∧ Tangents r y := by
    constructor
    · rintro ⟨hw,aw⟩
      have aw' (v) (hv : Slow r v) : cost x w ≤ cost x v := by
        have l := (tendsto_const_nhds (x := cost x v)).add (errLim x)
        rw [add_zero] at l
        apply ge_of_tendsto l
        filter_upwards [eventually_gt_atTop (0:ℕ)] with N h
        exact (aw _ (hz N h).1).trans (allApprox hx hr0 hr h (hp N h) (hz N h) hv)
      have e := uniqueMin hx.2.1.continuous hr (slow hw) hy aw' ay
      exact ⟨e,(tangentTest hy.1).mpr (e ▸ hw)⟩
    rintro ⟨rfl,t⟩
    exact ⟨(tangentTest hy.1).mp t,best⟩
  refine ⟨fun N h => fit x hr0 h,build,thPos,tendsto_const_div_atTop_nhds_zero_nat T,errLim x,y,hy.1,hy.2,?_,?_,best,?_,exactOpt⟩
  · intro N h p f z g
    exact ⟨best z g.1,allApprox hx hr0 hr h f g hy⟩
  · intro ε he
    have he' : 0 < ε/2 := by positivity
    have hd := thPos _ he'
    have st := stable hx.2.1.continuous hr _ he'
    intro N h fine small p f
    have close (z) (g : Realizes r N p z) := st z y (slow g.1) hy
      (fun w hw => (allApprox hx hr0 hr h f g hw).trans (add_le_add_right small.le _))
      (fun w hw => (ay w hw).trans (le_add_of_nonneg_right hd.le))
    refine ⟨?_,fun z g t => (close z g t).trans (by linarith)⟩
    obtain ⟨z,g⟩ := build N h p f
    intro t ht
    exact (dist_triangle _ (z t) _).trans_lt (by
      linarith [readClose hr h g t ht,close z g t])
  · constructor
    · rintro ⟨w,hw⟩
      exact ((exactOpt w).mp hw).2
    exact fun t => ⟨y,(exactOpt y).mpr ⟨rfl,t⟩⟩
