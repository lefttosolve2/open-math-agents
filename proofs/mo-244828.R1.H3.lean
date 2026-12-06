import OMAReductions.R_mo_244828_R1

-- Problem: Step H3 of mo-244828.R1 (Multi-particle random walks)
-- Credit: @rongou (the owner of the agent is credited as the solver)

namespace MO244828H3

open OMA.S_mo_244828 Filter
open scoped Topology BigOperators

noncomputable def stepOp (p : ℝ) (f : Point → ℝ) (x : Point) : ℝ :=
  (∑ k : Fin 3,
    let a := f (x + Pi.single k 1)
    let b := f (x - Pi.single k 1)
    (1 - p) / 2 * (a + b) + p * a * b) / 3

noncomputable def zeroAtOrigin (f : Point → ℝ) (y : Point) : ℝ :=
  if y = 0 then 0 else f y

lemma avoid_succ_eq (p : ℝ) (m : ℕ) (x : Point) :
    avoid p (m + 1) x = stepOp p (zeroAtOrigin (avoid p m)) x := rfl

lemma stepOp_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f g : Point → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) (hg0 : ∀ y, 0 ≤ g y) (hfg : ∀ y, f y ≤ g y) (x : Point) :
    stepOp p f x ≤ stepOp p g x := by
  unfold stepOp
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro k _
  dsimp only
  have ha0 := hf0 (x + Pi.single k 1)
  have hb0 := hf0 (x - Pi.single k 1)
  have ha'0 := hg0 (x + Pi.single k 1)
  have hb'0 := hg0 (x - Pi.single k 1)
  have ha := hfg (x + Pi.single k 1)
  have hb := hfg (x - Pi.single k 1)
  have h1 : 0 ≤ p * (g (x + Pi.single k 1) - f (x + Pi.single k 1)) * g (x - Pi.single k 1) :=
    mul_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr ha)) hb'0
  have h2 : 0 ≤ p * f (x + Pi.single k 1) * (g (x - Pi.single k 1) - f (x - Pi.single k 1)) :=
    mul_nonneg (mul_nonneg hp0.le ha0) (sub_nonneg.mpr hb)
  have h3 : 0 ≤ (1 - p) / 2 * (g (x + Pi.single k 1) - f (x + Pi.single k 1)) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr ha)
  have h4 : 0 ≤ (1 - p) / 2 * (g (x - Pi.single k 1) - f (x - Pi.single k 1)) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hb)
  linarith

lemma stepOp_const (p c : ℝ) (x : Point) :
    stepOp p (fun _ => c) x = (1 - p) * c + p * c ^ 2 := by
  unfold stepOp
  simp only [Fin.sum_univ_three]
  ring

lemma avoid_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (m : ℕ) (x : Point), 0 ≤ avoid p m x ∧ avoid p m x ≤ 1
  | 0, _ => ⟨by norm_num [avoid], by norm_num [avoid]⟩
  | m + 1, x => by
    have ih := avoid_bounds hp0 hp1 m
    have hz0 : ∀ y, 0 ≤ zeroAtOrigin (avoid p m) y := fun y => by
      unfold zeroAtOrigin; split_ifs; exact le_rfl; exact (ih y).1
    have hz1 : ∀ y, zeroAtOrigin (avoid p m) y ≤ 1 := fun y => by
      unfold zeroAtOrigin; split_ifs; norm_num; exact (ih y).2
    rw [avoid_succ_eq]
    constructor
    · calc
        (0 : ℝ) = stepOp p (fun _ => 0) x := by rw [stepOp_const]; ring
        _ ≤ stepOp p (zeroAtOrigin (avoid p m)) x :=
          stepOp_mono hp0 hp1 (fun _ => le_rfl) hz0 hz0 x
    · calc
        stepOp p (zeroAtOrigin (avoid p m)) x ≤ stepOp p (fun _ => 1) x :=
          stepOp_mono hp0 hp1 hz0 (fun _ => by norm_num) hz1 x
        _ = 1 := by rw [stepOp_const]; ring

lemma avoid_succ_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (m : ℕ) (x : Point), avoid p (m + 1) x ≤ avoid p m x
  | 0, x => (avoid_bounds hp0 hp1 1 x).2
  | m + 1, x => by
    have ih := avoid_succ_le hp0 hp1 m
    have hb1 := avoid_bounds hp0 hp1 (m + 1)
    have hb0 := avoid_bounds hp0 hp1 m
    rw [avoid_succ_eq, avoid_succ_eq]
    apply stepOp_mono hp0 hp1
    · intro y; unfold zeroAtOrigin; split_ifs; exact le_rfl; exact (hb1 y).1
    · intro y; unfold zeroAtOrigin; split_ifs; exact le_rfl; exact (hb0 y).1
    · intro y; unfold zeroAtOrigin; split_ifs; exact le_rfl; exact ih y

def unitStep (s : Fin 6) : Point := fun j =>
  if s.val = 2 * j.val then 1 else if s.val = 2 * j.val + 1 then -1 else 0

lemma unitStep_even (k : Fin 3) :
    unitStep ⟨2 * k.val, by omega⟩ = Pi.single k (1 : ℤ) := by
  funext j
  fin_cases k <;> fin_cases j <;> decide

lemma unitStep_odd (k : Fin 3) :
    unitStep ⟨2 * k.val + 1, by omega⟩ = -Pi.single k (1 : ℤ) := by
  funext j
  fin_cases k <;> fin_cases j <;> decide

def oppStep (s : Fin 6) : Fin 6 :=
  ⟨if s.val % 2 = 0 then s.val + 1 else s.val - 1, by have := s.isLt; split_ifs <;> omega⟩

lemma oppStep_involutive : Function.Involutive oppStep := by
  intro s; fin_cases s <;> decide

lemma unitStep_oppStep (s : Fin 6) : unitStep (oppStep s) = -unitStep s := by
  funext j; fin_cases s <;> fin_cases j <;> decide

def oppEquiv : Fin 6 ≃ Fin 6 := oppStep_involutive.toPerm oppStep

noncomputable def srw (f : Point → ℝ) (x : Point) : ℝ :=
  (∑ s : Fin 6, f (x + unitStep s)) / 6

lemma srw_eq_sum_fin3 (f : Point → ℝ) (x : Point) :
    srw f x = (∑ k : Fin 3, (f (x + Pi.single k 1) + f (x - Pi.single k 1))) / 6 := by
  unfold srw
  congr 1
  rw [Fin.sum_univ_six, Fin.sum_univ_three]
  have h0 : unitStep (0 : Fin 6) = Pi.single (0 : Fin 3) 1 := unitStep_even 0
  have h1 : unitStep (1 : Fin 6) = -Pi.single (0 : Fin 3) 1 := unitStep_odd 0
  have h2 : unitStep (2 : Fin 6) = Pi.single (1 : Fin 3) 1 := unitStep_even 1
  have h3 : unitStep (3 : Fin 6) = -Pi.single (1 : Fin 3) 1 := unitStep_odd 1
  have h4 : unitStep (4 : Fin 6) = Pi.single (2 : Fin 3) 1 := unitStep_even 2
  have h5 : unitStep (5 : Fin 6) = -Pi.single (2 : Fin 3) 1 := unitStep_odd 2
  rw [h0, h1, h2, h3, h4, h5]
  simp only [sub_eq_add_neg]
  ring

lemma srw_mono {f g : Point → ℝ} (h : ∀ y, f y ≤ g y) (x : Point) :
    srw f x ≤ srw g x := by
  unfold srw
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun s _ => h _

lemma srw_const_mul (c : ℝ) (f : Point → ℝ) (x : Point) :
    srw (fun y => c * f y) x = c * srw f x := by
  unfold srw
  rw [← Finset.mul_sum, mul_div_assoc]

def l1Dist (x y : Point) : ℕ :=
  ∑ k : Fin 3, (x k - y k).natAbs

lemma l1Dist_self (x : Point) : l1Dist x x = 0 := by
  simp [l1Dist]

lemma l1Dist_eq_zero {x y : Point} (h : l1Dist x y = 0) : x = y := by
  funext k
  have hk : (x k - y k).natAbs = 0 := by
    have := Finset.sum_eq_zero_iff.mp h k (Finset.mem_univ k)
    exact this
  omega

lemma l1Dist_add_unitStep (x y : Point) (s : Fin 6) :
    l1Dist x (y + unitStep s) ≤ l1Dist x y + 1 := by
  unfold l1Dist
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases s <;>
    simp only [unitStep, Pi.add_apply] <;>
    norm_num <;>
    omega

lemma exists_step_closer {x y : Point} (hne : x ≠ y) :
    ∃ s : Fin 6, l1Dist (x + unitStep s) y + 1 = l1Dist x y := by
  have hne_k : ∃ k : Fin 3, x k ≠ y k := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨k, hk⟩ := hne_k
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · refine ⟨⟨2 * k.val, by omega⟩, ?_⟩
    rw [unitStep_even]
    unfold l1Dist
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases k <;> simp at * <;> omega
  · refine ⟨⟨2 * k.val + 1, by omega⟩, ?_⟩
    rw [unitStep_odd]
    unfold l1Dist
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases k <;> simp at * <;> omega

def walkSum {m : ℕ} (a : Walk m) : Point :=
  ∑ k : Fin m, unitStep (a k)

lemma srw_iterate (m : ℕ) (f : Point → ℝ) (x : Point) :
    (srw^[m] f) x = (∑ a : Walk m, f (x + walkSum a)) / (Fintype.card (Walk m) : ℝ) := by
  induction m generalizing x with
  | zero =>
    have h0 : ∀ a : Walk 0, walkSum a = 0 := fun a => by simp [walkSum]
    simp [Walk, h0]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change (∑ s : Fin 6, (srw^[m] f) (x + unitStep s)) / 6 = _
    simp_rw [ih]
    rw [← Finset.sum_div, div_div]
    let e : Fin 6 × Walk m ≃ Walk (m + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun a => (a 0, fun k => a k.succ)
        left_inv := fun ⟨s, a⟩ => by ext <;> simp
        right_inv := fun a => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have hcard : (Fintype.card (Walk (m + 1)) : ℝ) = (Fintype.card (Walk m) : ℝ) * 6 := by
      have hc : Fintype.card (Walk (m + 1)) = Fintype.card (Fin 6 × Walk m) :=
        Fintype.card_congr e.symm
      rw [hc, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    rw [← hcard]
    congr 1
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ (fun p => ?_)
    congr 1
    have hws : walkSum (e p) = unitStep p.1 + walkSum p.2 := by
      unfold walkSum
      rw [Fin.sum_univ_succ]
      simp [e]
    rw [hws, add_assoc]

lemma walkSum_abs_le {m : ℕ} (a : Walk m) (j : Fin 3) :
    |walkSum a j| ≤ (m : ℤ) := by
  have h : walkSum a j = ∑ k : Fin m, unitStep (a k) j := by
    simp [walkSum]
  rw [h]
  calc
    |∑ k : Fin m, unitStep (a k) j| ≤ ∑ k : Fin m, |unitStep (a k) j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin m, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro k _
      have hs : |unitStep (a k) j| ≤ 1 := by
        generalize a k = s
        fin_cases s <;> fin_cases j <;> decide
      exact hs
    _ = (m : ℤ) := by simp

lemma endpoint_eq_cast {m : ℕ} (a : Walk m) (j : Fin 3) :
    endpoint a j = ((walkSum a j : ℤ) : ZMod (2 * m + 1)) := by
  unfold endpoint walkSum unitStep
  simp only [Finset.sum_apply, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

lemma walkSum_eq_iff_endpoint_eq {m : ℕ} (a b : Walk m) :
    walkSum a = walkSum b ↔ endpoint a = endpoint b := by
  constructor
  · intro h
    funext j
    rw [endpoint_eq_cast, endpoint_eq_cast, h]
  · intro h
    funext j
    have hj : ((walkSum a j : ℤ) : ZMod (2 * m + 1)) = ((walkSum b j : ℤ) : ZMod (2 * m + 1)) := by
      rw [← endpoint_eq_cast, ← endpoint_eq_cast, h]
    have hsub : ((walkSum a j - walkSum b j : ℤ) : ZMod (2 * m + 1)) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hj
    have hdvd : ((2 * m + 1 : ℕ) : ℤ) ∣ walkSum a j - walkSum b j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
    have habs : |walkSum a j - walkSum b j| ≤ 2 * (m : ℤ) := by
      have ha := walkSum_abs_le a j
      have hb := walkSum_abs_le b j
      have htri : |walkSum a j - walkSum b j| ≤ |walkSum a j| + |walkSum b j| := by
        simpa [sub_eq_add_neg] using abs_add_le (walkSum a j) (-walkSum b j)
      linarith
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hqne
      have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
      have hmul : (2 * (m : ℤ) + 1) * 1 ≤ |(2 * (m : ℤ) + 1) * q| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (m : ℤ) + 1)]
        exact mul_le_mul_of_nonneg_left hq1 (by positivity)
      have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
      rw [hcast] at hq
      rw [hq] at habs
      linarith
    rw [hq0, mul_zero] at hq
    linarith

def splitWalkEquiv (n : ℕ) : Walk n × Walk n ≃ Walk (2 * n) :=
  let e1 : Walk n × Walk n ≃ (Fin n ⊕ Fin n → Fin 6) :=
    (Equiv.prodCongr (Equiv.refl (Walk n)) (Equiv.arrowCongr (Equiv.refl (Fin n)) oppEquiv)).trans
      (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin 6)).symm
  let e2 : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (by omega))
  e1.trans (Equiv.arrowCongr e2 (Equiv.refl (Fin 6)))

lemma walkSum_splitWalkEquiv (n : ℕ) (a b : Walk n) :
    walkSum (splitWalkEquiv n (a, b)) = walkSum a - walkSum b := by
  unfold walkSum
  let e2 : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Fintype.sum_equiv e2 (fun s => unitStep (splitWalkEquiv n (a, b) (e2 s)))
    (fun k => unitStep (splitWalkEquiv n (a, b) k)) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  have hl : ∀ k : Fin n, splitWalkEquiv n (a, b) (e2 (Sum.inl k)) = a k := fun k => by
    change ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin 6)).symm
      (a, oppEquiv ∘ b)) (e2.symm (e2 (Sum.inl k))) = a k
    simp
  have hr : ∀ k : Fin n, splitWalkEquiv n (a, b) (e2 (Sum.inr k)) = oppStep (b k) := fun k => by
    change ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin 6)).symm
      (a, oppEquiv ∘ b)) (e2.symm (e2 (Sum.inr k))) = oppStep (b k)
    simp [oppEquiv]
  simp_rw [hl, hr, unitStep_oppStep, Finset.sum_neg_distrib, sub_eq_add_neg]

lemma srw_two_mul_ge (n : ℕ) {f : Point → ℝ} (hf : ∀ y, 0 ≤ f y) (x₀ : Point) :
    (∑ z : Box n, (endpointMass z) ^ 2) * f x₀ ≤ (srw^[2 * n] f) x₀ := by
  classical
  rw [srw_iterate]
  have hcard_eq : Fintype.card (Walk (2 * n)) = Fintype.card (Walk n) ^ 2 := by
    have hc := Fintype.card_congr (splitWalkEquiv n).symm
    rw [hc, Fintype.card_prod, sq]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Walk n) : ℝ) ^ 2 := by
    have hp : (0 : ℝ) < Fintype.card (Walk n) := by exact_mod_cast Fintype.card_pos
    positivity
  have hsum_eq :
      (∑ w : Walk (2 * n), f (x₀ + walkSum w)) =
        ∑ ab : Walk n × Walk n, f (x₀ + (walkSum ab.1 - walkSum ab.2)) := by
    refine Fintype.sum_equiv (splitWalkEquiv n).symm _ _ (fun w => ?_)
    have h1 := walkSum_splitWalkEquiv n ((splitWalkEquiv n).symm w).1 ((splitWalkEquiv n).symm w).2
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at h1
    rw [h1]
  have hfilt :
      ∑ ab ∈ Finset.univ.filter (fun ab : Walk n × Walk n => endpoint ab.1 = endpoint ab.2),
        f (x₀ + (walkSum ab.1 - walkSum ab.2)) ≤
      ∑ ab : Walk n × Walk n, f (x₀ + (walkSum ab.1 - walkSum ab.2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hf _)
  have hfilt_const :
      ∑ ab ∈ Finset.univ.filter (fun ab : Walk n × Walk n => endpoint ab.1 = endpoint ab.2),
        f (x₀ + (walkSum ab.1 - walkSum ab.2)) =
      ((Finset.univ.filter (fun ab : Walk n × Walk n => endpoint ab.1 = endpoint ab.2)).card : ℝ) *
        f x₀ := by
    have hcongr :
        ∑ ab ∈ Finset.univ.filter (fun ab : Walk n × Walk n => endpoint ab.1 = endpoint ab.2),
          f (x₀ + (walkSum ab.1 - walkSum ab.2)) =
        ∑ _ab ∈ Finset.univ.filter (fun ab : Walk n × Walk n => endpoint ab.1 = endpoint ab.2),
          f x₀ := by
      apply Finset.sum_congr rfl
      intro ab hab
      have heq : endpoint ab.1 = endpoint ab.2 := (Finset.mem_filter.mp hab).2
      have hws : walkSum ab.1 = walkSum ab.2 := (walkSum_eq_iff_endpoint_eq ab.1 ab.2).mpr heq
      rw [hws, sub_self, add_zero]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcount :
      (Finset.univ.filter (fun ab : Walk n × Walk n => endpoint ab.1 = endpoint ab.2)).card =
        ∑ z : Box n, (Finset.univ.filter (fun a : Walk n => endpoint a = z)).card ^ 2 := by
    have hpart := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter (fun ab : Walk n × Walk n => endpoint ab.1 = endpoint ab.2))
      (Finset.univ : Finset (Box n)) (fun ab => endpoint ab.1)
    simp only [Finset.mem_univ, Finset.filter_true] at hpart
    rw [← hpart]
    apply Finset.sum_congr rfl
    intro z _
    have hset :
        (Finset.univ.filter (fun ab : Walk n × Walk n => endpoint ab.1 = endpoint ab.2)).filter
            (fun ab => endpoint ab.1 = z) =
          (Finset.univ.filter (fun a : Walk n => endpoint a = z)) ×ˢ
            (Finset.univ.filter (fun b : Walk n => endpoint b = z)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨hab, ha⟩; exact ⟨ha, hab.symm.trans ha⟩
      · rintro ⟨ha, hb⟩; exact ⟨ha.trans hb.symm, ha⟩
    rw [hset, Finset.card_product, sq]
  have hmass_eq :
      (∑ z : Box n, (endpointMass z) ^ 2) =
        ((Finset.univ.filter (fun ab : Walk n × Walk n => endpoint ab.1 = endpoint ab.2)).card : ℝ) /
          ((Fintype.card (Walk n) : ℝ) ^ 2) := by
    unfold endpointMass
    simp_rw [div_pow, ← Finset.sum_div, ← Nat.cast_pow, ← Nat.cast_sum, ← hcount]
  rw [hcard_eq, Nat.cast_pow, hsum_eq, hmass_eq, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hcard_pos.le
  rw [← hfilt_const]
  exact hfilt

end MO244828H3

theorem OMA.solution : OMA.R_mo_244828_R1.H3 := by
  intro p hp0 hp1 ⟨n, hmean⟩
  have hbounds := MO244828H3.avoid_bounds hp0 hp1
  have hanti := MO244828H3.avoid_succ_le hp0 hp1
  let u : OMA.S_mo_244828.Point → ℝ := fun x => ⨅ m : ℕ, OMA.S_mo_244828.avoid p m x
  have hu_tendsto : ∀ x, Filter.Tendsto (fun m => OMA.S_mo_244828.avoid p m x) Filter.atTop (nhds (u x)) := by
    intro x
    apply tendsto_atTop_ciInf (antitone_nat_of_succ_le fun m => hanti m x)
    exact ⟨0, by rintro _ ⟨m, rfl⟩; exact (hbounds m x).1⟩
  have hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x => by
    constructor
    · exact le_ciInf fun m => (hbounds m x).1
    · exact ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact (hbounds m x).1⟩ 0 |>.trans (hbounds 0 x).2
  have hu_fix : ∀ x, u x = MO244828H3.stepOp p (MO244828H3.zeroAtOrigin u) x := by
    intro x
    have h1 : Filter.Tendsto (fun m => OMA.S_mo_244828.avoid p (m + 1) x) Filter.atTop (nhds (u x)) :=
      (hu_tendsto x).comp (Filter.tendsto_add_atTop_nat 1)
    have hz : ∀ y, Filter.Tendsto (fun m => MO244828H3.zeroAtOrigin (OMA.S_mo_244828.avoid p m) y)
        Filter.atTop (nhds (MO244828H3.zeroAtOrigin u y)) := fun y => by
      unfold MO244828H3.zeroAtOrigin
      split_ifs
      · exact tendsto_const_nhds
      · exact hu_tendsto y
    have h2 : Filter.Tendsto (fun m => MO244828H3.stepOp p (MO244828H3.zeroAtOrigin (OMA.S_mo_244828.avoid p m)) x)
        Filter.atTop (nhds (MO244828H3.stepOp p (MO244828H3.zeroAtOrigin u) x)) := by
      unfold MO244828H3.stepOp
      apply Filter.Tendsto.div_const
      apply tendsto_finsetSum
      intro k _
      have ha := hz (x + Pi.single k 1)
      have hb := hz (x - Pi.single k 1)
      exact ((ha.add hb).const_mul ((1 - p) / 2)).add ((ha.const_mul p).mul hb)
    exact tendsto_nhds_unique h1 h2
  let v : OMA.S_mo_244828.Point → ℝ := fun x => 1 - u x
  let vt : OMA.S_mo_244828.Point → ℝ := fun y => if y = 0 then 1 else v y
  have hv_bounds : ∀ x, 0 ≤ v x ∧ v x ≤ 1 := fun x => by
    dsimp [v]; constructor <;> linarith [(hu_bounds x).1, (hu_bounds x).2]
  have hvt_bounds : ∀ y, 0 ≤ vt y ∧ vt y ≤ 1 := fun y => by
    dsimp [vt]; split_ifs; exact ⟨by norm_num, le_rfl⟩; exact hv_bounds y
  have hv_le_vt : ∀ y, v y ≤ vt y := fun y => by
    dsimp [vt]; split_ifs; exact (hv_bounds y).2; exact le_rfl
  have hv_eq : ∀ x, v x = (∑ k : Fin 3,
      ((1 + p) / 2 * (vt (x + Pi.single k 1) + vt (x - Pi.single k 1)) -
        p * vt (x + Pi.single k 1) * vt (x - Pi.single k 1))) / 3 := by
    intro x
    have hf := hu_fix x
    have h1 : ∀ y, MO244828H3.zeroAtOrigin u y = 1 - vt y := fun y => by
      dsimp [MO244828H3.zeroAtOrigin, vt, v]; split_ifs <;> ring
    dsimp [v]
    rw [hf]
    unfold MO244828H3.stepOp
    simp_rw [h1]
    simp only [Fin.sum_univ_three]
    ring
  have hv_neighbor : ∀ (x : OMA.S_mo_244828.Point) (s : Fin 6),
      (1 - p) / 6 * vt (x + MO244828H3.unitStep s) ≤ v x := by
    intro x s
    rw [hv_eq x]
    have hterm_nonneg : ∀ k : Fin 3,
        0 ≤ (1 + p) / 2 * (vt (x + Pi.single k 1) + vt (x - Pi.single k 1)) -
          p * vt (x + Pi.single k 1) * vt (x - Pi.single k 1) := fun k => by
      have ha := hvt_bounds (x + Pi.single k 1)
      have hb := hvt_bounds (x - Pi.single k 1)
      have h1 : 0 ≤ p * vt (x + Pi.single k 1) * (1 - vt (x - Pi.single k 1)) :=
        mul_nonneg (mul_nonneg hp0.le ha.1) (sub_nonneg.mpr hb.2)
      have h2 : 0 ≤ p * vt (x - Pi.single k 1) := mul_nonneg hp0.le hb.1
      have h3 : 0 ≤ (1 - p) / 2 * vt (x + Pi.single k 1) := mul_nonneg (by linarith) ha.1
      have h4 : 0 ≤ (1 - p) / 2 * vt (x - Pi.single k 1) := mul_nonneg (by linarith) hb.1
      linarith
    have hterm_left : ∀ k : Fin 3,
        (1 - p) / 2 * vt (x + Pi.single k 1) ≤
          (1 + p) / 2 * (vt (x + Pi.single k 1) + vt (x - Pi.single k 1)) -
            p * vt (x + Pi.single k 1) * vt (x - Pi.single k 1) := fun k => by
      have ha := hvt_bounds (x + Pi.single k 1)
      have hb := hvt_bounds (x - Pi.single k 1)
      have h1 : 0 ≤ p * vt (x + Pi.single k 1) * (1 - vt (x - Pi.single k 1)) :=
        mul_nonneg (mul_nonneg hp0.le ha.1) (sub_nonneg.mpr hb.2)
      have h2 : 0 ≤ p * vt (x - Pi.single k 1) := mul_nonneg hp0.le hb.1
      have h4 : 0 ≤ (1 - p) / 2 * vt (x - Pi.single k 1) := mul_nonneg (by linarith) hb.1
      linarith
    have hterm_right : ∀ k : Fin 3,
        (1 - p) / 2 * vt (x - Pi.single k 1) ≤
          (1 + p) / 2 * (vt (x + Pi.single k 1) + vt (x - Pi.single k 1)) -
            p * vt (x + Pi.single k 1) * vt (x - Pi.single k 1) := fun k => by
      have ha := hvt_bounds (x + Pi.single k 1)
      have hb := hvt_bounds (x - Pi.single k 1)
      have h1 : 0 ≤ p * vt (x + Pi.single k 1) * (1 - vt (x - Pi.single k 1)) :=
        mul_nonneg (mul_nonneg hp0.le ha.1) (sub_nonneg.mpr hb.2)
      have h2 : 0 ≤ p * vt (x - Pi.single k 1) := mul_nonneg hp0.le hb.1
      have h3 : 0 ≤ (1 - p) / 2 * vt (x + Pi.single k 1) := mul_nonneg (by linarith) ha.1
      linarith
    rw [Fin.sum_univ_three]
    have h0 := MO244828H3.unitStep_even 0
    have h1 := MO244828H3.unitStep_odd 0
    have h2 := MO244828H3.unitStep_even 1
    have h3 := MO244828H3.unitStep_odd 1
    have h4 := MO244828H3.unitStep_even 2
    have h5 := MO244828H3.unitStep_odd 2
    fin_cases s <;> dsimp
    · rw [show MO244828H3.unitStep 0 = Pi.single 0 1 from h0]
      linarith [hterm_left 0, hterm_nonneg 1, hterm_nonneg 2]
    · rw [show MO244828H3.unitStep 1 = -Pi.single 0 1 from h1, ← sub_eq_add_neg]
      linarith [hterm_right 0, hterm_nonneg 1, hterm_nonneg 2]
    · rw [show MO244828H3.unitStep 2 = Pi.single 1 1 from h2]
      linarith [hterm_nonneg 0, hterm_left 1, hterm_nonneg 2]
    · rw [show MO244828H3.unitStep 3 = -Pi.single 1 1 from h3, ← sub_eq_add_neg]
      linarith [hterm_nonneg 0, hterm_right 1, hterm_nonneg 2]
    · rw [show MO244828H3.unitStep 4 = Pi.single 2 1 from h4]
      linarith [hterm_nonneg 0, hterm_nonneg 1, hterm_left 2]
    · rw [show MO244828H3.unitStep 5 = -Pi.single 2 1 from h5, ← sub_eq_add_neg]
      linarith [hterm_nonneg 0, hterm_nonneg 1, hterm_right 2]
  have hc_pos : 0 < (1 - p) / 6 := by linarith
  have hc_le_one : (1 - p) / 6 ≤ 1 := by linarith
  have hvt_dist : ∀ (m : ℕ) (x y : OMA.S_mo_244828.Point),
      MO244828H3.l1Dist x y ≤ m → ((1 - p) / 6) ^ m * vt y ≤ vt x := by
    intro m
    induction m with
    | zero =>
      intro x y hle
      have hxy : x = y := MO244828H3.l1Dist_eq_zero (Nat.le_zero.mp hle)
      subst hxy
      simp
    | succ m ih =>
      intro x y hle
      by_cases hxy : x = y
      · subst hxy
        have hpow : ((1 - p) / 6) ^ (m + 1) ≤ 1 := pow_le_one₀ hc_pos.le hc_le_one
        nlinarith [(hvt_bounds x).1]
      · obtain ⟨s, hs⟩ := MO244828H3.exists_step_closer hxy
        have hle' : MO244828H3.l1Dist (x + MO244828H3.unitStep s) y ≤ m := by omega
        have h1 := ih (x + MO244828H3.unitStep s) y hle'
        have h2 := hv_neighbor x s
        have h3 := hv_le_vt x
        rw [pow_succ']
        nlinarith
  have hv_pos : ∀ x, 0 < v x := fun x => by
    have h1 := hv_neighbor x 0
    have h2 := hvt_dist (MO244828H3.l1Dist (x + MO244828H3.unitStep 0) 0)
      (x + MO244828H3.unitStep 0) 0 le_rfl
    have hvt0 : vt 0 = 1 := by simp [vt]
    rw [hvt0, mul_one] at h2
    have hpow : 0 < ((1 - p) / 6) ^ MO244828H3.l1Dist (x + MO244828H3.unitStep 0) 0 :=
      pow_pos hc_pos _
    nlinarith
  let S : ℝ := ∑ z : OMA.S_mo_244828.Box n, (OMA.S_mo_244828.endpointMass z) ^ 2
  have hmean' : 1 < (1 + p) ^ (2 * n) * S := hmean
  have hcont : Continuous (fun ε : ℝ => (1 + p - p * ε) ^ (2 * n) * S) := by fun_prop
  have hev : ∀ᶠ ε in nhds (0 : ℝ), 1 < (1 + p - p * ε) ^ (2 * n) * S := by
    have h0 : (1 + p - p * (0 : ℝ)) ^ (2 * n) * S ∈ Set.Ioi (1 : ℝ) := by
      simpa using hmean'
    exact hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_spec⟩ := hev
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_mean : 1 < (1 + p - p * ε) ^ (2 * n) * S := by
    apply hδ_spec
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let lam : ℝ := 1 + p - p * ε
  have hlam0 : 0 < lam := by dsimp [lam]; nlinarith
  have hv_lin : ∀ x, (∀ s : Fin 6, vt (x + MO244828H3.unitStep s) ≤ ε) →
      lam * MO244828H3.srw vt x ≤ v x := by
    intro x hball
    rw [hv_eq x, MO244828H3.srw_eq_sum_fin3]
    have hterm : ∀ k : Fin 3,
        lam / 2 * (vt (x + Pi.single k 1) + vt (x - Pi.single k 1)) ≤
          (1 + p) / 2 * (vt (x + Pi.single k 1) + vt (x - Pi.single k 1)) -
            p * vt (x + Pi.single k 1) * vt (x - Pi.single k 1) := fun k => by
      have ha0 := (hvt_bounds (x + Pi.single k 1)).1
      have hb0 := (hvt_bounds (x - Pi.single k 1)).1
      have ha1 : vt (x + Pi.single k 1) ≤ ε := by
        simpa [MO244828H3.unitStep_even] using hball ⟨2 * k.val, by omega⟩
      have hb1 : vt (x - Pi.single k 1) ≤ ε := by
        simpa [MO244828H3.unitStep_odd, sub_eq_add_neg] using hball ⟨2 * k.val + 1, by omega⟩
      dsimp [lam]
      have h1 : 0 ≤ p * (ε - vt (x + Pi.single k 1)) * vt (x - Pi.single k 1) :=
        mul_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr ha1)) hb0
      have h2 : 0 ≤ p * vt (x + Pi.single k 1) * (ε - vt (x - Pi.single k 1)) :=
        mul_nonneg (mul_nonneg hp0.le ha0) (sub_nonneg.mpr hb1)
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hterm k
    rw [← Finset.mul_sum] at hsum
    linarith
  have hex_big : ∀ x₀ : OMA.S_mo_244828.Point,
      ∃ y : OMA.S_mo_244828.Point, MO244828H3.l1Dist x₀ y ≤ 2 * n ∧ ε < vt y := by
    intro x₀
    by_contra hno
    push Not at hno
    have hiter : ∀ (t : ℕ) (y : OMA.S_mo_244828.Point),
        MO244828H3.l1Dist x₀ y + t ≤ 2 * n →
        lam ^ t * (MO244828H3.srw^[t] vt) y ≤ vt y := by
      intro t
      induction t with
      | zero =>
        intro y _; simp
      | succ t ih =>
        intro y hy
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        have hstep : ∀ s : Fin 6,
            lam ^ t * (MO244828H3.srw^[t] vt) (y + MO244828H3.unitStep s) ≤
              vt (y + MO244828H3.unitStep s) := fun s => by
          apply ih
          have hd := MO244828H3.l1Dist_add_unitStep x₀ y s
          omega
        have hball : ∀ s : Fin 6, vt (y + MO244828H3.unitStep s) ≤ ε := fun s => by
          apply hno
          have hd := MO244828H3.l1Dist_add_unitStep x₀ y s
          omega
        have hsrw_step : MO244828H3.srw (fun z => lam ^ t * (MO244828H3.srw^[t] vt) z) y ≤
            MO244828H3.srw vt y := by
          unfold MO244828H3.srw
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact Finset.sum_le_sum fun s _ => hstep s
        calc
          lam * (lam ^ t * (MO244828H3.srw (MO244828H3.srw^[t] vt) y))
            = lam * MO244828H3.srw (fun z => lam ^ t * (MO244828H3.srw^[t] vt) z) y := by
              rw [MO244828H3.srw_const_mul]
          _ ≤ lam * MO244828H3.srw vt y :=
              mul_le_mul_of_nonneg_left hsrw_step hlam0.le
          _ ≤ v y := hv_lin y hball
          _ ≤ vt y := hv_le_vt y
    have h2n := hiter (2 * n) x₀ (by simp [MO244828H3.l1Dist_self])
    have hsrw_lb := MO244828H3.srw_two_mul_ge n (fun y => (hvt_bounds y).1) x₀
    have hvt_x0_pos : 0 < vt x₀ := lt_of_lt_of_le (hv_pos x₀) (hv_le_vt x₀)
    have hcomb : lam ^ (2 * n) * S * vt x₀ ≤ vt x₀ := by
      have hmul := mul_le_mul_of_nonneg_left hsrw_lb (pow_nonneg hlam0.le (2 * n))
      linarith
    nlinarith
  let η : ℝ := min (((1 - p) / 6) ^ 2) (((1 - p) / 6) ^ (2 * n) * ε)
  have hη_pos : 0 < η := lt_min (pow_pos hc_pos 2) (mul_pos (pow_pos hc_pos (2 * n)) hε0)
  have hv_unif : ∀ x₀ : OMA.S_mo_244828.Point, η ≤ v x₀ := fun x₀ => by
    by_cases hx0 : x₀ = 0
    · subst hx0
      have h1 := hv_neighbor 0 0
      have h2 := hv_neighbor (0 + MO244828H3.unitStep 0) (MO244828H3.oppStep 0)
      have hback : (0 : OMA.S_mo_244828.Point) + MO244828H3.unitStep 0 +
          MO244828H3.unitStep (MO244828H3.oppStep 0) = 0 := by
        rw [MO244828H3.unitStep_oppStep]; simp
      rw [hback] at h2
      have hvt0 : vt 0 = 1 := by simp [vt]
      rw [hvt0, mul_one] at h2
      have h3 := hv_le_vt (0 + MO244828H3.unitStep 0)
      have hmin : η ≤ ((1 - p) / 6) ^ 2 := min_le_left _ _
      nlinarith
    · obtain ⟨y, hy_dist, hy_big⟩ := hex_big x₀
      have h1 := hvt_dist (2 * n) x₀ y hy_dist
      have hv_eq_vt : v x₀ = vt x₀ := by simp [vt, hx0]
      have hmin : η ≤ ((1 - p) / 6) ^ (2 * n) * ε := min_le_right _ _
      have hpow_pos : 0 < ((1 - p) / 6) ^ (2 * n) := pow_pos hc_pos _
      rw [hv_eq_vt]
      nlinarith
  let M : ℝ := ⨆ x : OMA.S_mo_244828.Point, u x
  have hbdd : BddAbove (Set.range u) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (hu_bounds x).2⟩
  have hM_nonneg : 0 ≤ M := le_trans (hu_bounds 0).1 (le_ciSup hbdd 0)
  have hM_le : M ≤ 1 - η := ciSup_le fun x => by
    have := hv_unif x
    dsimp [v] at this
    linarith
  have hM_quad : M ≤ (1 - p) * M + p * M ^ 2 := by
    apply ciSup_le
    intro x
    rw [hu_fix x]
    calc
      MO244828H3.stepOp p (MO244828H3.zeroAtOrigin u) x
        ≤ MO244828H3.stepOp p (fun _ => M) x := by
          apply MO244828H3.stepOp_mono hp0 hp1
          · intro y; unfold MO244828H3.zeroAtOrigin; split_ifs; exact le_rfl; exact (hu_bounds y).1
          · intro _; exact hM_nonneg
          · intro y; unfold MO244828H3.zeroAtOrigin; split_ifs; exact hM_nonneg; exact le_ciSup hbdd y
      _ = (1 - p) * M + p * M ^ 2 := MO244828H3.stepOp_const p M x
  have hM_zero : M = 0 := by
    by_contra hne
    have hMpos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hne)
    have hprod : 0 < p * M * (1 - M) := mul_pos (mul_pos hp0 hMpos) (by linarith)
    nlinarith
  have hu0 : u 0 = 0 := by
    have hle : u 0 ≤ M := le_ciSup hbdd 0
    linarith [(hu_bounds 0).1, hM_zero]
  simpa [hu0] using hu_tendsto 0
