import OMAStatements.S_mo_273710
namespace W273710
open scoped ENNReal
open Filter Topology

def c1 : ℕ → ℕ := fun n => 2 * n + 1
def c2 : ℕ → ℕ := fun n => 2 * n + 2

lemma c1_inj : Function.Injective c1 := fun a b h => by
  simp only [c1] at h; omega

lemma c2_inj : Function.Injective c2 := fun a b h => by
  simp only [c2] at h; omega

/-- parent part -/
def par (f : ℕ → ℂ) : ℕ → ℂ := fun n => if n = 0 then 0 else f ((n - 1) / 2)

def op (f : ℕ → ℂ) : ℕ → ℂ := fun n => f (c1 n) + f (c2 n) + par f n

lemma par_eq (f : ℕ → ℂ) : par f = Function.extend c1 f 0 + Function.extend c2 f 0 := by
  funext n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 : ¬ ∃ a, c1 a = 0 := by rintro ⟨a, ha⟩; simp only [c1] at ha; omega
      have h2 : ¬ ∃ a, c2 a = 0 := by rintro ⟨a, ha⟩; simp only [c2] at ha; omega
      show (if (0 : ℕ) = 0 then (0 : ℂ) else f ((0 - 1) / 2)) =
        Function.extend c1 f 0 0 + Function.extend c2 f 0 0
      rw [Function.extend_apply' _ _ _ h1, Function.extend_apply' _ _ _ h2]
      simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 : ¬ ∃ a, c1 a = 2 * (j + 1) := by rintro ⟨a, ha⟩; simp only [c1] at ha; omega
      have h2 : 2 * (j + 1) = c2 j := by simp only [c2]; ring
      have h3 : (2 * (j + 1) - 1) / 2 = j := by omega
      have h4 : 2 * (j + 1) ≠ 0 := by omega
      simp only [par, Pi.add_apply, Function.extend_apply' _ _ _ h1, h3, if_neg h4]
      rw [h2, c2_inj.extend_apply]
      simp
  · have h1 : ¬ ∃ a, c2 a = 2 * k + 1 := by rintro ⟨a, ha⟩; simp only [c2] at ha; omega
    have h2 : 2 * k + 1 = c1 k := rfl
    have h3 : (2 * k + 1 - 1) / 2 = k := by omega
    have h4 : 2 * k + 1 ≠ 0 := by omega
    simp only [par, Pi.add_apply, Function.extend_apply' _ _ _ h1, h3, if_neg h4]
    rw [h2, c1_inj.extend_apply]
    simp

lemma mem_comp {c : ℕ → ℕ} (hc : Function.Injective c) {f : ℕ → ℂ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hf : Memℓp f p) : Memℓp (f ∘ c) p := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · rw [memℓp_infty_iff] at hf ⊢
    exact hf.mono (Set.range_comp_subset_range c (fun i => ‖f i‖))
  · have h0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
    rw [memℓp_gen_iff h0] at hf ⊢
    exact hf.comp_injective hc

lemma mem_ext {c : ℕ → ℕ} (hc : Function.Injective c) {f : ℕ → ℂ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hf : Memℓp f p) : Memℓp (Function.extend c f 0) p := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · rw [memℓp_infty_iff] at hf ⊢
    obtain ⟨C, hC⟩ := hf
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases h : ∃ k, c k = m
    · obtain ⟨k, rfl⟩ := h
      show ‖Function.extend c f 0 (c k)‖ ≤ _
      rw [hc.extend_apply]
      exact (hC ⟨k, rfl⟩).trans (le_max_left _ _)
    · show ‖Function.extend c f 0 m‖ ≤ _
      rw [Function.extend_apply' _ _ _ h]
      simp
  · have h0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
    rw [memℓp_gen_iff h0] at hf ⊢
    refine (hc.summable_iff ?_).mp ?_
    · intro x hx
      have h : ¬ ∃ k, c k = x := fun ⟨k, hk⟩ => hx ⟨k, hk⟩
      rw [Function.extend_apply' _ _ _ h]
      simp [Real.zero_rpow h0.ne']
    · have e : ((fun i => ‖Function.extend c f 0 i‖ ^ p.toReal) ∘ c) =
          fun i => ‖f i‖ ^ p.toReal := by
        funext i
        simp [Function.comp, hc.extend_apply]
      rw [e]; exact hf

lemma mem_op {f : ℕ → ℂ} {p : ℝ≥0∞} (hp : p ≠ 0) (hf : Memℓp f p) : Memℓp (op f) p := by
  have e : op f = (f ∘ c1 + f ∘ c2) + (Function.extend c1 f 0 + Function.extend c2 f 0) := by
    rw [← par_eq]; rfl
  rw [e]
  exact ((mem_comp c1_inj hp hf).add (mem_comp c2_inj hp hf)).add
    ((mem_ext c1_inj hp hf).add (mem_ext c2_inj hp hf))

lemma op_add (f g : ℕ → ℂ) : op (f + g) = op f + op g := by
  funext n
  simp only [op, par, Pi.add_apply]
  split_ifs <;> ring

lemma op_smul (a : ℂ) (f : ℕ → ℂ) : op (a • f) = a • op f := by
  funext n
  simp only [op, par, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma ne_zero_of_fact (p : ℝ≥0∞) [h : Fact (1 ≤ p)] : p ≠ 0 := by
  intro h0
  have := h.out
  rw [h0] at this
  simp at this

noncomputable def TL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ => ℂ) p →ₗ[ℂ] lp (fun _ : ℕ => ℂ) p where
  toFun f := ⟨op (f : ℕ → ℂ), mem_op (ne_zero_of_fact p) (lp.memℓp f)⟩
  map_add' f g := by
    apply Subtype.ext
    show op ((f + g : lp (fun _ : ℕ => ℂ) p) : ℕ → ℂ) = op (f : ℕ → ℂ) + op (g : ℕ → ℂ)
    rw [lp.coeFn_add, op_add]
  map_smul' a f := by
    apply Subtype.ext
    show op ((a • f : lp (fun _ : ℕ => ℂ) p) : ℕ → ℂ) = a • op (f : ℕ → ℂ)
    rw [lp.coeFn_smul, op_smul]

lemma TL_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lp (fun _ : ℕ => ℂ) p) (n : ℕ) :
    TL p f n = op (f : ℕ → ℂ) n := rfl

lemma eval_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : ℕ → lp (fun _ : ℕ => ℂ) p)
    (x : lp (fun _ : ℕ => ℂ) p) (h : Tendsto u atTop (𝓝 x)) (i : ℕ) :
    Tendsto (fun k => u k i) atTop (𝓝 (x i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h
  have := lp.norm_apply_le_norm (ne_zero_of_fact p) (u k - x) i
  simpa using this

lemma TL_cont (p : ℝ≥0∞) [Fact (1 ≤ p)] : Continuous (TL p) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hu hy
  apply lp.ext
  funext n
  have h1 := eval_tendsto p _ y hy n
  have e1 := eval_tendsto p u x hu
  have h2 : Tendsto (fun k => (TL p ∘ u) k n) atTop (𝓝 (TL p x n)) := by
    simp only [Function.comp, TL_apply, op, par]
    refine ((e1 _).add (e1 _)).add ?_
    split_ifs
    · exact tendsto_const_nhds
    · exact e1 _
  exact tendsto_nhds_unique h1 h2

noncomputable def T (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  ⟨TL p, TL_cont p⟩

lemma T_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lp (fun _ : ℕ => ℂ) p) (n : ℕ) :
    T p f n = op (f : ℕ → ℂ) n := rfl

/-- Hölder-type summability. -/
lemma hold {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1) {a b : ℕ → ℂ}
    (ha : Memℓp a p) (hb : Memℓp b q) : Summable (fun n => a n * b n) := by
  have hp0 : p ≠ 0 := fun h => by rw [h] at hp; simp at hp
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [memℓp_gen_iff hpr] at ha
  rcases eq_or_ne q ∞ with rfl | hq
  · have hp1 : p = 1 := by
      have : p⁻¹ = 1 := by simpa using hpq
      exact ENNReal.inv_eq_one.mp this
    subst hp1
    rw [memℓp_infty_iff] at hb
    obtain ⟨C, hC⟩ := hb
    have ha' : Summable (fun n => ‖a n‖) := by simpa using ha
    refine Summable.of_norm_bounded (ha'.mul_right C) (fun n => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) (norm_nonneg _)
  · have hq0 : q ≠ 0 := by
      intro h
      rw [h] at hpq
      simp at hpq
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    rw [memℓp_gen_iff hqr] at hb
    have hreal : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
      have h := congrArg ENNReal.toReal hpq
      rw [ENNReal.toReal_add (by simpa using hp0) (by simpa using hq0), ENNReal.toReal_inv,
        ENNReal.toReal_inv] at h
      simpa using h
    have hp1 : 1 < p.toReal := by
      have hqpos : 0 < q.toReal⁻¹ := inv_pos.mpr hqr
      have h1 : p.toReal⁻¹ < 1 := by linarith
      by_contra hcon
      have h2 : p.toReal ≤ 1 := not_lt.mp hcon
      have h3 : 1 ≤ p.toReal⁻¹ := (one_le_inv₀ hpr).mpr h2
      linarith
    have hconj : p.toReal.HolderConjugate q.toReal := Real.holderConjugate_iff.mpr ⟨hp1, hreal⟩
    refine Summable.of_norm_bounded ((ha.div_const p.toReal).add (hb.div_const q.toReal))
      (fun n => ?_)
    rw [norm_mul]
    exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hconj

lemma q_ne_zero {p q : ℝ≥0∞} (hpq : p⁻¹ + q⁻¹ = 1) : q ≠ 0 := by
  intro h
  rw [h] at hpq
  simp at hpq

lemma sym_one {c : ℕ → ℕ} (hc : Function.Injective c) (f g : ℕ → ℂ) :
    ∑' n, f (c n) * g n = ∑' k, f k * Function.extend c g 0 k := by
  have h := hc.tsum_eq (f := fun k => f k * Function.extend c g 0 k) (by
    intro k hk
    by_contra hcon
    have h' : ¬ ∃ a, c a = k := fun ⟨a, ha⟩ => hcon ⟨a, ha⟩
    simp [Function.extend_apply' _ _ _ h'] at hk)
  rw [← h]
  congr 1
  funext n
  rw [hc.extend_apply]

noncomputable def dep (m : ℕ) : ℕ := Nat.log 2 (m + 1)

lemma dep_c1 (m : ℕ) : dep (c1 m) = dep m + 1 := by
  simp only [dep, c1]
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
  congr 2
  omega

lemma dep_c2 (m : ℕ) : dep (c2 m) = dep m + 1 := by
  simp only [dep, c2]
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
  congr 2
  omega

noncomputable def fe (e : ℕ) : ℂ := (2 / 3) * Complex.I ^ e + (1 / 3) * (-Complex.I / 2) ^ e

noncomputable def F : ℕ → ℂ := fun m => fe (dep m)

lemma fe_rec (e : ℕ) : 2 * fe (e + 2) + fe e = Complex.I * fe (e + 1) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [fe, pow_succ]
  linear_combination ((2 / 3) * Complex.I ^ e + (1 / 3) * (-Complex.I / 2) ^ e) * hI

lemma fe_norm (e : ℕ) : ‖fe e‖ ≤ 1 := by
  have h1 : ‖(2 / 3 : ℂ) * Complex.I ^ e‖ = 2 / 3 := by
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow]; norm_num
  have h2 : ‖(1 / 3 : ℂ) * (-Complex.I / 2) ^ e‖ ≤ 1 / 3 := by
    rw [norm_mul, norm_pow]
    have : ‖-Complex.I / 2‖ = 1 / 2 := by
      rw [norm_div, norm_neg, Complex.norm_I]; norm_num
    rw [this]
    have h3 : ((1 : ℝ) / 2) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    rw [h4]
    nlinarith
  calc ‖fe e‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ 1 := by rw [h1]; linarith

lemma F_mem : Memℓp F ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact fe_norm _

lemma op_F (m : ℕ) : op F m = Complex.I * F m := by
  simp only [op, par, F]
  rw [dep_c1, dep_c2]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : dep 0 = 0 := by simp [dep]
    simp only [h0, if_true]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    simp only [fe, pow_succ, pow_zero]
    ring
  · rw [if_neg (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, m = c1 j ∨ m = c2 j := by
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · exact ⟨k - 1, Or.inr (by simp only [c2]; omega)⟩
      · exact ⟨k, Or.inl rfl⟩
    have hpar : (m - 1) / 2 = j := by
      rcases hj with rfl | rfl <;> simp only [c1, c2] <;> omega
    have hd : dep m = dep j + 1 := by
      rcases hj with rfl | rfl
      · exact dep_c1 j
      · exact dep_c2 j
    rw [hpar, hd]
    have := fe_rec (dep j)
    linear_combination this

end W273710

open scoped ENNReal in
open W273710 Filter Topology OMA.S_mo_273710 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273710.main) := by
  intro hmain
  have hS : ∀ (f : lp (fun _ : ℕ => ℂ) ∞) (n : ℕ), T ∞ f n = op (f : ℕ → ℂ) n := fun f n => rfl
  have H := hmain (T ∞) ?_ ?_ ?_ ?_ ∞ (by simp) (T ∞) (fun f g hfg n => by
    have : g = f := lp.ext (funext hfg)
    rw [this]) Complex.I ?_
  · simp at H
  · intro p hp f hf
    have hp0 : p ≠ 0 := fun h => by rw [h] at hp; simp at hp
    have e : ((T ∞ f : lp (fun _ : ℕ => ℂ) ∞) : ℕ → ℂ) = op (f : ℕ → ℂ) := rfl
    rw [e]
    exact mem_op hp0 hf
  · intro p _
    refine ⟨T p, fun f g hfg n => ?_⟩
    rw [T_apply, hS]
    have : (g : ℕ → ℂ) = (f : ℕ → ℂ) := funext hfg
    rw [this]
  · intro p q hp hpt hpq f g hf hg
    have hp0 : p ≠ 0 := fun h => by rw [h] at hp; simp at hp
    have hq0 : q ≠ 0 := q_ne_zero hpq
    have hqp : q⁻¹ + p⁻¹ = 1 := by rw [add_comm]; exact hpq
    simp only [hS]
    -- summabilities
    have s1 := hold hp hpt hpq (mem_comp c1_inj hp0 hf) hg
    have s2 := hold hp hpt hpq (mem_comp c2_inj hp0 hf) hg
    have s3 := hold hp hpt hpq (mem_ext c1_inj hp0 hf) hg
    have s4 := hold hp hpt hpq (mem_ext c2_inj hp0 hf) hg
    have t1 := hold hp hpt hpq hf (mem_comp c1_inj hq0 hg)
    have t2 := hold hp hpt hpq hf (mem_comp c2_inj hq0 hg)
    have t3 := hold hp hpt hpq hf (mem_ext c1_inj hq0 hg)
    have t4 := hold hp hpt hpq hf (mem_ext c2_inj hq0 hg)
    have eL : (fun n => op (f : ℕ → ℂ) n * g n) = fun n =>
        ((f ∘ c1) n * g n + (f ∘ c2) n * g n) +
        (Function.extend c1 (f : ℕ → ℂ) 0 n * g n + Function.extend c2 (f : ℕ → ℂ) 0 n * g n) := by
      funext n
      have := congrFun (par_eq (f : ℕ → ℂ)) n
      simp only [op, Function.comp, this, Pi.add_apply]
      ring
    have eR : (fun n => f n * op (g : ℕ → ℂ) n) = fun n =>
        (f n * (g ∘ c1) n + f n * (g ∘ c2) n) +
        (f n * Function.extend c1 (g : ℕ → ℂ) 0 n + f n * Function.extend c2 (g : ℕ → ℂ) 0 n) := by
      funext n
      have := congrFun (par_eq (g : ℕ → ℂ)) n
      simp only [op, Function.comp, this, Pi.add_apply]
      ring
    rw [eL, eR, (s1.add s2).tsum_add (s3.add s4), s1.tsum_add s2, s3.tsum_add s4,
      (t1.add t2).tsum_add (t3.add t4), t1.tsum_add t2, t3.tsum_add t4]
    have a1 := sym_one c1_inj (f : ℕ → ℂ) (g : ℕ → ℂ)
    have a2 := sym_one c2_inj (f : ℕ → ℂ) (g : ℕ → ℂ)
    have b1 := sym_one c1_inj (g : ℕ → ℂ) (f : ℕ → ℂ)
    have b2 := sym_one c2_inj (g : ℕ → ℂ) (f : ℕ → ℂ)
    simp only [Function.comp]
    simp only [mul_comm] at b1 b2 ⊢
    simp only [mul_comm] at a1 a2
    rw [a1, a2, ← b1, ← b2]
    ring
  · intro f g hfg n
    rw [hS, hS]
    simp only [op, par, hfg, map_add]
    split_ifs <;> simp
  · -- I is in the spectrum
    rw [spectrum.mem_iff]
    intro hu
    let FF : lp (fun _ : ℕ => ℂ) ∞ := ⟨F, F_mem⟩
    have hFF : (algebraMap ℂ (lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞) Complex.I - T ∞) FF
        = 0 := by
      apply lp.ext
      funext m
      show Complex.I • F m - op F m = 0
      rw [op_F, smul_eq_mul, sub_self]
    obtain ⟨u, hu'⟩ := hu
    have h1 : FF = 0 := by
      have := congrArg (fun A => (↑u⁻¹ : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞) A) hFF
      rw [← hu'] at this
      simpa [← ContinuousLinearMap.mul_apply] using this
    have h2 : F 0 = 0 := congrFun (congrArg (fun x : lp (fun _ : ℕ => ℂ) ∞ => (x : ℕ → ℂ)) h1) 0
    have h3 : F 0 = 1 := by simp [F, dep, fe]; norm_num
    rw [h3] at h2
    exact one_ne_zero h2
