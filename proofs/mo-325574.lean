import OMAStatements.S_mo_325574
open OMA.S_mo_325574
open Filter
open scoped Topology
namespace OMAAux_S_mo_325574
open Filter
open scoped Topology
noncomputable def fa (s x : ℝ) : ℝ := x + (1 + s * Real.sin (2 * Real.pi * x)) / (4 * Real.pi)

lemma fa_deriv (s x : ℝ) : HasDerivAt (fa s) (1 + s * Real.cos (2 * Real.pi * x) / 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have h2 := (hasDerivAt_id x).add (((h1.sin.const_mul s).const_add 1).div_const (4 * Real.pi))
  refine h2.congr_deriv ?_
  have := Real.pi_ne_zero
  field_simp
  ring

lemma fa_mono (s : ℝ) (hs : |s| = 1) : StrictMono (fa s) := by
  refine strictMono_of_deriv_pos (fun x => ?_)
  rw [(fa_deriv s x).deriv]
  have h : |s * Real.cos (2 * Real.pi * x)| ≤ 1 := by
    rw [abs_mul, hs, one_mul]; exact Real.abs_cos_le_one _
  have := (abs_le.mp h).1
  linarith

lemma fa_add (s x : ℝ) : fa s (x + 1) = fa s x + 1 := by
  unfold fa
  rw [mul_add, mul_one, Real.sin_add_two_pi]
  ring

lemma fa_ge (s : ℝ) (hs : |s| = 1) (x : ℝ) : x ≤ fa s x := by
  unfold fa
  have h : |s * Real.sin (2 * Real.pi * x)| ≤ 1 := by
    rw [abs_mul, hs, one_mul]; exact Real.abs_sin_le_one _
  have := (abs_le.mp h).1
  have h2 : 0 ≤ (1 + s * Real.sin (2 * Real.pi * x)) / (4 * Real.pi) :=
    div_nonneg (by linarith) (by positivity)
  linarith

lemma fa_surj (s : ℝ) (hs : |s| = 1) : Function.Surjective (fa s) := by
  have hc : Continuous (fa s) := continuous_iff_continuousAt.mpr
    (fun x => (fa_deriv s x).continuousAt)
  intro y
  have hle : ∀ x, fa s x ≤ x + 1 := by
    intro x
    unfold fa
    have h : |s * Real.sin (2 * Real.pi * x)| ≤ 1 := by
      rw [abs_mul, hs, one_mul]; exact Real.abs_sin_le_one _
    have := (abs_le.mp h).2
    have h2 : (1 + s * Real.sin (2 * Real.pi * x)) / (4 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Real.two_le_pi
      linarith
    linarith
  have h1 : fa s (y - 1) ≤ y := by
    have := hle (y - 1); linarith
  have h2 : y ≤ fa s y := fa_ge s hs y
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show y - 1 ≤ y by linarith) hc.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx⟩

noncomputable def pa (s : ℝ) (hs : |s| = 1) : Equiv.Perm ℝ :=
  Equiv.ofBijective (fa s) ⟨(fa_mono s hs).injective, fa_surj s hs⟩

def good : Subgroup (Equiv.Perm ℝ) where
  carrier := {σ | StrictMono σ ∧ ∀ x, σ (x + 1) = σ x + 1}
  one_mem' := ⟨strictMono_id, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨ha.comp hb, fun x => by simp [hb', ha']⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · apply ha.lt_iff_lt.mp
      simpa using h
    · apply a.injective
      rw [ha']
      simp

lemma good_defect (σ τ : Equiv.Perm ℝ) (hσ : σ ∈ good) (hτ : τ ∈ good) :
    |σ (τ 0) - (σ 0 + τ 0)| ≤ 1 := by
  obtain ⟨hm, hp⟩ := hσ
  have hint : ∀ (n : ℤ) (x : ℝ), σ (x + n) = σ x + n := by
    intro n x
    have hper : Function.Periodic (fun x => σ x - x) 1 := fun x => by
      show σ (x + 1) - (x + 1) = σ x - x
      rw [hp]; ring
    have := hper.int_mul n x
    simp only [mul_one] at this
    linarith
  set y := τ 0
  have h1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h2 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
  have a1 : σ (0 + (⌊y⌋ : ℝ)) ≤ σ y := hm.monotone (by simpa using h1)
  have a2 : σ y ≤ σ (0 + ((⌊y⌋ + 1 : ℤ) : ℝ)) := hm.monotone (by push_cast; linarith)
  rw [hint] at a1 a2
  push_cast at a2
  rw [abs_le]
  constructor <;> linarith
theorem main_aux : ¬ (∀ (Γ : Type) (G : ℕ → Type) [AddGroup Γ] [∀ n, AddGroup (G n)]
      [∀ n, MetricSpace (G n)],
      (∀ n (a x y : G n), dist (a + x) (a + y) = dist x y) →
      (∀ n (a x y : G n), dist (x + a) (y + a) = dist x y) →
      (∀ φ : ∀ n, Γ → G n,
        (∀ x y, Tendsto (fun n => dist (φ n (x + y)) (φ n x + φ n y)) atTop (𝓝 0)) →
        ∃ ψ : ∀ n, Γ →+ G n, ∀ x,
          Tendsto (fun n => dist (ψ n x) (φ n x)) atTop (𝓝 0)) →
      ∀ φ : ∀ n, Γ → G n,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y,
          dist (φ n (x + y)) (φ n x + φ n y) < ε) →
        ∃ ψ : ∀ n, Γ →+ G n, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ x, dist (ψ n x) (φ n x) < ε) := by
  intro H
  have hs1 : |(1:ℝ)| = 1 := abs_one
  have hs2 : |(-1:ℝ)| = 1 := by simp
  let gen : Bool → Equiv.Perm ℝ := fun i => cond i (pa 1 hs1) (pa (-1) hs2)
  let ρ : FreeGroup Bool →* Equiv.Perm ℝ := FreeGroup.lift gen
  have hgen : ∀ i, gen i ∈ good := by
    intro i
    cases i
    · exact ⟨fa_mono _ hs2, fa_add _⟩
    · exact ⟨fa_mono _ hs1, fa_add _⟩
  have hρ : ∀ g, ρ g ∈ good := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact one_mem _
    | of x => simp only [ρ, FreeGroup.lift_apply_of]; exact hgen x
    | inv_of x ih => rw [map_inv]; exact inv_mem ih
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  let q : Additive (FreeGroup Bool) → ℝ := fun g => ρ (Additive.toMul g) 0
  have main := H (Additive (FreeGroup Bool)) (fun _ => ℝ)
    (fun _ a x y => dist_add_left a x y) (fun _ a x y => dist_add_right x y a) ?_
    (fun n g => q g / n) ?_
  · obtain ⟨ψ, hψ⟩ := main
    obtain ⟨n, hn, hn1⟩ := ((hψ 1 one_pos).and (eventually_ge_atTop 1)).exists
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    let h : Additive (FreeGroup Bool) → ℝ := fun g => (n:ℝ) * ψ n g
    have hclose : ∀ g, |h g - q g| < n := by
      intro g
      have := hn g
      rw [Real.dist_eq] at this
      have e : h g - q g = (n:ℝ) * (ψ n g - q g / n) := by
        simp only [h]; field_simp
      rw [e, abs_mul, abs_of_pos hn0]
      calc (n:ℝ) * |ψ n g - q g / n| < n * 1 := mul_lt_mul_of_pos_left this hn0
        _ = n := mul_one _
    have hpow : ∀ (g : FreeGroup Bool) (k : ℕ),
        h (Additive.ofMul (g ^ k)) = k * h (Additive.ofMul g) := by
      intro g k
      simp only [h, ofMul_pow, map_nsmul, nsmul_eq_mul]
      ring
    have hq : ∀ (g : FreeGroup Bool) (k : ℕ), q (Additive.ofMul (g ^ k)) = (ρ g)^[k] 0 := by
      intro g k
      show ρ (g ^ k) 0 = _
      rw [map_pow, Equiv.Perm.coe_pow]
    have hzero : ∀ i, h (Additive.ofMul (FreeGroup.of i)) = 0 := by
      intro i
      have hfix : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ gen i p = p := by
        cases i
        · refine ⟨1/4, by norm_num, by norm_num, ?_⟩
          show fa (-1) (1/4) = 1/4
          unfold fa
          rw [show 2 * Real.pi * (1/4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
          simp
        · refine ⟨3/4, by norm_num, by norm_num, ?_⟩
          show fa 1 (3/4) = 3/4
          unfold fa
          rw [show 2 * Real.pi * (3/4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_two]
          simp
      obtain ⟨p, hp0, hp1, hp⟩ := hfix
      have hge : ∀ x, x ≤ gen i x := by
        intro x
        cases i
        · exact fa_ge _ hs2 x
        · exact fa_ge _ hs1 x
      have hbd : ∀ k : ℕ, |q (Additive.ofMul (FreeGroup.of i ^ k))| ≤ 1 := by
        intro k
        rw [hq]
        have e : ρ (FreeGroup.of i) = gen i := by simp [ρ]
        rw [e]
        have hm : Monotone (gen i) := (hgen i).1.monotone
        have h1 : (gen i)^[k] 0 ≤ p := by
          have := (hm.iterate k) hp0
          rwa [Function.iterate_fixed hp] at this
        have h2 : (0:ℝ) ≤ (gen i)^[k] 0 :=
          Function.id_le_iterate_of_id_le hge k 0
        rw [abs_of_nonneg h2]
        linarith
      by_contra hne
      obtain ⟨k, hk⟩ := exists_nat_gt (((n:ℝ) + 1) / |h (Additive.ofMul (FreeGroup.of i))|)
      rw [div_lt_iff₀ (abs_pos.mpr hne)] at hk
      have h1 := hclose (Additive.ofMul (FreeGroup.of i ^ k))
      have h2 := hbd k
      have h3 : |h (Additive.ofMul (FreeGroup.of i ^ k))| < n + 1 := by
        have := abs_sub_abs_le_abs_sub (h (Additive.ofMul (FreeGroup.of i ^ k)))
          (q (Additive.ofMul (FreeGroup.of i ^ k)))
        linarith
      rw [hpow, abs_mul, Nat.abs_cast] at h3
      linarith
    set c : FreeGroup Bool := FreeGroup.of true * FreeGroup.of false with hc
    have hcz : h (Additive.ofMul c) = 0 := by
      have e : h (Additive.ofMul c) = h (Additive.ofMul (FreeGroup.of true)) +
          h (Additive.ofMul (FreeGroup.of false)) := by
        simp only [h, hc, ofMul_mul, map_add, mul_add]
      rw [e, hzero, hzero, add_zero]
    have eρ : ⇑(ρ c) = fun x => fa 1 (fa (-1) x) := by
      have : ρ c = pa 1 hs1 * pa (-1) hs2 := by simp [ρ, hc, gen]
      rw [this]
      rfl
    have hdisp : ∃ m : ℝ, 0 < m ∧ ∀ x, x + m ≤ fa 1 (fa (-1) x) := by
      let d : ℝ → ℝ := fun x => fa 1 (fa (-1) x) - x
      have hcont : ∀ s, Continuous (fa s) := fun s => continuous_iff_continuousAt.mpr
        (fun x => (fa_deriv s x).continuousAt)
      have hd : Continuous d := ((hcont 1).comp (hcont (-1))).sub continuous_id
      have hper : Function.Periodic d 1 := by
        intro x
        simp only [d, fa_add]
        ring
      have hdpos : ∀ x, 0 < d x := by
        intro x
        have h1 := fa_ge _ hs2 x
        have h2 := fa_ge _ hs1 (fa (-1) x)
        rcases eq_or_lt_of_le h1 with e | l
        · have hsin : Real.sin (2 * Real.pi * x) = 1 := by
            have : (1 + (-1) * Real.sin (2 * Real.pi * x)) / (4 * Real.pi) = 0 := by
              unfold fa at e; linarith
            rw [div_eq_zero_iff] at this
            rcases this with t | t
            · linarith
            · have := Real.pi_pos; linarith
          have : x < fa 1 x := by
            unfold fa
            rw [hsin]
            have : (0:ℝ) < (1 + 1 * 1) / (4 * Real.pi) := by positivity
            linarith
          simp only [d, ← e]
          linarith
        · simp only [d]; linarith
      obtain ⟨x0, _, hx0⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
        (Set.nonempty_Icc.mpr zero_le_one) hd.continuousOn
      refine ⟨d x0, hdpos x0, fun x => ?_⟩
      obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos x
      have : d x0 ≤ d y := hx0 (Set.Ico_subset_Icc_self hy)
      rw [← e] at this
      simp only [d] at this ⊢
      linarith
    obtain ⟨m, hm0, hm⟩ := hdisp
    have hiter : ∀ k : ℕ, (k:ℝ) * m ≤ (ρ c)^[k] 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have := hm ((ρ c)^[k] 0)
        rw [eρ] at this ih ⊢
        push_cast
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((n:ℝ) / m)
    rw [div_lt_iff₀ hm0] at hk
    have h1 := hclose (Additive.ofMul (c ^ k))
    rw [hpow, hcz, mul_zero, zero_sub, abs_neg, hq] at h1
    have := (abs_lt.mp h1).2
    have := hiter k
    linarith
  · intro φ hφ
    let ψ : ℕ → (Additive (FreeGroup Bool) →+ ℝ) := fun n =>
      MonoidHom.toAdditiveLeft (FreeGroup.lift
        (fun i => Multiplicative.ofAdd (φ n (Additive.ofMul (FreeGroup.of i)))))
    refine ⟨ψ, fun x => ?_⟩
    have hd : ∀ x y, Tendsto (fun n => φ n (x + y) - (φ n x + φ n y)) atTop (𝓝 0) := by
      intro x y
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact (hφ x y).congr (fun n => dist_eq_norm _ _)
    have key : ∀ g : FreeGroup Bool,
        Tendsto (fun n => φ n (Additive.ofMul g) - ψ n (Additive.ofMul g)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => φ n 0) atTop (𝓝 0) := by
        have := (hd 0 0).neg
        rw [neg_zero] at this
        refine this.congr (fun n => ?_)
        rw [add_zero]; ring
      intro g
      induction g using FreeGroup.induction_on with
      | C1 => simpa only [ofMul_one, map_zero, sub_zero] using h0
      | of x =>
        refine tendsto_const_nhds.congr (fun n => ?_)
        simp [ψ]
      | inv_of x ih =>
        have := (h0.sub (hd (Additive.ofMul (FreeGroup.of x)) (-Additive.ofMul (FreeGroup.of x)))).sub ih
        simp only [sub_zero] at this
        refine this.congr (fun n => ?_)
        rw [add_neg_cancel, ofMul_inv, map_neg]
        ring
      | mul x y hx hy =>
        have := ((hd (Additive.ofMul x) (Additive.ofMul y)).add hx).add hy
        simp only [add_zero] at this
        refine this.congr (fun n => ?_)
        rw [ofMul_mul, map_add]
        ring
    have := (key (Additive.toMul x)).norm
    rw [norm_zero] at this
    refine this.congr (fun n => ?_)
    rw [dist_comm, dist_eq_norm]
    rfl
  · intro ε hε
    filter_upwards [eventually_gt_atTop (⌈1/ε⌉₊), eventually_ge_atTop 1] with n hn hn1 x y
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have h1 : |q (x + y) - (q x + q y)| ≤ 1 := by
      have e : q (x + y) = ρ (Additive.toMul x) (ρ (Additive.toMul y) 0) := by
        show ρ (Additive.toMul x * Additive.toMul y) 0 = _
        rw [map_mul, Equiv.Perm.mul_apply]
      rw [e]
      exact good_defect _ _ (hρ _) (hρ _)
    have h2 : 1 < (n:ℝ) * ε := by
      have : 1/ε < n := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
      rwa [div_lt_iff₀ hε] at this
    rw [Real.dist_eq, ← add_div, ← sub_div, abs_div, Nat.abs_cast, div_lt_iff₀ hn0]
    linarith
end OMAAux_S_mo_325574

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325574.main) := by exact @OMAAux_S_mo_325574.main_aux
