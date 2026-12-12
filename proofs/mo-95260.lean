import OMAStatements.S_mo_95260
import Mathlib

/-!
Method of steps. Write `Q n` for the `n`-th quadrature. By induction every `Q n` is continuous on
all of `ℝ` (the clamped history is continuous, `t ↦ t ^ a` is continuous for `a ≥ 0`, and a primitive
of a continuous function is continuous) and positive (the integrand is nonnegative). Also
`Q (n+1) = Q n` on `(-∞, n]`, since the integrands agree there. Put `y x = Q ⌈x⌉₊ x`: then
`y = Q k` on `(-∞, k]`, so near any point `y` is some `Q N`, which gives continuity, and for
`x > 0` the fundamental theorem of calculus gives `y' x = A * (Q M (x-1)) ^ a = A * y (x-1) ^ a`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_95260.main := by
  intro A a h hA ha _ hh hpos
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = OMA.S_mo_95260.quadrature A a h := ⟨_, rfl⟩
  rw [← hQ]
  have hQ0 : ∀ x, Q 0 x = h (max (-1) (min x 0)) := fun x => by rw [hQ]; rfl
  have hQs : ∀ n x, Q (n + 1) x = h (max (-1) (min x 0)) +
      A * ∫ t in (0 : ℝ)..max x 0, (Q n (t - 1)) ^ a := fun n x => by rw [hQ]; rfl
  have hclamp : ∀ x : ℝ, max (-1) (min x 0) ∈ Set.Icc (-1 : ℝ) 0 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hc0 : Continuous fun x : ℝ => h (max (-1) (min x 0)) :=
    ContinuousOn.comp_continuous hh (continuous_const.max (continuous_id.min continuous_const))
      hclamp
  have hcont : ∀ n, Continuous (Q n) := by
    intro n
    induction n with
    | zero =>
      have : Q 0 = fun x => h (max (-1) (min x 0)) := funext hQ0
      rw [this]
      exact hc0
    | succ n ih =>
      have : Q (n + 1) = fun x => h (max (-1) (min x 0)) +
          A * ∫ t in (0 : ℝ)..max x 0, (Q n (t - 1)) ^ a := funext (hQs n)
      rw [this]
      have hf : Continuous fun t : ℝ => (Q n (t - 1)) ^ a :=
        (Real.continuous_rpow_const ha.le).comp (ih.comp (continuous_id.sub continuous_const))
      have hprim := intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
        (fun u v => hf.intervalIntegrable u v) (0 : ℝ)
      exact hc0.add (continuous_const.mul (hprim.comp (continuous_id.max continuous_const)))
  have hQpos : ∀ n x, 0 < Q n x := by
    intro n
    induction n with
    | zero => intro x; rw [hQ0]; exact hpos _ (hclamp x)
    | succ n ih =>
      intro x
      rw [hQs]
      have hI : 0 ≤ ∫ t in (0 : ℝ)..max x 0, (Q n (t - 1)) ^ a :=
        intervalIntegral.integral_nonneg (le_max_right _ _)
          (fun u _ => Real.rpow_nonneg (ih _).le _)
      have := hpos _ (hclamp x)
      have := mul_nonneg hA.le hI
      linarith
  have hstep : ∀ n : ℕ, ∀ x : ℝ, x ≤ n → Q (n + 1) x = Q n x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hx' : x ≤ 0 := by exact_mod_cast hx
      rw [hQs, hQ0, max_eq_right hx', intervalIntegral.integral_same, mul_zero, add_zero]
    | succ n ih =>
      intro x hx
      rw [hQs, hQs]
      congr 2
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_right x 0)] at ht
      have hx' : x ≤ (n : ℝ) + 1 := by exact_mod_cast hx
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : t - 1 ≤ (n : ℝ) := by
        have := ht.2
        have : max x 0 ≤ (n : ℝ) + 1 := max_le hx' (by linarith)
        linarith
      simp only
      rw [ih (t - 1) h1]
  have hmono : ∀ n k : ℕ, ∀ x : ℝ, x ≤ n → Q (n + k) x = Q n x := by
    intro n k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      have : x ≤ ((n + k : ℕ) : ℝ) := by
        have : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k
        linarith
      rw [← add_assoc, hstep _ x this, ih x hx]
  let y : ℝ → ℝ := fun x => Q ⌈x⌉₊ x
  have hy : ∀ k : ℕ, ∀ x : ℝ, x ≤ k → Q k x = y x := by
    intro k x hx
    have hk : ⌈x⌉₊ ≤ k := Nat.ceil_le.2 hx
    have := hmono ⌈x⌉₊ (k - ⌈x⌉₊) x (Nat.le_ceil x)
    rw [Nat.add_sub_cancel' hk] at this
    exact this
  have hloc : ∀ x : ℝ, ∀ N : ℕ, x < N → y =ᶠ[nhds x] Q N := by
    intro x N hN
    filter_upwards [Iio_mem_nhds hN] with z hz
    exact (hy N z (le_of_lt hz)).symm
  have hlt : ∀ x : ℝ, x < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by
    intro x
    have := Nat.le_ceil x
    push_cast
    linarith
  have hycont : Continuous y := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hcont _).continuousAt.congr (hloc x _ (hlt x)).symm
  refine ⟨y, hycont.continuousOn, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hy 0 x (by exact_mod_cast hx.2), hQ0, min_eq_left hx.2, max_eq_right hx.1]
  · intro x _
    exact hQpos _ _
  · intro x hx
    set M := ⌈x⌉₊ with hM
    have hf : Continuous fun t : ℝ => (Q M (t - 1)) ^ a :=
      (Real.continuous_rpow_const ha.le).comp ((hcont M).comp (continuous_id.sub continuous_const))
    have hd := (((hf.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul A).const_add
      (h (max (-1) (min x 0)))
    have hyx : y (x - 1) = Q M (x - 1) := by
      rw [hy M (x - 1) (by have := Nat.le_ceil x; linarith)]
    rw [hyx]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hloc x (M + 1) (hlt x), Ioi_mem_nhds hx] with z hz hz0
    have hz0' : (0 : ℝ) ≤ z := le_of_lt hz0
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    rw [hz, hQs, min_eq_right hz0', min_eq_right hx0, max_eq_left hz0']
  · intro n x hx
    exact (hy n x hx).symm
