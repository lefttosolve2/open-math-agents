import OMAStatements.S_mo_95260

open OMA.S_mo_95260

namespace OMA.P_mo_95260

lemma q_zero (A a : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    quadrature A a h 0 x = h (max (-1) (min x 0)) := rfl

lemma q_succ (A a : ℝ) (h : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    quadrature A a h (n + 1) x = h (max (-1) (min x 0)) +
      A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a) := rfl

lemma clamp_mem (x : ℝ) : max (-1 : ℝ) (min x 0) ∈ Set.Icc (-1 : ℝ) 0 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma q_pos (A a : ℝ) (h : ℝ → ℝ) (hA : 0 < A)
    (hpos : ∀ x ∈ Set.Icc (-1 : ℝ) 0, 0 < h x) :
    ∀ (n : ℕ) (x : ℝ), 0 < quadrature A a h n x := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [q_zero]
    exact hpos _ (clamp_mem x)
  | succ n ih =>
    intro x
    rw [q_succ]
    have h1 := hpos _ (clamp_mem x)
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a :=
      intervalIntegral.integral_nonneg (le_max_right _ _)
        (fun t _ => Real.rpow_nonneg (ih _).le _)
    have h3 := mul_nonneg hA.le h2
    linarith

lemma q_cont (A a : ℝ) (h : ℝ → ℝ) (ha : 0 < a)
    (hc : ContinuousOn h (Set.Icc (-1) 0)) :
    ∀ n : ℕ, Continuous (quadrature A a h n) := by
  have h0 : Continuous (fun x : ℝ => h (max (-1) (min x 0))) :=
    hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) clamp_mem
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hg : Continuous (fun t : ℝ => (quadrature A a h n (t - 1)) ^ a) :=
      (ih.comp (continuous_id.sub continuous_const)).rpow_const (fun t => Or.inr ha.le)
    have hF : Continuous (fun u : ℝ => ∫ t in (0 : ℝ)..u, (quadrature A a h n (t - 1)) ^ a) :=
      continuous_iff_continuousAt.2
        (fun u => (hg.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt)
    have e : quadrature A a h (n + 1) = fun x : ℝ => h (max (-1) (min x 0)) +
        A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a) :=
      funext (fun x => q_succ A a h n x)
    rw [e]
    exact h0.add (continuous_const.mul (hF.comp (continuous_id.max continuous_const)))

lemma q_step (A a : ℝ) (h : ℝ → ℝ) : ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) →
    quadrature A a h (n + 1) x = quadrature A a h n x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [q_succ, q_zero]
    have hm : max x 0 = 0 := max_eq_right (by simpa using hx)
    rw [hm]
    simp
  | succ n ih =>
    intro x hx
    rw [q_succ A a h (n + 1) x, q_succ A a h n x]
    congr 2
    apply intervalIntegral.integral_congr
    intro t ht
    have hm : (0 : ℝ) ≤ max x 0 := le_max_right _ _
    rw [Set.uIcc_of_le hm] at ht
    have hx' : x ≤ (n : ℝ) + 1 := by
      push_cast at hx
      exact hx
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : max x 0 ≤ (n : ℝ) + 1 := max_le hx' (by linarith)
    have h2 : t - 1 ≤ (n : ℝ) := by linarith [ht.2]
    show quadrature A a h (n + 1) (t - 1) ^ a = quadrature A a h n (t - 1) ^ a
    rw [ih _ h2]

lemma q_mono (A a : ℝ) (h : ℝ → ℝ) (n : ℕ) (x : ℝ) (hx : x ≤ (n : ℝ)) :
    ∀ m : ℕ, n ≤ m → quadrature A a h m x = quadrature A a h n x := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hxm : x ≤ (m : ℝ) := hx.trans (by exact_mod_cast hm)
    rw [q_step A a h m x hxm, ih]

end OMA.P_mo_95260

open OMA.P_mo_95260

theorem OMA.solution : type_of% @OMA.S_mo_95260.main := by
  intro A a h hA ha _ hc hpos
  have key : ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) →
      quadrature A a h ⌈x⌉₊ x = quadrature A a h n x := by
    intro n x hx
    exact (q_mono A a h ⌈x⌉₊ x (Nat.le_ceil x) n (Nat.ceil_le.2 hx)).symm
  refine ⟨fun x => quadrature A a h ⌈x⌉₊ x, ?_, ?_, ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    rw [continuous_iff_continuousAt]
    intro x0
    obtain ⟨N, hN⟩ := exists_nat_gt x0
    refine ((q_cont A a h ha hc N).continuousAt).congr ?_
    filter_upwards [Iio_mem_nhds hN] with x hx
    exact (key N x (le_of_lt hx)).symm
  · intro x hx
    show quadrature A a h ⌈x⌉₊ x = h x
    have hx0 : x ≤ ((0 : ℕ) : ℝ) := by simpa using hx.2
    rw [key 0 x hx0, q_zero, min_eq_left hx.2, max_eq_right hx.1]
  · intro x _
    exact q_pos A a h hA hpos _ _
  · intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt x
    have hg : Continuous (fun t : ℝ => (quadrature A a h N (t - 1)) ^ a) :=
      ((q_cont A a h ha hc N).comp (continuous_id.sub continuous_const)).rpow_const
        (fun t => Or.inr ha.le)
    have hd : HasDerivAt (fun u : ℝ => h (max (-1) 0) +
        A * ∫ t in (0 : ℝ)..u, (quadrature A a h N (t - 1)) ^ a)
        (A * (quadrature A a h N (x - 1)) ^ a) x :=
      ((hg.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul A).const_add _
    have e1 : quadrature A a h ⌈x - 1⌉₊ (x - 1) = quadrature A a h N (x - 1) :=
      key N (x - 1) (by linarith)
    show HasDerivAt (fun x => quadrature A a h ⌈x⌉₊ x)
      (A * (quadrature A a h ⌈x - 1⌉₊ (x - 1)) ^ a) x
    rw [e1]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx hN] with u hu
    show quadrature A a h ⌈u⌉₊ u = h (max (-1) 0) +
        A * ∫ t in (0 : ℝ)..u, (quadrature A a h N (t - 1)) ^ a
    have hu1 : u ≤ ((N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [hu.2]
    rw [key (N + 1) u hu1, q_succ, max_eq_left hu.1.le, min_eq_right hu.1.le]
  · intro n x hx
    exact key n x hx
