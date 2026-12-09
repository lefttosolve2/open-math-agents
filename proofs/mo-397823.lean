import OMAStatements.S_mo_397823

-- Crux: For every finite type ι and all d e : ι → ℝ, if some i : ι satisfies
-- d i < 0 and some j : ι satisfies 0 < d j, then there exists b : ℝ with
-- ∑ k : ι, d k * Real.exp (e k + b * d k) = 0.

open scoped BigOperators

private theorem signed_exp_sum_nonneg {ι : Type*} [Fintype ι]
    (d e : ι → ℝ) (j : ι) (hj : 0 < d j) :
    ∃ b : ℝ, 0 ≤ b ∧ 0 ≤ ∑ i, d i * Real.exp (e i + b * d i) := by
  classical
  let c : ι → ℝ := fun i => |d i| * Real.exp (e i)
  let C : ℝ := ∑ i, c i
  have hc (i : ι) : 0 ≤ c i := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hC : d j * Real.exp (e j) ≤ C := by
    have h : c j ≤ C := Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ j)
    simpa [c, abs_of_pos hj] using h
  have hp : 0 < d j * Real.exp (e j) := mul_pos hj (Real.exp_pos _)
  let r := (C + 1) / (d j * Real.exp (e j))
  have hr : 1 ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ hp).2
    linarith
  let b := Real.log r / d j
  have hb : 0 ≤ b := div_nonneg (Real.log_nonneg hr) hj.le
  refine ⟨b, hb, ?_⟩
  let f : ι → ℝ := fun i => d i * Real.exp (e i + b * d i)
  have hf (i : ι) : 0 ≤ f i + c i := by
    by_cases hi : 0 ≤ d i
    · exact add_nonneg (mul_nonneg hi (Real.exp_pos _).le) (hc i)
    · have hd : d i ≤ 0 := le_of_not_ge hi
      have hexp : Real.exp (e i + b * d i) ≤ Real.exp (e i) := by
        apply Real.exp_le_exp.mpr
        linarith [mul_nonpos_of_nonneg_of_nonpos hb hd]
      have hmul := mul_le_mul_of_nonpos_left hexp hd
      dsimp [f, c]
      rw [abs_of_nonpos hd]
      linarith
  have hfj : f j = C + 1 := by
    have hbd : b * d j = Real.log r := div_mul_cancel₀ _ hj.ne'
    dsimp [f]
    rw [hbd, Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one hr), ← mul_assoc]
    exact mul_div_cancel₀ _ hp.ne'
  have hs : f j + c j ≤ ∑ i, (f i + c i) :=
    Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ j)
  rw [hfj, Finset.sum_add_distrib] at hs
  change C + 1 + c j ≤ (∑ i, f i) + C at hs
  change 0 ≤ ∑ i, f i
  linarith [hc j]

private theorem signed_exp_sum_zero {ι : Type*} [Fintype ι]
    (d e : ι → ℝ) (i j : ι) (hi : d i < 0) (hj : 0 < d j) :
    ∃ b : ℝ, ∑ k, d k * Real.exp (e k + b * d k) = 0 := by
  obtain ⟨upper, hupper, hhi⟩ := signed_exp_sum_nonneg d e j hj
  obtain ⟨v, hv, hlo⟩ :=
    signed_exp_sum_nonneg (fun k => -d k) e i (neg_pos.mpr hi)
  let F : ℝ → ℝ := fun b => ∑ k, d k * Real.exp (e k + b * d k)
  have hloF : F (-v) ≤ 0 := by
    unfold F
    rw [← neg_nonneg, ← Finset.sum_neg_distrib]
    simpa only [neg_mul, mul_neg] using hlo
  have hhiF : 0 ≤ F upper := hhi
  have hcont : Continuous F := by
    unfold F
    fun_prop
  have hslope : -v ≤ upper := le_trans (neg_nonpos.mpr hv) hupper
  obtain ⟨b, -, hb⟩ := intermediate_value_Icc hslope hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F (-v)) (F upper) from ⟨hloF, hhiF⟩)
  exact ⟨b, hb⟩

private theorem log_gap_lt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    p * (Real.log q - Real.log p) < q - p := by
  rcases eq_or_lt_of_le hp with hp | hp
  · simpa [← hp] using hq
  have hrne : q / p ≠ 1 := by
    intro h
    have hqp := (div_eq_iff hp.ne').mp h
    exact hne (by linarith)
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hq hp) hrne
  rw [Real.log_div hq.ne' hp.ne'] at hlog
  calc
    p * (Real.log q - Real.log p) < p * (q / p - 1) := mul_lt_mul_of_pos_left hlog hp
    _ = q - p := by field_simp

open OMA.S_mo_397823

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  intro N hN e x hx₁ hx₂
  let t : Fin (2 * N + 1) → ℝ := fun i => (((i : ℕ) : ℝ) - N) / N
  let lo : Fin (2 * N + 1) := ⟨0, by omega⟩
  let hi : Fin (2 * N + 1) := ⟨2 * N, by omega⟩
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have htlo : t lo = -1 := by
    simp [t, lo, neg_div_self hNreal.ne']
  have hthi : t hi = 1 := by
    have h : ((2 * N : ℕ) : ℝ) - (N : ℝ) = N := by push_cast; ring
    change (((2 * N : ℕ) : ℝ) - N) / N = 1
    rw [h, div_self hNreal.ne']
  obtain ⟨b, hb⟩ := signed_exp_sum_zero (fun i => t i - x) e lo hi
    (sub_neg.mpr (htlo.symm ▸ hx₁)) (sub_pos.mpr (hthi.symm ▸ hx₂))
  let Z := ∑ i, Real.exp (e i + b * (t i - x))
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨lo, Finset.mem_univ lo⟩
  let a := -(b * x) - Real.log Z
  let q : Fin (2 * N + 1) → ℝ := fun i => Real.exp (e i + b * (t i - x)) / Z
  have hqpos (i) : 0 < q i := div_pos (Real.exp_pos _) hZ
  have hform (i) : q i = Real.exp (e i + a + b * t i) := by
    calc
      q i = Real.exp (e i + b * (t i - x) - Real.log Z) := by
        rw [Real.exp_sub, Real.exp_log hZ]
      _ = _ := by
        congr 1
        dsimp [a]
        ring
  have hsum : ∑ i, q i = 1 := by
    change (∑ i, Real.exp (e i + b * (t i - x)) / Z) = 1
    rw [← Finset.sum_div, div_self hZ.ne']
  have hcenter : ∑ i, (t i - x) * q i = 0 := by
    simp only [q, ← mul_div_assoc, ← Finset.sum_div]
    rw [hb, zero_div]
  have hmoment : ∑ i, t i * q i = x := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one] at hcenter
    linarith
  have hq : Feasible x q := ⟨fun i => (hqpos i).le, hsum, hmoment⟩
  have heval (p : Fin (2 * N + 1) → ℝ) (hp : Feasible x p) :
      obj e p = -(a + b * x) + ∑ i, p i * (Real.log (q i) - Real.log (p i)) := by
    have hline (i) : e i - Real.log (q i) = -a - b * t i := by
      rw [hform, Real.log_exp]
      ring
    calc
      obj e p = ∑ i, ((-a - b * t i) * p i + p i * (Real.log (q i) - Real.log (p i))) := by
        unfold obj
        apply Finset.sum_congr rfl
        intro i _
        rw [← hline i]
        ring
      _ = _ := by
        have hpSum : ∑ i, p i = 1 := hp.2.1
        have hpMoment : ∑ i, t i * p i = x := hp.2.2
        simp only [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, mul_assoc,
          ← Finset.mul_sum, hpSum, hpMoment, mul_one]
        ring
  have hobj : obj e q = -(a + b * x) := by simp [heval q hq]
  refine ⟨q, hq, ?_, a, b, hform⟩
  intro p hp
  have hbound (i) : p i * (Real.log (q i) - Real.log (p i)) ≤ q i - p i := by
    by_cases h : p i = q i
    · simp [h]
    · exact (log_gap_lt (hp.1 i) (hqpos i) h).le
  have hdiff : ∑ i, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, hp.2.1, sub_self]
  constructor
  · have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbound i)
    rw [hdiff] at hle
    rw [heval p hp, hobj]
    linarith
  · intro heq
    funext i
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun k _ => hbound k)
      ⟨i, Finset.mem_univ i, log_gap_lt (hp.1 i) (hqpos i) hne⟩
    rw [hdiff] at hlt
    rw [heval p hp, hobj] at heq
    linarith
