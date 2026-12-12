import OMAReductions.R_oeis_a159825_R1

namespace CompleteQuotients

open Polynomial

noncomputable def step (x : ℝ) := (Int.fract x)⁻¹

private lemma fract_positive {x : ℝ} (h : Transcendental ℚ x) : 0 < Int.fract x := by
  refine lt_of_le_of_ne (Int.fract_nonneg x) ?_
  intro hz
  apply h.irrational.ne_int ⌊x⌋
  have hf := Int.floor_add_fract x
  rw [← hz, add_zero] at hf
  exact hf.symm

private lemma step_ge {x : ℝ} (h : Transcendental ℚ x) : 1 ≤ step x :=
  (one_le_inv₀ (fract_positive h)).mpr (Int.fract_lt_one x).le

private lemma step_trans {x : ℝ} (h : Transcendental ℚ x) :
    Transcendental ℚ (step x) := by
  intro ha
  apply h
  have hf : IsAlgebraic ℚ (Int.fract x) := by
    simpa only [step, inv_inv] using (IsAlgebraic.inv ha)
  exact Int.floor_add_fract x ▸ (isAlgebraic_intCast ⌊x⌋).add hf

private lemma trans_iter {x : ℝ} (h : Transcendental ℚ x) (i : ℕ) :
    Transcendental ℚ (step^[i] x) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact step_trans ih

private lemma step_eq {x : ℝ} (h : Transcendental ℚ x) :
    (x - (⌊x⌋ : ℝ)) * step x = 1 := by
  change Int.fract x * (Int.fract x)⁻¹ = 1
  exact mul_inv_cancel₀ (fract_positive h).ne'

-- Recover the whole pair at index n, not just its partial denominator.
private lemma at_digit {x : ℝ} (h : Transcendental ℚ x) (n : ℕ) :
    (GenContFract.of x).s.get? n =
    some ⟨1, (⌊step^[n+1] x⌋ : ℝ)⟩ := by
  induction n generalizing x with
  | zero => exact GenContFract.of_s_head (fract_positive h).ne'
  | succ n ih =>
    rw [GenContFract.of_s_succ, Function.iterate_succ_apply step (n+1)]
    exact ih (step_trans h)

private lemma at_den {x : ℝ} (h : Transcendental ℚ x) (n : ℕ) :
    (GenContFract.of x).partDens.get? n =
    some (⌊step^[n+1] x⌋ : ℝ) := by
  change Option.map GenContFract.Pair.b ((GenContFract.of x).s.get? n) = _
  rw [at_digit h]
  rfl

private lemma unique {x y : ℝ} (hx : Transcendental ℚ x) (hy : Transcendental ℚ y)
    (hh : ∀ i : ℕ, (⌊step^[i] x⌋ : ℝ) = (⌊step^[i] y⌋ : ℝ)) : x = y := by
  have he : GenContFract.of x = GenContFract.of y := by
    apply GenContFract.ext
    · rw [GenContFract.of_h_eq_floor, GenContFract.of_h_eq_floor]
      exact hh 0
    · apply Stream'.Seq.ext
      intro n
      rw [at_digit hx, at_digit hy, hh]
  have tx := GenContFract.of_convergence x
  rw [he] at tx
  exact tendsto_nhds_unique tx (GenContFract.of_convergence y)

-- Compose the linear fractional maps by cross multiplication.
-- Both first-column entries stay positive for complete quotients ≥ 1.
private lemma relation (p : ℕ) (hp : 0 < p) {x : ℝ}
    (hx : Transcendental ℚ x) (h1 : 1 ≤ x) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 < c ∧
    x * ((c : ℝ) * step^[p] x + d) = (a : ℝ) * step^[p] x + b := by
  have hf : 0 < ⌊x⌋ := Int.le_floor.mpr (by simpa using h1)
  induction p generalizing x with
  | zero => omega
  | succ p ih =>
    rw [Function.iterate_succ_apply]
    by_cases hz : p = 0
    · subst p
      refine ⟨⌊x⌋, 1, 1, 0, hf, by decide, ?_⟩
      simp only [Int.cast_zero, Int.cast_one, one_mul, add_zero, Function.iterate_zero_apply]
      linarith only [step_eq hx]
    have h1' := step_ge hx
    obtain ⟨a,b,c,d,ha,hc,he⟩ := ih (by omega) (step_trans hx) h1'
      (Int.le_floor.mpr (by simpa using h1'))
    refine ⟨⌊x⌋*a+c, ⌊x⌋*b+d, a, b, add_pos (mul_pos hf ha) hc, ha, ?_⟩
    push_cast
    let y := step^[p] (step x)
    have ht : (x - (⌊x⌋ : ℝ)) * ((a : ℝ)*y + b) = (c : ℝ)*y + d := by
      unfold y
      rw [← he, ← mul_assoc, step_eq hx, one_mul]
    change x * ((a : ℝ) * y + b) =
      ((⌊x⌋ : ℝ)*a+c) * y + ((⌊x⌋ : ℝ)*b+d)
    linarith only [ht]

private lemma no_return {x : ℝ} (hx : Transcendental ℚ x) (h1 : 1 ≤ x)
    {p : ℕ} (hp : 0 < p) (hr : step^[p] x = x) : False := by
  obtain ⟨a,b,c,d,_,hc,he⟩ := relation p hp hx h1
  rw [hr] at he
  let f : ℚ[X] := C (c : ℚ) * X^2 + C ((d : ℚ)-a) * X - C (b : ℚ)
  have hz : aeval x f = 0 := by
    simp only [f, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    simp only [map_intCast]
    linarith only [he]
  have h0 := congrArg (fun g : ℚ[X] => g.coeff 2) (transcendental_iff.mp hx f hz)
  change f.coeff 2 = (0 : ℚ[X]).coeff 2 at h0
  simp only [f, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0
  norm_num at h0
  exact (ne_of_gt hc) h0

end CompleteQuotients

open CompleteQuotients in
theorem OMA.solution : OMA.R_oeis_a159825_R1.H2 := by
  rintro x hx ⟨N,p,hp,period⟩
  let y := step^[N+1] x
  have hy : Transcendental ℚ y := trans_iter hx _
  have hy1 : 1 ≤ y := by
    unfold y
    rw [Function.iterate_succ_apply']
    exact step_ge (trans_iter hx N)
  apply no_return hy hy1 hp
  apply unique (trans_iter hy p) hy
  intro i
  have h := period (i+N) (by omega)
  rw [at_den hx, at_den hx] at h
  unfold y
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply, show i + p + (N+1) = i + N + p + 1 by omega,
    show i + (N+1) = i + N + 1 by omega]
  exact Option.some.inj h
