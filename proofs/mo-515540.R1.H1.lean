import OMAReductions.R_mo_515540_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# mo-515540.R1.H1 — Fejér kernel off-peak bound

For `q ≥ 3` and `x : ℝ` with `Int.fract x ≤ 1 - 1/q`, the target is

`1 + 2 ∑_{h=1}^{2q²} (1 - h/(2q²+1)) cos(2π h (x + 1/(2q))) < 1/2`,

which is the Fejér kernel `F_{2q²}` at `θ = x + 1/(2q)`. The Fejér identity

`F_n(θ) = (sin((n+1)πθ)/sin(πθ))² / (n+1)`

is built from the Dirichlet kernel `1 + 2∑_{h=1}^{k} cos(2πhθ) = sin((k+1/2)φ)/sin(φ/2)`
with `φ = 2πθ` (finite geometric sum; Mathlib's `Real.sum_cos`), and the arithmetic sine
sum `Real.sin_mul_sum_sin`. The hypothesis puts `dist(θ, ℤ) ≥ 1/(2q)`, so Jordan's
inequality gives `sin²(πθ) ≥ 1/q²`, whence `F_{2q²} ≤ q²/(2q²+1) < 1/2`.
-/

namespace Mo515540H1

open Finset

/-- `∑_{h=1}^{k} cos(hφ)`, the partial cosine sum. -/
private noncomputable def cosSum (φ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, Real.cos (((i + 1 : ℕ) : ℝ) * φ)

/-- `∑_{h=1}^{n} ((n+1) - h) cos(hφ)`, the integer-weight cosine sum. -/
private noncomputable def weightedCos (φ : ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 n, (((n : ℝ) + 1) - (h : ℝ)) * Real.cos ((h : ℝ) * φ)

/-- Shift a sum over `Icc 1 k` to a sum over `range k`. -/
private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (k : ℕ) :
    ∑ h ∈ Finset.Icc 1 k, f h = ∑ i ∈ Finset.range k, f (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega) (f := f), ih, Finset.sum_range_succ]

/-- The Dirichlet kernel in closed form: `1 + 2∑_{h=1}^{k} cos(hφ) = sin((k+1/2)φ)/sin(φ/2)`. -/
private lemma dirichlet_closed (φ : ℝ) (hs : Real.sin (φ / 2) ≠ 0) (k : ℕ) :
    (1 : ℝ) + 2 * cosSum φ k
      = Real.sin (((k : ℝ) + 1 / 2) * φ) / Real.sin (φ / 2) := by
  have hper : ∀ m : ℤ, φ ≠ m * (2 * Real.pi) := by
    intro m hm
    apply hs
    have h2 : φ / 2 = (m : ℝ) * Real.pi := by rw [hm]; ring
    rw [h2, Real.sin_eq_zero_iff]
    exact ⟨m, rfl⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [cosSum, Finset.sum_range_zero, mul_zero, add_zero]
    have e : ((↑(0 : ℕ) : ℝ) + 1 / 2) * φ = φ / 2 := by
      push_cast
      ring
    rw [e, div_self hs]
  · have hsc := Real.sum_cos k (a := φ) hper (φ)
    have hsum : cosSum φ k
        = Real.sin ((k : ℝ) * φ / 2) * Real.cos (((k : ℝ) - 1) * φ / 2 + φ)
            / Real.sin (φ / 2) := by
      rw [cosSum, ← hsc]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      push_cast
      ring
    rw [hsum]
    have harg : ((k : ℝ) - 1) * φ / 2 + φ = ((k : ℝ) + 1) * φ / 2 := by ring
    rw [harg]
    have hpt := Real.sin_sub_sin (((k : ℝ) + 1 / 2) * φ) (φ / 2)
    have hA : (((k : ℝ) + 1 / 2) * φ - φ / 2) / 2 = (k : ℝ) * φ / 2 := by ring
    have hB : (((k : ℝ) + 1 / 2) * φ + φ / 2) / 2 = ((k : ℝ) + 1) * φ / 2 := by ring
    rw [hA, hB] at hpt
    have hmul : Real.sin (((k : ℝ) + 1 / 2) * φ)
        = Real.sin (φ / 2)
          + 2 * (Real.sin ((k : ℝ) * φ / 2) * Real.cos (((k : ℝ) + 1) * φ / 2)) := by
      linarith [hpt]
    rw [hmul]
    field_simp

/-- `∑_{k=0}^{n} sin((k+1/2)φ) = sin((n+1)φ/2)² / sin(φ/2)`. -/
private lemma sum_sin_closed (φ : ℝ) (hs : Real.sin (φ / 2) ≠ 0) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Real.sin (((k : ℝ) + 1 / 2) * φ))
      = Real.sin (((n : ℝ) + 1) * φ / 2) ^ 2 / Real.sin (φ / 2) := by
  have h := Real.sin_mul_sum_sin (n + 1) φ (φ / 2)
  have h1 : ∀ i : ℕ, Real.sin (((i : ℝ) + 1 / 2) * φ) = Real.sin (φ * (i : ℝ) + φ / 2) := by
    intro i
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  rw [eq_div_iff hs, mul_comm, h]
  push_cast
  have e : ((n : ℝ) + 1 - 1) * φ / 2 + φ / 2 = ((n : ℝ) + 1) * φ / 2 := by ring
  rw [e]
  ring

/-- The weight rewrite: `∑ (1 - h/(n+1)) cos(hφ) = weightedCos φ n / (n+1)`. -/
private lemma weighted_eq (φ : ℝ) (n : ℕ) (hn : (n : ℝ) + 1 ≠ 0) :
    (∑ h ∈ Finset.Icc 1 n, (1 - (h : ℝ) / ((n : ℝ) + 1)) * Real.cos ((h : ℝ) * φ))
      = weightedCos φ n / ((n : ℝ) + 1) := by
  rw [eq_div_iff hn, Finset.sum_mul]
  simp only [weightedCos]
  apply Finset.sum_congr rfl
  intro h _
  field_simp [hn]

/-- The averaging recurrence: `weightedCos (n+1) = weightedCos n + cosSum (n+1)`. -/
private lemma weighted_succ (φ : ℝ) (n : ℕ) :
    weightedCos φ (n + 1) = weightedCos φ n + cosSum φ (n + 1) := by
  simp only [weightedCos, cosSum]
  rw [← sum_Icc_one_eq_sum_range (fun h => Real.cos ((h : ℝ) * φ)) (n + 1)]
  rw [Finset.sum_Icc_succ_top (by omega)]
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hA : (∑ k ∈ Finset.Icc 1 n, (((n + 1 : ℕ) : ℝ) + 1 - (k : ℝ)) * Real.cos ((k : ℝ) * φ))
      = (∑ h ∈ Finset.Icc 1 n, (((n : ℝ) + 1) - (h : ℝ)) * Real.cos ((h : ℝ) * φ))
        + (∑ k ∈ Finset.Icc 1 n, Real.cos ((k : ℝ) * φ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  rw [hA]
  push_cast
  ring

/-- Fejér identity: `(n+1) + 2 weightedCos n = (sin((n+1)φ/2)/sin(φ/2))²`. -/
private lemma fejer_core (φ : ℝ) (hs : Real.sin (φ / 2) ≠ 0) (n : ℕ) :
    ((n : ℝ) + 1) + 2 * weightedCos φ n
      = (Real.sin (((n : ℝ) + 1) * φ / 2) / Real.sin (φ / 2)) ^ 2 := by
  have hmain : ((n : ℝ) + 1) + 2 * weightedCos φ n
      = ∑ k ∈ Finset.range (n + 1), (1 + 2 * cosSum φ k) := by
    induction n with
    | zero => simp [weightedCos, cosSum]
    | succ n ih =>
      rw [weighted_succ φ n, Finset.sum_range_succ]
      have e : (((n + 1 : ℕ) : ℝ) + 1) + 2 * (weightedCos φ n + cosSum φ (n + 1))
          = (((n : ℝ) + 1) + 2 * weightedCos φ n) + (1 + 2 * cosSum φ (n + 1)) := by
        push_cast
        ring
      rw [e, ih]
  rw [hmain]
  have hD : ∀ k ∈ Finset.range (n + 1), (1 + 2 * cosSum φ k)
      = Real.sin (((k : ℝ) + 1 / 2) * φ) / Real.sin (φ / 2) := by
    intro k _
    exact dirichlet_closed φ hs k
  rw [Finset.sum_congr rfl hD]
  have hsumdiv : (∑ k ∈ Finset.range (n + 1),
        Real.sin (((k : ℝ) + 1 / 2) * φ) / Real.sin (φ / 2))
      = (∑ k ∈ Finset.range (n + 1), Real.sin (((k : ℝ) + 1 / 2) * φ))
        / Real.sin (φ / 2) := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
  rw [hsumdiv, sum_sin_closed φ hs n, div_div, div_pow]
  ring

/-- The full Fejér identity in the shape of the target sum. -/
private lemma fejer_identity (n : ℕ) (φ : ℝ) (hs : Real.sin (φ / 2) ≠ 0) :
    ((n : ℝ) + 1) * (1 + 2 * ∑ h ∈ Finset.Icc 1 n,
        (1 - (h : ℝ) / ((n : ℝ) + 1)) * Real.cos ((h : ℝ) * φ))
      = (Real.sin (((n : ℝ) + 1) * φ / 2) / Real.sin (φ / 2)) ^ 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [weighted_eq φ n hn]
  have h1 : ((n : ℝ) + 1) * (1 + 2 * (weightedCos φ n / ((n : ℝ) + 1)))
      = ((n : ℝ) + 1) + 2 * weightedCos φ n := by
    field_simp
  rw [h1, fejer_core φ hs n]

/-- Jordan's inequality gives `sin²(π(x + 1/(2q))) ≥ 1/q²` under the hypothesis. -/
private lemma sin_sq_bound (q : ℕ) (hq : 3 ≤ q) (x : ℝ)
    (hx : Int.fract x ≤ 1 - 1 / (q : ℝ)) :
    (1 / (q : ℝ)) ^ 2 ≤ (Real.sin (Real.pi * (x + 1 / (2 * (q : ℝ))))) ^ 2 := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  set f : ℝ := Int.fract x with hf
  set δ : ℝ := f + 1 / (2 * (q : ℝ)) with hδdef
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hδlo : 1 / (2 * (q : ℝ)) ≤ δ := by rw [hδdef]; linarith
  have hδhi : δ ≤ 1 - 1 / (2 * (q : ℝ)) := by
    rw [hδdef]
    have he : (1 : ℝ) - 1 / (q : ℝ) + 1 / (2 * (q : ℝ)) = 1 - 1 / (2 * (q : ℝ)) := by
      field_simp
      ring
    linarith
  have hδpos : 0 < δ := by
    have h2q : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
    linarith
  have hx' : x = (Int.floor x : ℝ) + f := by rw [hf]; exact (Int.floor_add_fract x).symm
  have hper : Real.cos (2 * Real.pi * (x + 1 / (2 * (q : ℝ)))) = Real.cos (2 * Real.pi * δ) := by
    rw [hx', hδdef]
    have harg : 2 * Real.pi * ((Int.floor x : ℝ) + f + 1 / (2 * (q : ℝ)))
        = 2 * Real.pi * (f + 1 / (2 * (q : ℝ))) + (Int.floor x : ℝ) * (2 * Real.pi) := by
      ring
    rw [harg, Real.cos_periodic.int_mul]
  have hsq : (Real.sin (Real.pi * (x + 1 / (2 * (q : ℝ))))) ^ 2
      = (Real.sin (Real.pi * δ)) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub]
    have h2 : Real.cos (2 * (Real.pi * (x + 1 / (2 * (q : ℝ)))))
        = Real.cos (2 * (Real.pi * δ)) := by
      have e1 : 2 * (Real.pi * (x + 1 / (2 * (q : ℝ))))
          = 2 * Real.pi * (x + 1 / (2 * (q : ℝ))) := by ring
      have e2 : 2 * (Real.pi * δ) = 2 * Real.pi * δ := by ring
      rw [e1, e2]
      exact hper
    rw [h2]
  rw [hsq]
  have key : ∀ y : ℝ, 1 / (2 * (q : ℝ)) ≤ y → y ≤ 1 / 2 → 1 / (q : ℝ) ≤ Real.sin (Real.pi * y) := by
    intro y hy1 hy2
    have hy0 : 0 < y := by
      have h2q : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
      linarith
    have h0 : 0 ≤ Real.pi * y := by positivity
    have h1 : Real.pi * y ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin h0 h1
    have he : 2 / Real.pi * (Real.pi * y) = 2 * y := by
      field_simp [Real.pi_ne_zero]
    rw [he] at hj
    have h2y : 1 / (q : ℝ) ≤ 2 * y := by
      have h2 : 2 * (1 / (2 * (q : ℝ))) = 1 / (q : ℝ) := by
        field_simp
      linarith
    linarith
  have hsin_lb : 1 / (q : ℝ) ≤ Real.sin (Real.pi * δ) := by
    by_cases hle : δ ≤ 1 / 2
    · exact key δ hδlo hle
    · have hle' : 1 / 2 < δ := not_le.mp hle
      have hy1 : 1 / (2 * (q : ℝ)) ≤ 1 - δ := by linarith
      have hy2 : 1 - δ ≤ 1 / 2 := by linarith
      have hsin_eq : Real.sin (Real.pi * δ) = Real.sin (Real.pi * (1 - δ)) := by
        have harg : Real.pi * δ = Real.pi - Real.pi * (1 - δ) := by ring
        rw [harg, Real.sin_pi_sub]
      rw [hsin_eq]
      exact key (1 - δ) hy1 hy2
  exact pow_le_pow_left₀ (by positivity) hsin_lb 2

end Mo515540H1

theorem OMA.solution : OMA.R_mo_515540_R1.H1 := by
  intro q hq x hx
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  set θ : ℝ := x + 1 / (2 * (q : ℝ)) with hθ
  set φ : ℝ := 2 * Real.pi * θ with hφ
  set n : ℕ := 2 * q ^ 2 with hn
  have hsin2 : (1 / (q : ℝ)) ^ 2 ≤ (Real.sin (Real.pi * θ)) ^ 2 := by
    rw [hθ]
    exact Mo515540H1.sin_sq_bound q hq x hx
  have hsinne : Real.sin (Real.pi * θ) ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ) < (1 / (q : ℝ)) ^ 2 := by positivity
    rw [h0] at hsin2
    nlinarith [hpos]
  have hφhalf : φ / 2 = Real.pi * θ := by rw [hφ]; ring
  have hsφ : Real.sin (φ / 2) ≠ 0 := by rwa [hφhalf]
  have hid := Mo515540H1.fejer_identity n φ hsφ
  have hcast : ((2 * q ^ 2 + 1 : ℕ) : ℝ) = ((2 * q ^ 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hsum : (∑ h ∈ Finset.Icc (1 : ℕ) (2 * q ^ 2),
        (1 - (h : ℝ) / ((2 * q ^ 2 + 1 : ℕ) : ℝ))
          * Real.cos (2 * Real.pi * (h : ℝ) * θ))
      = (∑ h ∈ Finset.Icc (1 : ℕ) n,
        (1 - (h : ℝ) / ((n : ℝ) + 1)) * Real.cos ((h : ℝ) * φ)) := by
    rw [hn]
    apply Finset.sum_congr rfl
    intro h _
    rw [hcast]
    have harg : 2 * Real.pi * (h : ℝ) * θ = (h : ℝ) * φ := by rw [hφ]; ring
    rw [harg]
  rw [hsum]
  have hargA : ((n : ℝ) + 1) * φ / 2 = ((n : ℝ) + 1) * (Real.pi * θ) := by
    have e : ((n : ℝ) + 1) * φ / 2 = ((n : ℝ) + 1) * (φ / 2) := by ring
    rw [e, hφhalf]
  have hid2 : ((n : ℝ) + 1)
        * (1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) n,
            (1 - (h : ℝ) / ((n : ℝ) + 1)) * Real.cos ((h : ℝ) * φ))
      = (Real.sin (((n : ℝ) + 1) * (Real.pi * θ)) / Real.sin (Real.pi * θ)) ^ 2 := by
    simpa only [hargA, hφhalf] using hid
  have hLmul : (1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) n,
        (1 - (h : ℝ) / ((n : ℝ) + 1)) * Real.cos ((h : ℝ) * φ)) * ((n : ℝ) + 1)
      = (Real.sin (((n : ℝ) + 1) * (Real.pi * θ))) ^ 2 / (Real.sin (Real.pi * θ)) ^ 2 := by
    rw [mul_comm, hid2, div_pow]
  have hratio : (Real.sin (((n : ℝ) + 1) * (Real.pi * θ))) ^ 2
        / (Real.sin (Real.pi * θ)) ^ 2 ≤ (q : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < (Real.sin (Real.pi * θ)) ^ 2)]
    have h1 : (Real.sin (((n : ℝ) + 1) * (Real.pi * θ))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith [hqR]
      calc (1 : ℝ) = (q : ℝ) ^ 2 * (1 / (q : ℝ)) ^ 2 := by
            field_simp
        _ ≤ (q : ℝ) ^ 2 * (Real.sin (Real.pi * θ)) ^ 2 := by gcongr
    linarith
  have hfinal : (1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) n,
        (1 - (h : ℝ) / ((n : ℝ) + 1)) * Real.cos ((h : ℝ) * φ)) ≤ (q : ℝ) ^ 2 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    rw [hLmul]
    exact hratio
  have hlt : (q : ℝ) ^ 2 / ((n : ℝ) + 1) < 1 / 2 := by
    rw [hn]
    have hcast2 : ((2 * q ^ 2 : ℕ) : ℝ) + 1 = 2 * (q : ℝ) ^ 2 + 1 := by push_cast; ring
    rw [hcast2, div_lt_iff₀ (by positivity : 0 < 2 * (q : ℝ) ^ 2 + 1)]
    nlinarith [sq_nonneg (q : ℝ)]
  exact lt_of_le_of_lt hfinal hlt
