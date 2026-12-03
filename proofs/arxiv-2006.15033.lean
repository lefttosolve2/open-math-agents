import OMAStatements.S_arxiv_2006_15033
import Mathlib

/-!
Write v = ![a, b, d]. The equation i (n × v) = v is three scalar equations. Using two of them
and i^2 = -1, b (x^2 - 1) = a (x y - i z) and d (x^2 - 1) = a (x z + i y), so v is the multiple
a / (N (x^2 - 1)) of the polarization vector (N is nonzero, its real part factor is 1).
Conversely the polarization vector satisfies the equations, using x^2 + y^2 + z^2 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_15033.main := by
  intro x y z hs hx v
  have hC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hx1 : (x : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h
    apply hx
    exact_mod_cast sub_eq_zero.mp h
  have hN : OMA.S_arxiv_2006_15033.normalization x ≠ 0 := by
    unfold OMA.S_arxiv_2006_15033.normalization
    apply mul_ne_zero
    · have : Real.sqrt (15 / Real.pi) / 8 ≠ 0 := by positivity
      exact_mod_cast this
    · intro h
      have := congrArg Complex.re h
      simp at this
  unfold OMA.S_arxiv_2006_15033.polarization
  generalize OMA.S_arxiv_2006_15033.normalization x = N at hN ⊢
  obtain ⟨a, b, d, rfl⟩ : ∃ a b d : ℂ, v = ![a, b, d] :=
    ⟨v 0, v 1, v 2, by funext i; fin_cases i <;> rfl⟩
  have hcross : Complex.I • crossProduct ![(x : ℂ), (y : ℂ), (z : ℂ)] ![a, b, d]
      = ![Complex.I * (y * d - z * b), Complex.I * (z * a - x * d),
          Complex.I * (x * b - y * a)] := by
    funext i; fin_cases i <;> rfl
  rw [hcross]
  constructor
  · intro h
    have E1 : Complex.I * (z * a - x * d) = b := congrFun h 1
    have E2 : Complex.I * (x * b - y * a) = d := congrFun h 2
    have hb : b * ((x : ℂ) ^ 2 - 1) = a * (x * y - Complex.I * z) := by
      linear_combination E1 - Complex.I * x * E2 - (x * y * a - x ^ 2 * b) * hI
    have hd : d * ((x : ℂ) ^ 2 - 1) = a * (x * z + Complex.I * y) := by
      linear_combination E2 + Complex.I * x * E1 - (x * z * a - x ^ 2 * d) * hI
    refine ⟨a / (N * ((x : ℂ) ^ 2 - 1)), ?_⟩
    funext i; fin_cases i
    · show a = a / (N * ((x : ℂ) ^ 2 - 1)) * (N * ((x : ℂ) ^ 2 - 1))
      exact (div_mul_cancel₀ a (mul_ne_zero hN hx1)).symm
    · show b = a / (N * ((x : ℂ) ^ 2 - 1)) * (N * (x * y - Complex.I * z))
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hN hx1)]
      linear_combination N * hb
    · show d = a / (N * ((x : ℂ) ^ 2 - 1)) * (N * (x * z + Complex.I * y))
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hN hx1)]
      linear_combination N * hd
  · rintro ⟨c, hc⟩
    have ha : a = c * (N * ((x : ℂ) ^ 2 - 1)) := congrFun hc 0
    have hb : b = c * (N * (x * y - Complex.I * z)) := congrFun hc 1
    have hd : d = c * (N * (x * z + Complex.I * y)) := congrFun hc 2
    rw [ha, hb, hd]
    funext i; fin_cases i
    · show Complex.I * (y * (c * (N * (x * z + Complex.I * y)))
          - z * (c * (N * (x * y - Complex.I * z)))) = c * (N * ((x : ℂ) ^ 2 - 1))
      linear_combination (c * N * (y ^ 2 + z ^ 2)) * hI - (c * N) * hC
    · show Complex.I * (z * (c * (N * ((x : ℂ) ^ 2 - 1)))
          - x * (c * (N * (x * z + Complex.I * y)))) = c * (N * (x * y - Complex.I * z))
      linear_combination (-(c * N) * x * y) * hI
    · show Complex.I * (x * (c * (N * (x * y - Complex.I * z)))
          - y * (c * (N * ((x : ℂ) ^ 2 - 1)))) = c * (N * (x * z + Complex.I * y))
      linear_combination (-(c * N) * x * z) * hI
