import Mathlib

/-!
# MathOverflow 201098: Oscillation aspects of two-way infinite alternating series

Source: https://mathoverflow.net/questions/201098
Credit: @YevhenDiachenko0

f(x) = ∑_{k≥0} (-1)^k x^(2^k) on (0,1). Expanding x^(2^k) = ∑_m (2^k log x)^m / m! and swapping
the sums, the inner divergent series ∑_k (-1)^k (2^m)^k is evaluated as 1/(1+2^m) (its Abel
value), giving the asker's double-series function g(x) = ∑_{m≥0} (log x)^m / (m! (1+2^m)); more
generally g_b(x) = ∑_m (log x)^m / (m! (1+b^m)) for the base map x ↦ x^b, b > 1 real.
d = f - g. We settle the two precise questions of the post:
Q2 (is the amplitude of d constant?): d(x^2) = -d(x) on (0,1), so d is periodic in the iteration
height h (x_h = x^(2^h)); on every half period [x^2, x] the function |d| takes exactly its set of
values on (0,1), and on every period [x^4, x] d takes exactly its set of values on (0,1) (same
maximum and minimum everywhere).
Q4 (g_b(x) = x - s_{b,hi}(x) with s_{b,hi}(x) = x_0 - x_{-1} + x_{-2} - ..., x_{-h} = x^(b^(-h))):
s_{b,hi} diverges in the ordinary sense (its terms tend to ±1), so it is read as an Abel sum:
lim_{r→1-} ∑_h (-1)^h x^(b^(-h)) r^h exists and equals x - g_b(x), for every real b > 1.
-/

namespace OMA.S_mo_201098

noncomputable def f (x : ℝ) : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k * x ^ (2 ^ k)

noncomputable def gb (b x : ℝ) : ℝ := ∑' m : ℕ, Real.log x ^ m / (m.factorial * (1 + b ^ m))

noncomputable def g (x : ℝ) : ℝ := gb 2 x

noncomputable def d (x : ℝ) : ℝ := f x - g x

theorem main :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, d (x ^ 2) = - d x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (fun y => |d y|) '' Set.Icc (x ^ 2) x = (fun y => |d y|) '' Set.Ioo 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, d '' Set.Icc (x ^ 4) x = d '' Set.Ioo 0 1) ∧
    (∀ b : ℝ, 1 < b → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun r : ℝ => ∑' h : ℕ, (-1 : ℝ) ^ h * x ^ ((b ^ h)⁻¹) * r ^ h)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (x - gb b x))) := by
  sorry

end OMA.S_mo_201098
