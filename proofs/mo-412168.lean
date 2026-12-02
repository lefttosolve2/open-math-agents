import OMAStatements.S_mo_412168
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

-- Problem: addition theorem for the cyclic analogues of cosh, sinh (MathOverflow 412168)
-- Upstream: formal-conjectures statements/mo-412168.lean (declaration OMA.S_mo_412168.main)
-- Credit: @yhay81
-- With ω a primitive cube root of unity, t_k x = (e^x + ω^(2k) e^(ωx) + ω^k e^(ω²x)) / 3
-- (the exponential series filtered by n ≡ k mod 3); then use e^(a(x+y)) = e^(ax) e^(ay).

namespace OMA.P412168

noncomputable def w : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem w_sq : w ^ 2 + w + 1 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [w, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem w_cube : w ^ 3 = 1 := by linear_combination (w - 1) * w_sq

theorem w_pow (n : ℕ) : w ^ n = w ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, w_cube, one_pow, one_mul]

theorem coeff (n k : ℕ) (hk : k < 3) :
    (1 + w ^ (n + 2 * k) + w ^ (2 * n + k)) / 3 = if n % 3 = k then 1 else 0 := by
  rw [w_pow (n + 2 * k), w_pow (2 * n + k)]
  have e1 : (n + 2 * k) % 3 = (n % 3 + 2 * k) % 3 := by omega
  have e2 : (2 * n + k) % 3 = (2 * (n % 3) + k) % 3 := by omega
  rw [e1, e2]
  have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize n % 3 = r at hr ⊢
  interval_cases r <;> interval_cases k <;> norm_num <;>
    first | linear_combination w_sq | linear_combination (1 / 3 : ℂ) * w_sq

theorem decomp (x : ℂ) (k : ℕ) (hk : k < 3) :
    HasSum (fun m : ℕ => x ^ (3 * m + k) / ((3 * m + k).factorial : ℂ))
      ((Complex.exp x + w ^ (2 * k) * Complex.exp (w * x) + w ^ k * Complex.exp (w ^ 2 * x)) / 3) := by
  rw [Complex.exp_eq_exp_ℂ]
  have h0 := NormedSpace.expSeries_div_hasSum_exp x
  have h1 := NormedSpace.expSeries_div_hasSum_exp (w * x)
  have h2 := NormedSpace.expSeries_div_hasSum_exp (w ^ 2 * x)
  have hs := ((h0.add (h1.mul_left (w ^ (2 * k)))).add (h2.mul_left (w ^ k))).div_const 3
  let f : ℕ → ℂ := fun n => if n % 3 = k then x ^ n / (n.factorial : ℂ) else 0
  have hf : HasSum f
      ((NormedSpace.exp x + w ^ (2 * k) * NormedSpace.exp (w * x) +
        w ^ k * NormedSpace.exp (w ^ 2 * x)) / 3) := by
    have hfeq : (fun i : ℕ => (x ^ i / (i.factorial : ℂ) + w ^ (2 * k) * ((w * x) ^ i / (i.factorial : ℂ)) +
        w ^ k * ((w ^ 2 * x) ^ i / (i.factorial : ℂ))) / 3) = f := by
      funext n
      have hc := coeff n k hk
      simp only [f]
      rw [show (x ^ n / (n.factorial : ℂ) + w ^ (2 * k) * ((w * x) ^ n / (n.factorial : ℂ)) +
          w ^ k * ((w ^ 2 * x) ^ n / (n.factorial : ℂ))) / 3 =
          x ^ n / (n.factorial : ℂ) * ((1 + w ^ (n + 2 * k) + w ^ (2 * n + k)) / 3) by
        rw [mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]; ring, hc]
      split_ifs <;> simp
    rw [hfeq] at hs
    exact hs
  have hinj : Function.Injective (fun m : ℕ => 3 * m + k) := by
    intro a b h
    simp only at h
    omega
  have hzero : ∀ n, n ∉ Set.range (fun m : ℕ => 3 * m + k) → f n = 0 := by
    intro n hn
    simp only [f]
    rw [if_neg]
    intro h
    apply hn
    exact ⟨n / 3, show 3 * (n / 3) + k = n by omega⟩
  have := (hinj.hasSum_iff hzero).2 hf
  convert this using 1
  funext m
  simp only [f, Function.comp]
  rw [if_pos (by omega)]

theorem t_eq (x : ℂ) (k : ℕ) (hk : k < 3) :
    ∑' n : ℕ, x ^ (3 * n + k) / ((3 * n + k).factorial : ℂ) =
      (Complex.exp x + w ^ (2 * k) * Complex.exp (w * x) + w ^ k * Complex.exp (w ^ 2 * x)) / 3 :=
  (decomp x k hk).tsum_eq

end OMA.P412168

open OMA.P412168 in
theorem OMA.solution : type_of% @OMA.S_mo_412168.main := by
  intro x y t
  have ht : ∀ k z, k < 3 → t k z = (Complex.exp z + w ^ (2 * k) * Complex.exp (w * z) +
      w ^ k * Complex.exp (w ^ 2 * z)) / 3 := fun k z hk => t_eq z k hk
  have e0 : ∀ z, t 0 z = _ := fun z => ht 0 z (by norm_num)
  have e1 : ∀ z, t 1 z = _ := fun z => ht 1 z (by norm_num)
  have e2 : ∀ z, t 2 z = _ := fun z => ht 2 z (by norm_num)
  rw [e0, e0, e0, e1, e1, e1, e2, e2, e2]
  simp only [mul_add, Complex.exp_add]
  set A := Complex.exp x
  set B := Complex.exp (w * x)
  set C := Complex.exp (w ^ 2 * x)
  set D := Complex.exp y
  set E := Complex.exp (w * y)
  set F := Complex.exp (w ^ 2 * y)
  have h3 := w_cube
  have h1 := w_sq
  have p4 : w ^ 4 = w := by linear_combination w * h3
  have p5 : w ^ 5 = w ^ 2 := by linear_combination w ^ 2 * h3
  have p6 : w ^ 6 = 1 := by linear_combination (w ^ 3 + 1) * h3
  have p7 : w ^ 7 = w := by linear_combination (w ^ 4 + w) * h3
  have p8 : w ^ 8 = w ^ 2 := by linear_combination (w ^ 5 + w ^ 2) * h3
  have p2 : w ^ 2 = -1 - w := by linear_combination h1
  refine ⟨?_, ?_, ?_⟩ <;>
  · ring_nf
    simp only [h3, p4, p5, p6, p7, p8]
    ring_nf
    simp only [p2]
    ring_nf
