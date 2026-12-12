import OMAStatements.S_mo_338244
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_338244 Finset Polynomial
namespace CircleSamples

lemma cancel {ζ : ℂ} {n k : ℕ} (hζ : IsPrimitiveRoot ζ (n+1)) (hk : k < n) :
    ∑ j ∈ range (n+1), (ζ^(k+1))^j = 0 := by
  have a := hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero k) (Nat.succ_lt_succ hk)
  apply mul_right_cancel₀ (sub_ne_zero.mpr a)
  rw [geom_sum_mul, zero_mul, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

lemma fourier (a : ℕ → ℂ) (r ζ : ℂ) (n : ℕ) (hζ : IsPrimitiveRoot ζ (n+1)) :
    ∑ j ∈ range (n+1), ζ^j * (∑ k ∈ range (n+1), a k * (r * ζ^j)^k) =
    a n * (((n+1 : ℕ) : ℂ) * r^n) := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  have term (k j : ℕ) :
      ζ^j * (a k * (r * ζ^j)^k) = (a k * r^k) * (ζ^(k+1))^j := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j k, Nat.add_mul, pow_add, one_mul]
    ring
  simp_rw [term, ← Finset.mul_sum]
  rw [sum_eq_single n]
  · simp [hζ.pow_eq_one]; ring
  · intro k hk hkn
    rw [cancel hζ (by have := mem_range.mp hk; omega), mul_zero]
  · intro h; exact (h (mem_range.mpr (Nat.lt_succ_self n))).elim

lemma tail (a : ℕ → ℂ) (ha : ∀ j, ‖a j‖ ≤ 1) (x z : ℂ)
    (hs : HasSum (fun j : ℕ => a j * z^j) x) (r : ℝ) (hr : ‖z‖ = r) (hl : r < 1)
    (n : ℕ) :
    ‖x - ∑ k ∈ range (n+1), a k * z^k‖ ≤ r^(n+1) * (1-r)⁻¹ := by
  have h := (hasSum_nat_add_iff' (n+1)).mpr hs
  refine h.norm_le_of_bounded ((hasSum_geometric_of_lt_one (hr ▸ norm_nonneg z) hl).mul_left _) ?_
  intro j
  rw [norm_mul, norm_pow, hr, Nat.add_comm, pow_add]
  exact mul_le_of_le_one_left (by have : 0 ≤ r := hr ▸ norm_nonneg z; positivity) (ha _)


lemma hidden (n : ℕ) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ P : ℂ[X], (∀ j, ‖P.coeff j‖ ≤ 1) ∧ P.coeff n = 1 / 2^n ∧
      (∀ i, P.eval (z i) = 0) ∧ ∀ j, n < j → P.coeff j = 0 := by
  induction n with
  | zero =>
    refine ⟨1,?_,by simp,fun i => i.elim0,?_⟩
    · intro j
      cases j <;> simp [Polynomial.coeff_one]
    · intro j hj
      cases j <;> simp_all [Polynomial.coeff_one]
  | succ n ih =>
    obtain ⟨Q,b,top,roots,high⟩ := ih (fun i => z i.succ) (fun i => hz i.succ)
    let w := z 0
    have bound (i) : ‖Q.coeff i * w‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hz 0)).trans (b i)
    refine ⟨C (1/2) * (Q * (X-C w)),?_,?_,?_,?_⟩
    · intro j
      rw [coeff_C_mul, norm_mul]
      have r : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
      rw [r]
      cases j with
      | zero =>
        rw [mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C,zero_sub,norm_neg]
        linarith [bound 0]
      | succ i =>
        rw [coeff_mul_X_sub_C]
        linarith [norm_sub_le (Q.coeff i) (Q.coeff (i+1)*w),b i,bound (i+1)]
    · rw [coeff_C_mul,coeff_mul_X_sub_C,high _ (Nat.lt_succ_self _),top,zero_mul,sub_zero,pow_succ]
      ring
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [w]
      · simp [roots j]
    · intro j hj
      obtain _|j := j
      · omega
      rw [coeff_C_mul,coeff_mul_X_sub_C,high j (by omega),high (j+1) (by omega)]
      ring

lemma upper (n : ℕ) (a : ℕ → ℂ) (f : ℂ → ℂ) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hf : ∀ z, ‖z‖ < 1 → HasSum (fun j : ℕ => a j * z^j) (f z))
    (r δ : ℝ) (hr : 0 < r) (hl : r < 1)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (n+1)) (y : ℕ → ℂ)
    (hy : ∀ j < n+1, ‖y j - f (r * ζ^j)‖ ≤ δ) :
    ‖extract n r ζ y - a n‖ ≤ δ / r^n + r / (1-r) := by
  let w : ℂ := ((n+1 : ℕ) : ℂ) * (r:ℂ)^n
  have norm : ‖w‖ = ((n+1 : ℕ) : ℝ) * r^n := by
    unfold w
    rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have pos : 0 < ‖w‖ := by rw [norm]; positivity
  have nz := norm_pos_iff.mp pos
  let p (j : ℕ) := ∑ k ∈ range (n+1), a k * (r*ζ^j)^k
  have err (j : ℕ) (hj : j ∈ range (n+1)) :
      ‖ζ^j * y j - ζ^j * p j‖ ≤ δ + r^(n+1) * (1-r)⁻¹ := by
    have unit := hζ.norm'_eq_one (Nat.succ_ne_zero _)
    have eq : ‖(r:ℂ)*ζ^j‖ = r := by
      rw [norm_mul, norm_pow, unit, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [← mul_sub,norm_mul,norm_pow,unit,one_pow,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub (y j) (f (r * ζ^j)) (p j)).trans
      (add_le_add (hy j (mem_range.mp hj)) (tail a ha _ _ (hf _ (eq.trans_lt hl)) r eq hl n))
  have id : extract n r ζ y - a n =
      (∑ j ∈ range (n+1), (ζ^j * y j - ζ^j * p j)) / w := by
    rw [sum_sub_distrib]
    unfold p
    rw [fourier a _ _ _ hζ, sub_div, mul_div_cancel_right₀ _ nz]
    rfl
  rw [id, norm_div, div_le_iff₀ pos, norm]
  apply le_trans (norm_sum_le_of_le _ err)
  rw [Finset.sum_const,card_range,nsmul_eq_mul]
  have hp : 0 < 1-r := by linarith
  field_simp
  exact le_of_eq (by ring)
end CircleSamples

theorem OMA.solution : type_of% @OMA.S_mo_338244.main := by
  intro n
  refine ⟨fun a f ha hf r δ hr hl _ => CircleSamples.upper n a f ha hf r δ hr hl, ?_⟩
  intro z hz
  obtain ⟨p,b,c,h,_⟩ := CircleSamples.hidden n z hz
  exact ⟨p,b,c,h⟩


