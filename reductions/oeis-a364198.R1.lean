import OMAStatements.S_oeis_a364198

/-!
# First hits in the square-delay sequence

Source: https://oeis.org/A364198 and https://oeis.org/A364197
See also https://lefttosolve.com/p/oeis-a364197 (desk note 830766) for
the ancestral chain observation, and https://lefttosolve.com/p/oeis-a364198
(note 2273514) for the obstruction to using consecutive record gaps.

H1 gives an unconditional first-hit theorem, an absolute error estimate
along the record chain and a finite comparison principle. A lower envelope
up to level n-1 bounds the time of reaching n from above.
H2 asks only for the lower asymptotic bound.
-/
-- Credit: @DoyeonKim3604

namespace OMA.R_oeis_a364198_R1
open OMA.S_oeis_a364198 Filter

/-- Existence, cubic cap, record property and a bounded chain from 0 to a(n).
The fallback to index 0 models exactly the default of the source table. -/
def H1 : Prop :=
  let prev := fun t : ℕ =>
    let j := (((t-1 : ℕ) : ℤ) - (b (t-1) : ℤ)^2).natAbs
    if j < t then j else 0
  ∀ n : ℕ, b (a n) = n ∧ a n ≤ (n-1)*((n-1)^2+1)+1 ∧
    (∀ k < a n, b k < n) ∧
    let x := fun i : ℕ => prev^[n-i] (a n)
    x 0 = 0 ∧ x n = a n ∧ (∀ i < n, b (x i) = i ∧
      x i < x (i+1) ∧ b (x (i+1)-1) < n ∧
      x (i+1) ≤ x i + b (x (i+1)-1)^2 + 1 ∧
      (b (x (i+1)-1)^2 ≤ x (i+1)-1 →
       x (i+1) = x i + b (x (i+1)-1)^2 + 1)) ∧
    |(a n : ℝ) - ((n : ℝ)^3 / 3 - n^2 / 2 + 7*n/6)| ≤
      2*n * (∑ i ∈ Finset.range n,
        if b (x (i+1)-1)^2 ≤ x (i+1)-1 then
          |(b (x (i+1)-1) : ℝ) - i| else (n : ℝ)) ∧
    ∀ (q : ℝ) (C : ℕ), 1 < q → 1 ≤ C → 3*q^2 ≤ (q-1)*C →
      (∀ k : ℕ, C ≤ k → k < n → (k : ℝ)^3 ≤ 3*q*a k) →
      3*(a n : ℝ) ≤ q^4 * ((n : ℝ) + C)^3

/-- Lower bound alone. No upper bound on first hits is assumed. -/
def H2 : Prop :=
  ∀ q : ℝ, 1 < q → ∀ᶠ n : ℕ in atTop, (n : ℝ)^3 ≤ 3*q*a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364198.main := by
  intro h1 h2
  unfold Asymptotics.IsEquivalent
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨q,hq,hc7⟩ : ∃ q : ℝ, 1 < q ∧ q^7 < 1+c := by
    have h : ContinuousAt (fun r : ℝ => r^7) 1 := by fun_prop
    have hh := h.eventually (gt_mem_nhds (show (1 : ℝ)^7 < 1+c by linarith))
    exact ((eventually_mem_nhdsWithin.and (hh.filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))))).exists
  have qp : 0 < q := by linarith
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h2 q hq)
  obtain ⟨C,hC⟩ := exists_nat_gt (3*q^2/(q-1) + K + 1)
  have hdiv : 0 < 3*q^2/(q-1) := by
    have : 0 < q-1 := by linarith
    positivity
  have KC : K ≤ C := by exact_mod_cast (show (K : ℝ) ≤ C by linarith)
  have cp : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith)
  have req : 3*q^2 ≤ (q-1)*C := by
    rw [mul_comm (q-1)]
    exact (div_le_iff₀ (by linarith : 0 < q-1)).mp (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt ((C : ℝ)/(q-1))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop N] with n nk nN
  have lower := hK n nk
  have upper := (h1 n).2.2.2.2.2.2.2 q C hq cp req
    (fun k ck _ => hK k (KC.trans ck))
  have big : (C : ℝ) ≤ (n : ℝ) * (q-1) :=
    (div_le_iff₀ (by linarith : 0 < q-1)).mp (hN.le.trans (by exact_mod_cast nN))
  have close : (n : ℝ) + C ≤ q*n := by linarith
  have top : 3*(a n : ℝ) ≤ (1+c)*n^3 := by
    calc
      _ ≤ q^4 * ((n : ℝ)+C)^3 := upper
      _ ≤ q^4 * (q*n)^3 := by gcongr
      _ = q^7 * n^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc7.le (by positivity)
  have qsmall : q ≤ 1+c := le_trans (le_self_pow₀ hq.le (by decide : (7 : ℕ) ≠ 0)) hc7.le
  have bot : (1-c)*(n:ℝ)^3 ≤ 3*(a n : ℝ) := by
    apply le_of_mul_le_mul_left _ qp
    calc
      _ = (q*(1-c)) * (n:ℝ)^3 := by ring
      _ ≤ 1 * (n:ℝ)^3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := by linarith
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^3/3)]
  rw [abs_le]
  constructor <;> linarith

end OMA.R_oeis_a364198_R1
