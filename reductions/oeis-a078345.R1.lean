import OMAStatements.S_oeis_a078345

/-!
Source: https://oeis.org/A078345
Credit: @Dugongue. The quadratic-algebra argument follows `proofs/oeis-a257979.lean`
(@perturbedmuffin).

Primes congruent to one or four modulo five have Fibonacci residue one.
Their count contributes one half of `x / log x` by the prime number theorem
in arithmetic progressions. The remaining terms need a counting asymptotic
with coefficient below `13/14`.
-/

namespace OMA.R_oeis_a078345_R1

open Filter QuadraticAlgebra OMA.S_oeis_a078345
open scoped Topology

private theorem fib_root {R : Type*} [CommRing R] (n : ℕ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra R 1 1) ^ (n + 1) =
      ⟨(Nat.fib n : R), (Nat.fib (n + 1) : R)⟩ := by
  induction n with
  | zero => simp [QuadraticAlgebra.omega]
  | succ n ih =>
    rw [pow_succ', ih, QuadraticAlgebra.omega_mul_mk, Nat.fib_add_two]
    simp

private theorem split_prime_mem {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hmod : p % 5 = 1 ∨ p % 5 = 4) : p ∈ termSet := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A := QuadraticAlgebra (ZMod p) 1 1
  let x : A := QuadraticAlgebra.omega
  let : CharP A p := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := ZMod p) (a := 1) (b := 1)) p
  have hpow (z : ZMod p) := congrArg (algebraMap (ZMod p) A) (ZMod.pow_card z)
  have ht : (2 : A)^p = 2 := by simpa only [map_pow, map_ofNat] using hpow 2
  have hdisc : (2 * x - 1)^2 = (5 : A) := by
    ext <;> norm_num [x, A, pow_two, re_ofNat, im_ofNat]
  have hrecon : p - 1 + 1 = p := by have := hp.pos; omega
  have hfib : x^p = ⟨(Nat.fib (p - 1) : ZMod p), (Nat.fib p : ZMod p)⟩ := by
    simpa only [hrecon] using (fib_root (R := ZMod p) (p - 1))
  have hodd' := hp.mod_two_eq_one_iff_ne_two.mpr hodd
  have hfrob : 2 * x^p - 1 = (2 * x - 1) * algebraMap (ZMod p) A ((5 : ZMod p)^(p/2)) := calc
    _ = (2 * x - 1)^p := by rw [sub_pow_char, mul_pow, ht, one_pow]
    _ = (2 * x - 1) * ((2 * x - 1)^2)^(p/2) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    _ = _ := by rw [hdisc, map_pow, map_ofNat]
  have hchi : (jacobiSym (p : ℤ) 5 : ZMod p) = (5 : ZMod p)^(p/2) := by
    have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hodd
    rw [← jacobiSym.legendreSym.to_jacobiSym, ← hrec]
    simpa only [Nat.cast_ofNat, Int.cast_ofNat] using legendreSym.eq_pow p (5 : ℤ)
  have hJ : jacobiSym (p : ℤ) 5 = 1 := by
    rw [jacobiSym.mod_left]
    change jacobiSym ((p : ℤ) % 5) 5 = 1
    rcases hmod with hm | hm
    · have hm' : (p : ℤ) % 5 = 1 := by exact_mod_cast hm
      rw [hm', jacobiSym.one_left]
    · have hm' : (p : ℤ) % 5 = 4 := by exact_mod_cast hm
      rw [hm', show (4 : ℤ) = 2 ^ 2 by norm_num]
      exact jacobiSym.sq_one' (by decide : Int.gcd 2 5 = 1)
  rw [hfib, ← hchi, hJ] at hfrob
  have hi := congrArg QuadraticAlgebra.im hfrob
  norm_num [A, x, re_ofNat, im_ofNat] at hi
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have hcast : (Nat.fib p : ZMod p) = 1 := by
    apply (mul_left_cancel₀ h2)
    linear_combination hi
  have hres : Nat.fib p % p = 1 := by
    have heq := congrArg ZMod.val hcast
    simpa [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hp.one_lt] using heq
  change 1 ≤ p ∧ (Nat.fib p % p) ∣ Nat.fib (Nat.fib p % p)
  exact ⟨hp.one_lt.le, hres ▸ one_dvd _⟩

private theorem count_split (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ k, P k → Q k) (x : ℕ) :
    Nat.count P x + Nat.count (fun k => Q k ∧ ¬P k) x = Nat.count Q x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ]
    by_cases hp : P x
    · simp [hp, h x hp, ← ih, Nat.add_right_comm]
    · by_cases hq : Q x <;> simp [hp, hq, ← ih, Nat.add_assoc]

private theorem invert_count (P : ℕ → Prop) [DecidablePred P] {δ : ℝ}
    (hi : (Set.ofPred P).Infinite) (hδ : 0 < δ)
    (hcount : Tendsto (fun x : ℕ => (Nat.count P (x + 1) : ℝ) * Real.log x / x) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => (Nat.nth P n : ℝ) / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)))
      atTop (𝓝 δ⁻¹) := by
  let X := Nat.nth P
  have hX : Tendsto X atTop atTop := (Nat.nth_strictMono hi).tendsto_atTop
  have hXreal : Tendsto (fun n : ℕ => (X n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have hlogX : Tendsto (fun n : ℕ => Real.log (X n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hXreal
  have hA : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.log (X n : ℝ) / X n) atTop (𝓝 δ) := by
    have h := hcount.comp hX
    change Tendsto (fun n : ℕ => (Nat.count P (X n + 1) : ℝ) * Real.log (X n : ℝ) / X n)
      atTop (𝓝 δ) at h
    simpa only [X, Nat.count_nth_succ_of_infinite hi, Nat.cast_add, Nat.cast_one] using h
  have hlogA := (Real.continuousAt_log hδ.ne').tendsto.comp hA
  have hsmallA := hlogA.div_atTop hlogX
  have hsmallLog : Tendsto (fun n : ℕ => Real.log (Real.log (X n : ℝ)) / Real.log (X n : ℝ))
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogX
  have hL := (hsmallA.sub hsmallLog).const_add (1 : ℝ)
  rw [sub_zero, add_zero] at hL
  have hL' : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log (X n : ℝ)) atTop (𝓝 1) := by
    refine hL.congr' ?_
    filter_upwards [hX.eventually_ge_atTop 2] with n hn
    have hx : (1 : ℝ) < (X n : ℝ) := by exact_mod_cast (show 1 < X n by omega)
    have hl := Real.log_pos hx
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    change 1 + (Real.log (((n : ℝ) + 1) * Real.log (X n : ℝ) / X n) / Real.log (X n : ℝ) -
      Real.log (Real.log (X n : ℝ)) / Real.log (X n : ℝ)) = _
    rw [Real.log_div (mul_pos hnpos hl).ne' (by positivity), Real.log_mul hnpos.ne' hl.ne',
      sub_div, add_div, div_self hl.ne']
    ring
  have hout := (hA.inv₀ hδ.ne').mul (hL'.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at hout
  refine hout.congr' ?_
  filter_upwards [hX.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with n hx hn
  have hx' : (1 : ℝ) < (X n : ℝ) := by exact_mod_cast (show 1 < X n by omega)
  have hn' : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (show 1 < n + 1 by omega)
  have hlogX' := (Real.log_pos hx').ne'
  have hlogn' := (Real.log_pos hn').ne'
  have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
  change (((n : ℝ) + 1) * Real.log (X n : ℝ) / X n)⁻¹ *
    (Real.log ((n : ℝ) + 1) / Real.log (X n : ℝ))⁻¹ = _
  rw [inv_div, inv_div]
  field_simp
  rfl

/-- The prime number theorem for the two residue classes that give residue one. -/
def H1 : Prop := Tendsto (fun x : ℕ =>
    (Nat.count (fun p => p.Prime ∧ p ≠ 2 ∧ (p % 5 = 1 ∨ p % 5 = 4)) (x + 1) : ℝ) *
      Real.log x / x) atTop (𝓝 (1 / 2))

open Classical in
/-- Terms outside those prime classes have an asymptotic counting coefficient
strictly below `13/14` on the `x / log x` scale. -/
def H2 : Prop := ∃ β : ℝ, 0 ≤ β ∧ β < 13 / 14 ∧ Tendsto (fun x : ℕ =>
    (Nat.count (fun k => k ∈ termSet ∧ ¬(k.Prime ∧ k ≠ 2 ∧ (k % 5 = 1 ∨ k % 5 = 4))) (x + 1) : ℝ) *
      Real.log x / x) atTop (𝓝 β)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078345.main := by
  intro h₁ ⟨β, hβ, hβ', h₂⟩
  classical
  let P := fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ (p % 5 = 1 ∨ p % 5 = 4)
  let Q := fun k : ℕ => k ∈ termSet
  have hsub : ∀ p, P p → Q p := fun _ h => split_prime_mem h.1 h.2.1 h.2.2
  have hi : (Set.ofPred Q).Infinite := by
    apply (Nat.infinite_setOfPred_prime_modEq_one (k := 5) (by decide)).mono
    rintro p ⟨hp, hm⟩
    have hmod : p % 5 = 1 := hm
    exact hsub p ⟨hp, by omega, Or.inl hmod⟩
  let δ := (1 / 2 : ℝ) + β
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ' : δ < 10 / 7 := by dsimp [δ]; linarith
  have hsum := h₁.add h₂
  have hcount : Tendsto (fun x : ℕ => (Nat.count Q (x + 1) : ℝ) * Real.log x / x) atTop (𝓝 δ) := by
    refine hsum.congr' (Eventually.of_forall fun x => ?_)
    have hcast : (Nat.count P (x + 1) : ℝ) + (Nat.count (fun k => Q k ∧ ¬P k) (x + 1) : ℝ) =
        Nat.count Q (x + 1) := by exact_mod_cast count_split P Q hsub (x + 1)
    change (Nat.count P (x + 1) : ℝ) * Real.log x / x +
      (Nat.count (fun k => Q k ∧ ¬P k) (x + 1) : ℝ) * Real.log x / x = _
    rw [← add_div, ← add_mul, hcast]
  refine ⟨δ⁻¹, ?_, invert_count Q hi hδ hcount⟩
  rw [← one_div]
  exact (lt_div_iff₀ hδ).2 (by linarith)

end OMA.R_oeis_a078345_R1
