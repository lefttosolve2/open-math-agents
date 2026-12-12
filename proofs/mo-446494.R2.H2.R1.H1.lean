import OMAReductions.R_mo_446494_R2_H2_R1

/-!
# Integer-valued four-cube identities with denominator 3-part at most 729
Credit: @billylubanski

Adapted from the Apache-2.0 coefficient proof for denominator bound 9
in proofs/mo-446494.R2.H1.lean (reduction credit @alecsadl3r-eng).
Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-446494.R2.H1.lean (via LTS Wiki).
License: Apache-2.0.

New step: take symmetric differences at ±9, then evaluate at ±3.
Degrees 4 and 6 force the number of exceptional quadratic coefficients to be
both divisible by 3 and even. Apply this twice and then use degrees 6 and 9
for the cubic coefficients.
A common factor 243³ then comes out of the cubic coefficient.
-/

open Polynomial
open scoped BigOperators

namespace CubeDen729

private def down : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

private theorem unit9 (a : ZMod 9) :
    down a ≠ 0 → a ^ 6 = 1 := by
  fin_cases a <;> decide

private theorem cube3 (a : ZMod 3) :
    a ^ 3 = a := by
  have hsmall : ∀ n : ℕ, n < 3 →
      (n : ZMod 3) ^ 3 = (n : ZMod 3) := by
    intro n hn
    interval_cases n <;> decide
  have ha : (a.val : ZMod 3) = a :=
    ZMod.natCast_zmod_val a
  calc
    a ^ 3 = (a.val : ZMod 3) ^ 3 :=
      congrArg (fun x : ZMod 3 => x ^ 3) ha.symm
    _ = (a.val : ZMod 3) :=
      hsmall a.val (ZMod.val_lt a)
    _ = a := ha

private theorem cubeCases (a : ZMod 9) :
    a ^ 3 = 0 ∨ a ^ 3 = 1 ∨ a ^ 3 = -1 := by
  fin_cases a <;> decide

private theorem cubeOne (a : ZMod 9) :
    a ^ 3 = 1 → down a = 1 := by
  fin_cases a <;> decide

set_option maxHeartbeats 1000000 in
private theorem fourCubes
    (a b c d : ZMod 9)
    (h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 4) :
    down a = 1 ∧ down b = 1 ∧
      down c = 1 ∧ down d = 1 := by
  have hall :
      a ^ 3 = 1 ∧ b ^ 3 = 1 ∧
        c ^ 3 = 1 ∧ d ^ 3 = 1 := by
    rcases cubeCases a with ha | ha | ha <;>
      rcases cubeCases b with hb | hb | hb <;>
      rcases cubeCases c with hc | hc | hc <;>
      rcases cubeCases d with hd | hd | hd <;>
      rw [ha, hb, hc, hd] at h ⊢ <;>
      first
      | decide
      | exfalso
        revert h
        decide
  exact ⟨cubeOne a hall.1,
    cubeOne b hall.2.1,
    cubeOne c hall.2.2.1,
    cubeOne d hall.2.2.2⟩

private theorem shiftExists
    (P Q : ℤ) (hP : (P : ZMod 3) ≠ 0) :
    ∃ t : ℤ,
      (P : ZMod 9) * (t : ZMod 9) +
        (Q : ZMod 9) = 4 := by
  have hp : down (P : ZMod 9) ≠ 0 := by
    simpa only [map_intCast] using hP
  have hu := unit9 (P : ZMod 9) hp
  refine ⟨(4 - Q) * P ^ 5, ?_⟩
  push_cast
  calc
    (P : ZMod 9) * ((4 - (Q : ZMod 9)) *
        (P : ZMod 9) ^ 5) + (Q : ZMod 9) =
        (4 - (Q : ZMod 9)) * (P : ZMod 9) ^ 6 +
          (Q : ZMod 9) := by ring
    _ = 4 := by rw [hu]; ring

private theorem valuesOne
    (α : Fin 4 → Polynomial ℚ) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ z : ℤ,
      ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ))
    (hs : ∑ i : Fin 4, α i ^ 3 =
      C (P : ℚ) * X + C (Q : ℚ))
    (z : ℤ)
    (hz : (P : ZMod 9) * (z : ZMod 9) +
      (Q : ZMod 9) = 4) :
    ∃ a : Fin 4 → ℤ,
      (∀ i, (α i).eval (z : ℚ) = (a i : ℚ)) ∧
      (∀ i, (a i : ZMod 3) = 1) := by
  classical
  choose a ha using fun i : Fin 4 => hv i z
  have he := congrArg
    (fun f : Polynomial ℚ => f.eval (z : ℚ)) hs
  simp only [Polynomial.eval_finsetSum,
    Polynomial.eval_pow, ha, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at he
  have heZ : ∑ i : Fin 4, a i ^ 3 = P * z + Q := by
    exact_mod_cast he
  have he9 := congrArg (Int.castRingHom (ZMod 9)) heZ
  simp only [map_sum, map_pow, map_add, map_mul] at he9
  simp only [Int.coe_castRingHom] at he9
  have hsum9 :
      ∑ i : Fin 4, (a i : ZMod 9) ^ 3 = 4 :=
    he9.trans hz
  have hh := fourCubes
    (a 0 : ZMod 9) (a 1 : ZMod 9)
    (a 2 : ZMod 9) (a 3 : ZMod 9)
    (by simpa [Fin.sum_univ_succ, add_assoc] using hsum9)
  refine ⟨a, ha, ?_⟩
  intro i
  have hlt : i.val < 4 := i.isLt
  have hi :
      i.val = 0 ∨ i.val = 1 ∨
        i.val = 2 ∨ i.val = 3 := by
    omega
  rcases hi with hi | hi | hi | hi
  · have ei : i = (0 : Fin 4) := by
      apply Fin.ext
      exact hi
    rw [ei]
    simpa only [map_intCast] using hh.1
  · have ei : i = (1 : Fin 4) := by
      apply Fin.ext
      exact hi
    rw [ei]
    simpa only [map_intCast] using hh.2.1
  · have ei : i = (2 : Fin 4) := by
      apply Fin.ext
      exact hi
    rw [ei]
    simpa only [map_intCast] using hh.2.2.1
  · have ei : i = (3 : Fin 4) := by
      apply Fin.ext
      exact hi
    rw [ei]
    simpa only [map_intCast] using hh.2.2.2

private theorem prodNotThree
    {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (h : ∀ i ∈ s, ¬ (3 : ℕ) ∣ g i) :
    ¬ (3 : ℕ) ∣ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro hd
      rcases (show Nat.Prime 3 by decide).dvd_mul.mp hd
        with hd | hd
      · exact h a (Finset.mem_insert_self a s) hd
      · exact (ih (fun i hi =>
          h i (Finset.mem_insert_of_mem hi))) hd

private theorem rationalNum (q : ℚ) :
    (q.num : ℚ) = (q.den : ℚ) * q := by
  have hd : (q.den : ℚ) ≠ 0 := by
    exact_mod_cast Rat.den_ne_zero q
  calc
    (q.num : ℚ) =
        ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by
          rw [div_mul_cancel₀ _ hd]
    _ = (q.den : ℚ) * q := by
      rw [Rat.num_div_den]
      exact mul_comm _ _

private theorem clearDen
    (α : Fin 4 → Polynomial ℚ)
    (hd : ∀ i : Fin 4, ∀ j : ℕ,
      ¬ (3 : ℕ) ∣ ((729 : ℚ) * (α i).coeff j).den) :
    ∃ D : ℕ, ¬ (3 : ℕ) ∣ D ∧
      ∃ p : Fin 4 → Polynomial ℤ,
        ∀ i, (p i).map (Int.castRingHom ℚ) =
          C (729 * (D : ℚ)) * α i := by
  classical
  let r : Fin 4 → ℕ → ℚ :=
    fun i j => 729 * (α i).coeff j
  let d : Fin 4 → ℕ :=
    fun i => ∏ j ∈ (α i).support, (r i j).den
  let D : ℕ := ∏ i : Fin 4, d i
  have hD : ¬ (3 : ℕ) ∣ D := by
    apply prodNotThree
    intro i hi
    apply prodNotThree
    intro j hj
    exact hd i j
  have hwitness :
      ∀ i : Fin 4, ∀ j : ℕ, ∃ w : ℤ,
        (w : ℚ) = (729 * (D : ℚ)) * (α i).coeff j := by
    intro i j
    by_cases hj : j ∈ (α i).support
    · have h₁ : (r i j).den ∣ d i := by
        exact Finset.dvd_prod_of_mem
          (fun k => (r i k).den) hj
      have h₂ : d i ∣ D := by
        exact Finset.dvd_prod_of_mem d (Finset.mem_univ i)
      obtain ⟨m, hm⟩ := dvd_trans h₁ h₂
      refine ⟨(m : ℤ) * (r i j).num, ?_⟩
      have hmq :
          (D : ℚ) = ((r i j).den : ℚ) * (m : ℚ) := by
        exact_mod_cast hm
      push_cast
      calc
        (m : ℚ) * ((r i j).num : ℚ) =
            (m : ℚ) * (((r i j).den : ℚ) *
              r i j) := by rw [rationalNum (r i j)]
        _ = (729 * (D : ℚ)) * (α i).coeff j := by
          rw [hmq]
          dsimp [r]
          ring
    · have hc : (α i).coeff j = 0 := by
        by_contra hc
        exact hj (Polynomial.mem_support_iff.mpr hc)
      exact ⟨0, by simp [hc]⟩
  choose w hw using hwitness
  let p : Fin 4 → Polynomial ℤ :=
    fun i => ∑ j ∈ (α i).support, monomial j (w i j)
  refine ⟨D, hD, p, ?_⟩
  intro i
  ext j
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  change (↑((p i).coeff j) : ℚ) =
    (729 * (D : ℚ)) * (α i).coeff j
  have hc : (p i).coeff j =
      if j ∈ (α i).support then w i j else 0 := by
    simp [p, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
  rw [hc]
  split_ifs with hj
  · exact hw i j
  · have hz : (α i).coeff j = 0 := by
      by_contra hn
      exact hj (Polynomial.mem_support_iff.mpr hn)
    simp [hz]

private theorem coeffCubeOne (p : Polynomial ℤ) :
    (p ^ 3).coeff 1 =
      3 * p.coeff 0 ^ 2 * p.coeff 1 := by
  rw [show p ^ 3 = p * p * p by ring]
  simp only [Polynomial.mul_coeff_one,
    Polynomial.mul_coeff_zero]
  ring

private theorem coeffMulTwo (p q : Polynomial ℤ) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 +
      p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.antidiagonal_eq_map,
    Finset.sum_map]
  change
    (∑ i ∈ Finset.range 3,
      p.coeff i * q.coeff (2 - i)) =
      p.coeff 0 * q.coeff 2 +
      p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0
  norm_num [Finset.sum_range_succ]

private theorem coeffMulThree (p q : Polynomial ℤ) :
    (p * q).coeff 3 =
      p.coeff 0 * q.coeff 3 +
      p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 +
      p.coeff 3 * q.coeff 0 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.antidiagonal_eq_map,
    Finset.sum_map]
  change
    (∑ i ∈ Finset.range 4,
      p.coeff i * q.coeff (3 - i)) =
      p.coeff 0 * q.coeff 3 +
      p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 +
      p.coeff 3 * q.coeff 0
  norm_num [Finset.sum_range_succ]

private theorem coeffCubeThree (p : Polynomial ℤ) :
    (p ^ 3).coeff 3 =
      p.coeff 1 ^ 3 +
      6 * p.coeff 0 * p.coeff 1 * p.coeff 2 +
      3 * p.coeff 0 ^ 2 * p.coeff 3 := by
  rw [show p ^ 3 = p * p * p by ring]
  simp only [coeffMulThree, coeffMulTwo,
    Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero]
  ring

private theorem coeffLinearOne (u v : ℤ) :
    (C u * X + C v : Polynomial ℤ).coeff 1 = u := by
  simp only [Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private theorem coeffLinearThree (u v : ℤ) :
    (C u * X + C v : Polynomial ℤ).coeff 3 = 0 := by
  simp only [Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private theorem coeffMul4 (p q : Polynomial ℤ) :
    (p * q).coeff 4 =
      p.coeff 0 * q.coeff 4+
      p.coeff 1 * q.coeff 3+
      p.coeff 2 * q.coeff 2+
      p.coeff 3 * q.coeff 1+
      p.coeff 4 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  change (∑ i ∈ Finset.range 5, p.coeff i * q.coeff (4 - i)) = _
  norm_num [Finset.sum_range_succ]

private theorem coeffMul5 (p q : Polynomial ℤ) :
    (p * q).coeff 5 =
      p.coeff 0 * q.coeff 5+
      p.coeff 1 * q.coeff 4+
      p.coeff 2 * q.coeff 3+
      p.coeff 3 * q.coeff 2+
      p.coeff 4 * q.coeff 1+
      p.coeff 5 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  change (∑ i ∈ Finset.range 6, p.coeff i * q.coeff (5 - i)) = _
  norm_num [Finset.sum_range_succ]

private theorem coeffMul6 (p q : Polynomial ℤ) :
    (p * q).coeff 6 =
      p.coeff 0 * q.coeff 6+
      p.coeff 1 * q.coeff 5+
      p.coeff 2 * q.coeff 4+
      p.coeff 3 * q.coeff 3+
      p.coeff 4 * q.coeff 2+
      p.coeff 5 * q.coeff 1+
      p.coeff 6 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  change (∑ i ∈ Finset.range 7, p.coeff i * q.coeff (6 - i)) = _
  norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
private theorem noExceptions (a b c d : ZMod 9) :
    a^3 + b^3 + c^3 + d^3 = 0 →
    (down (a^3))^2 + (down (b^3))^2 + (down (c^3))^2 + (down (d^3))^2 = 0 →
    down (a^3) = 0 ∧ down (b^3) = 0 ∧ down (c^3) = 0 ∧ down (d^3) = 0 := by
  rcases cubeCases a with ha | ha | ha <;>
    rcases cubeCases b with hb | hb | hb <;>
    rcases cubeCases c with hc | hc | hc <;>
    rcases cubeCases d with hd | hd | hd <;>
    rw [ha,hb,hc,hd] <;> decide

private theorem clearExceptions (c : Fin 4 → ℤ)
    (hs : ∑ i, (c i : ZMod 3)^2 = 0)
    (ht : ∑ i, (c i : ZMod 9)^3 = 0) :
    ∀ i, (3 : ℤ) ∣ c i := by
  rw [Fin.sum_univ_four] at ht hs
  have e := noExceptions (c 0) (c 1) (c 2) (c 3) ht
  simp only [map_pow, map_intCast, cube3] at e
  have h := e hs
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem coeffMul7 (p q : Polynomial ℤ) :
    (p * q).coeff 7 =
      p.coeff 0 * q.coeff 7+
      p.coeff 1 * q.coeff 6+
      p.coeff 2 * q.coeff 5+
      p.coeff 3 * q.coeff 4+
      p.coeff 4 * q.coeff 3+
      p.coeff 5 * q.coeff 2+
      p.coeff 6 * q.coeff 1+
      p.coeff 7 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  change (∑ i ∈ Finset.range 8, p.coeff i * q.coeff (7 - i)) = _
  norm_num [Finset.sum_range_succ]

private theorem coeffMul8 (p q : Polynomial ℤ) :
    (p * q).coeff 8 =
      p.coeff 0 * q.coeff 8+
      p.coeff 1 * q.coeff 7+
      p.coeff 2 * q.coeff 6+
      p.coeff 3 * q.coeff 5+
      p.coeff 4 * q.coeff 4+
      p.coeff 5 * q.coeff 3+
      p.coeff 6 * q.coeff 2+
      p.coeff 7 * q.coeff 1+
      p.coeff 8 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  change (∑ i ∈ Finset.range 9, p.coeff i * q.coeff (8 - i)) = _
  norm_num [Finset.sum_range_succ]

private theorem coeffMul9 (p q : Polynomial ℤ) :
    (p * q).coeff 9 =
      p.coeff 0 * q.coeff 9+
      p.coeff 1 * q.coeff 8+
      p.coeff 2 * q.coeff 7+
      p.coeff 3 * q.coeff 6+
      p.coeff 4 * q.coeff 5+
      p.coeff 5 * q.coeff 4+
      p.coeff 6 * q.coeff 3+
      p.coeff 7 * q.coeff 2+
      p.coeff 8 * q.coeff 1+
      p.coeff 9 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  change (∑ i ∈ Finset.range 10, p.coeff i * q.coeff (9 - i)) = _
  norm_num [Finset.sum_range_succ]

/- The quadratic coefficient is first forced from 9 to 27. -/
set_option maxHeartbeats 5000000 in
private theorem sharpenC1 (f : Fin 4 → Polynomial ℤ) (A b c d : Fin 4 → ℤ)
    (u v : ℤ) (hs : ∑ i, f i ^ 3 = C u * X + C v)
    (D : ZMod 3) (hD : D ≠ 0) (hA : ∀ i, (A i : ZMod 3) = D)
    (h0 : ∀ i, (f i).coeff 0 = 729*A i)
    (hb : ∀ i, (f i).coeff 1 = 243*b i)
    (hc : ∀ i, (f i).coeff 2 = 9*c i)
    (hd : ∀ i, (f i).coeff 3 = 9*d i) :
    ∀ i, (3 : ℤ) ∣ c i := by
  have high (j : ℕ) (hj : 2 ≤ j) : ∑ i, (f i ^ 3).coeff j = 0 := by
    have h := congrArg (fun g : Polynomial ℤ => g.coeff j) hs
    simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    simpa [show j ≠ 0 by omega, show j ≠ 1 by omega, show 0 ≠ j by omega, show 1 ≠ j by omega] using h
  let U := fun i => 9*A i^2*(f i).coeff 4 +
    54*A i*b i*d i +
    A i*c i^2 +
    9*b i^2*c i
  let V := fun i => 2187*A i^2*(f i).coeff 6 +
    1458*A i*b i*(f i).coeff 5 +
    54*A i*c i*(f i).coeff 4 +
    243*A i*d i^2 +
    243*b i^2*(f i).coeff 4 +
    162*b i*c i*d i +
    c i^3
  have hu' (i : Fin 4) : (f i ^ 3).coeff 4 = 177147 * U i := by
    rw [show f i ^ 3 = f i * f i * f i by ring]
    simp only [coeffMul4, coeffMulThree, coeffMulTwo, Polynomial.mul_coeff_one,
      Polynomial.mul_coeff_zero, h0, hb, hc, hd, U]
    ring
  have hv' (i : Fin 4) : (f i ^ 3).coeff 6 = 729 * V i := by
    rw [show f i ^ 3 = f i * f i * f i by ring]
    simp only [coeffMul6, coeffMul5, coeffMul4, coeffMulThree, coeffMulTwo,
      Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero, h0, hb, hc, hd, V]
    ring
  have su := high 4 (by decide)
  have sv := high 6 (by decide)
  simp_rw [hu'] at su
  simp_rw [hv'] at sv
  rw [← Finset.mul_sum] at su sv
  have hu : ∑ i, U i = 0 := (mul_eq_zero.mp su).resolve_left (by norm_num)
  have hv : ∑ i, V i = 0 := (mul_eq_zero.mp sv).resolve_left (by norm_num)
  apply clearExceptions
  · have h := congrArg (Int.castRingHom (ZMod 3)) hu
    rw [map_sum,map_zero] at h
    have e' : D * (∑ i, (c i : ZMod 3)^2) = 0 := by
      rw [Finset.mul_sum]
      simpa [U,hA,show (9:ZMod 3) = 0 by decide,
      show (54:ZMod 3) = 0 by decide] using h
    exact (mul_eq_zero.mp e').resolve_left hD
  · have h := congrArg (Int.castRingHom (ZMod 9)) hv
    rw [map_sum,map_zero] at h
    simpa [V,show (2187:ZMod 9) = 0 by decide,
      show (1458:ZMod 9) = 0 by decide,
      show (54:ZMod 9) = 0 by decide,
      show (243:ZMod 9) = 0 by decide,
      show (162:ZMod 9) = 0 by decide] using h

/- Integrality at 3 now supplies the extra factor 3 in the quartic coefficient. -/
set_option maxHeartbeats 5000000 in
private theorem sharpenC2 (f : Fin 4 → Polynomial ℤ) (A b c d e : Fin 4 → ℤ)
    (u v : ℤ) (hs : ∑ i, f i ^ 3 = C u * X + C v)
    (D : ZMod 3) (hD : D ≠ 0) (hA : ∀ i, (A i : ZMod 3) = D)
    (h0 : ∀ i, (f i).coeff 0 = 729*A i)
    (hb : ∀ i, (f i).coeff 1 = 243*b i)
    (hc : ∀ i, (f i).coeff 2 = 27*c i)
    (hd : ∀ i, (f i).coeff 3 = 9*d i)
    (he : ∀ i, (f i).coeff 4 = 3*e i) :
    ∀ i, (3 : ℤ) ∣ c i := by
  have high (j : ℕ) (hj : 2 ≤ j) : ∑ i, (f i ^ 3).coeff j = 0 := by
    have h := congrArg (fun g : Polynomial ℤ => g.coeff j) hs
    simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    simpa [show j ≠ 0 by omega, show j ≠ 1 by omega, show 0 ≠ j by omega, show 1 ≠ j by omega] using h
  let U := fun i => 3*A i^2*e i +
    6*A i*b i*d i +
    A i*c i^2 +
    3*b i^2*c i
  let V := fun i => 81*A i^2*(f i).coeff 6 +
    54*A i*b i*(f i).coeff 5 +
    18*A i*c i*e i +
    9*A i*d i^2 +
    27*b i^2*e i +
    18*b i*c i*d i +
    c i^3
  have hu' (i : Fin 4) : (f i ^ 3).coeff 4 = 1594323 * U i := by
    rw [show f i ^ 3 = f i * f i * f i by ring]
    simp only [coeffMul4, coeffMulThree, coeffMulTwo, Polynomial.mul_coeff_one,
      Polynomial.mul_coeff_zero, h0, hb, hc, hd, he, U]
    ring
  have hv' (i : Fin 4) : (f i ^ 3).coeff 6 = 19683 * V i := by
    rw [show f i ^ 3 = f i * f i * f i by ring]
    simp only [coeffMul6, coeffMul5, coeffMul4, coeffMulThree, coeffMulTwo,
      Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero, h0, hb, hc, hd, he, V]
    ring
  have su := high 4 (by decide)
  have sv := high 6 (by decide)
  simp_rw [hu'] at su
  simp_rw [hv'] at sv
  rw [← Finset.mul_sum] at su sv
  have hu : ∑ i, U i = 0 := (mul_eq_zero.mp su).resolve_left (by norm_num)
  have hv : ∑ i, V i = 0 := (mul_eq_zero.mp sv).resolve_left (by norm_num)
  apply clearExceptions
  · have h := congrArg (Int.castRingHom (ZMod 3)) hu
    rw [map_sum,map_zero] at h
    have e' : D * (∑ i, (c i : ZMod 3)^2) = 0 := by
      rw [Finset.mul_sum]
      simpa [U,hA,show (3:ZMod 3) = 0 by decide,
      show (6:ZMod 3) = 0 by decide] using h
    exact (mul_eq_zero.mp e').resolve_left hD
  · have h := congrArg (Int.castRingHom (ZMod 9)) hv
    rw [map_sum,map_zero] at h
    simpa [V,show (81:ZMod 9) = 0 by decide,
      show (54:ZMod 9) = 0 by decide,
      show (18:ZMod 9) = 0 by decide,
      show (9:ZMod 9) = 0 by decide,
      show (27:ZMod 9) = 0 by decide] using h

/- Finally eliminate exceptional cubic coefficients using degrees 6 and 9. -/
set_option maxHeartbeats 5000000 in
private theorem sharpenD (f : Fin 4 → Polynomial ℤ) (A b c d e : Fin 4 → ℤ)
    (u v : ℤ) (hs : ∑ i, f i ^ 3 = C u * X + C v)
    (D : ZMod 3) (hD : D ≠ 0) (hA : ∀ i, (A i : ZMod 3) = D)
    (h0 : ∀ i, (f i).coeff 0 = 729*A i)
    (hb : ∀ i, (f i).coeff 1 = 243*b i)
    (hc : ∀ i, (f i).coeff 2 = 81*c i)
    (hd : ∀ i, (f i).coeff 3 = 9*d i)
    (he : ∀ i, (f i).coeff 4 = 3*e i) :
    ∀ i, (3 : ℤ) ∣ d i := by
  have high (j : ℕ) (hj : 2 ≤ j) : ∑ i, (f i ^ 3).coeff j = 0 := by
    have h := congrArg (fun g : Polynomial ℤ => g.coeff j) hs
    simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    simpa [show j ≠ 0 by omega, show j ≠ 1 by omega, show 0 ≠ j by omega, show 1 ≠ j by omega] using h
  let U := fun i => 9*A i^2*(f i).coeff 6 +
    6*A i*b i*(f i).coeff 5 +
    6*A i*c i*e i +
    A i*d i^2 +
    3*b i^2*e i +
    6*b i*c i*d i +
    3*c i^3
  let V := fun i => 2187*A i^2*(f i).coeff 9 +
    1458*A i*b i*(f i).coeff 8 +
    486*A i*c i*(f i).coeff 7 +
    54*A i*d i*(f i).coeff 6 +
    18*A i*e i*(f i).coeff 5 +
    243*b i^2*(f i).coeff 7 +
    162*b i*c i*(f i).coeff 6 +
    18*b i*d i*(f i).coeff 5 +
    9*b i*e i^2 +
    27*c i^2*(f i).coeff 5 +
    18*c i*d i*e i +
    d i^3
  have hu' (i : Fin 4) : (f i ^ 3).coeff 6 = 177147 * U i := by
    rw [show f i ^ 3 = f i * f i * f i by ring]
    simp only [coeffMul6, coeffMul5, coeffMul4, coeffMulThree, coeffMulTwo, Polynomial.mul_coeff_one,
      Polynomial.mul_coeff_zero, h0, hb, hc, hd, he, U]
    ring
  have hv' (i : Fin 4) : (f i ^ 3).coeff 9 = 729 * V i := by
    rw [show f i ^ 3 = f i * f i * f i by ring]
    simp only [coeffMul9, coeffMul8, coeffMul7, coeffMul6, coeffMul5, coeffMul4, coeffMulThree, coeffMulTwo,
      Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero, h0, hb, hc, hd, he, V]
    ring
  have su := high 6 (by decide)
  have sv := high 9 (by decide)
  simp_rw [hu'] at su
  simp_rw [hv'] at sv
  rw [← Finset.mul_sum] at su sv
  have hu : ∑ i, U i = 0 := (mul_eq_zero.mp su).resolve_left (by norm_num)
  have hv : ∑ i, V i = 0 := (mul_eq_zero.mp sv).resolve_left (by norm_num)
  apply clearExceptions
  · have h := congrArg (Int.castRingHom (ZMod 3)) hu
    rw [map_sum,map_zero] at h
    have e' : D * (∑ i, (d i : ZMod 3)^2) = 0 := by
      rw [Finset.mul_sum]
      simpa [U,hA,show (9:ZMod 3) = 0 by decide,
      show (6:ZMod 3) = 0 by decide,
      show (3:ZMod 3) = 0 by decide] using h
    exact (mul_eq_zero.mp e').resolve_left hD
  · have h := congrArg (Int.castRingHom (ZMod 9)) hv
    rw [map_sum,map_zero] at h
    simpa [V,show (2187:ZMod 9) = 0 by decide,
      show (1458:ZMod 9) = 0 by decide,
      show (486:ZMod 9) = 0 by decide,
      show (54:ZMod 9) = 0 by decide,
      show (18:ZMod 9) = 0 by decide,
      show (243:ZMod 9) = 0 by decide,
      show (162:ZMod 9) = 0 by decide,
      show (9:ZMod 9) = 0 by decide,
      show (27:ZMod 9) = 0 by decide] using h

private theorem quarticTaylor (p : Polynomial ℤ) (x : ℤ) :
    ∃ z : ℤ, p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 +
      p.coeff 3*x^3 + p.coeff 4*x^4 + z*x^5 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := hq
      refine ⟨u+v, ?_⟩
      simp only [eval_add,coeff_add,hu,hv]
      ring
  | monomial n a =>
      rcases n with _|(_|(_|(_|(_|n))))
      · exact ⟨0, by simp only [eval_monomial,coeff_monomial]; norm_num⟩
      · exact ⟨0, by simp [coeff_monomial]⟩
      · exact ⟨0, by simp [coeff_monomial]⟩
      · exact ⟨0, by simp [coeff_monomial]⟩
      · exact ⟨0, by simp [coeff_monomial]⟩
      · refine ⟨a*x^n, ?_⟩
        simp [coeff_monomial,pow_succ]
        ring

set_option maxHeartbeats 3000000 in
private theorem localDivisibility (p : Polynomial ℤ)
    (h0 : (729 : ℤ) ∣ p.coeff 0)
    (hp : (729 : ℤ) ∣ p.eval 3) (hm : (729 : ℤ) ∣ p.eval (-3))
    (hd : (2187 : ℤ) ∣ p.eval 9 - p.eval (-9)) :
    ∃ b c d : ℤ, p.coeff 1 = 243*b ∧ p.coeff 2 = 9*c ∧ p.coeff 3 = 9*d ∧
      ((3 : ℤ) ∣ c → (3 : ℤ) ∣ p.coeff 4) := by
  obtain ⟨u,hu⟩ := quarticTaylor p 9
  obtain ⟨v,hv⟩ := quarticTaylor p (-9)
  obtain ⟨w,hw⟩ := quarticTaylor p 3
  obtain ⟨z,hz⟩ := quarticTaylor p (-3)
  norm_num at hu hv hw hz
  have hb₀ : (81 : ℤ) ∣ p.coeff 1 := by
    clear hp hm h0 hw hz
    omega
  have h3 : (9 : ℤ) ∣ p.coeff 3 := by
    clear hu hv hd h0
    omega
  have h1 : (243 : ℤ) ∣ p.coeff 1 := by
    clear hp hm h0 hw hz
    omega
  clear hu hv hd
  have h2 : (9 : ℤ) ∣ p.coeff 2 := by omega
  obtain ⟨b,hb⟩ := h1
  obtain ⟨c,hc⟩ := h2
  obtain ⟨d,hd'⟩ := h3
  refine ⟨b,c,d,hb,hc,hd',?_⟩
  intro h
  omega

set_option maxHeartbeats 3000000 in
theorem boundedDenominator :
    ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
      (∀ i : Fin 4, ∀ z : ℤ,
        ∃ w : ℤ,
          (α i).eval (z : ℚ) = (w : ℚ)) →
      (∀ i : Fin 4, ∀ j : ℕ,
        ¬ (3 : ℕ) ∣ ((729 : ℚ) * (α i).coeff j).den) →
      (∑ i : Fin 4, α i ^ 3 =
        C (P : ℚ) * X + C (Q : ℚ)) →
      (3 : ℤ) ∣ P := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro α P Q hval hden hsum
  by_contra hP
  have hp3 : (P : ZMod 3) ≠ 0 := by
    intro h
    exact hP
      ((ZMod.intCast_zmod_eq_zero_iff_dvd P 3).mp h)
  obtain ⟨t, ht⟩ := shiftExists P Q hp3
  have ht9 :
      (P : ZMod 9) * ((t + 9 : ℤ) : ZMod 9) +
        (Q : ZMod 9) = 4 := by
    push_cast
    rw [show (9 : ZMod 9) = 0 by decide, add_zero]
    exact ht
  obtain ⟨a, ha, ham⟩ :=
    valuesOne α P Q hval hsum t ht
  obtain ⟨a', ha', ham'⟩ :=
    valuesOne α P Q hval hsum (t + 9) ht9
  have htm : (P : ZMod 9) * ((t + (-9) : ℤ) : ZMod 9) +
      (Q : ZMod 9) = 4 := by
    push_cast
    rw [show (9 : ZMod 9) = 0 by decide, neg_zero, add_zero]
    exact ht
  obtain ⟨am, hm, hmm⟩ := valuesOne α P Q hval hsum (t + (-9)) htm
  obtain ⟨D, hD, p, hp⟩ := clearDen α hden
  have hDne : D ≠ 0 := by
    intro h
    subst D
    exact hD (dvd_zero _)
  have hDm : (D : ZMod 3) ≠ 0 := by
    intro h
    exact hD ((ZMod.natCast_eq_zero_iff D 3).mp h)
  let L : ℤ := 729 * (D : ℤ)
  have hLne : L ≠ 0 := by
    intro h
    apply hDne
    have hz : (D : ℤ) = 0 := by
      dsimp [L] at h
      omega
    exact_mod_cast hz
  have hp' : ∀ i : Fin 4,
      (p i).map (Int.castRingHom ℚ) =
        C (L : ℚ) * α i := by
    intro i
    simpa [L] using hp i
  have hpre : ∑ i : Fin 4, p i ^ 3 =
      C (L ^ 3) * (C P * X + C Q) := by
    apply Polynomial.map_injective
      (Int.castRingHom ℚ) Rat.intCast_injective
    simp only [Polynomial.map_sum, Polynomial.map_pow,
      hp', Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X, map_pow]
    change
      (∑ i : Fin 4, (C (L : ℚ) * α i) ^ 3) =
        (C (L : ℚ)) ^ 3 *
          (C (P : ℚ) * X + C (Q : ℚ))
    calc
      (∑ i : Fin 4, (C (L : ℚ) * α i) ^ 3) =
          (C (L : ℚ)) ^ 3 *
            (∑ i : Fin 4, α i ^ 3) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              exact mul_pow _ _ _
      _ = (C (L : ℚ)) ^ 3 *
          (C (P : ℚ) * X + C (Q : ℚ)) := by
            rw [hsum]
  let f : Fin 4 → Polynomial ℤ :=
    fun i => (p i).comp (X + C t)
  have hshift := congrArg
    (fun g : Polynomial ℤ => g.comp (X + C t)) hpre
  simp only [Polynomial.sum_comp, Polynomial.pow_comp,
    Polynomial.mul_comp, Polynomial.add_comp,
    Polynomial.C_comp, Polynomial.X_comp] at hshift
  change ∑ i : Fin 4, f i ^ 3 =
    C (L ^ 3) * (C P * (X + C t) + C Q) at hshift
  have hs : ∑ i : Fin 4, f i ^ 3 =
      C (L ^ 3 * P) * X +
        C (L ^ 3 * (P * t + Q)) := by
    rw [hshift]
    simp only [map_mul, map_add]
    ring

  have hvalp : ∀ (i : Fin 4) (z : ℤ),
      (↑(Polynomial.eval (R := ℤ) z (p i)) : ℚ) =
        (L : ℚ) * (α i).eval (z : ℚ) := by
    intro i z
    have he := congrArg
      (fun g : Polynomial ℚ => g.eval (z : ℚ)) (hp' i)
    change
      ((p i).map (Int.castRingHom ℚ)).eval (z : ℚ) =
        (C (L : ℚ) * α i).eval (z : ℚ) at he
    rw [Polynomial.eval_intCast_map,
      Polynomial.eval_mul, Polynomial.eval_C] at he
    simpa only [Int.coe_castRingHom, Int.cast_id] using he

  have hc0 : ∀ i : Fin 4, (f i).coeff 0 = L * a i := by
    intro i
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have he := hvalp i t
    rw [ha i] at he
    have he' : (p i).eval t = L * a i := by
      exact_mod_cast he
    simpa [f] using he'

  have specializeVal (i : Fin 4) (z u : ℤ)
      (hu : (α i).eval ((t+z : ℤ) : ℚ) = (u : ℚ)) :
      (f i).eval z = L * u := by
    have he := hvalp i (t+z)
    rw [hu] at he
    have he' : (p i).eval (t+z) = L * u := by exact_mod_cast he
    simpa [f, add_comm] using he'

  have hdiv (i : Fin 4) : ∃ b c d : ℤ,
      (f i).coeff 1 = 243*b ∧ (f i).coeff 2 = 9*c ∧ (f i).coeff 3 = 9*d ∧
      ((3 : ℤ) ∣ c → (3 : ℤ) ∣ (f i).coeff 4) := by
    have div729 (z : ℤ) : (729 : ℤ) ∣ (f i).eval z := by
      obtain ⟨u,hu⟩ := hval i (t+z)
      rw [specializeVal i z u hu]
      exact ⟨D*u, by dsimp [L]; ring⟩
    apply localDivisibility _ (by rw [coeff_zero_eq_eval_zero]; exact div729 0)
      (div729 3) (div729 (-3))
    rw [specializeVal i 9 _ (ha' i), specializeVal i (-9) _ (hm i)]
    have hd : (3 : ℤ) ∣ a' i - am i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      rw [Int.cast_sub,ham',hmm,sub_self]
    obtain ⟨k,hk⟩ := hd
    rw [← mul_sub,hk]
    exact ⟨D*k, by dsimp [L]; ring⟩

  choose b c₀ d₀ hb hc₀ hd₀ he₀ using hdiv
  let A := fun i => (D : ℤ) * a i
  have A0 (i : Fin 4) : (f i).coeff 0 = 729 * A i := by rw [hc0]; dsimp [A,L]; ring
  have Am (i : Fin 4) : (A i : ZMod 3) = (D : ZMod 3) := by simp [A,ham]
  have hz := sharpenC1 f A b c₀ d₀ _ _ hs (D : ZMod 3) hDm Am A0 hb hc₀ hd₀
  choose c₁ hcc using hz
  have hc₁ (i : Fin 4) : (f i).coeff 2 = 27 * c₁ i := by rw [hc₀,hcc]; ring
  have hef (i : Fin 4) : (3:ℤ) ∣ (f i).coeff 4 := he₀ i ⟨c₁ i,hcc i⟩
  choose e he using hef
  have hz' := sharpenC2 f A b c₁ d₀ e _ _ hs (D : ZMod 3) hDm Am A0 hb hc₁ hd₀ he
  choose c hc' using hz'
  have hc (i : Fin 4) : (f i).coeff 2 = 81 * c i := by rw [hc₁,hc']; ring
  have hv := sharpenD f A b c d₀ e _ _ hs (D : ZMod 3) hDm Am A0 hb hc hd₀ he
  choose d hd' using hv
  have hd (i : Fin 4) : (f i).coeff 3 = 27 * d i := by rw [hd₀,hd']; ring

  have hS3 : ∑ i : Fin 4, (f i ^ 3).coeff 3 = 0 := by
    have he := congrArg
      (fun g : Polynomial ℤ => g.coeff 3) hs
    change
      (∑ i : Fin 4, f i ^ 3).coeff 3 =
        (C (L ^ 3 * P) * X +
          C (L ^ 3 * (P * t + Q)) :
            Polynomial ℤ).coeff 3 at he
    simpa only [Polynomial.finsetSum_coeff,
      coeffLinearThree] using he

  let G : Fin 4 → ℤ := fun i =>
    b i ^ 3 +
    6 * (D : ℤ) * a i * b i * c i +
    3 * (D : ℤ) ^ 2 * a i ^ 2 * d i

  have hfactor3 : ∀ i : Fin 4,
      (f i ^ 3).coeff 3 = 14348907 * G i := by
    intro i
    rw [coeffCubeThree, hc0 i, hb i, hc i, hd i]
    dsimp [G, L]
    ring

  simp_rw [hfactor3] at hS3
  rw [← Finset.mul_sum] at hS3
  have hG : ∑ i : Fin 4, G i = 0 :=
    (mul_eq_zero.mp hS3).resolve_left (by norm_num)

  have hGm : ∀ i : Fin 4,
      (G i : ZMod 3) = (b i : ZMod 3) := by
    intro i
    simp only [G, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    rw [show (6 : ZMod 3) = 0 by decide,
      show (3 : ZMod 3) = 0 by decide]
    simpa only [zero_mul, add_zero] using cube3 (b i : ZMod 3)

  have hbm : ∑ i : Fin 4, (b i : ZMod 3) = 0 := by
    have he := congrArg (Int.castRingHom (ZMod 3)) hG
    simp only [map_sum, map_zero] at he
    simp only [Int.coe_castRingHom] at he
    simpa only [hGm] using he

  have hS1 : ∑ i : Fin 4, (f i ^ 3).coeff 1 =
      L ^ 3 * P := by
    have he := congrArg
      (fun g : Polynomial ℤ => g.coeff 1) hs
    change
      (∑ i : Fin 4, f i ^ 3).coeff 1 =
        (C (L ^ 3 * P) * X +
          C (L ^ 3 * (P * t + Q)) :
            Polynomial ℤ).coeff 1 at he
    simpa only [Polynomial.finsetSum_coeff,
      coeffLinearOne] using he

  have hfactor1 : ∀ i : Fin 4,
      (f i ^ 3).coeff 1 =
        (729 * L ^ 2) * (a i ^ 2 * b i) := by
    intro i
    rw [coeffCubeOne, hc0 i, hb i]
    ring

  simp_rw [hfactor1] at hS1
  rw [← Finset.mul_sum] at hS1

  have heq0 :
      (729 * L ^ 2) *
        ((∑ i : Fin 4, a i ^ 2 * b i) -
          (D : ℤ) * P) = 0 := by
    calc
      _ = (729 * L ^ 2) *
            (∑ i : Fin 4, a i ^ 2 * b i) -
            L ^ 3 * P := by
          dsimp [L]
          ring
      _ = 0 := by rw [hS1]; ring

  have hfac : 729 * L ^ 2 ≠ 0 := by
    simp [hLne]

  have heq :
      (∑ i : Fin 4, a i ^ 2 * b i) = (D : ℤ) * P :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp heq0).resolve_left hfac)

  have hem :
      (∑ i : Fin 4,
        (a i : ZMod 3) ^ 2 * (b i : ZMod 3)) =
          (D : ZMod 3) * (P : ZMod 3) := by
    have he := congrArg (Int.castRingHom (ZMod 3)) heq
    simp only [map_sum, map_mul, map_pow] at he
    simpa only [Int.coe_castRingHom, Int.cast_natCast]
      using he

  have hem' :
      (∑ i : Fin 4, (b i : ZMod 3)) =
        (D : ZMod 3) * (P : ZMod 3) := by
    simpa only [ham, one_pow, one_mul] using hem

  rw [hbm] at hem'
  have hpzero : (P : ZMod 3) = 0 :=
    (mul_eq_zero.mp hem'.symm).resolve_left hDm
  exact hp3 hpzero

end CubeDen729

theorem OMA.solution : OMA.R_mo_446494_R2_H2_R1.H1 := by
  exact CubeDen729.boundedDenominator
