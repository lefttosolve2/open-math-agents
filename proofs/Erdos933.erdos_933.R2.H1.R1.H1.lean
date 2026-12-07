import OMAReductions.R_Erdos933_erdos_933_R2_H1_R1
import Mathlib.NumberTheory.PowModTotient

namespace TwinSmooth

private theorem two_coprime_three_pow (b : ℕ) : Nat.Coprime 2 (3 ^ b) :=
  (by decide : Nat.Coprime 2 3).pow_right b

private theorem three_pow_totient {b : ℕ} (hb : 0 < b) :
    (3 ^ b).totient = 2 * 3 ^ (b - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_three hb, Nat.mul_comm]

private theorem signed_of_modEq {m x y : ℕ} (hxy : x ≡ y [MOD m])
    (hy : (y ≡ 1 [MOD m]) ∨ (y + 1 ≡ 0 [MOD m])) :
    (x ≡ 1 [MOD m]) ∨ (x + 1 ≡ 0 [MOD m]) :=
  hy.elim (fun h => Or.inl (hxy.trans h)) (fun h => Or.inr ((hxy.add_right 1).trans h))

private theorem small_unsigned_residue {m c t : ℕ} (hm : 1 < m)
    (ht : (c * t ≡ 1 [MOD m]) ∨ (c * t + 1 ≡ 0 [MOD m])) :
    let r := t % m
    let u := min r (m - r)
    1 ≤ u ∧ u ≤ t ∧ u ≤ m / 2 ∧
      ((c * u ≡ 1 [MOD m]) ∨ (c * u + 1 ≡ 0 [MOD m])) := by
  let r := t % m
  change 1 ≤ min r (m - r) ∧ min r (m - r) ≤ t ∧ min r (m - r) ≤ m / 2 ∧ _
  have hres := signed_of_modEq ((Nat.mod_modEq t m).mul_left c) ht
  change (c * r ≡ 1 [MOD m]) ∨ (c * r + 1 ≡ 0 [MOD m]) at hres
  have hrpos : r ≠ 0 := by
    intro h
    simp [h, Nat.ModEq, Nat.mod_eq_of_lt hm] at hres
  have hrlt : r < m := Nat.mod_lt _ (by omega)
  have hrle : r ≤ t := Nat.mod_le _ _
  by_cases h : r ≤ m - r
  · rw [min_eq_left h]
    exact ⟨by omega, hrle, by omega, hres⟩
  · rw [min_eq_right (by omega : m - r ≤ r)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hsum : c * r + c * (m - r) ≡ 0 [MOD m] := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hrlt.le]
      exact (dvd_mul_left m c).modEq_zero_nat
    rcases hres with hpos | hneg
    · right
      exact (hpos.add_left (c * (m - r))).symm.trans (by simpa [add_comm] using hsum)
    · left
      exact Nat.ModEq.add_left_cancel' (c * r) (hsum.trans hneg.symm)
/-- Euler's theorem gives an explicit unsigned inverse for an exponent in the totient range. -/
theorem unsigned_inverse_formula {a b : ℕ} (hb : 1 ≤ b) (ha : a ≤ 2 * 3 ^ (b - 1)) :
    let r := (2 ^ (2 * 3 ^ (b - 1) - a)) % (3 ^ b)
    let u := min r (3 ^ b - r)
    1 ≤ u ∧ u ≤ 3 ^ b / 2 ∧
      ((2 ^ a * u ≡ 1 [MOD 3 ^ b]) ∨ (2 ^ a * u + 1 ≡ 0 [MOD 3 ^ b])) := by
  have hm : 1 < (3 : ℕ) ^ b := Nat.one_lt_pow (by omega) (by decide)
  have hinv : 2 ^ a * 2 ^ (2 * 3 ^ (b - 1) - a) ≡ 1 [MOD 3 ^ b] := by
    rw [← pow_add, Nat.add_sub_of_le ha, ← three_pow_totient hb]
    exact Nat.ModEq.pow_totient (two_coprime_three_pow b)
  obtain ⟨h₁, _, h₂, h₃⟩ := small_unsigned_residue hm (Or.inl hinv)
  exact ⟨h₁, h₂, h₃⟩

end TwinSmooth
open TwinSmooth Real

theorem OMA.solution : OMA.R_Erdos933_erdos_933_R2_H1_R1.H1 := by
  intro C N a b hb ha hperiod
  let t := min (2^(2*3^(b-1)-a) % 3^b) (3^b - 2^(2*3^(b-1)-a) % 3^b)
  let K := max (2*⌈|C|⌉₊+2) (N+2)
  intro _ hsmall
  change K*t*(a+b)<3^b at hsmall
  obtain ⟨ht,_,hs⟩ := unsigned_inverse_formula hb hperiod
  change 1≤t at ht
  change (2^a*t ≡ 1 [MOD 3^b]) ∨ (2^a*t+1 ≡ 0 [MOD 3^b]) at hs
  have hK1 : 2*⌈|C|⌉₊+2 ≤ K := le_max_left _ _
  have hK2 : N+2 ≤ K := le_max_right _ _
  have hK : 1≤K := by omega
  have hsum : 1≤a+b := by omega
  have hKt : K ≤ K*t*(a+b) := (Nat.le_mul_of_pos_right _ ht).trans (Nat.le_mul_of_pos_right _ hsum)
  have htq : t ≤ 3^b := by
    have h1 : t ≤ K*t := Nat.le_mul_of_pos_left _ hK
    exact (h1.trans (Nat.le_mul_of_pos_right _ hsum)).trans hsmall.le
  let x := 2^a*t
  have hx2 : 2≤x := by
    have hp : 2^1 ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    exact (by simpa using hp : 2≤2^a) |>.trans (Nat.le_mul_of_pos_right _ ht)
  have hex : ∃ n, (n=x ∨ n+1=x) ∧ (3^b∣n ∨ 3^b∣n+1) := by
    rcases hs with hs|hs
    · exact ⟨x-1,.inr (by omega),.inl ((Nat.modEq_iff_dvd' (by omega : 1≤x)).mp hs.symm)⟩
    · exact ⟨x,.inl rfl,.inr (Nat.modEq_zero_iff_dvd.mp hs)⟩
  obtain ⟨n,hn,hd⟩ := hex
  have hnpos : 0<n := by omega
  have hnx : n≤x := by omega
  have hq : 3^b≤n+1 := hd.elim (fun z => (Nat.le_of_dvd hnpos z).trans (by omega)) (Nat.le_of_dvd (by omega))
  refine ⟨n,by omega,?_,hd,?_⟩
  · rcases hn with hn|hn <;> [left;right] <;> rw [hn] <;> exact dvd_mul_right _ _
  have hu : (n:ℝ) ≤ (2:ℝ)^a*3^b := by exact_mod_cast hnx.trans (Nat.mul_le_mul_left (2^a) htq)
  have hl := Real.log_le_log (by exact_mod_cast hnpos) hu
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hl
  have hl' : log n ≤ 2*((a:ℝ)+b) := by
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity : 0≤(a:ℝ)),
      mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le (by positivity : 0≤(b:ℝ))]
  have hnc : (n:ℝ)≤(2:ℝ)^a*t := by exact_mod_cast hnx
  have hprod := mul_le_mul hnc hl' (Real.log_natCast_nonneg n) (by positivity : 0≤(2:ℝ)^a*t)
  have hC : 2*|C|≤(K:ℝ) := by
    have hceil := Nat.le_ceil |C|
    have hh : 2*(⌈|C|⌉₊:ℝ)+2 ≤ (K:ℝ) := by exact_mod_cast hK1
    linarith
  have hbound := mul_le_mul_of_nonneg_left hprod (abs_nonneg C)
  have hstep := mul_le_mul_of_nonneg_right hC (by positivity : 0≤(2:ℝ)^a*t*(a+b))
  have hfin : (K:ℝ)*t*(a+b) < (3:ℝ)^b := by exact_mod_cast hsmall
  have hlt := mul_lt_mul_of_pos_left hfin (by positivity : 0<(2:ℝ)^a)
  have hsign := mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
  push_cast
  nlinarith only [hbound,hstep,hlt,hsign]

