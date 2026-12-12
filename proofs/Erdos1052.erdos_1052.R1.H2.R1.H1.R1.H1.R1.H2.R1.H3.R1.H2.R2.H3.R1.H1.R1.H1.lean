import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1

/-! When the exponent of 2 is an odd multiple of 524, a unitary perfect
number has a repeated prime in {1271332666556177, 499, 5}. The first prime
divides 2^524+1; its successor is divisible by 499, and 499+1 by 25.
The 16-digit factor was located in FactorDB and is certified below. -/

-- Credit: @jacklarmer

-- The Lucas certificate verifier is adapted from CBaquero's merged Erdős 1052 reduction R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R4.
namespace OMA.Factor524

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)

set_option maxRecDepth 16000 in
private theorem prime_877169 : Nat.Prime 877169 := by
  refine prime_from_factors 877169 3 [2, 2, 2, 2, 73, 751] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16000 in
private theorem prime_85962563 : Nat.Prime 85962563 := by
  refine prime_from_factors 85962563 2 [2, 7, 7, 877169] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_877169

set_option maxRecDepth 16000 in
private theorem prime_3094652269 : Nat.Prime 3094652269 := by
  refine prime_from_factors 3094652269 2 [2, 2, 3, 3, 85962563] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_85962563

set_option maxRecDepth 16000 in
private theorem prime_86650263533 : Nat.Prime 86650263533 := by
  refine prime_from_factors 86650263533 2 [2, 2, 7, 3094652269] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3094652269

set_option maxRecDepth 16000 in
theorem prime_1271332666556177 : Nat.Prime 1271332666556177 := by
  refine prime_from_factors 1271332666556177 3 [2, 2, 2, 2, 7, 131, 86650263533] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_86650263533

end OMA.Factor524

namespace OMA.Factor524

private theorem component_divides {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p^n.factorization p ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hp

private theorem simple_component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (h : ¬ p^2 ∣ n) : p+1 ∣ 2*n := by
  have hn0 := hn.2.ne'
  have he' := hp.factorization_pos_of_dvd hn0 hd
  have hlt : ¬ 2 ≤ n.factorization p := fun hle =>
    h ((hp.pow_dvd_iff_le_factorization hn0).mpr hle)
  have he : n.factorization p = 1 := by omega
  simpa [he, Nat.add_comm] using
    component_divides hn (Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩)

/-- Three explicit candidates for a repeated odd prime when the binary
exponent is an odd multiple of 524. No restriction on the other exponents
is needed. -/
theorem forces_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hmod : padicValNat 2 n % 1048 = 524) :
    1271332666556177^2 ∣ n ∨ 499^2 ∣ n ∨ 5^2 ∣ n := by
  have hn0 := hn.2.ne'
  have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have bin := component_divides hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn0⟩)
  have residue : n.factorization 2 % (2*524) = 524 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have chain := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
    (z := 2) residue
  have root : 1271332666556177 ∣ n :=
    (show Nat.Coprime 1271332666556177 2 by decide).dvd_of_dvd_mul_left
      ((show 1271332666556177 ∣ 1+2^524 by decide +kernel).trans (chain.trans bin))
  by_cases hroot : 1271332666556177^2 ∣ n
  · exact Or.inl hroot
  right
  have shift := simple_component hn prime_1271332666556177 root hroot
  have h499 : 499 ∣ n := (show Nat.Coprime 499 2 by decide).dvd_of_dvd_mul_left
    ((show 499 ∣ 1271332666556177+1 by decide).trans shift)
  by_cases hsq : 499^2 ∣ n
  · exact Or.inl hsq
  exact Or.inr ((show Nat.Coprime (5^2) 2 by decide).dvd_of_dvd_mul_left
    ((show 5^2 ∣ 499+1 by decide).trans
      (simple_component hn (by norm_num : Nat.Prime 499) h499 hsq)))

end OMA.Factor524

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hiff _ _ _ _ hmod
  have noSquare (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : ¬ p^2 ∣ n :=
    fun hs => h3 ((hiff p).mp ⟨hp,h2,hs⟩)
  rcases OMA.Factor524.forces_square hn hmod with h | h | h
  · exact (noSquare _ OMA.Factor524.prime_1271332666556177 (by decide) (by decide) h).elim
  · exact (noSquare _ (by norm_num : Nat.Prime 499) (by decide) (by decide) h).elim
  · exact (noSquare _ (by norm_num : Nat.Prime 5) (by decide) (by decide) h).elim
