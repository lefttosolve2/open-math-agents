import OMAReductions.R_oeis_a238194_R1

/-! Exclude the next band of prime-square divisors using bounded modular powers
and a squarefree product of primes. -/
namespace OMA.R_oeis_a238194_R1_H2_R1
open OMA.S_oeis_a238194 (v listed)

private def primeBand : Finset ℕ := (Finset.Icc 89 997).filter Nat.Prime

private def primeProduct : ℕ :=
  73354337600552098548225690436014392255839698310540236315167471665612246210606552151717996797612992384121990455485461093161323748912068292044579518609834260155319000774017116885958293324160995111092576555665102909930332979186938478287342304810760295821551266303627522622675353366809104123373675956702499072691149127494974816631026069260558748710068733773935571870052018131205276786529

private def modulus : ℕ := primeProduct * primeProduct

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem primeProduct_eq : primeProduct = ∏ p ∈ primeBand, p := by decide +kernel

private theorem primeProduct_squarefree : Squarefree primeProduct := by
  rw [primeProduct_eq]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes h₁ h₂).mpr hab)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.prime.squarefree

/-- Repeated squaring keeps the intermediate values below the fixed modulus. -/
private def pm (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e =>
    if e = 0 then 1 else
      let b := pm a f (e / 2)
      if e % 2 = 1 then (b * b % modulus) * a % modulus else b * b % modulus

private theorem pm_spec (a : ℕ) : ∀ f e, e < 2 ^ f → pm a f e = a ^ e % modulus := by
  intro f
  have h1 : 1 % modulus = 1 := by decide +kernel
  induction f with
  | zero => intro e he; simp at he; subst e; simp [pm, h1]
  | succ f ih =>
    intro e he
    simp only [pm]
    have h₂ : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [ih _ h₂]
    split_ifs with h0 hodd
    · subst e; simp [h1]
    · have hs := (Nat.mod_modEq (a ^ (e / 2)) modulus).mul
        (Nat.mod_modEq (a ^ (e / 2)) modulus)
      have hr := (Nat.mod_modEq _ _).trans hs
      have he' : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he', pow_succ, pow_add]
      exact hr.mul (Nat.ModEq.refl a)
    · have he' : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he', pow_add]
      exact (Nat.mod_modEq (a ^ (e / 2)) modulus).mul (Nat.mod_modEq (a ^ (e / 2)) modulus)

private def residue (n : ℕ) : ℤ :=
  (pm n 13 n : ℤ) + (if n % 2 = 0 then 1 else -1) * (pm (n - 1) 13 (n - 1) : ℤ)

private theorem residue_cast {n : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 7101) :
    (residue n : ZMod modulus) = (v n : ZMod modulus) := by
  have ha := pm_spec n 13 n (by omega)
  have hb := pm_spec (n - 1) 13 (n - 1) (by omega)
  unfold residue v
  simp only [ha, hb, neg_one_pow_eq_ite, Nat.even_iff, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_pow, Int.cast_neg,
    Int.cast_sub, Int.cast_one, apply_ite, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]

private def passes (n : ℕ) : Bool :=
  decide (n ∈ listed ∨ Nat.gcd (residue n).natAbs modulus ∣ primeProduct)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem blocks (k : ℕ) (hk : k < 71) : ∀ r : Fin 100,
    passes (2 + 100 * k + r.val) = true := by
  interval_cases k <;> decide +kernel

private theorem checked {n : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 7101) (hn : n ∉ listed) :
    Nat.gcd (residue n).natAbs modulus ∣ primeProduct := by
  have h := blocks ((n - 2) / 100) (by omega) ⟨(n - 2) % 100, Nat.mod_lt _ (by decide)⟩
  have he : 2 + 100 * ((n - 2) / 100) + (n - 2) % 100 = n := by omega
  change passes (2 + 100 * ((n - 2) / 100) + (n - 2) % 100) = true at h
  rw [he] at h
  exact ((decide_eq_true_eq.mp h) : n ∈ listed ∨ _).resolve_left hn

private theorem checked_primes {n p : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 7101) (hn : n ∉ listed)
    (hp : p.Prime) (hp₁ : 89 ≤ p) (hp₂ : p ≤ 997) : ¬ ((p * p : ℕ) : ℤ) ∣ v n := by
  intro hd
  have hp_mem : p ∈ primeBand := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₁, hp₂⟩, hp⟩
  have hp_product : p ∣ primeProduct := by
    rw [primeProduct_eq]
    exact Finset.dvd_prod_of_mem id hp_mem
  have hp_modulus : p * p ∣ modulus := mul_dvd_mul hp_product hp_product
  have hmod : (modulus : ℤ) ∣ v n - residue n :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (residue_cast hlo hhi)
  have hsub : ((p * p : ℕ) : ℤ) ∣ v n - residue n :=
    (show ((p * p : ℕ) : ℤ) ∣ (modulus : ℤ) by exact_mod_cast hp_modulus).trans hmod
  have hr : ((p * p : ℕ) : ℤ) ∣ residue n := by
    simpa only [sub_sub_cancel] using dvd_sub hd hsub
  have hrNat : p * p ∣ (residue n).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hr
  exact (Nat.squarefree_iff_prime_squarefree.mp primeProduct_squarefree p hp)
    ((Nat.dvd_gcd hrNat hp_modulus).trans (checked hlo hhi hn))

/-- The remaining large primes for the first part of the tabulated n range. -/
def H1 : Prop := ∀ n p : ℕ, 2 ≤ n → n ≤ 3550 → n ∉ listed → p.Prime → 997 < p →
  p ≤ (v n).natAbs.sqrt → ¬ ((p * p : ℕ) : ℤ) ∣ v n

/-- The remaining large primes for the second part of the tabulated n range. -/
def H2 : Prop := ∀ n p : ℕ, 3550 < n → n ≤ 7101 → n ∉ listed → p.Prime → 997 < p →
  p ≤ (v n).natAbs.sqrt → ¬ ((p * p : ℕ) : ℤ) ∣ v n

theorem main : H1 → H2 → OMA.R_oeis_a238194_R1.H2 := by
  intro h₁ h₂ n p hlo hhi hn hp hperiod hsize
  by_cases hsmall : p ≤ 997
  · have hp₁ : 89 ≤ p := by
      by_contra! h
      have hp88 : p ≤ 88 := by omega
      have hp84 : p ≤ 84 := by
        by_contra! h'
        interval_cases p <;> norm_num at hp
      have hb := Nat.mul_le_mul hp84 (show p - 1 ≤ 83 by omega)
      omega
    exact checked_primes hlo hhi hn hp hp₁ hsmall
  by_cases hn' : n ≤ 3550
  · exact h₁ n p hlo hn' hn hp (by omega) hsize
  · exact h₂ n p (by omega) hhi hn hp (by omega) hsize

end OMA.R_oeis_a238194_R1_H2_R1
