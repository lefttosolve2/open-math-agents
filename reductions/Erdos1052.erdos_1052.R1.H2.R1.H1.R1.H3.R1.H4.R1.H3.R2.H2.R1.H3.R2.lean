import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1
import Mathlib

/-!
# Odd-valuation paths and the modulo-13 balance

The binary source has odd degree in the graph obtained from odd
valuations at primes congruent to two modulo three. The graph gives
a connected source of odd exponent with even v2(q+1), and the absence
of 5 forces q at least 43. With 13 absent, the odd-factor ratios have
product 8 modulo 13, giving an odd exceptional residue count. With
13 present, an odd source supplies it and that source's exponent is
1, 2, or 3 modulo four.
-/

-- Credit: @cfopuser
-- Uses: #50534 and desk notes #291073, #292341

open scoped BigOperators

namespace OMA.DualSimpleRepeated

private theorem odd_shift_quotient {q : ℕ} (hq : q % 2 = 1) (k : ℕ) :
    ∃ z : ℕ, z % 2 = 1 ∧ 1 + q ^ (2 * k + 1) = (1 + q) * z := by
  have hpred : (q - 1) % 2 = 0 := by omega
  have hsquare : 1 + (1 + q) * (q - 1) = q ^ 2 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [hd, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  induction k with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz, h⟩ := ih
    refine ⟨z + q ^ (2 * k + 1) * (q - 1), ?_, ?_⟩
    · rw [Nat.add_mod, Nat.mul_mod, hz, hpred, mul_zero, Nat.zero_mod, add_zero]
    · calc
        1 + q ^ (2 * (k + 1) + 1) = 1 + q ^ (2 * k + 1) * q ^ 2 := by
          rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add]
        _ = (1 + q ^ (2 * k + 1)) + (1 + q) * (q ^ (2 * k + 1) * (q - 1)) := by
          conv_lhs => rw [← hsquare]
          ring
        _ = (1 + q) * (z + q ^ (2 * k + 1) * (q - 1)) := by rw [h, mul_add]

theorem two_factorization_odd_shift_odd_exponent {q e : ℕ} (hq : q % 2 = 1)
    (he : e % 2 = 1) : (1 + q ^ e).factorization 2 = (1 + q).factorization 2 := by
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr he
  obtain ⟨z, hz, hprod⟩ := odd_shift_quotient hq k
  have hEq : e = 2 * k + 1 := by omega
  rw [hEq, hprod, Nat.factorization_mul (by omega) (by omega : z ≠ 0), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ z by omega), add_zero]

theorem two_factorization_odd_shift_even_exponent {q e : ℕ} (hq : q % 2 = 1)
    (he : e % 2 = 0) : (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨k, hk⟩ := Nat.even_iff.mpr he
  have hEq : e = 2 * k := by omega
  have hsq : q ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have hc : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hc with h | h <;> rw [h]
  have hp : q ^ e % 4 = 1 := by
    rw [hEq, pow_mul, Nat.pow_mod (q ^ 2) k 4, hsq, one_pow] <;> decide
  have hf : (1 + q ^ e) % 4 = 2 := by rw [Nat.add_mod, hp]
  have hNZ : 1 + q ^ e ≠ 0 := by positivity
  have hOne := (Nat.prime_two.pow_dvd_iff_le_factorization hNZ).mp
    (show 2 ^ 1 ∣ 1 + q ^ e by change 2 ∣ 1 + q ^ e; omega)
  have hTwo := mt (Nat.prime_two.pow_dvd_iff_le_factorization hNZ).mpr
    (show ¬ 2 ^ 2 ∣ 1 + q ^ e by change ¬ 4 ∣ 1 + q ^ e; omega)
  omega

theorem two_part_odd_shift_dvd {q e : ℕ} (hq : q % 2 = 1) :
    2 ^ ((1 + q ^ e).factorization 2) ∣ q + 1 := by
  by_cases he : e % 2 = 1
  · rw [two_factorization_odd_shift_odd_exponent hq he]
    simpa only [Nat.add_comm] using (Nat.ordProj_dvd (1 + q) 2)
  · rw [two_factorization_odd_shift_even_exponent hq (by omega)]
    change 2 ∣ q + 1
    omega

theorem two_part_odd_shift_le {q e : ℕ} (hq : q % 2 = 1) :
    2 ^ ((1 + q ^ e).factorization 2) ≤ q + 1 :=
  Nat.le_of_dvd (by omega) (two_part_odd_shift_dvd hq)

end OMA.DualSimpleRepeated

open scoped BigOperators

namespace OMA.NoThreeParitySuppliers

private theorem factorization_prod_at {T : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ q ∈ T, f q ≠ 0) (p : ℕ) :
    (∏ q ∈ T, f q).factorization p = ∑ q ∈ T, (f q).factorization p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    have hT : ∀ r ∈ T, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hq, Finset.sum_insert hq,
      Nat.factorization_mul (hf q (Finset.mem_insert_self q T)) (Finset.prod_ne_zero_iff.mpr hT),
      Finsupp.add_apply, ih hT]

private theorem sum_add_even_card (T : Finset ℕ) (v : ℕ → ℕ) :
    ((∑ q ∈ T, v q) + (T.filter fun q => v q % 2 = 0).card) % 2 = T.card % 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    have hqf : q ∉ T.filter (fun q => v q % 2 = 0) := fun h => hq (Finset.mem_filter.mp h).1
    by_cases hv : v q % 2 = 0
    · simp [Finset.sum_insert, Finset.filter_insert, hq, hqf, hv]
      omega
    · simp [Finset.sum_insert, Finset.filter_insert, hq, hv]
      omega

/-- An odd number of odd-prime shifts have an even two-adic valuation. -/
theorem odd_card_even_two_adic_shifts {n : ℕ} (hN : n ≠ 0)
    (hbal : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n)
    (hapos : 0 < n.factorization 2) (ha : n.factorization 2 % 2 = 0)
    (hcard : n.primeFactors.card % 2 = 1) :
    Odd ((n.primeFactors.erase 2).filter
      (fun q => (1 + q ^ n.factorization q).factorization 2 % 2 = 0)).card := by
  let R := n.primeFactors.erase 2
  let F (q : ℕ) := 1 + q ^ n.factorization q
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hapos.ne'
  have hIns : insert 2 R = n.primeFactors := Finset.insert_erase h2m
  have hNo2 : 2 ∉ R := fun hm => (Finset.mem_erase.mp hm).1 rfl
  have hCard : (insert 2 R).card = R.card + 1 := by simp [hNo2]
  rw [hIns] at hCard
  have hSeedTwo : (F 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 hapos.ne'
    dsimp [F]
    omega
  have hbal' : (∏ q ∈ n.primeFactors, F q) = 2 * n := by simpa only [F] using hbal
  have hS : (∏ q ∈ n.primeFactors, F q).factorization 2 = (2 * n).factorization 2 :=
    congrArg (fun m : ℕ => m.factorization 2) hbal'
  have hF (q : ℕ) : F q ≠ 0 := by dsimp [F]; omega
  rw [factorization_prod_at (fun q _ => hF q),
    Nat.factorization_mul (by decide) hN, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
    ← hIns, Finset.sum_insert hNo2, hSeedTwo, zero_add] at hS
  have hp := sum_add_even_card R (fun q => (F q).factorization 2)
  rw [hS] at hp
  apply Nat.odd_iff.mpr
  change (R.filter (fun q => (F q).factorization 2 % 2 = 0)).card % 2 = 1
  omega

private theorem factorization_prod_powers {m : ℕ} (hm : m ≠ 0) :
    (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
  rw [← Nat.support_factorization]
  change m.factorization.prod (fun p e => p ^ e) = m
  first | exact Nat.prod_factorization_pow_eq_self hm | exact Nat.factorization_prod_pow_eq_self hm

private theorem pow_sum_zmod_three {U : Finset ℕ} (v : ℕ → ℕ) :
    (-1 : ZMod 3) ^ (∑ p ∈ U, v p) = ∏ p ∈ U, (-1 : ZMod 3) ^ v p := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hp ih => rw [Finset.sum_insert hp, Finset.prod_insert hp, pow_add, ih]

/-- In a number congruent to two modulo three, the total multiplicity of primes
congruent to two modulo three is odd. -/
theorem odd_sum_residue_two_valuations {m : ℕ} (hm : m % 3 = 2) :
    Odd (∑ p ∈ m.primeFactors.filter (fun p => p % 3 = 2), m.factorization p) := by
  let v (p : ℕ) := if p % 3 = 2 then m.factorization p else 0
  have h0 : m ≠ 0 := by omega
  have hProd := congrArg (Nat.cast : ℕ → ZMod 3) (factorization_prod_powers h0)
  push_cast at hProd
  have hProd' : (∏ p ∈ m.primeFactors, (p : ZMod 3) ^ m.factorization p) =
      ∏ p ∈ m.primeFactors, (-1 : ZMod 3) ^ v p := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hp0 : p % 3 ≠ 0 := fun hz => by
      have hd : 3 ∣ p := by omega
      have hdm := hd.trans hpm
      omega
    by_cases hp2 : p % 3 = 2
    · have hpCast : (p : ZMod 3) = -1 :=
        ((ZMod.natCast_eq_natCast_iff' p 2 3).mpr hp2).trans (by decide)
      simp [v, hp2, hpCast]
    · have hp1 : p % 3 = 1 := by omega
      have hpCast : (p : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 3).mpr hp1
      simp [v, hp2, hpCast]
  have hmCast : (m : ZMod 3) = -1 :=
    ((ZMod.natCast_eq_natCast_iff' m 2 3).mpr hm).trans (by decide)
  have hPow := hProd'.symm.trans hProd
  rw [← pow_sum_zmod_three, hmCast] at hPow
  have hSum : (∑ p ∈ m.primeFactors.filter (fun p => p % 3 = 2), m.factorization p) =
      ∑ p ∈ m.primeFactors, v p := by
    rw [Finset.sum_filter]
  rw [hSum]
  apply Nat.odd_iff.mpr
  by_contra hb
  have he : (∑ p ∈ m.primeFactors, v p) % 2 = 0 := by omega
  obtain ⟨k, hk⟩ := Nat.even_iff.mpr he
  rw [hk, ← two_mul, pow_mul] at hPow
  have hSquare : (-1 : ZMod 3) ^ 2 = 1 := by decide
  rw [hSquare, one_pow] at hPow
  exact (by decide : (1 : ZMod 3) ≠ -1) hPow

end OMA.NoThreeParitySuppliers

open scoped BigOperators

namespace OMA.NoThreeParitySuppliers

private theorem sum_mod_two_eq_odd_card (S : Finset ℕ) (w : ℕ → ℕ) :
    (∑ s ∈ S, w s) % 2 = (S.filter (fun s => w s % 2 = 1)).card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hs ih =>
    have hsf : s ∉ S.filter (fun s => w s % 2 = 1) := fun h => hs (Finset.mem_filter.mp h).1
    by_cases hw : w s % 2 = 1
    · simp [Finset.sum_insert, Finset.filter_insert, hs, hsf, hw]
      omega
    · simp [Finset.sum_insert, Finset.filter_insert, hs, hw]
      omega

private theorem sum_mod_two_zero {S : Finset ℕ} {w : ℕ → ℕ}
    (h : ∀ s ∈ S, w s % 2 = 0) : (∑ s ∈ S, w s) % 2 = 0 := by
  rw [sum_mod_two_eq_odd_card]
  have hEmpty : S.filter (fun s => w s % 2 = 1) = ∅ := by
    ext s
    constructor
    · intro hs
      have hm := Finset.mem_filter.mp hs
      have he := h s hm.1
      omega
    · simp
  simp [hEmpty]

open Classical in
/-- Join two rows when they both have an odd entry in one column. If every column has
even sum, each row with odd sum is joined by a chain to an odd number of other odd rows. -/
theorem odd_connected_endpoints {S T : Finset ℕ} (v : ℕ → ℕ → ℕ) {s₀ : ℕ}
    (hs₀ : s₀ ∈ S) (hodd : (∑ t ∈ T, v s₀ t) % 2 = 1)
    (hcol : ∀ t ∈ T, (∑ s ∈ S, v s t) % 2 = 0) :
    Odd ((S.erase s₀).filter (fun s =>
      Relation.EqvGen (fun a b =>
        a ∈ S ∧ b ∈ S ∧ ∃ t ∈ T, v a t % 2 = 1 ∧ v b t % 2 = 1) s₀ s ∧
      (∑ t ∈ T, v s t) % 2 = 1)).card := by
  classical
  let R (a b : ℕ) : Prop := a ∈ S ∧ b ∈ S ∧ ∃ t ∈ T, v a t % 2 = 1 ∧ v b t % 2 = 1
  let A := S.filter (fun s => Relation.EqvGen R s₀ s)
  have hA : A ⊆ S := Finset.filter_subset _ _
  have hs₀A : s₀ ∈ A := Finset.mem_filter.mpr ⟨hs₀, Relation.EqvGen.refl s₀⟩
  have hcut : ∀ t ∈ T, (∑ s ∈ A, v s t) % 2 = 0 := by
    intro t ht
    by_cases hc : ∃ a ∈ A, v a t % 2 = 1
    · obtain ⟨a, ha, hoddA⟩ := hc
      have hExt : (∑ s ∈ S \ A, v s t) % 2 = 0 := by
        apply sum_mod_two_zero
        intro s hs
        obtain ⟨hsS, hsA⟩ := Finset.mem_sdiff.mp hs
        have hp : v s t % 2 ≠ 1 := fun hp =>
          hsA (Finset.mem_filter.mpr ⟨hsS,
            Relation.EqvGen.trans s₀ a s (Finset.mem_filter.mp ha).2
              (Relation.EqvGen.rel a s ⟨hA ha, hsS, t, ht, hoddA, hp⟩)⟩)
        omega
      have hsplit := Finset.sum_sdiff (f := fun s => v s t) hA
      change (∑ s ∈ S \ A, v s t) + (∑ s ∈ A, v s t) = ∑ s ∈ S, v s t at hsplit
      have htPar := hcol t ht
      omega
    · apply sum_mod_two_zero
      intro s hs
      have hn : v s t % 2 ≠ 1 := fun h => hc ⟨s, hs, h⟩
      omega
  have hsum : (∑ s ∈ A, ∑ t ∈ T, v s t) % 2 = 0 := by
    rw [Finset.sum_comm]
    exact sum_mod_two_zero hcut
  have hsum' : (∑ s ∈ A.erase s₀, ∑ t ∈ T, v s t) % 2 = 1 := by
    have hs₀B : s₀ ∉ A.erase s₀ := fun h => (Finset.mem_erase.mp h).1 rfl
    rw [← Finset.insert_erase hs₀A, Finset.sum_insert hs₀B] at hsum
    omega
  rw [sum_mod_two_eq_odd_card] at hsum'
  apply Nat.odd_iff.mpr
  have hSet : ((A.erase s₀).filter fun s => (∑ t ∈ T, v s t) % 2 = 1) =
      (S.erase s₀).filter (fun s => Relation.EqvGen R s₀ s ∧ (∑ t ∈ T, v s t) % 2 = 1) := by
    ext s
    simp only [A, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hSet] at hsum'
  exact hsum'

end OMA.NoThreeParitySuppliers

open scoped BigOperators

namespace OMA.NoThreeParitySuppliers

private theorem no_three_shift_mod {q e : ℕ} (hq : q % 3 ≠ 0)
    (he : q % 3 = 2 → e % 2 = 0) : (1 + q ^ e) % 3 = 2 := by
  have hp : q ^ e % 3 = 1 := by
    by_cases h : q % 3 = 1
    · rw [Nat.pow_mod, h, one_pow, show (1 : ℕ) % 3 = 1 from rfl]
    · have hq2 : q % 3 = 2 := by omega
      obtain ⟨k, hk⟩ := Nat.even_iff.mpr (he hq2)
      have hqSq : q ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hq2]
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod (q ^ 2) k 3, hqSq, one_pow,
        show (1 : ℕ) % 3 = 1 from rfl]
  rw [Nat.add_mod, hp]

open Classical in
/-- In the source graph for a unitary perfect number, join two sources by an
odd valuation at a shared odd prime congruent to two modulo three. The component
of the binary source contains an odd number of odd-prime endpoints. Each endpoint
has odd exponent and is congruent to one modulo three, with even valuation at two
of its successor. -/
theorem odd_binary_component_endpoints {n : ℕ} (hn : n ≠ 0)
    (hprod : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n)
    (ha : 0 < n.factorization 2) (haEven : n.factorization 2 % 2 = 0)
    (hNo3 : ¬3 ∣ n)
    (hEven : ∀ q ∈ n.primeFactors, q ≠ 2 → q % 3 = 2 → n.factorization q % 2 = 0) :
    Odd ((n.primeFactors.erase 2).filter (fun q =>
      Relation.EqvGen (fun a b => a ∈ n.primeFactors ∧ b ∈ n.primeFactors ∧
        ∃ z ∈ (n.primeFactors.erase 2).filter (fun z => z % 3 = 2),
          (1 + a ^ n.factorization a).factorization z % 2 = 1 ∧
          (1 + b ^ n.factorization b).factorization z % 2 = 1) 2 q ∧
      q % 3 = 1 ∧ n.factorization q % 2 = 1 ∧
      (1 + q).factorization 2 % 2 = 0 ∧ 2 ≤ (1 + q).factorization 2)).card := by
  classical
  let S := n.primeFactors
  let T := (S.erase 2).filter (fun z => z % 3 = 2)
  let F (q : ℕ) := 1 + q ^ n.factorization q
  let v (q z : ℕ) := (F q).factorization z
  let R (a b : ℕ) : Prop := a ∈ S ∧ b ∈ S ∧ ∃ z ∈ T, v a z % 2 = 1 ∧ v b z % 2 = 1
  have h2 : 2 ∈ S := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr (by omega), hn⟩
  have h2T : 2 ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hF (q : ℕ) : F q ≠ 0 := by dsimp [F]; omega
  have hbal : (∏ q ∈ S, F q) = 2 * n := hprod
  have hRowSupport : ∀ q ∈ S, (F q).primeFactors ⊆ S := by
    intro q hq z hz
    have hp := Nat.prime_of_mem_primeFactors hz
    have hd : z ∣ 2 * n := by
      rw [← hbal]
      exact (Nat.dvd_of_mem_primeFactors hz).trans (Finset.dvd_prod_of_mem F hq)
    rcases hp.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      simpa only [he] using h2
    · exact Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩
  have hq3 : ∀ q ∈ S, q % 3 ≠ 0 := by
    intro q hq hzero
    have hd : 3 ∣ q := by omega
    exact hNo3 (hd.trans (Nat.dvd_of_mem_primeFactors hq))
  have hRow : ∀ q ∈ S, (v q 2 + ∑ z ∈ T, v q z) % 2 = 1 := by
    intro q hq
    have hm : F q % 3 = 2 := by
      apply no_three_shift_mod (hq3 q hq)
      intro hq'
      by_cases h : q = 2
      · simpa only [h] using haEven
      · exact hEven q hq h hq'
    have hSub : (F q).primeFactors.filter (fun z => z % 3 = 2) ⊆ insert 2 T := by
      intro z hz
      obtain ⟨hzm, hz3⟩ := Finset.mem_filter.mp hz
      apply Finset.mem_insert.mpr
      by_cases hz2 : z = 2
      · exact Or.inl hz2
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz2, hRowSupport q hq hzm⟩, hz3⟩)
    have hSum : (∑ z ∈ (F q).primeFactors.filter (fun z => z % 3 = 2), v q z) =
        ∑ z ∈ insert 2 T, v q z := by
      apply Finset.sum_subset hSub
      intro z hz hzm
      have hz3 : z % 3 = 2 := by
        rcases Finset.mem_insert.mp hz with h | h
        · rw [h]
        · exact (Finset.mem_filter.mp h).2
      have hzF : z ∉ (F q).primeFactors := fun h => hzm (Finset.mem_filter.mpr ⟨h, hz3⟩)
      have hzF' : z ∉ (F q).factorization.support := by simpa only [Nat.support_factorization] using hzF
      exact Finsupp.not_mem_support_iff.mp hzF'
    have hParity := Nat.odd_iff.mp (odd_sum_residue_two_valuations hm)
    change (∑ z ∈ (F q).primeFactors.filter (fun z => z % 3 = 2), v q z) % 2 = 1 at hParity
    rw [hSum, Finset.sum_insert h2T] at hParity
    exact hParity
  have hSeed : (∑ z ∈ T, v 2 z) % 2 = 1 := by
    have hp := hRow 2 h2
    have hSeedTwo : v 2 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha.ne'
      dsimp [F]
      omega
    rwa [hSeedTwo, zero_add] at hp
  have hCol : ∀ z ∈ T, (∑ q ∈ S, v q z) % 2 = 0 := by
    intro z hz
    obtain ⟨hzS, hz3⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz2, hzm⟩ := Finset.mem_erase.mp hzS
    have hp := Nat.prime_of_mem_primeFactors hzm
    have htwo0 : (2 : ℕ).factorization z = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => hz2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    change (∑ q ∈ S, (F q).factorization z) % 2 = 0
    rw [← factorization_prod_at (fun q _ => hF q), hbal, Nat.factorization_mul (by decide) hn,
      Finsupp.add_apply, htwo0, zero_add]
    exact hEven z hzm hz2 hz3
  have hConn := odd_connected_endpoints v h2 hSeed hCol
  have hEnd : ∀ q ∈ S.erase 2, (∑ z ∈ T, v q z) % 2 = 1 ↔
      q % 3 = 1 ∧ n.factorization q % 2 = 1 ∧
      (1 + q).factorization 2 % 2 = 0 ∧ 2 ≤ (1 + q).factorization 2 := by
    intro q hq
    obtain ⟨hq2, hqm⟩ := Finset.mem_erase.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hqm
    have hqOdd := Nat.odd_iff.mp (hprime.odd_of_ne_two hq2)
    have hRowPar := hRow q hqm
    constructor
    · intro hOddDegree
      have hv2 : v q 2 % 2 = 0 := by omega
      have hOddE : n.factorization q % 2 = 1 := by
        by_contra hh
        have he : n.factorization q % 2 = 0 := by omega
        have h := OMA.DualSimpleRepeated.two_factorization_odd_shift_even_exponent hqOdd he
        change v q 2 = 1 at h
        omega
      have hqrem := hq3 q hqm
      have hqOne : q % 3 = 1 := by
        by_contra hh
        have h := hEven q hqm hq2 (by omega)
        omega
      have hShift := OMA.DualSimpleRepeated.two_factorization_odd_shift_odd_exponent hqOdd hOddE
      change v q 2 = (1 + q).factorization 2 at hShift
      rw [hShift] at hv2
      have hPos := (Nat.prime_two.dvd_iff_one_le_factorization (show 1 + q ≠ 0 by omega)).mp
        (show 2 ∣ 1 + q by omega)
      exact ⟨hqOne, hOddE, hv2, by omega⟩
    · rintro ⟨_, he, hp, _⟩
      have hShift := OMA.DualSimpleRepeated.two_factorization_odd_shift_odd_exponent hqOdd he
      change v q 2 = (1 + q).factorization 2 at hShift
      rw [hShift] at hRowPar
      omega
  have hSet : ((S.erase 2).filter (fun q => Relation.EqvGen R 2 q ∧
      (∑ z ∈ T, v q z) % 2 = 1)) = (S.erase 2).filter (fun q => Relation.EqvGen R 2 q ∧
      q % 3 = 1 ∧ n.factorization q % 2 = 1 ∧
      (1 + q).factorization 2 % 2 = 0 ∧ 2 ≤ (1 + q).factorization 2) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hqm, hqr, hq⟩
      exact ⟨hqm, hqr, (hEnd q hqm).mp hq⟩
    · rintro ⟨hqm, hqr, hq⟩
      exact ⟨hqm, hqr, (hEnd q hqm).mpr hq⟩
  change Odd ((S.erase 2).filter (fun q => Relation.EqvGen R 2 q ∧ (∑ z ∈ T, v q z) % 2 = 1)).card at hConn
  rw [hSet] at hConn
  exact hConn

end OMA.NoThreeParitySuppliers

open scoped BigOperators

namespace OMA.Lease38Source

private theorem not_four_of_minus_one {q e : ℕ} (hq : q ^ e % 13 = 12) : e % 4 ≠ 0 := by
  intro he
  have heq : e = 4 * (e / 4) := by omega
  have he0 : 0 < e := by
    by_contra h
    have hz : e = 0 := by omega
    simp [hz] at hq
  have hd0 : e / 4 ≠ 0 := by omega
  have htable (r : ℕ) (hr : r < 13) : r ^ 12 % 13 = 0 ∨ r ^ 12 % 13 = 1 := by
    interval_cases r <;> decide
  have h12 : q ^ 12 % 13 = 0 ∨ q ^ 12 % 13 = 1 := by
    rw [Nat.pow_mod]
    exact htable _ (Nat.mod_lt _ (by decide))
  have hbad : ((q ^ e) ^ 3) % 13 = 12 := by rw [Nat.pow_mod, hq]
  have hEq : (q ^ e) ^ 3 = (q ^ 12) ^ (e / 4) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  rw [hEq, Nat.pow_mod] at hbad
  rcases h12 with h | h
  · simp [h, zero_pow hd0] at hbad
  · simp [h] at hbad

private theorem seed_mod_thirteen {a : ℕ} (ha : a % 24 = 16) : (1 + 2 ^ a) % 13 = 4 := by
  have hab : a % 12 = 4 := by omega
  have he : a = 12 * (a / 12) + 4 := by omega
  have hbase : ((2 : ℕ) ^ 12) ^ (a / 12) % 13 = 1 := by
    rw [Nat.pow_mod, show (2 : ℕ) ^ 12 % 13 = 1 by decide, one_pow]
    decide
  nth_rewrite 1 [he]
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, hbase]
  decide

theorem thirteen_odd_supplier {n : ℕ}
    (ha : n.factorization 2 % 24 = 16) (h13 : 13 ∣ n)
    (hbal : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n) :
    ∃ q ∈ n.primeFactors.erase 2, q ≠ 13 ∧ q ^ n.factorization q % 13 = 12 ∧
      n.factorization q % 4 ≠ 0 := by
  have hp : Nat.Prime 13 := by decide
  have hd : 13 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right h13 2
  obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hd
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    have hz := Nat.mod_eq_zero_of_dvd hqd
    rw [seed_mod_thirteen ha] at hz
    exact (by decide : (4 : ℕ) ≠ 0) hz
  have hqm : q ^ n.factorization q % 13 = 12 := by
    have hz := Nat.mod_eq_zero_of_dvd hqd
    rw [Nat.add_mod] at hz
    have hlt := Nat.mod_lt (q ^ n.factorization q) (by decide : 0 < 13)
    omega
  have hq13 : q ≠ 13 := by
    intro heq
    subst q
    rw [Nat.pow_mod, Nat.mod_self] at hqm
    by_cases h0 : n.factorization 13 = 0
    · simpa [h0] using hqm
    · simpa [zero_pow h0] using hqm
  exact ⟨q, Finset.mem_erase.mpr ⟨hq2, hq⟩, hq13, hqm, not_four_of_minus_one hqm⟩

end OMA.Lease38Source

namespace OMA.Lease38Source

open OMA.NoThreeParitySuppliers (odd_binary_component_endpoints)

private theorem nonempty_of_odd_card {α : Type*} {s : Finset α} (h : Odd s.card) : s.Nonempty :=
  Finset.card_pos.mp (by obtain ⟨k, hk⟩ := h; omega)

theorem seeded_parity_endpoint {n : ℕ} (hn : n ≠ 0)
    (hprod : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n)
    (ha : 0 < n.factorization 2) (haEven : n.factorization 2 % 2 = 0)
    (hNo3 : ¬ 3 ∣ n) (hNo5 : ¬ 5 ∣ n)
    (hEven : ∀ q ∈ n.primeFactors, q ≠ 2 → q % 3 = 2 → n.factorization q % 2 = 0) :
    let N := n.primeFactors
    let e := n.factorization
    let R := fun u v => u ∈ N ∧ v ∈ N ∧ ∃ z ∈ N.erase 2, z % 3 = 2 ∧
      (1 + u ^ e u).factorization z % 2 = 1 ∧ (1 + v ^ e v).factorization z % 2 = 1
    ∃ q ∈ N.erase 2, 43 ≤ q ∧ q % 3 = 1 ∧ e q % 2 = 1 ∧
      (1 + q).factorization 2 % 2 = 0 ∧ 2 ≤ (1 + q).factorization 2 ∧ Relation.EqvGen R 2 q := by
  classical
  have hS := odd_binary_component_endpoints hn hprod ha haEven hNo3 hEven
  obtain ⟨q, hq⟩ := nonempty_of_odd_card hS
  obtain ⟨hqm, hr, hq3, hqe, hva, hv2⟩ := Finset.mem_filter.mp hq
  have hd4 : 4 ∣ 1 + q := by
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (show 1 + q ≠ 0 by omega)).mpr hv2
  have hq12 : q % 12 = 7 := by omega
  have h43 : 43 ≤ q := by
    by_contra! hl
    have hsmall : q = 7 ∨ q = 19 ∨ q = 31 := by omega
    rcases hsmall with rfl | rfl | rfl
    · rw [show (1 + 7 : ℕ) = 2 ^ 3 by decide, Nat.prime_two.factorization_pow] at hva
      norm_num at hva
    · obtain ⟨j, hj⟩ := Nat.odd_iff.mpr hqe
      have hp : ((19 : ℕ) ^ 2) ^ j % 5 = 1 := by
        rw [Nat.pow_mod, show (19 : ℕ) ^ 2 % 5 = 1 by decide, one_pow]
        decide
      have hm : (19 : ℕ) ^ n.factorization 19 % 5 = 4 := by
        rw [hj, pow_add, pow_mul, Nat.mul_mod, hp]
        decide
      have hfive : 5 ∣ 1 + (19 : ℕ) ^ n.factorization 19 := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hm]
      have hd := hfive.trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ n.factorization r)
        (Finset.mem_erase.mp hqm).2)
      rw [hprod] at hd
      exact hNo5 (((show Nat.Prime 5 by decide).dvd_mul.mp hd).resolve_left (by decide))
    · rw [show (1 + 31 : ℕ) = 2 ^ 5 by decide, Nat.prime_two.factorization_pow] at hva
      norm_num at hva
  refine ⟨q, hqm, h43, hq3, hqe, hva, hv2, ?_⟩
  refine Relation.EqvGen.mono ?_ hr
  intro u v huv
  obtain ⟨hu, hv, z, hz, huOdd, hvOdd⟩ := huv
  obtain ⟨hzm, hz3⟩ := Finset.mem_filter.mp hz
  exact ⟨hu, hv, z, hzm, hz3, huOdd, hvOdd⟩

end OMA.Lease38Source

open scoped BigOperators

namespace OMA.Lease38Mod13

private theorem ratio_character {x : ℕ} (h0 : x % 13 ≠ 0) (h12 : x % 13 ≠ 12) :
    (((x : ZMod 13) + 1) * (x : ZMod 13) ^ 11) ^ 6 =
      if x % 13 ∈ ({1, 2, 4, 8, 10, 11} : Finset ℕ) then -1 else 1 := by
  have hcast : (x : ZMod 13) = ((x % 13 : ℕ) : ZMod 13) := by
    exact (ZMod.natCast_eq_natCast_iff' x (x % 13) 13).mpr (by rw [Nat.mod_mod])
  rw [hcast]
  have hlt : x % 13 < 13 := Nat.mod_lt _ (by decide)
  generalize x % 13 = r at h0 h12 hlt ⊢
  have hl : 1 ≤ r := by omega
  have hu : r ≤ 11 := by omega
  interval_cases r <;> decide +kernel

/-- For a nonzero residue `x`, `x^11` is its inverse modulo 13. -/
theorem odd_exceptional_count_of_ratio_product {ι : Type*} {I : Finset ι} {x : ι → ℕ} {ratio : ZMod 13}
    (h0 : ∀ q ∈ I, x q % 13 ≠ 0) (h12 : ∀ q ∈ I, x q % 13 ≠ 12)
    (hprod : ∏ q ∈ I, ((x q : ZMod 13) + 1) * (x q : ZMod 13) ^ 11 = ratio)
    (hcharRatio : ratio ^ 6 = -1) :
    Odd ((I.filter (fun q => x q % 13 ∈ ({1, 2, 4, 8, 10, 11} : Finset ℕ))).card) := by
  classical
  let A := I.filter (fun q => x q % 13 ∈ ({1, 2, 4, 8, 10, 11} : Finset ℕ))
  let f := fun q => ((x q : ZMod 13) + 1) * (x q : ZMod 13) ^ 11
  have hpoint : ∀ q ∈ I, f q ^ 6 = if q ∈ A then -1 else 1 := by
    intro q hq
    simpa [f, A, hq] using ratio_character (h0 q hq) (h12 q hq)
  have hchar : (∏ q ∈ I, f q ^ 6) = (-1 : ZMod 13) := by
    rw [Finset.prod_pow, show (∏ q ∈ I, f q) = ratio from hprod, hcharRatio]
  have hpow : (∏ q ∈ I, f q ^ 6) = (-1 : ZMod 13) ^ A.card := by
    calc
      (∏ q ∈ I, f q ^ 6) = ∏ q ∈ I, if q ∈ A then -1 else 1 :=
        Finset.prod_congr rfl hpoint
      _ = ∏ q ∈ A, if q ∈ A then -1 else 1 := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro q _ hq
        have hq' : q ∉ A := hq
        rw [if_neg hq']
      _ = ∏ _q ∈ A, (-1 : ZMod 13) := by
        apply Finset.prod_congr rfl
        intro q hq
        simp [hq]
      _ = (-1 : ZMod 13) ^ A.card := Finset.prod_const _
  obtain he | ho := Nat.even_or_odd A.card
  · have hb := hpow.symm.trans hchar
    rw [he.neg_pow, one_pow] at hb
    exact False.elim ((by decide : (1 : ZMod 13) ≠ -1) hb)
  · exact ho

end OMA.Lease38Mod13

namespace OMA.Lease38Mod13

private theorem two_pow_of_mod24 {a r : ℕ} (ha : a % 24 = r) :
    (2 : ZMod 13) ^ a = (2 : ZMod 13) ^ r := by
  have hh : a = 24 * (a / 24) + r := by omega
  conv_lhs => rw [hh, pow_add, pow_mul, show (2 : ZMod 13) ^ 24 = 1 by decide,
    one_pow, one_mul]

theorem odd_exceptional_count_of_no_thirteen {n : ℕ} (hn : n ≠ 0)
    (hN : ¬ 13 ∣ n) (hTwo : 2 ∈ n.primeFactors)
    (ha : n.factorization 2 % 24 = 8 ∨ n.factorization 2 % 24 = 16)
    (hBalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n) :
    Odd (((n.primeFactors.erase 2).filter (fun q =>
      (q ^ n.factorization q) % 13 ∈ ({1, 2, 4, 8, 10, 11} : Finset ℕ))).card) := by
  classical
  let I := n.primeFactors.erase 2
  let x := fun q : ℕ => q ^ n.factorization q
  let a := n.factorization 2
  have hProd : ∏ q ∈ n.primeFactors, x q = n := by
    rw [← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hn
  have hNsplit : (2 : ℕ) ^ a * ∏ q ∈ I, x q = n := by
    simpa only [I, x, a, mul_comm] using
      (Finset.prod_erase_mul n.primeFactors x hTwo).trans hProd
  have hBsplit : (1 + (2 : ℕ) ^ a) * ∏ q ∈ I, (1 + x q) = 2 * n := by
    simpa only [I, x, a, mul_comm] using
      (Finset.prod_erase_mul n.primeFactors (fun q => 1 + x q) hTwo).trans hBalance
  obtain ⟨v, ratio, hv, hcoef, hv1, hchar⟩ : ∃ v ratio : ZMod 13,
      (2 : ZMod 13) ^ a = v ∧ (1 + v) * ratio = 2 * v ∧ 1 + v ≠ 0 ∧ ratio ^ 6 = -1 := by
    rcases ha with ha | ha
    · exact ⟨9, 7, (two_pow_of_mod24 ha).trans (by decide), by decide, by decide, by decide⟩
    · exact ⟨3, 8, (two_pow_of_mod24 ha).trans (by decide), by decide, by decide, by decide⟩
  have hpN := congrArg (fun m : ℕ => (m : ZMod 13)) hNsplit
  have hpB := congrArg (fun m : ℕ => (m : ZMod 13)) hBsplit
  push_cast at hpN hpB
  rw [hv] at hpN hpB
  have hpB' : (1 + v) * ∏ q ∈ I, ((x q : ZMod 13) + 1) = 2 * (n : ZMod 13) := by
    simpa only [add_comm] using hpB
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hNum : (∏ q ∈ I, ((x q : ZMod 13) + 1)) = ratio * ∏ q ∈ I, (x q : ZMod 13) := by
    apply mul_left_cancel₀ hv1
    rw [hpB', ← hpN, ← mul_assoc, ← mul_assoc, hcoef]
  have hnZ : (n : ZMod 13) ≠ 0 := by
    intro he
    apply hN
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hm := (ZMod.natCast_eq_natCast_iff' n 0 13).mp (by simpa using he)
    simpa using hm
  have hDen : (∏ q ∈ I, (x q : ZMod 13)) ≠ 0 := by
    intro h
    apply hnZ
    rw [← hpN, h, mul_zero]
  have hFermat : (∏ q ∈ I, (x q : ZMod 13)) ^ 12 = 1 := by
    exact ZMod.pow_card_sub_one_eq_one hDen
  have hRatios : ∏ q ∈ I, ((x q : ZMod 13) + 1) * (x q : ZMod 13) ^ 11 = ratio := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, hNum, mul_assoc, ← pow_succ', hFermat, mul_one]
  have h0 (q : ℕ) (hq : q ∈ I) : x q % 13 ≠ 0 := by
    intro h
    have hx : x q ∣ n := by
      rw [← hNsplit]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem x hq) _
    exact hN ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hx)
  have h12 (q : ℕ) (hq : q ∈ I) : x q % 13 ≠ 12 := by
    intro h
    have hx : 1 + x q ∣ 2 * n := by
      rw [← hBsplit]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => 1 + x q) hq) _
    have hd : 13 ∣ 1 + x q := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
    exact hN ((show Nat.Prime 13 by decide).dvd_mul.mp (hd.trans hx) |>.resolve_left (by decide))
  exact odd_exceptional_count_of_ratio_product h0 h12 hRatios hchar

end OMA.Lease38Mod13

open scoped BigOperators

namespace OMA.Lease38Mod13

theorem seven_dvd_of_simple_thirteen {n : ℕ}
    (hBalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hSimple : n.factorization 13 = 1) : 7 ∣ n := by
  have hMem : 13 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hSimple]
    decide
  have hShift : (14 : ℕ) ∣ 2 * n := by
    rw [← hBalance]
    simpa only [hSimple, pow_one] using
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hMem)
  have hSeven : 7 ∣ 2 * n := (show (7 : ℕ) ∣ 14 by decide).trans hShift
  exact ((show Nat.Prime 7 by decide).dvd_mul.mp hSeven).resolve_left (by decide)

end OMA.Lease38Mod13

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1_H3_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → let a := padicValNat 2 n; let e := n.factorization; let N :=
  n.primeFactors; let R := fun u v => u ∈ N ∧ v ∈ N ∧ ∃ z ∈ N.erase 2, z % 3 = 2 ∧ (1 + u ^ e u).factorization z % 2 = 1 ∧
  (1 + v ^ e v).factorization z % 2 = 1; ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → ¬ ((∀ z
  ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) → ¬ 3 ∣ n → ¬ 5
  ∣ n → 608 ≤ a → (∀ p ∈ N, p ≠ 2 → e p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) → (∀ q ∈ N, q % 3 = 2 → e q % 2 = 0) → (∀ q ∈ S, q %
  3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → e q % 4 = 0) → N.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ q ∈ N, q ≠ 2 ∧ q ≠ z ∧
  z ∣ 1 + q ^ e q) → (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ q - 1) → (∃ z ∈ S, z %
  3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ q ∈ N, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ e
  q).factorization z)) → (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) → (a %
  128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) → (257 ∈ S → e 257 % 4 = 0 ∧ (e 257 % 8 = 4 → 17 ∈ S) ∧ (e 257 % 16 = 8 →
  1601 ∈ S ∧ 15377 ∈ S) ∧ (e 257 % 32 = 16 → 25409 ∈ S)) → (65537 ∈ S → e 65537 % 4 = 0 ∧ (e 65537 % 8 = 4 → 17 ∈ S) ∧ (e
  65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) → (641 ∈ S → (e 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧ (e 641 % 16 = 8 → 17 ∈
  S)) → a % 24 = 16 → (∃ q ∈ N.erase 2, 43 ≤ q ∧ q % 3 = 1 ∧ e q % 2 = 1 ∧ (1 + q).factorization 2 % 2 = 0 ∧ 2 ≤ (1 +
  q).factorization 2 ∧ Relation.EqvGen R 2 q) → ¬ 13 ∣ n → Odd ((N.erase 2).filter (fun q => q ^ e q % 13 ∈ ({1, 2, 4, 8,
  10, 11} : Finset ℕ))).card → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → let a := padicValNat 2 n; let e := n.factorization; let N :=
  n.primeFactors; let R := fun u v => u ∈ N ∧ v ∈ N ∧ ∃ z ∈ N.erase 2, z % 3 = 2 ∧ (1 + u ^ e u).factorization z % 2 = 1 ∧
  (1 + v ^ e v).factorization z % 2 = 1; ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → ¬ ((∀ z
  ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) → ¬ 3 ∣ n → ¬ 5
  ∣ n → 608 ≤ a → (∀ p ∈ N, p ≠ 2 → e p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) → (∀ q ∈ N, q % 3 = 2 → e q % 2 = 0) → (∀ q ∈ S, q %
  3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → e q % 4 = 0) → N.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ q ∈ N, q ≠ 2 ∧ q ≠ z ∧
  z ∣ 1 + q ^ e q) → (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ q - 1) → (∃ z ∈ S, z %
  3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ q ∈ N, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ e
  q).factorization z)) → (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) → (a %
  128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) → (257 ∈ S → e 257 % 4 = 0 ∧ (e 257 % 8 = 4 → 17 ∈ S) ∧ (e 257 % 16 = 8 →
  1601 ∈ S ∧ 15377 ∈ S) ∧ (e 257 % 32 = 16 → 25409 ∈ S)) → (65537 ∈ S → e 65537 % 4 = 0 ∧ (e 65537 % 8 = 4 → 17 ∈ S) ∧ (e
  65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) → (641 ∈ S → (e 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧ (e 641 % 16 = 8 → 17 ∈
  S)) → a % 24 = 16 → (∃ q ∈ N.erase 2, 43 ≤ q ∧ q % 3 = 1 ∧ e q % 2 = 1 ∧ (1 + q).factorization 2 % 2 = 0 ∧ 2 ≤ (1 +
  q).factorization 2 ∧ Relation.EqvGen R 2 q) → 13 ∣ n → (∃ q ∈ N.erase 2, q ≠ 13 ∧ q ^ e q % 13 = 12 ∧ e q % 4 ≠ 0) → (e
  13 = 1 → 7 ∣ n) → a ≤ A

open OMA.Lease38Source (seeded_parity_endpoint thirteen_odd_supplier)
open OMA.Lease38Mod13 (odd_exceptional_count_of_no_thirteen seven_dvd_of_simple_thirteen)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hsize hweight h3 h5 _ ha hsimple hodd hodd5 hparity hsup hroot hseed
    hf3 hf4 hf5 hf6 he3 he4 he5 h24
  have hbal := prod_eq_two_mul hn
  have heπ := Nat.factorization_def n Nat.prime_two
  have ha16 : n.factorization 2 % 24 = 16 := by rwa [heπ]
  have ha0 : 0 < n.factorization 2 := by rw [heπ]; omega
  have ha2 : n.factorization 2 % 2 = 0 := by omega
  have hTwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega), hn.2.ne'⟩
  have hEndpoint := seeded_parity_endpoint hn.2.ne' hbal ha0 ha2 h3 h5 (fun q hq _ => hodd q hq)
  by_cases h13 : 13 ∣ n
  · exact (hB n hn S hS hsize hweight h3 h5 ha hsimple hodd hodd5 hparity hsup hroot hseed
      hf3 hf4 hf5 hf6 he3 he4 he5 h24 hEndpoint h13 (thirteen_odd_supplier ha16 h13 hbal)
      (seven_dvd_of_simple_thirteen hbal)).trans (le_max_right A B)
  · exact (hA n hn S hS hsize hweight h3 h5 ha hsimple hodd hodd5 hparity hsup hroot hseed
      hf3 hf4 hf5 hf6 he3 he4 he5 h24 hEndpoint h13
      (odd_exceptional_count_of_no_thirteen hn.2.ne' h13 hTwo (Or.inr ha16) hbal)).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1_H3_R2
