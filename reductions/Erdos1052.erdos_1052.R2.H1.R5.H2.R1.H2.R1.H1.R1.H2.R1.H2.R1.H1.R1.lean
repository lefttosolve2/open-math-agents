import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    ∀ q ∈ n.primeFactors, ∀ p : ℕ, p.Prime → p ≠ 2 →
      ¬ p ∣ 1 + q → p ∣ 1 + q ^ n.factorization q →
      p ∣ n.factorization q → p ≤ P

def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    ∀ q ∈ n.primeFactors, ∀ p : ℕ, p.Prime → p ≠ 2 →
      ¬ p ∣ 1 + q → p ∣ 1 + q ^ n.factorization q →
      (q : ZMod (p ^ 2)) ^ (p - 1) = 1 → p ≤ P

lemma fermat_lift {p q e : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (he : ¬ p ∣ e) (hs : p ^ 2 ∣ 1 + q ^ e) :
    (q : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  let x : ZMod (p ^ 2) := q
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
  push_cast at hz
  have hx : x ^ e = -1 := by
    change 1 + x ^ e = 0 at hz
    linear_combination hz
  have hpow : x ^ (e * 2) = 1 := by rw [pow_mul, hx]; norm_num
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero _)
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one hpow (by positivity)
  have ht := congrArg (fun v : (ZMod (p ^ 2))ˣ => (v : ZMod (p ^ 2))) (ZMod.pow_totient u)
  simp only [Units.val_pow_eq_pow_val, Units.val_one, hu, Nat.totient_prime_pow_succ hp,
    pow_one] at ht
  let y := x ^ (p - 1)
  have hy : orderOf y ∣ p := orderOf_dvd_of_pow_eq_one (by
    change (x ^ (p - 1)) ^ p = 1
    simpa only [← pow_mul, Nat.mul_comm (p - 1) p] using ht)
  rcases (Nat.dvd_prime hp).mp hy with h | h
  · exact orderOf_eq_one_iff.mp h
  · have hk : orderOf y ∣ e * 2 := orderOf_dvd_of_pow_eq_one (by
      change (x ^ (p - 1)) ^ (e * 2) = 1
      rw [pow_right_comm, hpow, one_pow])
    rw [h] at hk
    exact False.elim ((hp.dvd_mul.mp hk).elim he (fun hd => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn
  dsimp only
  intro hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq p hp hp2 hlin hsq
  have hdiv := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
  by_cases he : p ∣ n.factorization q
  · exact (ha n hn hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq p hp hp2 hlin hdiv he).trans
      (le_max_left _ _)
  · exact (hb n hn hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq p hp hp2 hlin hdiv
      (fermat_lift hp hp2 he hsq)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
