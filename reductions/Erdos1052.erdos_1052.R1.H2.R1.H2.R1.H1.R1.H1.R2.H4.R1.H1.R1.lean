import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1

/-!
# Cubic 223-source order sieve

The exceptional 223-donor p has odd exponent e, 3|e and 223|p^e+1
but 223 does not divide p+1. Splitting by 37|e:

- If 37|e then 111|e, e>=111, and p^111+1 divides p^e+1.
- Otherwise, the multiplicative order of p modulo 223 divides 6,
  forcing p^3=-1 (mod 223). The only nontrivial roots are
  p=40 or184 (mod 223), which with p prime, p%3=1, p>=2100
  implies p>=3529. All residue and primality checks are Lean-certified.

The two explicit residual hypotheses are genuine restrictions; neither
asserts a solution to the original unbounded valuation problem.
-/
open scoped BigOperators
namespace LTS1052S4G

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma root223 : ∀ x : ZMod 223,
    x^3 = -1 → x ≠ -1 → x=40 ∨ x=184 := by
  decide

lemma odd_quotient_three {e m : ℕ} (he : Odd e) (heq : e=3*m) : Odd m := by
  rcases he with ⟨k,hk⟩
  refine ⟨m/2, ?_⟩
  omega

lemma residue223 {p e : ℕ} (heodd : Odd e) (hthree : 3 ∣ e) (h37 : ¬ 37 ∣ e)
    (h223 : 223 ∣ p^e+1) (hnot : ¬223 ∣ p+1) :
    p%223 = 40 ∨ p%223 = 184 := by
  haveI : Fact (Nat.Prime 223) := ⟨by norm_num⟩
  let x : ZMod 223 := p
  have hz : (x:ZMod 223)^e = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff (p^e+1) 223).mpr h223
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hnonzero : e ≠ 0 := by
    intro he0
    subst e
    exact h37 (dvd_zero 37)
  have hnx : x ≠ 0 := by
    intro hh
    rw [hh] at hz
    have hbad : (0:ZMod 223)=-1 := by simpa [hnonzero] using hz
    exact (by norm_num : (0:ZMod 223) ≠ -1) hbad
  have h222 : x^222=1 := by simpa using ZMod.pow_card_sub_one_eq_one hnx
  have h2e : x^(2*e)=1 := by
    rw [mul_comm 2 e,pow_mul,hz]
    norm_num
  have hd222 := orderOf_dvd_of_pow_eq_one h222
  have hd2e := orderOf_dvd_of_pow_eq_one h2e
  have h37prime : Nat.Prime 37 := by norm_num
  have hd37 : ¬37∣orderOf x := by
    intro hd
    have h37m : 37∣2*e := hd.trans hd2e
    rcases h37prime.dvd_mul.mp h37m with h|h
    · norm_num at h
    · exact h37 h
  have hc : (orderOf x).Coprime 37 :=
    (h37prime.coprime_iff_not_dvd.mpr hd37).symm
  have hd6 : orderOf x ∣ 6 := by
    apply hc.dvd_of_dvd_mul_right
    convert hd222 using 1 <;> norm_num
  have hx6 : x^6 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd6
  obtain ⟨m,hm⟩ := hthree
  have hme : e=3*m := hm
  have hmo : Odd m := odd_quotient_three heodd hme
  have hy2 : (x^3)^2=1 := by simpa [←pow_mul] using hx6
  have hym : (x^3)^m = -1 := by
    rw [←pow_mul,←hme]
    exact hz
  obtain ⟨k,hk⟩ := hmo
  have hy : (x^3)^m=x^3 := by
    rw [hk,pow_add,pow_mul,hy2]
    simp
  have hx3 : x^3=-1 := by rw [←hy]; exact hym
  have hnotx : x≠-1 := by
    intro heq
    have hh : ((p+1:ℕ):ZMod 223)=0 := by
      simp only [Nat.cast_add, Nat.cast_one]
      change x+1=0
      rw [heq]
      simp
    exact hnot ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  rcases root223 x hx3 hnotx with h40|h184
  · left
    have heq : p ≡ 40 [MOD 223] :=
      (ZMod.natCast_eq_natCast_iff p 40 223).mp (by simpa [x] using h40)
    simpa [Nat.ModEq] using heq
  · right
    have heq : p ≡ 184 [MOD 223] :=
      (ZMod.natCast_eq_natCast_iff p 184 223).mp (by simpa [x] using h184)
    simpa [Nat.ModEq] using heq

lemma prime_floor223 {p : ℕ} (hp : p.Prime)
    (hmin : 2100 ≤ p) (h3 : p%3=1)
    (hm : p%223=40 ∨ p%223=184) : 3529 ≤ p := by
  by_contra! hlt
  have hcand : p=2191 ∨ p=2716 ∨ p=2860 ∨ p=3385 := by
    rcases hm with h | h <;> omega
  rcases hcand with h | h | h | h
  all_goals subst p
  all_goals norm_num at hp


lemma exponent_111 {e : ℕ} (he : Odd e) (h3 : 3∣e) (h37 : 37∣e) :
    111∣e ∧ 111≤e := by
  have hcop : Nat.Coprime 3 37 := by decide
  have h111 : 111∣e := by
    convert hcop.mul_dvd_of_dvd_of_dvd h3 h37 using 1 <;> norm_num
  obtain ⟨k,hk⟩ := he
  have hepos : 0<e := by omega
  exact ⟨h111, Nat.le_of_dvd hepos h111⟩

lemma odd_multiple_plus {p d e : ℕ} (hd : d∣e) (he : Odd e) :
    p^d+1 ∣ p^e+1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : Odd k := (Nat.odd_mul.mp he).2
  simpa only [pow_mul,one_pow] using hk.nat_add_dvd_pow_add_pow (p^d) 1


end LTS1052S4G

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H1_R1
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p ^ n.factorization p + 1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p + 1 ∧
      3 ∣ n.factorization p ∧ p ^ 3 + 1 ∣ p ^ n.factorization p + 1 ∧
      37 ∣ n.factorization p ∧ 111 ∣ n.factorization p ∧ 111 ≤ n.factorization p ∧
      p^111+1 ∣ p^n.factorization p+1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p ^ n.factorization p + 1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p + 1 ∧
      3 ∣ n.factorization p ∧ p ^ 3 + 1 ∣ p ^ n.factorization p + 1 ∧
      ¬37 ∣ n.factorization p ∧ (p%223=40 ∨ p%223=184) ∧ 3529 ≤ p) → padicValNat 2 n ≤ A

open LTS1052S4G
set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1.H1 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩
  refine ⟨max A1 A2, fun n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64
      h31 hlo h223 hex => ?_⟩
  obtain ⟨p,⟨hpmem,h223p,hodd,he223⟩,h2100,hmod3,hnot223,h3e,hdiv3⟩ := hex
  by_cases h37 : 37 ∣ n.factorization p
  · obtain ⟨h111,h111lo⟩ := exponent_111 hodd h3e h37
    have h111div : p^111+1 ∣ p^n.factorization p+1 :=
      odd_multiple_plus h111 hodd
    exact (hA1 n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223
      ⟨p,⟨hpmem,h223p,hodd,he223⟩,h2100,hmod3,hnot223,h3e,hdiv3,
        h37,h111,h111lo,h111div⟩).trans (le_max_left _ _)
  · have hmod223 := residue223 hodd h3e h37 h223p hnot223
    have hpprime := Nat.prime_of_mem_primeFactors hpmem
    have hp3529 := prime_floor223 hpprime h2100 hmod3 hmod223
    exact (hA2 n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223
      ⟨p,⟨hpmem,h223p,hodd,he223⟩,h2100,hmod3,hnot223,h3e,hdiv3,
        h37,hmod223,hp3529⟩).trans (le_max_right _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H1_R1
