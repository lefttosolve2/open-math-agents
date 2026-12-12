import OMAReductions.R_oeis_a376478_R1_H2_R1_H2_R1

/-!
Separate exactly two prime powers in the cofactor from three or more
distinct primes. The squarefree two-prime case was removed by the parent.
Credit: @Tina-Sprant
-/

namespace OMA.R_oeis_a376478_R1_H2_R1_H2_R1_H2_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ B q r b c : ℕ, B%3=2 → q.Prime → r.Prime → q < r →
    B+1 < q → 0 < b → 0 < c → ¬(b=1 ∧ c=1) →
    B*σ 1 (q^b*r^c)+1 ≠ (B+1)*(q^b*r^c)

def H2 : Prop := ∀ a m : ℕ, 0 < a → 1 < m → Odd m → ¬3 ∣ m →
    3 ≤ m.primeFactors.card → (∀ q ∈ m.primeFactors, 3*3^a < q) →
    (3*3^a-1)*(∑ d ∈ m.properDivisors, d)+1 ≠ m

private theorem ordered_two {t : Finset ℕ} (size : t.card=2) :
    ∃ q r : ℕ, q < r ∧ t={q,r} := by
  let f := t.orderEmbOfFin size
  refine ⟨f 0,f 1,f.strictMono (by decide),?_⟩
  calc t = Finset.image f Finset.univ := (t.image_orderEmbOfFin_univ size).symm
       _ = {f 0,f 1} := by
         rw [show (Finset.univ : Finset (Fin 2)) = {0,1} by decide]
         simp

theorem main : H1 → H2 → OMA.R_oeis_a376478_R1_H2_R1_H2_R1.H2 := by
  intro noTwo rest a m ha hm odd h3 card large notPair eqn
  by_cases many : 3 ≤ m.primeFactors.card
  · exact rest a m ha hm odd h3 many large eqn
  obtain ⟨q,r,qr,support⟩ := ordered_two (show m.primeFactors.card=2 by omega)
  have qm : q∈m.primeFactors := by simp [support]
  have rm : r∈m.primeFactors := by simp [support]
  have qp := Nat.prime_of_mem_primeFactors qm
  have rp := Nat.prime_of_mem_primeFactors rm
  have nz : m≠0 := by omega
  have facts := Nat.prod_primeFactors_pow_factorization nz
  rw [support,prod_insert (by simpa using qr.ne),prod_singleton] at facts
  have hb := qp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors qm)
  have hc := rp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors rm)
  have nonexp : ¬(m.factorization q=1 ∧ m.factorization r=1) := by
    rintro ⟨hq,hr⟩
    exact notPair q r qp rp qr.ne (by simpa [hq,hr] using facts)
  let B := 3*3^a-1
  have powpos : 0 < 3^a := by positivity
  have bmod : B%3=2 := by dsimp [B]; omega
  have qlo : B+1 < q := by have := large q qm; dsimp [B]; omega
  have sig : σ 1 m = (∑ d ∈ m.properDivisors,d)+m := by
    rw [sigma_one_apply,← Nat.insert_self_properDivisors nz,sum_insert Nat.self_notMem_properDivisors]
    exact Nat.add_comm _ _
  change B*(∑ d ∈ m.properDivisors,d)+1=m at eqn
  have raw : B*σ 1 m+1=(B+1)*m := by rw [sig]; nlinarith
  rw [facts] at raw
  exact noTwo B q r _ _ bmod qp rp qr qlo hb hc nonexp raw

end OMA.R_oeis_a376478_R1_H2_R1_H2_R1_H2_R1
