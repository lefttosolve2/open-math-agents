import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1

/- Restrictions on the lengths of local divisor sums in the almost-perfect identity. -/
namespace OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def geom (p n : ℕ) : ℕ := ∑ j ∈ range n, p ^ j

private theorem geom_blocks (p d n : ℕ) : geom p (d * n) = geom p d * geom (p ^ d) n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    unfold geom at ih ⊢
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, mul_add, ← ih, sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_add, Nat.add_comm i (d * n)]

private theorem short_dvd {p d n : ℕ} (h : d ∣ n) : geom p d ∣ geom p n := by
  obtain ⟨k, rfl⟩ := h
  rw [geom_blocks]
  exact dvd_mul_right _ _

private theorem square_mod_eight {p : ℕ} (ho : Odd p) : p ^ 2 ≡ 1 [MOD 8] := by
  have hp := Nat.odd_iff.mp ho
  have h := Nat.mod_lt p (by decide : 0 < 8)
  have hh : p % 8 % 2 = 1 := by omega
  change p ^ 2 % 8 = 1
  rw [Nat.pow_mod]
  interval_cases (p % 8) <;> first | contradiction | decide

private theorem odd_geom_mod_eight (p k : ℕ) (ho : Odd p) :
    geom p (2 * k + 1) ≡ 1 + k * (1 + p) [MOD 8] := by
  have he (j : ℕ) : p ^ (2 * j) ≡ 1 [MOD 8] := by
    rw [pow_mul]
    simpa using (square_mod_eight ho).pow j
  induction k with
  | zero => simp [geom, Nat.ModEq]
  | succ k ih =>
    have hodd : p ^ (2 * k + 1) ≡ p [MOD 8] := by
      rw [pow_succ]
      simpa using (he k).mul (Nat.ModEq.refl p)
    unfold geom at ih ⊢
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
      sum_range_succ, sum_range_succ,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    convert (ih.add hodd).add (he (k + 1)) using 1
    ring

private theorem length_residues {p d : ℕ} (hp : Odd p) (hd : Odd d)
    (h : geom p d % 8 = 1 ∨ geom p d % 8 = 7) :
    (p % 8 = 1 → d % 8 = 1 ∨ d % 8 = 7) ∧
    (p % 8 = 3 → d % 4 = 1) ∧
    (p % 8 = 5 → d % 8 = 1 ∨ d % 8 = 3) := by
  obtain ⟨k, rfl⟩ := hd
  have hmod : p ≡ p % 8 [MOD 8] := by exact (Nat.mod_mod p 8).symm
  have hlinear := (odd_geom_mod_eight p k hp).trans
    (((Nat.ModEq.refl 1).add hmod).mul_left k |>.add_left 1)
  change geom p (2 * k + 1) % 8 = (1 + k * (1 + p % 8)) % 8 at hlinear
  rw [hlinear] at h
  refine ⟨?_, ?_, ?_⟩ <;> intro hp8 <;> rw [hp8] at h <;> omega

private theorem local_dvd_sigma {b p : ℕ} (hb : b ≠ 0) (hp : p ∈ b.primeFactors) :
    geom p (2 * b.factorization p + 1) ∣ σ 1 (b ^ 2) := by
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero _ hb), Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_prod_of_mem _ hp

private theorem no_common {b q g : ℕ} (h : σ 1 (b ^ 2) + 1 = 2 * b ^ 2)
    (hqb : q ∣ b) (hgr : g ∣ σ 1 (b ^ 2)) (hq : q.Prime) : ¬ q ∣ g := by
  intro hg
  have hs := hg.trans hgr
  have ht : q ∣ 2 * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow hqb (by decide : 2 ≠ 0)) _
  rw [← h] at ht
  exact hq.not_dvd_one (by simpa using Nat.dvd_sub ht hs)

private theorem geom_one_mod {p q : ℕ} (h : p ≡ 1 [MOD q]) (d : ℕ) :
    geom p d ≡ d [MOD q] := by
  induction d with
  | zero => simp [geom, Nat.ModEq]
  | succ d ih =>
    have hp : p ^ d ≡ 1 [MOD q] := by simpa using h.pow d
    unfold geom at ih ⊢
    rw [sum_range_succ]
    exact ih.add hp

private theorem cross_prime {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hno : ¬ q ∣ geom p d) (hpow : p ^ d ≡ 1 [MOD q]) :
    p ≡ 1 [MOD q] ∧ ¬ q ∣ d := by
  have hpp : 1 ≤ p ^ d := Nat.one_le_pow _ _ hp.pos
  have hprod : q ∣ geom p d * (p - 1) := by
    rw [geom, geom_sum_mul_of_one_le hp.one_le]
    exact (Nat.modEq_iff_dvd' hpp).mp hpow.symm
  have heq : p ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' hp.one_le).mpr ((hq.dvd_mul.mp hprod).resolve_left hno)).symm
  exact ⟨heq, fun hd => hno ((geom_one_mod heq d).dvd_iff (dvd_refl q) |>.mpr hd)⟩

/-- Each odd divisor of a local geometric length obeys these simultaneous residue restrictions. -/
private def Allowed (b : ℕ) : Prop := ∀ p ∈ b.primeFactors, ∀ d : ℕ,
  d ∣ 2 * b.factorization p + 1 →
  (p % 8 = 1 → d % 8 = 1 ∨ d % 8 = 7) ∧
  (p % 8 = 3 → d % 4 = 1) ∧
  (p % 8 = 5 → d % 8 = 1 ∨ d % 8 = 3) ∧
  (∀ q ∈ b.primeFactors, p ^ d ≡ 1 [MOD q] → p ≡ 1 [MOD q] ∧ ¬ q ∣ d)

/-- The case where every repeated local exponent has prime geometric length. -/
def H1 : Prop := ∀ b : ℕ, Odd b → 257 ≤ b → ¬ Squarefree b →
    (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p ^ e) →
    (∀ p ∈ b.primeFactors, ∀ d : ℕ, d ∣ geom p (2 * b.factorization p + 1) →
      d % 8 = 1 ∨ d % 8 = 7) →
    Allowed b →
    (∀ p ∈ b.primeFactors, 2 ≤ b.factorization p → (2 * b.factorization p + 1).Prime) →
    σ 1 (b ^ 2) + 1 = 2 * b ^ 2 →
    ∀ q : ℕ, q.Prime → 2 ^ ((b ^ 2).log2 + 1) < q → 2 * b ^ 2 ≤ q

/-- A composite local length factors the geometric sum and imposes the restrictions on all of its factors. -/
def H2 : Prop := ∀ b : ℕ, Odd b → 257 ≤ b → ¬ Squarefree b →
    (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p ^ e) →
    (∀ p ∈ b.primeFactors, ∀ d : ℕ, d ∣ geom p (2 * b.factorization p + 1) →
      d % 8 = 1 ∨ d % 8 = 7) →
    Allowed b →
    (∃ p ∈ b.primeFactors, 2 ≤ b.factorization p ∧ ¬ (2 * b.factorization p + 1).Prime) →
    σ 1 (b ^ 2) + 1 = 2 * b ^ 2 →
    ∀ q : ℕ, q.Prime → 2 ^ ((b ^ 2).log2 + 1) < q → 2 * b ^ 2 ≤ q

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1.H2 := by
  intro hprime hcomposite b hodd hlo hsf hnp hlocal hsum
  have hl : Allowed b := by
    intro p hp d hd
    have hshort := short_dvd (p := p) hd
    have hpodd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hdodd := Odd.of_dvd_nat (show Odd (2 * b.factorization p + 1) from
      ⟨b.factorization p, by omega⟩) hd
    obtain ⟨h1, h3, h5⟩ := length_residues hpodd hdodd (hlocal p hp _ hshort)
    refine ⟨h1, h3, h5, ?_⟩
    intro q hq hpow
    have hfull := hshort.trans (local_dvd_sigma (by omega : b ≠ 0) hp)
    have prime_q := Nat.prime_of_mem_primeFactors hq
    exact cross_prime (Nat.prime_of_mem_primeFactors hp) prime_q
      (no_common hsum (Nat.dvd_of_mem_primeFactors hq) hfull prime_q) hpow
  by_cases hs : ∀ p ∈ b.primeFactors, 2 ≤ b.factorization p → (2 * b.factorization p + 1).Prime
  · exact hprime b hodd hlo hsf hnp hlocal hl hs hsum
  · push Not at hs
    exact hcomposite b hodd hlo hsf hnp hlocal hl hs hsum

end OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H2_R1
