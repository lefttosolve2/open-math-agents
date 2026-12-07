import OMAStatements.S_oeis_a117223

/-!
Replace ternary cyclotomic flatness and the Type 3 quotient witness by
bounded sums of binary coefficients. The inverse of the binary polynomial
has one positive and one negative interval in each period pq. The formula
also applies to a composite substitution s coprime to pq.

Broadhurst proposed the classification, and Kaplan proved the dependence
of the ternary height on the signed residue. The signed formulation is
due to @francescog91. Credit: @sunidhiashtekar
-/
namespace OMA.R_oeis_a117223_R1
open Polynomial OMA.S_oeis_a117223

def H1 : Prop :=
  let good (p q s : ℕ) : Prop := ∀ n ≤ s*(p*q),
    (∑ j ∈ Finset.range (n+1),
      (if s ∣ j then (cyclotomic (p*q) ℤ).coeff (j/s) else 0) *
      ((if (n-j)%(p*q) < p then 1 else 0) -
       (if q ≤ (n-j)%(p*q) ∧ (n-j)%(p*q) < q+p then 1 else 0))).natAbs ≤ 1
  ∀ p q s : ℕ, p.Prime → q.Prime → p<q → 0<s → s.Coprime (p*q) →
    ∃ Q : ℤ[X], Q * cyclotomic (p*q) ℤ = expand ℤ s (cyclotomic (p*q) ℤ) ∧
      (Flat Q ↔ good p q s)

def H2 : Prop :=
  let good (p q s : ℕ) : Prop := ∀ n ≤ s*(p*q),
    (∑ j ∈ Finset.range (n+1),
      (if s ∣ j then (cyclotomic (p*q) ℤ).coeff (j/s) else 0) *
      ((if (n-j)%(p*q) < p then 1 else 0) -
       (if q ≤ (n-j)%(p*q) ∧ (n-j)%(p*q) < q+p then 1 else 0))).natAbs ≤ 1
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r →
    p < q → q < r → ∀ w : ℕ, 0 < w → w ≤ (p*q-1)/2 →
    ModEqUpToSign (p*q) r w →
    (good p q r ↔ w = 1 ∨
      (1 < w ∧ q ≡ 1 [MOD p*w] ∧ p ≡ 1 [MOD w]) ∨
      (p < w ∧ p*(p-1) < q ∧ ModEqUpToSign p q 1 ∧ ModEqUpToSign p w 1 ∧
        ((w ≡ 1 [MOD p]) → ¬ w*p ∣ q+1 ∧ ¬ w*p ∣ q-1) ∧
        ∃ s : ℕ, IsLeast {j : ℕ | 0 < j ∧ j ≡ 1 [MOD p] ∧ ModEqUpToSign (p*q) j r} s ∧
          good p q s))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117223.main := by
  intro formula classify p q r hp hq hr op oq ore pq qr w hw hmax hm
  have hnd : ¬ r ∣ p*q := fun h => (hr.dvd_mul.mp h).elim
    (Nat.not_dvd_of_pos_of_lt hp.pos (pq.trans qr)) (Nat.not_dvd_of_pos_of_lt hq.pos qr)
  have hrq := formula p q r hp hq pq hr.pos (hr.coprime_iff_not_dvd.mpr hnd)
  obtain ⟨Q,eqQ,testQ⟩ := hrq
  have hQt : Q = cyclotomic (p*q*r) ℤ := mul_right_cancel₀ (cyclotomic_ne_zero _ _)
    (eqQ.trans (cyclotomic_expand_eq_cyclotomic_mul hr hnd ℤ))
  subst Q
  apply testQ.trans
  apply (classify p q r hp hq hr op oq ore pq qr w hw hmax hm).trans
  repeat' first | apply or_congr Iff.rfl | apply and_congr Iff.rfl
  apply exists_congr
  intro s
  apply and_congr_right
  intro hleast
  have hmem := hleast.1
  obtain ⟨hpos, _, hsign⟩ := hmem
  have no (l : ℕ) (hdiv : l ∣ p*q) (hnot : ¬l ∣ r) : ¬l ∣ s := by
    intro hls
    apply hnot
    rcases hsign with plus | minus
    · exact (plus.dvd_iff hdiv).mp hls
    · exact (Nat.dvd_add_iff_right hls).mpr (hdiv.trans (Nat.modEq_zero_iff_dvd.mp minus))
  have cop : s.Coprime (p*q) := by
    apply Nat.Coprime.symm
    rw [Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, hq.coprime_iff_not_dvd]
    have npr := (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.pos (pq.trans qr))).symm
    have nqr := (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos qr)).symm
    exact ⟨no p (dvd_mul_right _ _) (hp.coprime_iff_not_dvd.mp npr),
           no q (dvd_mul_left _ _) (hq.coprime_iff_not_dvd.mp nqr)⟩
  obtain ⟨P,he,ht⟩ := formula p q s hp hq pq hpos cop
  constructor
  · intro h
    exact ⟨P, ht.mpr h, he⟩
  · rintro ⟨Z,hZ,eqZ⟩
    have : Z = P := mul_right_cancel₀ (cyclotomic_ne_zero _ _) (eqZ.trans he.symm)
    exact ht.mp (this ▸ hZ)
end OMA.R_oeis_a117223_R1
