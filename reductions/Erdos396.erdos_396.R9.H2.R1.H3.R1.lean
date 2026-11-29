import OMAReductions.R_Erdos396_erdos_396_R9_H2_R1

namespace OMA.R_Erdos396_erdos_396_R9_H2_R1_H3_R1

-- Move the window across the middle of Pascal's row by cancelling factorials.
def H1 : Prop :=
  ∀ n d : ℕ, d ≤ n →
    (n + d).descFactorial d * Nat.centralBinom n =
      n.descFactorial d * (2 * n).choose (n - d)

-- Find an off-centre entry divisible by the product from n+1 through n+d.
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ n : ℕ, d ≤ n ∧
    (n + d).descFactorial d ∣ (2 * n).choose (n - d)

-- Legendre's formula at the two binary endpoints and the middle entry.
def H3 : Prop :=
  ∀ n d : ℕ, d ≤ n →
    (n.descFactorial d).factorization 2 + (Nat.digits 2 n).sum =
      d + (Nat.digits 2 (n - d)).sum ∧
    (Nat.centralBinom n).factorization 2 = (Nat.digits 2 n).sum

-- Kummer's count for the middle entry.
def H4 : Prop :=
  ∀ n p : ℕ, p.Prime → p ≠ 2 →
    (Nat.centralBinom n).factorization p =
      ((Finset.range (Nat.log p (2 * n) + 1)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R9_H2_R1.H3 := by
  intro hshift hex hbinary hkummer k
  obtain ⟨n, hn, q, hq⟩ := hex (k + 1) (by omega)
  have h := hshift n (k + 1) hn
  rw [hq] at h
  have hpos : 0 < (n + (k + 1)).descFactorial (k + 1) :=
    Nat.descFactorial_pos.mpr (by omega)
  have hd : n.descFactorial (k + 1) ∣ Nat.centralBinom n := by
    refine ⟨q, Nat.eq_of_mul_eq_mul_left hpos ?_⟩
    exact h.trans (by ac_rfl)
  have hv := (Nat.factorization_le_iff_dvd
    (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hn)) (Nat.centralBinom_pos n).ne').2 hd
  obtain ⟨h₁, h₂⟩ := hbinary n (k + 1) hn
  refine ⟨n, by omega, ?_, ?_⟩
  · have htwo := hv 2
    omega
  · intro p hp hodd
    exact (hv p).trans_eq (hkummer n p hp hodd)

end OMA.R_Erdos396_erdos_396_R9_H2_R1_H3_R1
