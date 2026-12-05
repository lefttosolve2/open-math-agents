import OMAReductions.R_Erdos711_erdos_711_parts_i_R1_H2_R1

/-!
Proof of `Erdos711.erdos_711.parts.i.R1.H2.R1.H1`.

1. **Composite `y`-rough lower bound**: for composite `a ≥ 2`, let `p = a.minFac` and `q = a / p`.
   Then `p.Prime` and `p ∣ a`, so `y + 1 ≤ p`. Since `¬ a.Prime`, we have `2 ≤ q`, so `r = q.minFac`
   is prime and divides `q ∣ a`, giving `y + 1 ≤ r ≤ q`. Multiplying yields `(y + 1) ^ 2 ≤ p * q = a`.
2. **Multiplicative closure of `y`-roughness**: immediate from Euclid's lemma (`Nat.Prime.dvd_mul`).
-/

namespace OMA.P_Erdos711_erdos_711_parts_i_R1_H2_R1_H1

private lemma composite_rough_ge_sq (y a : ℕ) (ha2 : 2 ≤ a) (hcomp : ¬ a.Prime)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ a → y < p) : (y + 1) ^ 2 ≤ a := by
  have ha1 : a ≠ 1 := by omega
  set p := a.minFac
  have hp : p.Prime := Nat.minFac_prime ha1
  have hpdvd : p ∣ a := Nat.minFac_dvd a
  have hpy : y + 1 ≤ p := hrough p hp hpdvd
  obtain ⟨q, hpq⟩ := hpdvd
  have hq2 : 2 ≤ q := by
    by_contra hqlt
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · rw [mul_zero] at hpq; omega
    · rw [mul_one] at hpq; exact hcomp (hpq ▸ hp)
  set r := q.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrdvd_q : r ∣ q := Nat.minFac_dvd q
  have hrdvd_a : r ∣ a := dvd_trans hrdvd_q ⟨p, by rw [mul_comm]; exact hpq⟩
  have hry : y + 1 ≤ r := hrough r hr hrdvd_a
  have hrq : r ≤ q := Nat.le_of_dvd (by omega) hrdvd_q
  calc (y + 1) ^ 2 = (y + 1) * (y + 1) := sq (y + 1)
    _ ≤ p * q := Nat.mul_le_mul hpy (hry.trans hrq)
    _ = a := hpq.symm

private lemma mul_rough (y a k : ℕ)
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → y < p)
    (hk : ∀ p : ℕ, p.Prime → p ∣ k → y < p) :
    ∀ p : ℕ, p.Prime → p ∣ a * k → y < p := by
  intro p hp hdiv
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact ha p hp h
  · exact hk p hp h

end OMA.P_Erdos711_erdos_711_parts_i_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R1_H2_R1.H1 :=
  ⟨OMA.P_Erdos711_erdos_711_parts_i_R1_H2_R1_H1.composite_rough_ge_sq,
   OMA.P_Erdos711_erdos_711_parts_i_R1_H2_R1_H1.mul_rough⟩
