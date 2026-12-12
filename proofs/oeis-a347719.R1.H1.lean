import OMAReductions.R_oeis_a347719_R1

/-!
Divisor peaks for the first eight prime thresholds in OEIS A347719.
The candidate values are from the computation by @ENM1989 in note #807990.
Each peak is certified by factoring it and its two neighbors.
-/

namespace RoughPeakCertificates

private theorem primePowerCount (p a : ℕ) (hp : p.Prime) :
    (p ^ a).divisors.card = a + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem twoFactorCount (p a q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (cop : (p ^ a).Coprime q) :
    (p ^ a * q).divisors.card = (a + 1) * 2 := by
  have count : q.divisors.card = 2 := by simpa using primePowerCount q 1 hq
  rw [cop.card_divisors_mul, primePowerCount p a hp, count]

private theorem threeFactorCount (p a q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (cop : (p ^ a).Coprime q) (cop' : (p ^ a * q).Coprime r) :
    (p ^ a * q * r).divisors.card = (a + 1) * 2 * 2 := by
  have count : r.divisors.card = 2 := by simpa using primePowerCount r 1 hr
  rw [cop'.card_divisors_mul, twoFactorCount p a q hp hq cop, count]

private theorem witness (p k left peak right : ℕ)
    (large : 2 ≤ k) (rough : ∀ q : Fin p, q.val.Prime → ¬ q.val ∣ k)
    (hleft : (k - 1).divisors.card = left) (hpeak : k.divisors.card = peak)
    (hright : (k + 1).divisors.card = right)
    (greater : left < peak ∧ right < peak)
    (size : k < p^5 ∨ (p = 7 ∧ k < 19208)) :
    ∃ k : ℕ, 2 ≤ k ∧ (∀ q : ℕ, q.Prime → q ∣ k → p ≤ q) ∧
      (k - 1).divisors.card < k.divisors.card ∧ (k + 1).divisors.card < k.divisors.card ∧
      (k < p^5 ∨ (p = 7 ∧ k < 19208)) := by
  refine ⟨k,large,?_,by rw [hleft,hpeak]; exact greater.1,
    by rw [hright,hpeak]; exact greater.2,size⟩
  intro q hq hd
  exact le_of_not_gt fun h => rough ⟨q,h⟩ hq hd

end RoughPeakCertificates

open RoughPeakCertificates

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a347719_R1.H1 := by
  intro p hp small
  have table : ∀ x : Fin 20, x.val.Prime →
      x.val = 2 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 7 ∨
      x.val = 11 ∨ x.val = 13 ∨ x.val = 17 ∨ x.val = 19 := by decide
  have casesP : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨
      p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := table ⟨p,by omega⟩ hp
  rcases casesP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness 2 4 2 3 2 (by decide) (by decide)
      (primePowerCount 3 1 (by norm_num))
      (primePowerCount 2 2 (by norm_num))
      (primePowerCount 5 1 (by norm_num))
      (by decide) (by decide)
  · exact witness 3 165 6 8 4 (by decide) (by decide)
      (twoFactorCount 2 2 41 (by norm_num) (by norm_num) (by decide))
      (threeFactorCount 3 1 5 11 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (twoFactorCount 2 1 83 (by norm_num) (by norm_num) (by decide))
      (by decide) (by decide)
  · exact witness 5 2275 8 12 6 (by decide) (by decide)
      (threeFactorCount 2 1 3 379 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (threeFactorCount 5 2 7 13 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (twoFactorCount 2 2 569 (by norm_num) (by norm_num) (by decide))
      (by decide) (by decide)
  · exact witness 7 18473 8 12 8 (by decide) (by decide)
      (twoFactorCount 2 3 2309 (by norm_num) (by norm_num) (by decide))
      (threeFactorCount 7 2 13 29 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (threeFactorCount 2 1 3 3079 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (by decide) (by decide)
  · exact witness 11 45617 10 12 8 (by decide) (by decide)
      (twoFactorCount 2 4 2851 (by norm_num) (by norm_num) (by decide))
      (threeFactorCount 11 2 13 29 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (threeFactorCount 2 1 3 7603 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (by decide) (by decide)
  · exact witness 13 71383 8 12 8 (by decide) (by decide)
      (threeFactorCount 2 1 3 11897 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (threeFactorCount 17 2 13 19 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (twoFactorCount 2 3 8923 (by norm_num) (by norm_num) (by decide))
      (by decide) (by decide)
  · exact witness 17 257393 10 12 8 (by decide) (by decide)
      (twoFactorCount 2 4 16087 (by norm_num) (by norm_num) (by decide))
      (threeFactorCount 19 2 23 31 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (threeFactorCount 2 1 3 42899 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (by decide) (by decide)
  · exact witness 19 257393 10 12 8 (by decide) (by decide)
      (twoFactorCount 2 4 16087 (by norm_num) (by norm_num) (by decide))
      (threeFactorCount 19 2 23 31 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (threeFactorCount 2 1 3 42899 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide))
      (by decide) (by decide)
