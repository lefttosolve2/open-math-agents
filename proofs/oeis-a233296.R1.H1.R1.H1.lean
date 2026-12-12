import OMAReductions.R_oeis_a233296_R1_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace A233296Linear

open OMA.S_oeis_a233296

private theorem prime_three : prime 3 = 5 := Nat.nth_prime_two_eq_five

private theorem prime_four : prime 4 = 7 := Nat.nth_prime_three_eq_seven

private theorem witness (n b i : ℕ) (hi : 3 ≤ i) (hin : i < n) (parity : n % 2 = i % 2)
    (hp : ((n - i) * prime i + b - 1).Prime) :
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let m := 2*t * prime (n - 2*t) + b - 1
      ∀ q : ℕ, q.Prime → q^2 ≤ m → ¬ q ∣ m := by
  let t := (n - i) / 2
  have hsize : 2*t = n - i := by dsimp [t]; omega
  have hindex : n - 2*t = i := by omega
  refine ⟨t, by omega, by omega, ?_⟩
  dsimp only
  rw [hindex, hsize]
  intro q hq hbound hd
  rcases hp.eq_one_or_self_of_dvd q hd with h1 | hself
  · exact hq.ne_one h1
  · have hlt : q < q^2 := by nlinarith [hq.two_le]
    omega

private theorem family_at (B t i b : ℕ) (hB : B < t) (hi : 3 ≤ i)
    (hd : 3 ∣ (2*t + i - 1) * 2 + b - 1)
    (hp : (2*t * prime i + b - 1).Prime) :
    ∃ n : ℕ, B < n ∧ i < n ∧ n % 2 = i % 2 ∧
      ¬ ((n - 1) * 2 + b - 1).Prime ∧
      ((n - i) * prime i + b - 1).Prime := by
  refine ⟨2*t + i, by omega, by omega, by omega, ?_, ?_⟩
  · intro hend
    rcases hend.eq_one_or_self_of_dvd 3 hd with h1 | hself <;> omega
  · rwa [show 2*t + i - i = 2*t by omega]

private theorem cofinal (B i b : ℕ) (hi : i = 3 ∨ i = 4) (hb : b = 2 ∨ b = 0) :
    ∃ n : ℕ, B < n ∧ i < n ∧ n % 2 = i % 2 ∧
      ¬ ((n - 1) * 2 + b - 1).Prime ∧
      ((n - i) * prime i + b - 1).Prime := by
  rcases hi with rfl | rfl <;> rcases hb with rfl | rfl
  · obtain ⟨p, hpB, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq
      (30*B + 30) (q := 30) (a := 11) (by decide) (by decide)
    change p % 30 = 11 at hr
    let t := 3*(p / 30) + 1
    apply family_at B t 3 2 (by dsimp [t]; omega) (by decide)
    · apply Nat.dvd_of_mod_eq_zero
      dsimp [t]
      omega
    · rwa [prime_three, show 2*t*5 + 2 - 1 = p by dsimp [t]; omega]
  · obtain ⟨p, hpB, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq
      (30*B + 30) (q := 30) (a := 29) (by decide) (by decide)
    change p % 30 = 29 at hr
    let t := 3*(p / 30) + 3
    apply family_at B t 3 0 (by dsimp [t]; omega) (by decide)
    · apply Nat.dvd_of_mod_eq_zero
      dsimp [t]
      omega
    · rwa [prime_three, show 2*t*5 + 0 - 1 = p by dsimp [t]; omega]
  · obtain ⟨p, hpB, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq
      (42*B + 42) (q := 42) (a := 29) (by decide) (by decide)
    change p % 42 = 29 at hr
    let t := 3*(p / 42) + 2
    apply family_at B t 4 2 (by dsimp [t]; omega) (by decide)
    · apply Nat.dvd_of_mod_eq_zero
      dsimp [t]
      omega
    · rwa [prime_four, show 2*t*7 + 2 - 1 = p by dsimp [t]; omega]
  · obtain ⟨p, hpB, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq
      (42*B + 42) (q := 42) (a := 13) (by decide) (by decide)
    change p % 42 = 13 at hr
    let t := 3*(p / 42) + 1
    apply family_at B t 4 0 (by dsimp [t]; omega) (by decide)
    · apply Nat.dvd_of_mod_eq_zero
      dsimp [t]
      omega
    · rwa [prime_four, show 2*t*7 + 0 - 1 = p by dsimp [t]; omega]

end A233296Linear

theorem OMA.solution : OMA.R_oeis_a233296_R1_H1_R1.H1 :=
  ⟨A233296Linear.witness, A233296Linear.cofinal⟩
