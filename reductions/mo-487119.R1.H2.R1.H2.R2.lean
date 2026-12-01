import OMAReductions.R_mo_487119_R1_H2_R1
import Mathlib

/-!
# mo-487119.R1.H2.R1.H2.R1 — the mod-3 split and residual mod-6 cases

If `finalB n = n`, the second coordinate of the fold must increase by exactly one at every
step. At the second step this rules out `n ≡ 2 (mod 3)`, since `3 ∣ 2*n - 1`. If `3 ∣ n`
and `n ≥ 9`, a short trajectory calculation rules out a fixed point by the fifth step:
the first-coordinate gcd at step four is either `7`, making the second coordinate jump by
`7`, or it is `1`, making the next second-coordinate gcd divisible by `3`.

Thus every odd fixed point other than `1` is either `3` or `1 (mod 6)`. The remaining
hypotheses separate squarefree inputs from inputs with a repeated prime factor.
-/

namespace OMA.P487119c

open OMA.S_mo_487119

section Fold

variable {f : ℕ → (ℕ × ℕ) → ℕ → ℕ × ℕ}
variable {fold : ℕ → ℕ → ℕ × ℕ}
variable (hf : f = fun n s j =>
  (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
   s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1)))
variable (hfold : ∀ n j, fold n j = (List.range j).foldl (f n) (n, 1))

include hf hfold

theorem finalB_eq (n : ℕ) : finalB n = (fold n (n - 1)).2 := by
  rw [hfold, hf]
  rfl

theorem fold_succ (n j : ℕ) : fold n (j + 1) = f n (fold n j) j := by
  rw [hfold, hfold]
  simp [List.range_succ, List.foldl_append]

theorem fold_one (n : ℕ) : fold n 1 = (n + 1, 2) := by
  rw [hfold]
  show f n (n, 1) 0 = (n + 1, 2)
  rw [hf]
  simp

theorem fold_two (n : ℕ) :
    fold n 2 = (n + 1 + Nat.gcd (n + 3) 3, 2 + Nat.gcd (2 * n - 1) 3) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, fold_succ hf hfold, fold_one hf hfold]
  rw [hf]
  dsimp only
  have e1 : n + 1 + 2 = n + 3 := by omega
  have e2 : n + 1 - n + (1 + 1) = 3 := by omega
  have e3 : n + 1 + n - (1 + 1) = 2 * n - 1 := by omega
  have e4 : 2 + (1 + 1) - 1 = 3 := by omega
  rw [e1, e2, e3, e4]

theorem fold_two_snd (n : ℕ) : (fold n 2).2 = 2 + Nat.gcd (2 * n - 1) 3 := by
  rw [fold_two hf hfold]

theorem snd_ge (n : ℕ) (_hn : 1 ≤ n) : ∀ j ≤ n - 1, j + 1 ≤ (fold n j).2 := by
  intro j hj
  induction j with
  | zero =>
    simp [hfold]
  | succ j ih =>
    rw [fold_succ hf hfold]
    have ihv := ih (by omega)
    have hpos : 0 < Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) :=
      Nat.gcd_pos_of_pos_right _ (by
        have : 1 ≤ (fold n j).2 := by omega
        omega)
    have he : (f n (fold n j) j).2 =
        (fold n j).2 + Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) := by
      rw [hf]
    omega

theorem snd_eq (n : ℕ) (hn : 1 ≤ n) (hend : (fold n (n - 1)).2 = n) :
    ∀ j ≤ n - 1, (fold n j).2 = j + 1 := by
  have hge := snd_ge hf hfold n hn
  have key : ∀ t ≤ n - 1, (fold n ((n - 1) - t)).2 = (n - 1) - t + 1 := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.sub_zero]
      omega
    | succ t ih =>
      set m := (n - 1) - (t + 1)
      have hm : m + 1 = (n - 1) - t := by omega
      have ihv := ih (by omega)
      rw [← hm] at ihv
      rw [fold_succ hf hfold] at ihv
      have hpos : 0 < Nat.gcd ((fold n m).1 + n - (m + 1)) ((fold n m).2 + (m + 1) - 1) :=
        Nat.gcd_pos_of_pos_right _ (by
          have : 1 ≤ (fold n m).2 := by
            have := hge m (by omega)
            omega
          omega)
      have he : (f n (fold n m) m).2 =
          (fold n m).2 +
            Nat.gcd ((fold n m).1 + n - (m + 1)) ((fold n m).2 + (m + 1) - 1) := by
        rw [hf]
      have hgm := hge m (by omega)
      have hgoal : (fold n m).2 = m + 1 := by omega
      exact hgoal
  intro j hj
  have ht : (n - 1) - ((n - 1) - j) = j := by omega
  have hv := key ((n - 1) - j) (by omega)
  rw [ht] at hv
  exact hv

theorem incr_one (n : ℕ) (hn : 1 ≤ n) (hend : (fold n (n - 1)).2 = n) :
    ∀ j < n - 1,
      Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) = 1 := by
  intro j hj
  have h0 := snd_eq hf hfold n hn hend j (by omega)
  have h1 := snd_eq hf hfold n hn hend (j + 1) (by omega)
  rw [fold_succ hf hfold] at h1
  have he : (f n (fold n j) j).2 =
      (fold n j).2 + Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) := by
    rw [hf]
  omega

end Fold

theorem three_dvd_two_mul_sub_one (n : ℕ) (h : n % 3 = 2) : 3 ∣ 2 * n - 1 := by
  have hdiv := Nat.div_add_mod n 3
  obtain ⟨q, hq⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
  subst hq
  exact ⟨2 * q + 1, by omega⟩

theorem three_not_dvd_two_mul_sub_one (n : ℕ) (hn : 1 ≤ n) (h : 3 ∣ n) :
    ¬ (3 ∣ 2 * n - 1) := by
  obtain ⟨q, rfl⟩ := h
  intro hd
  obtain ⟨s, hs⟩ := hd
  omega

section Fold

variable {f : ℕ → (ℕ × ℕ) → ℕ → ℕ × ℕ}
variable {fold : ℕ → ℕ → ℕ × ℕ}
variable (hf : f = fun n s j =>
  (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
   s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1)))
variable (hfold : ∀ n j, fold n j = (List.range j).foldl (f n) (n, 1))

include hf hfold

theorem finalB_ne_of_mod_three_two (n : ℕ) (hn : 3 ≤ n) (h : n % 3 = 2) :
    finalB n ≠ n := by
  intro hfin
  have hn1 : 1 ≤ n := by omega
  have hend : (fold n (n - 1)).2 = n := by
    rw [← finalB_eq hf hfold]
    exact hfin
  have hB2 : (fold n 2).2 = 3 := snd_eq hf hfold n hn1 hend 2 (by omega)
  rw [fold_two_snd hf hfold n] at hB2
  have hg : Nat.gcd (2 * n - 1) 3 = 3 := Nat.gcd_eq_right (three_dvd_two_mul_sub_one n h)
  rw [hg] at hB2
  omega

theorem finalB_ne_of_three_dvd (n : ℕ) (hn : 9 ≤ n) (h3 : 3 ∣ n) : finalB n ≠ n := by
  intro hfin
  have hn1 : 1 ≤ n := by omega
  have hend : (fold n (n - 1)).2 = n := by
    rw [← finalB_eq hf hfold]
    exact hfin
  have hB : ∀ j ≤ n - 1, (fold n j).2 = j + 1 := snd_eq hf hfold n hn1 hend
  have hd2 : Nat.gcd (n + 3) 3 = 3 := by
    obtain ⟨t, ht⟩ := h3
    apply Nat.gcd_eq_right
    exact ⟨t + 1, by omega⟩
  have hg2 : Nat.gcd (2 * n - 1) 3 = 1 := by
    have hdvd : Nat.gcd (2 * n - 1) 3 ∣ 3 := Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact h
    · exfalso
      have h32 : 3 ∣ 2 * n - 1 := by
        rw [← h]
        exact Nat.gcd_dvd_left _ _
      exact three_not_dvd_two_mul_sub_one n (by omega) h3 h32
  have hS2 : fold n 2 = (n + 4, 3) := by
    rw [fold_two hf hfold n, hd2, hg2]
  have hS3raw : fold n 3 = (n + 4 + Nat.gcd (n + 7) 7, 3 + Nat.gcd (2 * n + 1) 5) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, fold_succ hf hfold, hS2]
    rw [hf]
    dsimp only
    have e1 : n + 4 + 3 = n + 7 := by omega
    have e2 : n + 4 - n + (2 + 1) = 7 := by omega
    have e3 : n + 4 + n - (2 + 1) = 2 * n + 1 := by omega
    have e4 : 3 + (2 + 1) - 1 = 5 := by omega
    rw [e1, e2, e3, e4]
  have hB3 : (fold n 3).2 = 4 := hB 3 (by omega)
  have hg3 : Nat.gcd (2 * n + 1) 5 = 1 := by
    rw [hS3raw] at hB3
    omega
  have hS3 : fold n 3 = (n + 4 + Nat.gcd (n + 7) 7, 4) := by
    rw [hS3raw, hg3]
  have hS4 : (fold n 4).2 = 4 + Nat.gcd (2 * n + Nat.gcd (n + 7) 7) 7 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, fold_succ hf hfold, hS3]
    rw [hf]
    dsimp only
    have e1 : n + 4 + Nat.gcd (n + 7) 7 + n - (3 + 1) =
        2 * n + Nat.gcd (n + 7) 7 := by omega
    have e2 : 4 + (3 + 1) - 1 = 7 := by omega
    rw [e1, e2]
  have hB4 : (fold n 4).2 = 5 := hB 4 (by omega)
  have hdvd : Nat.gcd (n + 7) 7 ∣ 7 := Nat.gcd_dvd_right _ _
  rcases (Nat.dvd_prime Nat.prime_seven).mp hdvd with hd1 | hd7
  · have hg4 : Nat.gcd (2 * n + 1) 7 = 1 := by
      have h := hB4
      rw [hS4, hd1] at h
      omega
    have hS3' : fold n 3 = (n + 5, 4) := by
      rw [hS3, hd1]
    have hA4 : fold n 4 = (n + 5 + Nat.gcd (n + 9) 9, 5) := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, fold_succ hf hfold, hS3']
      rw [hf]
      dsimp only
      have e1 : n + 5 + 4 = n + 9 := by omega
      have e2 : n + 5 - n + (3 + 1) = 9 := by omega
      have e3 : n + 5 + n - (3 + 1) = 2 * n + 1 := by omega
      have e4 : 4 + (3 + 1) - 1 = 7 := by omega
      rw [e1, e2, e3, e4, hg4]
    have hS5snd : (fold n 5).2 = 5 + Nat.gcd (2 * n + Nat.gcd (n + 9) 9) 9 := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, fold_succ hf hfold, hA4]
      rw [hf]
      dsimp only
      have e1 : n + 5 + Nat.gcd (n + 9) 9 + n - (4 + 1) =
          2 * n + Nat.gcd (n + 9) 9 := by omega
      have e2 : 5 + (4 + 1) - 1 = 9 := by omega
      rw [e1, e2]
    have hB5 : (fold n 5).2 = 6 := hB 5 (by omega)
    rw [hS5snd] at hB5
    have h3w : 3 ∣ Nat.gcd (n + 9) 9 := by
      obtain ⟨t, ht⟩ := h3
      exact Nat.dvd_gcd ⟨t + 3, by omega⟩ (by norm_num)
    have h3sum : 3 ∣ 2 * n + Nat.gcd (n + 9) 9 := by
      obtain ⟨t, ht⟩ := h3
      obtain ⟨s, hs⟩ := h3w
      exact ⟨2 * t + s, by omega⟩
    have h3g : 3 ∣ Nat.gcd (2 * n + Nat.gcd (n + 9) 9) 9 :=
      Nat.dvd_gcd h3sum (by norm_num)
    have hpos : 0 < Nat.gcd (2 * n + Nat.gcd (n + 9) 9) 9 :=
      Nat.gcd_pos_of_pos_right _ (by norm_num)
    have hle : 3 ≤ Nat.gcd (2 * n + Nat.gcd (n + 9) 9) 9 := Nat.le_of_dvd hpos h3g
    omega
  · have h7n : 7 ∣ n := by
      have h7 : 7 ∣ n + 7 := by
        have := Nat.gcd_dvd_left (n + 7) 7
        rw [hd7] at this
        exact this
      obtain ⟨t, ht⟩ := h7
      exact ⟨t - 1, by omega⟩
    have hg4 : Nat.gcd (2 * n + 7) 7 = 7 := by
      apply Nat.gcd_eq_right
      obtain ⟨t, ht⟩ := h7n
      exact ⟨2 * t + 1, by omega⟩
    rw [hS4, hd7, hg4] at hB4
    norm_num at hB4

end Fold

theorem finalB_fixed_mod_six (k : ℕ) (hodd : k % 2 = 1) (hk : 5 ≤ k)
    (hfin : finalB k = k) : k % 6 = 1 := by
  let f : ℕ → (ℕ × ℕ) → ℕ → ℕ × ℕ := fun n s j =>
    (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
     s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1))
  let fold : ℕ → ℕ → ℕ × ℕ := fun n j => (List.range j).foldl (f n) (n, 1)
  have hf : f = fun n s j =>
      (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
       s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1)) := rfl
  have hfold : ∀ n j, fold n j = (List.range j).foldl (f n) (n, 1) := fun _ _ => rfl
  have hmod3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod3 with h | h | h
  · exfalso
    have hk3 : 3 ∣ k := Nat.dvd_of_mod_eq_zero h
    have hk9 : 9 ≤ k := by
      obtain ⟨t, ht⟩ := hk3
      omega
    exact finalB_ne_of_three_dvd (f := f) (fold := fold) hf hfold k hk9 hk3 hfin
  · omega
  · exfalso
    exact finalB_ne_of_mod_three_two (f := f) (fold := fold) hf hfold k (by omega) h hfin

theorem reduction_mod_six (k : ℕ) (hodd : k % 2 = 1) (hk1 : k ≠ 1) (hfin : finalB k = k) :
    k = 3 ∨ k % 6 = 1 := by
  rcases Nat.lt_or_ge k 5 with h | h
  · left
    omega
  · exact Or.inr (finalB_fixed_mod_six k hodd h hfin)

end OMA.P487119c

namespace OMA.R_mo_487119_R1_H2_R1_H2_R2

open OMA.S_mo_487119

/-- Residual fixed-point problem for squarefree inputs congruent to `1 mod 6`. -/
def H1 : Prop := ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → k % 6 = 1 → Squarefree k →
  finalB k = k → k.Prime

/-- Residual fixed-point problem for inputs with a repeated prime factor, congruent to `1 mod 6`. -/
def H2 : Prop := ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → k % 6 = 1 → ¬ Squarefree k →
  finalB k = k → k.Prime

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1.H2 := by
  intro h1 h2 k hk hk1 hfin
  rcases OMA.P487119c.reduction_mod_six k hk hk1 hfin with h3 | hmod
  · subst h3
    norm_num
  · by_cases hs : Squarefree k
    · exact h1 k hk hk1 hmod hs hfin
    · exact h2 k hk hk1 hmod hs hfin

end OMA.R_mo_487119_R1_H2_R1_H2_R2
