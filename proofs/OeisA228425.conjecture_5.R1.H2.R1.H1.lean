import OMAReductions.R_OeisA228425_conjecture_5_R1_H2_R1

namespace OMA

/-- Trial division by d, d + 1, ... while d * d ≤ N, with fuel. -/
def a228425trial (N : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => Nat.blt N (d * d) || (!(Nat.beq (N % d) 0) && a228425trial N fuel (d + 1))

theorem a228425trial_sound (N : ℕ) :
    ∀ fuel d, a228425trial N fuel d = true → ∀ m, d ≤ m → m * m ≤ N → ¬ m ∣ N
  | 0, d, h => by simp [a228425trial] at h
  | fuel + 1, d, h => by
      intro m hdm hmN hmd
      simp only [a228425trial, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Nat.blt_eq] at h
      rcases h with h | ⟨h2, h3⟩
      · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
        omega
      · have h2' : N % d ≠ 0 := by
          intro h0
          rw [h0] at h2
          exact absurd h2 (by decide)
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2' (Nat.mod_eq_zero_of_dvd hmd)
        · exact a228425trial_sound N fuel (d + 1) h3 m hlt hmN hmd

def a228425isPrime (N : ℕ) : Bool := Nat.ble 2 N && a228425trial N 1000 2

theorem a228425isPrime_sound (N : ℕ) (h : a228425isPrime N = true) : N.Prime := by
  simp only [a228425isPrime, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, ht⟩ := h
  by_contra hp
  have hmp := Nat.minFac_prime (show N ≠ 1 by omega)
  have hle := Nat.minFac_sq_le_self (show 0 < N by omega) hp
  exact a228425trial_sound N 1000 2 ht (Nat.minFac N) hmp.two_le (by nlinarith [hle])
    (Nat.minFac_dvd N)

def a228425good (k m n : ℕ) : Bool :=
  (List.range n).any fun x =>
    Nat.blt 0 x && a228425isPrime (Nat.polygonalNumber k x + Nat.polygonalNumber m (n - x))

theorem a228425good_sound (k m n : ℕ) (h : a228425good k m n = true) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber m y) := by
  unfold a228425good at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxb⟩ := h
  rw [List.mem_range] at hx
  rw [Bool.and_eq_true, Nat.blt_eq] at hxb
  exact ⟨x, n - x, hxb.1, by omega, by omega, a228425isPrime_sound _ hxb.2⟩

def a228425pairs : List (ℕ × ℕ) :=
  [(4, 7), (4, 15), (4, 25), (4, 27), (4, 37), (4, 43), (4, 63), (4, 67), (4, 97),
   (6, 25), (6, 43), (6, 73), (7, 10), (7, 18), (7, 100),
   (10, 15), (10, 19), (10, 27), (10, 37), (10, 55), (10, 75), (10, 79), (10, 87), (10, 99)]

set_option maxHeartbeats 0 in
theorem a228425all :
    (a228425pairs.all fun p => (List.range' 2 119).all fun n => a228425good p.1 p.2 n) = true := by
  decide +kernel

theorem a228425pairs_sub :
    ∀ p ∈ OeisA228425.sunPolygonalPairs, 4 ≤ p.1 → p ∈ a228425pairs := by
  decide +kernel

end OMA

theorem OMA.solution : OMA.R_OeisA228425_conjecture_5_R1_H2_R1.H1 := by
  intro k m hk hm n hn1 hn
  have hp : (k, m) ∈ OMA.a228425pairs := OMA.a228425pairs_sub (k, m) hm hk
  have hall := OMA.a228425all
  rw [List.all_eq_true] at hall
  have h2 := hall (k, m) hp
  rw [List.all_eq_true] at h2
  exact OMA.a228425good_sound k m n (h2 n (by simp only [List.mem_range'_1]; omega))
