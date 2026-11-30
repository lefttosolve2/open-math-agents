import OMAStatements.S_oeis_a087331
import Mathlib

/-!
# A087331: the conjecture a(n) ≡ 0 (mod 3) for n > 2 fails at n = 12

`2 * R 32` (where `R k = (10 ^ k - 1) / 9`) is a repdigit with 12 distinct prime factors.
Every repdigit `d * R k ≤ 2 * R 32` with 12 distinct prime factors is `≢ 0 (mod 3)`:
for most `k ≤ 32` the kernel factors `d * R k` directly; for the nine lengths with a large
prime cofactor we bound `ω (R k) ≤ 9` (explicit primes times a cofactor coprime to `1000!`).
-/

namespace OMA.P_oeis_a087331

lemma pf_sub (l : List ℕ) (h : ∀ x ∈ l, x.Prime) : l.prod.primeFactors ⊆ l.toFinset := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro p hp
    obtain ⟨hpp, hdvd, hne⟩ := Nat.mem_primeFactors.mp hp
    rw [List.prod_cons] at hdvd hne
    rw [List.toFinset_cons, Finset.mem_insert]
    rcases hpp.dvd_mul.mp hdvd with h1 | h1
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpp (h x (by simp))).mp h1)
    · exact Or.inr (ih (fun y hy => h y (by simp [hy]))
        (Nat.mem_primeFactors.mpr ⟨hpp, h1, right_ne_zero_of_mul hne⟩))

lemma key (l : List ℕ) (c j : ℕ) (hl : ∀ x ∈ l, x.Prime) {n : ℕ}
    (h : n = l.prod * c ∧ c.Coprime (1000).factorial ∧ c < 1001 ^ (j + 1) ∧ l.toFinset.card + j ≤ 9) :
    n.primeFactors.card ≤ 9 := by
  obtain ⟨rfl, hc, hcj, hm⟩ := h
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · simp
  have hge : ∀ p ∈ c.primeFactors, 1001 ≤ p := fun p hp => by
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    by_contra hlt
    exact hpp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hpd hc).eq_one_of_dvd
      (Nat.dvd_factorial hpp.pos (by omega)))
  have h2 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt
    ((Finset.pow_card_le_prod _ _ _ hge).trans (Nat.le_of_dvd hc0 (Nat.prod_primeFactors_dvd c))) hcj)
  rw [Nat.primeFactors_mul (List.prod_ne_zero fun h0 => Nat.not_prime_zero (hl 0 h0)) hc0.ne']
  have := (Finset.card_union_le l.prod.primeFactors c.primeFactors).trans
    (Nat.add_le_add_right (Finset.card_le_card (pf_sub l hl)) _)
  omega

lemma hall (k : ℕ) (h : k ∈ [17, 19, 23, 25, 26, 27, 28, 29, 31]) :
    ((10 ^ k - 1) / 9).primeFactors.card ≤ 9 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key [2071723] 5363222357 3 (by norm_num) (by decide +kernel)
  · exact key [] 1111111111111111111 6 (by norm_num) (by decide +kernel)
  · exact key [] 11111111111111111111111 7 (by norm_num) (by decide +kernel)
  · exact key [41, 271, 21401, 25601] 182521213001 3 (by norm_num) (by decide +kernel)
  · exact key [11, 53, 79, 859] 280846283204599997 5 (by norm_num) (by decide +kernel)
  · exact key [3, 3, 3, 37, 757, 333667] 440334654777631 4 (by norm_num) (by decide +kernel)
  · exact key [11, 29, 101, 239, 281, 4649, 909091] 121499449 2 (by norm_num) (by decide +kernel)
  · exact key [3191, 16763, 43037, 62003] 77843839397 3 (by norm_num) (by decide +kernel)
  · exact key [2791, 6943319] 57336415063790604359 6 (by norm_num) (by decide +kernel)

end OMA.P_oeis_a087331

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
open OMA.P_oeis_a087331 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087331.main := by
  intro h
  have h12 := h 12 (by norm_num)
  unfold OMA.S_oeis_a087331.a at h12
  have hmem : 2 * ((10 ^ 32 - 1) / 9) ∈
      {m : ℕ | OMA.S_oeis_a087331.IsRepdigit m ∧ m.primeFactors.card = 12} :=
    ⟨⟨2, 32, by norm_num, by norm_num, by norm_num, rfl⟩, by decide +kernel⟩
  obtain ⟨⟨d, k, hd1, hd9, hk, heq⟩, hω⟩ := Nat.sInf_mem ⟨_, hmem⟩
  have hle := Nat.sInf_le hmem
  rw [heq] at hω hle h12
  have hk32 : k ≤ 32 := by
    by_contra hc
    exact absurd ((Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num)
      (show 33 ≤ k by omega)) 1)).trans ((Nat.le_mul_of_pos_left _ hd1).trans hle))
      (by decide +kernel)
  by_cases hh : k ∈ [17, 19, 23, 25, 26, 27, 28, 29, 31]
  · have := hall k hh
    rcases Nat.eq_zero_or_pos ((10 ^ k - 1) / 9) with h0 | h0
    · simp [h0] at hω
    rw [Nat.primeFactors_mul (by omega) h0.ne'] at hω
    have := Finset.card_union_le d.primeFactors ((10 ^ k - 1) / 9).primeFactors
    have := (by decide +kernel : ∀ d < 10, d.primeFactors.card ≤ 2) d (by omega)
    omega
  · exact (by decide +kernel : ∀ k < 33, k ∉ [17, 19, 23, 25, 26, 27, 28, 29, 31] → ∀ d < 10,
      d * ((10 ^ k - 1) / 9) ≤ 2 * ((10 ^ 32 - 1) / 9) ∧
      (d * ((10 ^ k - 1) / 9)).primeFactors.card = 12 → d * ((10 ^ k - 1) / 9) % 3 ≠ 0)
      k (by omega) hh d (by omega) ⟨hle, hω⟩ h12
