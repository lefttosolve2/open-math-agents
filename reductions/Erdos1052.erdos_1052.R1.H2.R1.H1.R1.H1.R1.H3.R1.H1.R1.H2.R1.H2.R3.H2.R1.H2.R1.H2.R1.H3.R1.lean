import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H3
-- Credit: @stoyanov-x

namespace OMA.StationaryResidue

theorem pow_period (e : Nat) : 2 ^ e % 31 = 2 ^ (e % 5) % 31 := by
  have one : (2 ^ 5) ^ (e / 5) % 31 = 1 := by
    rw [Nat.pow_mod]
    change 1 ^ (e / 5) % 31 = 1
    simp
  calc
    2 ^ e % 31 = 2 ^ (e % 5 + 5 * (e / 5)) % 31 := by rw [Nat.mod_add_div]
    _ = (2 ^ (e % 5) % 31 * ((2 ^ 5) ^ (e / 5) % 31)) % 31 := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod]
    _ = _ := by rw [one, Nat.mul_one, Nat.mod_mod]

theorem step_cost {x y e : Nat} (nz : x % 31 ≠ 0) (link : 1 + x = 2 ^ e * y) :
    1 + (x + 30) % 31 ≤ (y + 30) % 31 +
      (if e % 5 = 1 ∨ e % 5 = 4 then 15 else 0) +
      (if e % 5 = 2 ∨ e % 5 = 3 then 21 else 0) := by
  have table : ∀ a : Fin 5, ∀ u v : Fin 31, u.val ≠ 0 →
      (1 + u.val) % 31 = (2 ^ a.val * v.val) % 31 →
      1 + (u.val + 30) % 31 ≤ (v.val + 30) % 31 +
        (if a.val = 1 ∨ a.val = 4 then 15 else 0) +
        (if a.val = 2 ∨ a.val = 3 then 21 else 0) := by decide
  have edge : (1 + x % 31) % 31 = (2 ^ (e % 5) * (y % 31)) % 31 := by
    rw [Nat.add_mod_mod, link, Nat.mul_mod, pow_period, Nat.mod_mul_mod]
  have val := table ⟨e % 5, Nat.mod_lt _ (by decide)⟩
    ⟨x % 31, Nat.mod_lt _ (by decide)⟩ ⟨y % 31, Nat.mod_lt _ (by decide)⟩ nz edge
  simpa only [Nat.mod_add_mod] using val

theorem nonterminal {x y e : ℕ} (px : x.Prime) (py : y.Prime) (ny : y ≠ 2)
    (h : 1 + x = 2 ^ e * y) : x % 31 ≠ 0 := by
  intro z
  have eq : 31 = x := (Nat.prime_dvd_prime_iff_eq (by decide) px).mp (Nat.dvd_of_mod_eq_zero z)
  have hd : y ∣ 2 ^ 5 := by
    have d : y ∣ 2 ^ e * y := dvd_mul_left _ _
    rw [← h, ← eq] at d
    exact d
  exact ny ((Nat.prime_dvd_prime_iff_eq py Nat.prime_two).mp (py.dvd_of_dvd_pow hd))

theorem weighted_length {L : ℕ} {f e : ℕ → ℕ}
    (nodes : ∀ i ≤ L, (f i).Prime ∧ f i ≠ 2)
    (edges : ∀ i < L, 1 + f i = 2 ^ (e i) * f (i + 1)) :
    L + (f 0 + 30) % 31 ≤
      15 * ((Finset.range L).filter (fun i => e i % 5 = 1 ∨ e i % 5 = 4)).card +
      21 * ((Finset.range L).filter (fun i => e i % 5 = 2 ∨ e i % 5 = 3)).card +
      (f L + 30) % 31 := by
  let lo := fun i => e i % 5 = 1 ∨ e i % 5 = 4
  let hi := fun i => e i % 5 = 2 ∨ e i % 5 = 3
  have partial_bound (t : ℕ) (ht : t ≤ L) :
      t + (f 0 + 30) % 31 ≤
        15 * (∑ i ∈ Finset.range t, if lo i then 1 else 0) +
        21 * (∑ i ∈ Finset.range t, if hi i then 1 else 0) +
        (f t + 30) % 31 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hlt : t < L := ht
      have previous := ih (Nat.le_of_lt hlt)
      have n := nodes (t + 1) ht
      have nz := nonterminal (nodes t (Nat.le_of_lt hlt)).1 n.1 n.2 (edges t hlt)
      have c := step_cost nz (edges t hlt)
      change 1 + (f t + 30) % 31 ≤ (f (t + 1) + 30) % 31 +
        (if lo t then 15 else 0) + (if hi t then 21 else 0) at c
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      by_cases a : lo t <;> by_cases b : hi t <;>
        simp only [a, b, if_true, if_false] at c ⊢ <;> omega
  simpa [Finset.sum_boole, lo, hi] using partial_bound L le_rfl

end OMA.StationaryResidue

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H3_R1

open Finset

def H1 : Prop := ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i % 480 = 31) →
    (∀ i < L, 1 + f i = 2 ^ (e i) * f (i + 1)) →
    ((range L).filter (fun i => e i % 5 = 1 ∨ e i % 5 = 4)).card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i % 480 = 31) →
    (∀ i < L, 1 + f i = 2 ^ (e i) * f (i + 1)) →
    ((range L).filter (fun i => e i % 5 = 2 ∨ e i % 5 = 3)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  obtain ⟨A, a⟩ := h1
  obtain ⟨B, b⟩ := h2
  refine ⟨15 * A + 21 * B + 30, ?_⟩
  intro m mp me P ps no3 has41 has7 bal L f nodes edges
  classical
  let e (i : ℕ) := if h : i < L then Classical.choose (edges i h) else 0
  have he (i : ℕ) (h : i < L) : 1 + f i = 2 ^ (e i) * f (i + 1) := by
    simpa only [e, dif_pos h] using Classical.choose_spec (edges i h)
  have small := a m mp me P ps no3 has41 has7 bal L f e nodes he
  have large := b m mp me P ps no3 has41 has7 bal L f e nodes he
  have score := OMA.StationaryResidue.weighted_length
    (fun i h => ps (f i) (nodes i h).1) he
  have last := Nat.mod_lt (f L + 30) (by decide : 0 < 31)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H3_R1
