import OMAStatements.S_oeis_a349827
import Mathlib

namespace OMA.A349827proof

open OMA.S_oeis_a349827

def T (x : ℕ) : Prop := x.Prime ∨ x = 0 ∨ x = 27 ∨ x = 30 ∨ x = 28 ∨ x = 33

def R (n : ℕ) : Prop := ∃ k : ℕ, T (step^[k] n)

theorem R_of_T {n : ℕ} (h : T n) : R n := ⟨0, h⟩

theorem R_of_step {n : ℕ} (h : R (step n)) : R n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem listD : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) → 2 ^ L.length ≤ L.prod
  | [], _ => by simp
  | x :: L, h => by
    have hx := h x (by simp)
    have ih := listD L (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.prod_cons, pow_succ]
    calc 2 ^ L.length * 2 ≤ L.prod * x := Nat.mul_le_mul ih hx
      _ = x * L.prod := by ring

theorem listC : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) →
    2 ^ L.length * L.sum ≤ 2 * L.prod + 2 ^ L.length * 2 * (L.length - 1)
  | [], _ => by simp
  | x :: L, h => by
    have hx := h x (by simp)
    have hL : ∀ y ∈ L, 2 ≤ y := fun y hy => h y (by simp [hy])
    have ih := listC L hL
    have hd := listD L hL
    simp only [List.length_cons, List.prod_cons, List.sum_cons, Nat.add_sub_cancel, pow_succ]
    rcases Nat.eq_zero_or_pos L.length with h0 | hpos
    · have : L = [] := List.length_eq_zero_iff.mp h0
      subst this
      simp
    · obtain ⟨j, hj⟩ : ∃ j, L.length = j + 1 := ⟨L.length - 1, by omega⟩
      rw [hj] at ih hd ⊢
      simp only [Nat.add_sub_cancel] at ih
      nlinarith [Nat.mul_le_mul hx hd]

theorem pow_big : ∀ k : ℕ, 7 ≤ k → 2 * k ^ 2 + 8 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [ih, hk]

theorem big (n : ℕ) (hn : 84 < n) (hp : ¬ n.Prime) (h2 : ∀ q, q.Prime → n ≠ 2 * q) :
    step n + 8 < n := by
  have hs : step n = n.primeFactorsList.length * n.primeFactorsList.sum := rfl
  rw [hs]
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
  have hpr : ∀ x ∈ n.primeFactorsList, x.Prime := fun x hx => Nat.prime_of_mem_primeFactorsList hx
  have hge : ∀ x ∈ n.primeFactorsList, 2 ≤ x := fun x hx => (hpr x hx).two_le
  have hC := listC _ hge
  have hD := listD _ hge
  rw [hprod] at hC hD
  generalize hL : n.primeFactorsList = L at *
  rcases (by omega : L.length = 0 ∨ L.length = 1 ∨ L.length = 2 ∨ 3 ≤ L.length) with
    h0 | h1 | h2' | h3
  · rw [List.length_eq_zero_iff] at h0
    subst h0
    simp at hprod
    omega
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    simp at hprod
    exact absurd (hprod ▸ hpr a (by simp)) hp
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h2'
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have ha := hpr a (by simp)
    have hb := hpr b (by simp)
    have ha2 : a ≠ 2 := by
      rintro rfl
      exact h2 b hb hprod.symm
    have hb2 : b ≠ 2 := by
      rintro rfl
      exact h2 a ha (by rw [← hprod]; ring)
    have ha3 : 3 ≤ a := by have := ha.two_le; omega
    have hb3 : 3 ≤ b := by have := hb.two_le; omega
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
    subst hprod
    rcases (by omega : a = 3 ∨ 4 ≤ a) with rfl | ha4
    · omega
    rcases (by omega : b = 3 ∨ 4 ≤ b) with rfl | hb4
    · omega
    nlinarith [Nat.mul_le_mul ha4 hb4, sq_nonneg ((a : ℤ) - b)]
  · generalize hk : L.length = k at *
    generalize hS : L.sum = S at *
    rcases (by omega : k ≤ 6 ∨ 7 ≤ k) with hk6 | hk7
    · interval_cases k <;> norm_num at hC <;> omega
    · have ht := pow_big k hk7
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hC
      generalize ht' : 2 ^ (j + 1) = t at *
      by_contra hcon
      push Not at hcon
      have e1 : t * ((j + 1) * S) ≤ (j + 1) * (2 * n + t * 2 * j) := by
        calc t * ((j + 1) * S) = (j + 1) * (t * S) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hC
      have e2 : t * n ≤ t * ((j + 1) * S + 8) := Nat.mul_le_mul_left t hcon
      have e3 : (2 * (j + 1) ^ 2 + 8) * t < t * t := Nat.mul_lt_mul_of_pos_right ht (by omega)
      have h2k : 2 * (j + 1) ≤ t := by nlinarith
      have e4 : 2 * (j + 1) * (n - t) ≤ t * (n - t) := Nat.mul_le_mul_right _ h2k
      have e5 : t * (n - t) + t * t = t * n := by
        rw [← mul_add, Nat.sub_add_cancel hD]
      have e6 : 2 * (j + 1) * (n - t) + 2 * (j + 1) * t = 2 * (j + 1) * n := by
        rw [← mul_add, Nat.sub_add_cancel hD]
      nlinarith

theorem two_p (p : ℕ) (hp : p.Prime) : step (2 * p) = 2 * (p + 2) := by
  have hs : step (2 * p) = (2 * p).primeFactorsList.length * (2 * p).primeFactorsList.sum := rfl
  have hperm := Nat.perm_primeFactorsList_mul (by norm_num : (2 : ℕ) ≠ 0) hp.ne_zero
  rw [hs, hperm.length_eq, hperm.sum_eq, Nat.primeFactorsList_prime Nat.prime_two,
    Nat.primeFactorsList_prime hp]
  simp
  ring

theorem not2p (r : ℕ) (hr : ¬ r.Prime) : ∀ q, q.Prime → 2 * r ≠ 2 * q := by
  intro q hq h
  have : r = q := by omega
  exact hr (this ▸ hq)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem allR : ∀ n : ℕ, R n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n ≤ 84 ∨ 84 < n) with hle | hgt
    · interval_cases n <;>
        repeat (first
          | (apply R_of_T; norm_num [T]; done)
          | (apply ih; norm_num; done)
          | (apply R_of_step; simp [step, Nat.primeFactorsList_ofNat]))
    · by_cases hp : n.Prime
      · exact R_of_T (Or.inl hp)
      by_cases h2 : ∃ q, q.Prime ∧ n = 2 * q
      · obtain ⟨p, hpp, rfl⟩ := h2
        have hp42 : 42 < p := by omega
        apply R_of_step
        rw [two_p p hpp]
        by_cases hp2 : (p + 2).Prime
        · apply R_of_step
          rw [two_p _ hp2, show p + 2 + 2 = p + 4 by ring]
          have hnp4 : ¬ (p + 4).Prime := by
            intro h4
            have h3p : ¬ 3 ∣ p := fun hd =>
              by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hd; omega
            have h3p2 : ¬ 3 ∣ p + 2 := fun hd =>
              by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp2).mp hd; omega
            have h3p4 : 3 ∣ p + 4 := by omega
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).mp h3p4
            omega
          have hb := big (2 * (p + 4)) (by omega)
            (fun h => hnp4 (by
              rcases (Nat.prime_mul_iff).mp h with ⟨_, h1⟩ | ⟨h1, _⟩
              · omega
              · exact h1))
            (not2p _ hnp4)
          exact R_of_step (ih _ (by omega))
        · have hb := big (2 * (p + 2)) (by omega)
            (fun h => hp2 (by
              rcases (Nat.prime_mul_iff).mp h with ⟨_, h1⟩ | ⟨h1, _⟩
              · omega
              · exact h1))
            (not2p _ hp2)
          exact R_of_step (ih _ (by omega))
      · push Not at h2
        have hb := big n hgt hp (fun q hq => h2 q hq)
        exact R_of_step (ih _ (by omega))

end OMA.A349827proof

theorem OMA.solution : type_of% @OMA.S_oeis_a349827.main := by
  intro n
  obtain ⟨k, hk⟩ := OMA.A349827proof.allR n
  refine ⟨k, ?_⟩
  unfold OMA.A349827proof.T at hk
  unfold OMA.S_oeis_a349827.terminal
  tauto
