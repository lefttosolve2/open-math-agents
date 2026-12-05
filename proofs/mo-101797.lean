import OMAStatements.S_mo_101797
import Mathlib

/-!
Since t ^ 2 = b, multiplying e (x, y) by t ^ (2k) gives e (b^k x, b^k y), and by t ^ (2k+1) gives
e (b^(k+1) y, b^k x). As e is a bijection, t ^ i divides e (c i) exactly when the coordinates of
c i are divisible by the powers of b read off from the parity of i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_101797.main := by
  intro A B _ _ _ b t e he ht m c
  have hE : ∀ (k : ℕ) (x y : A), t ^ (2 * k) * e (x, y) = e (b ^ k * x, b ^ k * y) := by
    intro k x y
    have h1 : t ^ (2 * k) = algebraMap A B b ^ k := by rw [pow_mul, ht]
    rw [h1, he, he]
    dsimp only
    simp only [map_mul, map_pow]
    ring
  have hO : ∀ (k : ℕ) (x y : A),
      t ^ (2 * k + 1) * e (x, y) = e (b ^ (k + 1) * y, b ^ k * x) := by
    intro k x y
    have h1 : t ^ (2 * k + 1) = algebraMap A B b ^ k * t := by rw [pow_succ, pow_mul, ht]
    rw [h1, he, he]
    dsimp only
    simp only [map_mul, map_pow]
    linear_combination (algebraMap A B b ^ k * algebraMap A B y) * ht
  constructor
  · rintro ⟨a, ha⟩ i
    obtain ⟨⟨x, y⟩, hxy⟩ := e.surjective (a i)
    have hi := ha i
    rw [← hxy] at hi
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (i : ℕ)
    · rw [hk, hE] at hi
      have hc := e.injective hi
      have e1 : (2 * k + 1) / 2 = k := by omega
      have e2 : 2 * k / 2 = k := by omega
      rw [← hc, hk, e1, e2]
      exact ⟨Dvd.intro _ rfl, Dvd.intro _ rfl⟩
    · rw [hk, hO] at hi
      have hc := e.injective hi
      have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have e2 : (2 * k + 1) / 2 = k := by omega
      rw [← hc, hk, e1, e2]
      exact ⟨Dvd.intro _ rfl, Dvd.intro _ rfl⟩
  · intro h
    have key : ∀ i : Fin (m + 1), ∃ ai : B, t ^ (i : ℕ) * ai = e (c i) := by
      intro i
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h i
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (i : ℕ)
      · have e1 : (2 * k + 1) / 2 = k := by omega
        have e2 : 2 * k / 2 = k := by omega
        rw [hk, e1] at hu
        rw [hk, e2] at hv
        refine ⟨e (u, v), ?_⟩
        rw [hk, hE, show c i = (b ^ k * u, b ^ k * v) from Prod.ext hu hv]
      · have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have e2 : (2 * k + 1) / 2 = k := by omega
        rw [hk, e1] at hu
        rw [hk, e2] at hv
        refine ⟨e (v, u), ?_⟩
        rw [hk, hO, show c i = (b ^ (k + 1) * u, b ^ k * v) from Prod.ext hu hv]
    choose a ha using key
    exact ⟨a, ha⟩
