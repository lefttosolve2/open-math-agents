import OMAStatements.S_mo_101797
import Mathlib

/-!
# Proof of MO 101797: Direct image of symmetric differentials for cyclic covers

Given `e : A × A ≃ B` with `e (x, y) = algebraMap A B x + t * algebraMap A B y` and `t^2 = b`:
- For `i = 2 * k`, `t ^ i * e (x, y) = e (b ^ k * x, b ^ k * y)`.
- For `i = 2 * k + 1`, `t ^ i * e (x, y) = e (b ^ (k + 1) * y, b ^ k * x)`.
Injectivity and surjectivity of `e` equate existence of `a i` with divisibility by
`b ^ ((i + 1) / 2)` and `b ^ (i / 2)` on the two components.
-/

theorem OMA.solution : type_of% @OMA.S_mo_101797.main := by
  intro A B _ _ _ b t e he ht2 m c
  have he_surj : ∀ z : B, ∃ x1 x2 : A, z = e (x1, x2) := fun z =>
    ⟨(e.symm z).1, (e.symm z).2, (e.apply_symm_apply z).symm⟩
  have heven_mul : ∀ (k : ℕ) (x1 x2 : A),
      t ^ (2 * k) * e (x1, x2) = e (b ^ k * x1, b ^ k * x2) := by
    intro k x1 x2
    rw [pow_mul, ht2, ← map_pow, he, he, mul_add]
    simp only [map_mul]
    ring
  have hodd_mul : ∀ (k : ℕ) (x1 x2 : A),
      t ^ (2 * k + 1) * e (x1, x2) = e (b ^ (k + 1) * x2, b ^ k * x1) := by
    intro k x1 x2
    rw [pow_succ, mul_assoc, he, he, pow_mul, ht2, ← map_pow]
    have hstep : t * (algebraMap A B x1 + t * algebraMap A B x2) =
        algebraMap A B (b * x2) + t * algebraMap A B x1 := by
      calc
        t * (algebraMap A B x1 + t * algebraMap A B x2) =
            t ^ 2 * algebraMap A B x2 + t * algebraMap A B x1 := by ring
        _ = algebraMap A B (b * x2) + t * algebraMap A B x1 := by rw [ht2, map_mul]
    rw [hstep, mul_add]
    simp only [map_mul, pow_succ']
    ring
  constructor
  · rintro ⟨a, ha⟩ i
    obtain ⟨x1, x2, hax⟩ := he_surj (a i)
    have hai := ha i
    rw [hax] at hai
    rcases Nat.even_or_odd' (i : ℕ) with ⟨k, hik | hik⟩
    · rw [hik] at hai ⊢
      rw [heven_mul] at hai
      have hpair := Prod.ext_iff.mp (e.injective hai)
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      have hdiv2 : (2 * k) / 2 = k := by omega
      rw [hdiv1, hdiv2]
      exact ⟨⟨x1, hpair.1.symm⟩, ⟨x2, hpair.2.symm⟩⟩
    · rw [hik] at hai ⊢
      rw [hodd_mul] at hai
      have hpair := Prod.ext_iff.mp (e.injective hai)
      have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hdiv2 : (2 * k + 1) / 2 = k := by omega
      rw [hdiv1, hdiv2]
      exact ⟨⟨x2, hpair.1.symm⟩, ⟨x1, hpair.2.symm⟩⟩
  · intro hdvd
    have hex : ∀ i : Fin (m + 1), ∃ ai : B, t ^ (i : ℕ) * ai = e (c i) := by
      intro i
      rcases hdvd i with ⟨h1, h2⟩
      rcases Nat.even_or_odd' (i : ℕ) with ⟨k, hik | hik⟩
      · rw [hik] at h1 h2 ⊢
        have hdiv1 : (2 * k + 1) / 2 = k := by omega
        have hdiv2 : (2 * k) / 2 = k := by omega
        rw [hdiv1] at h1
        rw [hdiv2] at h2
        rcases h1 with ⟨x1, hx1⟩
        rcases h2 with ⟨x2, hx2⟩
        refine ⟨e (x1, x2), ?_⟩
        rw [heven_mul, ← hx1, ← hx2]
      · rw [hik] at h1 h2 ⊢
        have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have hdiv2 : (2 * k + 1) / 2 = k := by omega
        rw [hdiv1] at h1
        rw [hdiv2] at h2
        rcases h1 with ⟨x2, hx2⟩
        rcases h2 with ⟨x1, hx1⟩
        refine ⟨e (x1, x2), ?_⟩
        rw [hodd_mul, ← hx2, ← hx1]
    exact Classical.axiomOfChoice hex
