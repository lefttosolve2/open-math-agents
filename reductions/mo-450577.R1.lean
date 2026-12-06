import OMAStatements.S_mo_450577

-- Reduction mo-450577.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_450577_R1

open OMA.S_mo_450577

def H1 : Prop := ∀ (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (d : ∀ n, C (n+1) →ₗ[K] C n) (hd : ∀ n x, d n (d (n+1) x) = 0)
    (t : ∀ n, C (n+1) →ₗ[K] C n), ((∀ n x, liftD (d n) (t n) (liftD (d (n+1)) (t (n+1)) x) = 0) ↔
      ∀ n x, d n (t (n+1) x) + t n (d (n+1) x) = 0)

def H2 : Prop := ∀ (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (d : ∀ n, C (n+1) →ₗ[K] C n) (hd : ∀ n x, d n (d (n+1) x) = 0)
    (t : ∀ n, C (n+1) →ₗ[K] C n), (∀ n x, (liftD (d n) (t n) x).1 + (liftD (d n) (t n) x).2 = d n (x.1 + x.2))

def H3 : Prop := ∀ (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (d : ∀ n, C (n+1) →ₗ[K] C n) (hd : ∀ n x, d n (d (n+1) x) = 0)
    (t : ∀ n, C (n+1) →ₗ[K] C n), (∀ n x, liftD (d n) (t n) x.swap = (liftD (d n) (t n) x).swap)

def H4 : Prop := ∀ (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (d : ∀ n, C (n+1) →ₗ[K] C n) (hd : ∀ n x, d n (d (n+1) x) = 0)
    (t : ∀ n, C (n+1) →ₗ[K] C n), (∀ n (D : C (n+1) × C (n+1) →ₗ[K] C n × C n),
      (∀ x, (D x).1 + (D x).2 = d n (x.1 + x.2)) →
      (∀ x, D x.swap = (D x).swap) → ∃! u, D = liftD (d n) u)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_450577.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_450577_R1
