import Mathlib

/-!
# Stochastic Rellich compactness and Wiener chaos truncation

https://mathoverflow.net/questions/466226

For Brownian motion in dimension $n>0$ up to time one, use the normalized
Hermite coefficient realization of Wiener $L^2$. The Gaussian coordinates
are indexed by a countable orthonormal basis of the first chaos, one copy of
the time basis for each Brownian coordinate. A finitely supported multi-index
has chaos order given by its total degree. The second index is the output
coordinate in the question's Euclidean-valued $L^2$.

On order $k$, the Ornstein–Uhlenbeck generator acts by $-k$, so the
Sobolev norm weights each coefficient by $(1+k)^{s/2}$. The first $N$
chaoses have orders $0$ through $N-1$. The Sobolev unit ball fails to be
relatively compact, and the projection error has the stated sharp rate.
-/

namespace OMA.S_mo_466226

abbrev HermiteIndex (n : ℕ) := ((Fin n × ℕ) →₀ ℕ) × Fin n

abbrev WienerL2 (n : ℕ) := lp (fun _ : HermiteIndex n => ℝ) 2

def order {n : ℕ} (a : HermiteIndex n) : ℕ :=
  a.1.sum fun _ k => k

noncomputable def weight {n : ℕ} (s : ℝ) (a : HermiteIndex n) : ℝ :=
  (1 + (order a : ℝ)) ^ (s / 2)

def sobolevBall (n : ℕ) (s : ℝ) : Set (WienerL2 n) :=
  {f | ∃ g : WienerL2 n, (∀ a, g a = weight s a * f a) ∧ ‖g‖ ≤ 1}

noncomputable def project {n : ℕ} (N : ℕ) (f : WienerL2 n) : WienerL2 n :=
  ⟨fun a => if order a < N then f a else 0, (lp.memℓp f).mono' (by
    intro a
    split_ifs <;> simp)⟩

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (s : ℝ), 0 ≤ s → ∀ (N : ℕ), 0 < N →
    ¬ IsCompact (closure (sobolevBall n s)) ∧
    (∀ f ∈ sobolevBall n s, ‖project N f - f‖ ≤ (1 + (N : ℝ)) ^ (-(s / 2))) ∧
    (∃ f ∈ sobolevBall n s, ‖project N f - f‖ = (1 + (N : ℝ)) ^ (-(s / 2))) := by
  sorry

end OMA.S_mo_466226
