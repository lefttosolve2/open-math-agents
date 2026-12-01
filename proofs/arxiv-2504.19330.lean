import OMAStatements.S_arxiv_2504_19330
import Mathlib

namespace OMA.PSos

theorem sos_nonneg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (h : OMA.S_arxiv_2504_19330.IsSOS p)
    (x : Fin n → ℝ) : 0 ≤ MvPolynomial.eval x p := by
  obtain ⟨k, s, rfl⟩ := h
  rw [map_sum]
  exact Finset.sum_nonneg (fun j _ => by rw [map_pow]; exact sq_nonneg _)

theorem cert_nonneg {n : ℕ} (q : MvPolynomial (Fin n) ℝ)
    (h : (∀ x, 0 ≤ MvPolynomial.eval x q) ∨ OMA.S_arxiv_2504_19330.IsSOS q)
    (x : Fin n → ℝ) : 0 ≤ MvPolynomial.eval x q :=
  h.elim (fun h => h x) (fun h => sos_nonneg q h x)

end OMA.PSos

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19330.main := by
  intro n I w l
  constructor
  · rintro ⟨p, hp, hc⟩ x hw
    have h1 := OMA.PSos.cert_nonneg _ hc x
    have h2 : 0 ≤ ∑ i, MvPolynomial.eval x (p i) * MvPolynomial.eval x (w i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (OMA.PSos.sos_nonneg _ (hp i) x) (hw i))
    rw [map_sub, map_sum] at h1
    simp only [map_mul] at h1
    linarith
  · rintro ⟨ε, p, hε, hp, hc⟩ x hw
    have h1 := OMA.PSos.cert_nonneg _ hc x
    have h2 : 0 ≤ ∑ i, MvPolynomial.eval x (p i) * MvPolynomial.eval x (w i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (OMA.PSos.sos_nonneg _ (hp i) x) (hw i))
    rw [map_sub, map_sub, map_sum, MvPolynomial.eval_C] at h1
    simp only [map_mul] at h1
    linarith
