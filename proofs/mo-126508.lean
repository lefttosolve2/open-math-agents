import OMAStatements.S_mo_126508
import Mathlib
open OMA.S_mo_126508
theorem OMA.trJac {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    Matrix.trace (Jac R v) = ∑ i, ∑ j, v i * v j * Ric R i j := by
  simp only [Matrix.trace, Matrix.diag, Jac, Ric, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

theorem OMA.ricSymm {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h3 : ∀ a b c d, R a b c d = R c d a b) (i j : Fin n) : Ric R i j = Ric R j i := by
  unfold Ric
  exact Finset.sum_congr rfl (fun a _ => h3 a i a j)

theorem OMA.scal {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h1 : ∀ a b c d, R a b c d = -R b a c d)
    (h2 : ∀ a b c d, R a b c d = -R a b d c) :
    (∑ i, Ric R i i) = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), R i j i j := by
  have hs : ∀ a b, R a b a b = R b a b a := by
    intro a b; rw [h1, h2]; ring
  have hd : ∀ a, R a a a a = 0 := by
    intro a; have := h1 a a a a; linarith
  unfold Ric
  rw [Finset.sum_comm]
  have key : ∀ a : Fin n, ∑ i, R a i a i
      = ∑ i ∈ Finset.univ.filter (fun i => a < i), R a i a i
        + ∑ i ∈ Finset.univ.filter (fun i => i < a), R a i a i := by
    intro a
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a < i)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i => ¬ a < i)) (fun i => i < a)]
    have : ∑ x ∈ Finset.filter (fun i => ¬i < a) (Finset.filter (fun i => ¬a < i) Finset.univ), R a x a x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      have : x = a := le_antisymm hx.1 hx.2
      subst this; exact hd x
    rw [this, add_zero, Finset.filter_filter]
    congr 1
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨not_lt.mpr h.le, h⟩
  rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_add_distrib, two_mul]
  congr 1
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i => Finset.univ.filter (fun a => i < a))]
  · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => hs a i))
  · intro x y; simp

theorem OMA.solution : type_of% @OMA.S_mo_126508.main := by
  intro n _ R h1 h2 h3 _
  refine ⟨⟨fun h v => ?_, fun h i j => ?_⟩, fun v => OMA.trJac R v, fun i => rfl, OMA.scal R h1 h2⟩
  · rw [OMA.trJac]; simp [h]
  · have hd : ∀ k, Ric R k k = 0 := by
      intro k
      have := h (Pi.single k 1)
      rw [OMA.trJac] at this
      simpa [Pi.single_apply] using this
    by_cases hij : i = j
    · subst hij; exact hd i
    · have := h (Pi.single i 1 + Pi.single j 1)
      rw [OMA.trJac] at this
      simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      rw [hd i, hd j, OMA.ricSymm R h3 j i] at this
      linarith
