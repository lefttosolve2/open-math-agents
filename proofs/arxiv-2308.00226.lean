import OMAStatements.S_arxiv_2308_00226
import Mathlib

open OMA.S_arxiv_2308_00226

theorem OMA.key {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (f g h : Fin n → Fin n → ℝ)
    (hh : ∀ i j, h i j = h j i) :
    expect n (fun i k => act2 T f g i k * h i k) =
      (1 / (n:ℝ)^2) * ∑ a, ∑ b, ∑ c, T a b c * f a b * g a c * h b c := by
  unfold expect act2
  congr 1
  have e1 : ∑ i, ∑ k, ∑ j, T j i k * f j i * g j k * h i k
      = ∑ a, ∑ b, ∑ c, T a b c * f a b * g a c * h b c := by
    calc _ = ∑ i, ∑ j, ∑ k, T j i k * f j i * g j k * h i k :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have e2 : ∑ i, ∑ k, ∑ j, T j k i * f j k * g j i * h i k
      = ∑ a, ∑ b, ∑ c, T a b c * f a b * g a c * h b c := by
    calc _ = ∑ i, ∑ j, ∑ k, T j k i * f j k * g j i * h i k :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j, ∑ i, ∑ k, T j k i * f j k * g j i * h i k := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, T j k i * f j k * g j i * h i k :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => ?_
          rw [hh]
  have : ∀ i k, (1 / 2 * (∑ j, T j i k * f j i * g j k + ∑ j, T j k i * f j k * g j i)) * h i k
      = (1/2) * (∑ j, T j i k * f j i * g j k * h i k) + (1/2) * ∑ j, T j k i * f j k * g j i * h i k := by
    intro i k
    rw [mul_assoc, add_mul, Finset.sum_mul, Finset.sum_mul]; ring
  simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
  ring

theorem OMA.phi_swap12 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (f g h : Fin n → Fin n → ℝ)
    (hT : ∀ a b c, T a c b = T a b c) (hh : ∀ i j, h i j = h j i) :
    ∑ a, ∑ b, ∑ c, T a b c * g a b * f a c * h b c = ∑ a, ∑ b, ∑ c, T a b c * f a b * g a c * h b c := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hT, hh]; ring

theorem OMA.phi_swap23 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (f g h : Fin n → Fin n → ℝ)
    (hT : ∀ a b c, T b a c = T a b c) (hf : ∀ i j, f i j = f j i) :
    ∑ a, ∑ b, ∑ c, T a b c * f a b * h a c * g b c = ∑ a, ∑ b, ∑ c, T a b c * f a b * g a c * h b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hT, hf]; ring

theorem OMA.perm3_cases : ∀ π : Equiv.Perm (Fin 3), (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2) ∨ (π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2) ∨
   (π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1) ∨ (π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0) ∨ (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨
   (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) := by decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00226.main := by
  intro n T hT v hv π
  have h01 : ∀ a b c, T b a c = T a b c := fun a b c => by
    simpa [Equiv.swap_apply_def] using hT (Equiv.swap 0 1) ![a, b, c]
  have h12 : ∀ a b c, T a c b = T a b c := fun a b c => by
    simpa [Equiv.swap_apply_def] using hT (Equiv.swap 1 2) ![a, b, c]
  have A : ∀ p q r : Fin 3,
      ∑ a, ∑ b, ∑ c, T a b c * v q a b * v p a c * v r b c
        = ∑ a, ∑ b, ∑ c, T a b c * v p a b * v q a c * v r b c :=
    fun p q r => OMA.phi_swap12 T (v p) (v q) (v r) h12 (hv r)
  have B : ∀ p q r : Fin 3,
      ∑ a, ∑ b, ∑ c, T a b c * v p a b * v r a c * v q b c
        = ∑ a, ∑ b, ∑ c, T a b c * v p a b * v q a c * v r b c :=
    fun p q r => OMA.phi_swap23 T (v p) (v q) (v r) h01 (hv p)
  rw [OMA.key T (v 0) (v 1) (v 2) (hv 2), OMA.key T _ _ _ (hv (π 2))]
  congr 1
  rcases OMA.perm3_cases π with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2] <;>
    linarith [A 0 1 2, A 1 0 2, A 0 2 1, A 2 0 1, A 1 2 0, A 2 1 0,
      B 0 1 2, B 1 0 2, B 0 2 1, B 2 0 1, B 1 2 0, B 2 1 0]
