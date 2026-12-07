import OMAStatements.S_mo_233605
import Mathlib

open OMA.S_mo_233605

lemma OMA.der_pow_233605 {A : Type*} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (I : Ideal A) : ∀ (n : ℕ) (f : A), f ∈ I ^ (n + 1) → D f ∈ I ^ n := by
  intro n
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem ?_ ?_
      · exact Ideal.mul_mem_right _ _ ha
      · have := ih a ha
        rw [pow_succ']
        exact Ideal.mul_mem_mul hb this
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy

lemma OMA.iter_pow_233605 {A : Type*} [CommRing A] [Algebra ℂ A] (I : Ideal A) :
    ∀ (xs : List (Derivation ℂ A A)) (n : ℕ) (f : A), f ∈ I ^ (n + xs.length) →
      iter xs f ∈ I ^ n := by
  intro xs
  induction xs with
  | nil => intro n f hf; simpa [iter] using hf
  | cons X xs ih =>
    intro n f hf
    simp only [iter, LinearMap.comp_apply]
    apply ih
    apply OMA.der_pow_233605 X I
    simp only [List.length_cons] at hf
    rwa [← add_assoc] at hf

theorem OMA.solution : type_of% @OMA.S_mo_233605.main := by
  intro A _ _ P e xs
  have hker : ∀ p, van (e p) xs.length ≤ LinearMap.ker ((e p).toLinearMap ∘ₗ iter xs) := by
    intro p f hf
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    have hf' : f ∈ (RingHom.ker (e p).toRingHom) ^ (1 + xs.length) := by
      rw [add_comm]; exact hf
    have := OMA.iter_pow_233605 (RingHom.ker (e p).toRingHom) xs 1 f hf'
    rw [pow_one, RingHom.mem_ker] at this
    exact this
  exact ⟨fun p => (van (e p) xs.length).liftQ _ (hker p), fun f p => rfl⟩
