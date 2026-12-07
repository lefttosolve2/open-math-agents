import OMAStatements.S_mo_233605

open OMA.S_mo_233605 in
lemma OMA.S_mo_233605.deriv_pow_mem {A : Type*} [CommRing A] [Algebra ℂ A]
    (I : Ideal A) (X : Derivation ℂ A A) :
    ∀ (n : ℕ) (a : A), a ∈ I ^ (n + 1) → X a ∈ I ^ n := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro m hm b hb
      rw [Derivation.leibniz]
      refine Ideal.add_mem _ ?_ ?_
      · rw [smul_eq_mul]
        exact Ideal.mul_mem_right _ _ hm
      · rw [smul_eq_mul, pow_succ, mul_comm b]
        exact Ideal.mul_mem_mul (ih m hm) hb
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

open OMA.S_mo_233605 in
lemma OMA.S_mo_233605.iter_mem {A : Type*} [CommRing A] [Algebra ℂ A]
    (I : Ideal A) :
    ∀ (xs : List (Derivation ℂ A A)) (f : A), f ∈ I ^ (xs.length + 1) → iter xs f ∈ I := by
  intro xs
  induction xs with
  | nil => intro f hf; simpa [iter] using hf
  | cons X xs ih =>
    intro f hf
    exact ih _ (OMA.S_mo_233605.deriv_pow_mem I X _ f hf)

theorem OMA.solution : type_of% @OMA.S_mo_233605.main := by
  intro A _ _ P e xs
  have key : ∀ p : P, OMA.S_mo_233605.van (e p) xs.length ≤
      LinearMap.ker ((e p).toLinearMap.comp (OMA.S_mo_233605.iter xs)) := by
    intro p f hf
    have h := OMA.S_mo_233605.iter_mem (RingHom.ker (e p).toRingHom) xs f hf
    rw [LinearMap.mem_ker]
    exact h
  refine ⟨fun p => Submodule.liftQ _ _ (key p), ?_⟩
  intro f p
  rfl
