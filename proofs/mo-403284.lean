import OMAStatements.S_mo_403284
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  obtain ⟨x, hx⟩ : ∃ x : Fin n → K, eval x f ≠ eval (fun _ => 0) f := by
    by_contra hcon
    push_neg at hcon
    exact hf (eval (fun _ => 0) f) (MvPolynomial.funext (fun y => by rw [hcon y]; simp))
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have key : ∀ g : MvPolynomial (Fin n) K,
      map (algebraMap K (AlgebraicClosure K))
        (eval₂Hom C (fun i => C (x i) * X i0 ^ 2) g) =
      Polynomial.aeval (X i0 ^ 2 : MvPolynomial (Fin n) (AlgebraicClosure K))
        ((eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X) g).map
          (algebraMap K (AlgebraicClosure K))) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, Polynomial.map_mul, hp]
      simp
  have hG : ∀ (g : MvPolynomial (Fin n) K) (t : K), Polynomial.eval t
      (eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X) g) =
      eval (fun i => x i * t) g := by
    intro g t
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, Polynomial.eval_mul, hp]
      simp
  obtain ⟨G, hGdef⟩ : ∃ G : Polynomial K,
      G = eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X) f := ⟨_, rfl⟩
  have hneq : (G.map (algebraMap K (AlgebraicClosure K))).eval 0 ≠
      (G.map (algebraMap K (AlgebraicClosure K))).eval 1 := by
    rw [Polynomial.eval_zero_map, Polynomial.eval_one_map, hGdef, hG f 0, hG f 1]
    simp only [mul_zero, mul_one]
    intro h
    exact hx ((algebraMap K (AlgebraicClosure K)).injective h).symm
  have hdeg : (G.map (algebraMap K (AlgebraicClosure K))).degree ≠ 0 := by
    intro h
    apply hneq
    rw [Polynomial.eq_C_of_degree_eq_zero h]
    simp
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r (n := 2) (by norm_num)
  have E : ∀ y : AlgebraicClosure K, eval (fun _ => y)
      (Polynomial.aeval (X i0 ^ 2 : MvPolynomial (Fin n) (AlgebraicClosure K))
        (G.map (algebraMap K (AlgebraicClosure K)))) =
      Polynomial.eval (y ^ 2) (G.map (algebraMap K (AlgebraicClosure K))) := by
    intro y
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
      map_sum]
  refine ⟨fun i => C (x i) * X i0 ^ 2, ?_⟩
  intro v
  have hv1 : v = Polynomial.aeval (X i0 ^ 2 : MvPolynomial (Fin n) (AlgebraicClosure K))
      (G.map (algebraMap K (AlgebraicClosure K))) := by rw [hGdef]; exact key f
  clear_value v
  have hv2 : v = (X i0 - C s) * ((X i0 + C s) *
      Polynomial.aeval (X i0 ^ 2 : MvPolynomial (Fin n) (AlgebraicClosure K)) Q) := by
    rw [hv1, hQ, map_mul, ← hs]
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_pow]
    ring
  have hu1 : ¬ IsUnit (X i0 - C s : MvPolynomial (Fin n) (AlgebraicClosure K)) := by
    intro h
    have h2 := h.map (eval (fun _ : Fin n => s))
    simp at h2
  have hu2 : ¬ IsUnit ((X i0 + C s) * Polynomial.aeval
      (X i0 ^ 2 : MvPolynomial (Fin n) (AlgebraicClosure K)) Q) := by
    intro h
    have h2 := (isUnit_of_mul_isUnit_left h).map (eval (fun _ : Fin n => -s))
    simp at h2
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hneq
    have e0 := E 0
    have e1 := E 1
    rw [← hv1, h0] at e0 e1
    simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow]
      at e0 e1
    rw [← e0, ← e1]
  · rw [hv2]
    intro h
    exact hu1 (isUnit_of_mul_isUnit_left h)
  · intro hirr
    rcases hirr.isUnit_or_isUnit hv2 with h | h
    · exact hu1 h
    · exact hu2 h
