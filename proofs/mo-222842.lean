import OMAStatements.S_mo_222842

/-!
# MathOverflow 222842: the cubic data in a marked sextic

Every conjunct of `OMA.S_mo_222842.main` is proved.

* The bracket identities (projective covariance with weight `(pt-qs)^4`, the affine-chart
  coefficients, cyclic invariance, the reversal swap, the paired form's rotation/flip invariance,
  scaling weights, the projectivity-matrix form, the Hessian specialisation, and
  `qa*cr - cb*ca = delta^2`) are polynomial identities: unfold and `ring`.
* `unmarked` is invariant under relabelling by reindexing the product along `relabel σ`;
  its covariance follows from the triple covariance via `Finset.prod_mul_distrib` and `prod_const`.
* The raw fourth transvectant identity and the Hessian-of-a-cubic identity are proved by
  expanding the partial derivatives with the Leibniz rule (`Derivation.leibniz`, `pderiv_X`,
  `pderiv_C`) and normalising with `ring`.
* The matrix facts about `cycleMatrix` (trace, determinant, cube, eigenvectors, cyclic invariance,
  adjugate under reversal) are entrywise `ring` computations.
* `leftData`/`rightData` are invariant under `rho` and swapped by `tau` (direct computation).
* Galois descent: a ring hom commutes with `leftData`, `rightData` and `pairedPolynomial`; so each
  coefficient of `pairedPolynomial r`, each `leftData r j + rightData r j` and each
  `leftData r j * rightData r j` is fixed by `σ` and `τ`, hence (closure induction) by the whole
  Galois group, hence lies in `K` by `IsGalois.mem_range_algebraMap_iff_fixed`. The quadratic
  `x^2 - s x + t` then factors as `(x - L)(x - R)`.
-/

namespace OMA.S_mo_222842
open Matrix Biform

section W4
lemma w4c1 (R : Type*) [CommRing R] (p q s t : R) (a b c z w : R × R) :
    orient (act p q s t a) (act p q s t b) (act p q s t c)
      (act p q s t z) (act p q s t w) = (p*t-q*s)^4 * orient a b c z w := by
  simp only [orient, act, br]; ring

lemma w4c2 (R : Type*) [CommRing R] (a b c x y u v : R) :
    orient (a,1) (b,1) (c,1) (x,y) (u,v) =
      (a^2+b^2+c^2-a*b-b*c-c*a)*x*u +
      (3*a*b*c-a*b^2-a^2*c-b*c^2)*x*v +
      (3*a*b*c-a^2*b-a*c^2-b^2*c)*y*u +
      ((a*b+b*c+c*a)^2-3*(a+b+c)*a*b*c)*y*v := by
  simp only [orient, br]; ring

lemma w4c3 (R : Type*) [CommRing R] (a b c z w : R × R) :
    orient b c a z w = orient a b c z w := by
  simp only [orient, br]; ring

lemma w4c4 (R : Type*) [CommRing R] (a b c z w : R × R) :
    orient a c b z w = orient a b c w z := by
  simp only [orient, br]; ring

lemma w4c6 (R : Type*) [CommRing R] (i j k : R) (a b c z w : R × R) :
    orient (i • a) (j • b) (k • c) z w = (i*j*k)^2 * orient a b c z w := by
  simp only [orient, br, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma w4c7 (R : Type*) [CommRing R] (r : Fin 6 → R × R) (σ : Equiv.Perm (Fin 6)) (z w : R × R) :
    unmarked (r ∘ σ) z w = unmarked r z w := by
  unfold unmarked
  exact Fintype.prod_equiv (relabel σ) _ _ (fun e => rfl)

lemma w4c8 (R : Type*) [CommRing R] (r : Fin 6 → R × R) (p q s t : R) (z w : R × R) :
    unmarked (act p q s t ∘ r) (act p q s t z) (act p q s t w) =
      (p*t-q*s)^(4 * Fintype.card (Fin 3 ↪ Fin 6)) * unmarked r z w := by
  unfold unmarked
  simp only [Function.comp_apply, w4c1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_mul]

lemma w4c9 (R : Type*) [CommRing R] (a b c x y u v : R) :
    orient (a,1) (b,1) (c,1) (x,y) (u,v) =
      br (x,y) ((cycleMatrix a b c).mulVec ![u,v] 0,
        (cycleMatrix a b c).mulVec ![u,v] 1) := by
  simp [orient, br, cycleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, qa, ca, cb, cr]; ring

lemma w4c10 (R : Type*) [CommRing R] (a b c x y : R) :
    orient (a,1) (b,1) (c,1) (x,y) (x,y) = hess a b c x y := by
  simp only [orient, br, hess, qa, ca, cb, cr]; ring

lemma w4c11 (R : Type*) [CommRing R] (a b c : R) :
    qa a b c * cr a b c - cb a b c * ca a b c = (delta a b c)^2 := by
  simp only [qa, cr, cb, ca, delta]; ring

end W4

section W4B
lemma w4c14a (R:Type*) [CommRing R] (a b c:R) :
      (let M:=cycleMatrix a b c
       let D:=delta a b c
       ca a b c-cb a b c=D ∧ M.trace= -D ∧ M.det=D^2 ∧ M^3=D^3 • (1:Matrix (Fin 2) (Fin 2) R) ∧
       M.mulVec ![a,1]=((a-b)*(a-c)^2) • ![b,1] ∧
       M.mulVec ![b,1]=((b-c)*(b-a)^2) • ![c,1] ∧
       M.mulVec ![c,1]=((c-a)*(c-b)^2) • ![a,1] ∧
       cycleMatrix b c a=M ∧ cycleMatrix a c b= -M.adjugate) := by
  intro M D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [D, ca, cb, delta]; ring
  · simp only [M, D, cycleMatrix, Matrix.trace_fin_two_of, ca, cb, delta]; ring
  · simp only [M, D, cycleMatrix, Matrix.det_fin_two_of, ca, cb, qa, cr, delta]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, D, cycleMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ca, cb, qa, cr, delta] <;> ring
  · ext i; fin_cases i <;> simp [M, cycleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ca, cb, qa, cr] <;> ring
  · ext i; fin_cases i <;> simp [M, cycleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ca, cb, qa, cr] <;> ring
  · ext i; fin_cases i <;> simp [M, cycleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ca, cb, qa, cr] <;> ring
  · simp only [M, cycleMatrix, ca, cb, qa, cr]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp only [M, cycleMatrix, Matrix.adjugate_fin_two_of]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ca, cb, qa, cr] <;> ring

lemma w4c14b (R:Type*) [CommRing R] (a b c:R) :
      (let g:=cubicForm a b c
       let d₀:=MvPolynomial.pderiv (R:=R) (0:Fin 2)
       let d₁:=MvPolynomial.pderiv (R:=R) (1:Fin 2)
       d₀ (d₀ g)*d₁ (d₁ g)-(d₀ (d₁ g))^2 =
         -4*hess (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) (MvPolynomial.X 0) (MvPolynomial.X 1)) := by
  intro g d₀ d₁
  simp only [g, d₀, d₁, cubicForm, cubic, hess, qa, ca, cb, cr, Derivation.leibniz, map_sub, map_mul,
    MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, smul_eq_mul, Pi.single_apply]
  simp
  ring
end W4B

section W4C
set_option maxHeartbeats 4000000 in
lemma w4c13 (R : Type*) [CommRing R] (k a b c d e f : R) :
      rawFourth (MvPolynomial.C k*cubicForm a b c*cubicForm d e f) =
      576*(MvPolynomial.C k)^2*splitHess (MvPolynomial.C a) (MvPolynomial.C b)
        (MvPolynomial.C c) (MvPolynomial.C d) (MvPolynomial.C e) (MvPolynomial.C f)
        (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  simp only [rawFourth, cubicForm, cubic, splitHess, hess, qa, ca, cb, cr, Derivation.leibniz, map_sub,
    MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, smul_eq_mul, Pi.single_apply]
  simp
  ring
end W4C

section W4D
lemma w4c15 (R:Type*) [CommRing R] (r:Fin 6→R) : leftData (rho r)=leftData r ∧ rightData (rho r)=rightData r ∧
      leftData (tau r)=rightData r ∧ rightData (tau r)=leftData r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext j; fin_cases j) <;>
    simp [leftData, rightData, rho, tau, odd, even, ca, cb, qa, cr] <;> ring

lemma w4c5 (R : Type*) [CommRing R] (r : Fin 6 → R × R) (z w : R × R) :
    paired (rotate r) z w = paired r z w ∧ paired (Biform.flip r) z w = paired r z w := by
  constructor
  · simp [paired, rotate, orient, br]; ring
  · simp [paired, Biform.flip, orient, br]; ring

lemma w4fix {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (σ τ : E ≃ₐ[K] E) (gen : Subgroup.closure ({σ,τ} : Set (E ≃ₐ[K] E)) = ⊤) (x : E)
    (h1 : σ x = x) (h2 : τ x = x) : ∃ c : K, algebraMap K E c = x := by
  have hall : ∀ g : E ≃ₐ[K] E, g x = x := by
    intro g
    have hg : g ∈ Subgroup.closure ({σ,τ} : Set (E ≃ₐ[K] E)) := gen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact h1
      · exact h2
    | one => rfl
    | mul u v _ _ hu hv => rw [AlgEquiv.mul_apply, hv, hu]
    | inv u _ hu => rw [AlgEquiv.aut_inv]; exact (AlgEquiv.symm_apply_eq u).mpr hu.symm
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).mpr hall

lemma w4mapL {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) (r : Fin 6 → A) (j : Fin 4) :
    φ (leftData r j) = leftData (fun i => φ (r i)) j ∧ φ (rightData r j) = rightData (fun i => φ (r i)) j := by
  constructor <;> fin_cases j <;> simp [leftData, rightData, odd, even, ca, cb, qa, cr, map_ofNat]

lemma w4c16 (K E:Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
      (σ τ:E≃ₐ[K]E) (r:Fin 6→E) : Subgroup.closure ({σ,τ}:Set (E≃ₐ[K]E))=⊤ →
      (∀i,σ (r i)=rho r i) → (∀i,τ (r i)=tau r i) → ∀j:Fin 4,∃s t:K,
        algebraMap K E s=leftData r j+rightData r j ∧
        algebraMap K E t=leftData r j*rightData r j ∧
        ∀x:E,x=leftData r j ∨ x=rightData r j →
          x^2-algebraMap K E s*x+algebraMap K E t=0 := by
  intro gen hr ht j
  have hσ : (fun i => σ (r i)) = rho r := funext hr
  have hτ : (fun i => τ (r i)) = tau r := funext ht
  have L1 : σ (leftData r j) = leftData r j := by rw [(w4mapL σ r j).1, hσ, (w4c15 E r).1]
  have R1 : σ (rightData r j) = rightData r j := by rw [(w4mapL σ r j).2, hσ, (w4c15 E r).2.1]
  have L2 : τ (leftData r j) = rightData r j := by rw [(w4mapL τ r j).1, hτ, (w4c15 E r).2.2.1]
  have R2 : τ (rightData r j) = leftData r j := by rw [(w4mapL τ r j).2, hτ, (w4c15 E r).2.2.2]
  obtain ⟨s, hs⟩ := w4fix σ τ gen (leftData r j + rightData r j)
    (by rw [map_add, L1, R1]) (by rw [map_add, L2, R2, add_comm])
  obtain ⟨t, htt⟩ := w4fix σ τ gen (leftData r j * rightData r j)
    (by rw [map_mul, L1, R1]) (by rw [map_mul, L2, R2, mul_comm])
  refine ⟨s, t, hs, htt, ?_⟩
  rintro x (rfl | rfl) <;> rw [hs, htt] <;> ring

lemma w4pp {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (r : Fin 6 → A) :
    MvPolynomial.map f (pairedPolynomial r) = pairedPolynomial (fun i => f (r i)) := by
  simp [pairedPolynomial, paired, orient, br]

lemma w4c12 (K E : Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (σ τ : E ≃ₐ[K] E) (r : Fin 6 → E) (gen : Subgroup.closure ({σ,τ} : Set (E ≃ₐ[K] E)) = ⊤)
    (hr : ∀ i, σ (r i) = rho r i) (ht : ∀ i, τ (r i) = tau r i) (n : Fin 4 →₀ ℕ) :
    ∃ c : K, algebraMap K E c = (pairedPolynomial r).coeff n := by
  have hrot : pairedPolynomial (rho r) = pairedPolynomial r := by
    have e : (fun i => ((MvPolynomial.C (rho r i) : MvPolynomial (Fin 4) E), (1 : MvPolynomial (Fin 4) E))) =
        rotate (fun i => (MvPolynomial.C (r i), 1)) := by
      funext i; fin_cases i <;> rfl
    simp only [pairedPolynomial]; rw [e, (w4c5 _ _ _ _).1]
  have hflip : pairedPolynomial (tau r) = pairedPolynomial r := by
    have e : (fun i => ((MvPolynomial.C (tau r i) : MvPolynomial (Fin 4) E), (1 : MvPolynomial (Fin 4) E))) =
        Biform.flip (fun i => (MvPolynomial.C (r i), 1)) := by
      funext i; fin_cases i <;> rfl
    simp only [pairedPolynomial]; rw [e, (w4c5 _ _ _ _).2]
  apply w4fix σ τ gen
  · have h := MvPolynomial.coeff_map (σ : E →+* E) (pairedPolynomial r) n
    rw [w4pp] at h
    have hσ : (fun i => (σ : E →+* E) (r i)) = rho r := funext hr
    rw [hσ, hrot] at h
    exact h.symm
  · have h := MvPolynomial.coeff_map (τ : E →+* E) (pairedPolynomial r) n
    rw [w4pp] at h
    have hτ : (fun i => (τ : E →+* E) (r i)) = tau r := funext ht
    rw [hτ, hflip] at h
    exact h.symm
end W4D

end OMA.S_mo_222842

theorem OMA.solution : type_of% @OMA.S_mo_222842.main := by
  refine ⟨OMA.S_mo_222842.w4c1, OMA.S_mo_222842.w4c2, OMA.S_mo_222842.w4c3,
    OMA.S_mo_222842.w4c4, OMA.S_mo_222842.w4c5, OMA.S_mo_222842.w4c6, OMA.S_mo_222842.w4c7,
    OMA.S_mo_222842.w4c8, OMA.S_mo_222842.w4c9, OMA.S_mo_222842.w4c10, OMA.S_mo_222842.w4c11,
    OMA.S_mo_222842.w4c12, OMA.S_mo_222842.w4c13, ?_, OMA.S_mo_222842.w4c15,
    OMA.S_mo_222842.w4c16⟩
  intro R _ a b c
  exact ⟨OMA.S_mo_222842.w4c14a R a b c, OMA.S_mo_222842.w4c14b R a b c⟩
