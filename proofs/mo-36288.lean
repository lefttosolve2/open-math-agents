import OMAStatements.S_mo_36288

-- Problem: nilpotent matrices over polynomial rings
-- Upstream: formal-conjectures statements/mo-36288.lean:0 (declaration OMA.S_mo_36288.main)
-- Credit: @thijsmissiaen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA

open OMA.S_mo_36288 Polynomial

private lemma part1 (n m : ℕ) (A B : Mat m (CoeffRing n)) :
    IsConj A B ↔ Nonempty (MatrixModule A ≃ₗ[Polynomial (CoeffRing n)] MatrixModule B) := by
  let R := CoeffRing n
  constructor
  · rintro ⟨c, hc⟩
    have hc' : (↑c : Mat m R) * A = B * (↑c : Mat m R) := hc.eq
    let eR : (Fin m → R) ≃ₗ[R] (Fin m → R) :=
      { toLinearMap := Matrix.toLinAlgEquiv' (↑c : Mat m R)
        invFun := Matrix.toLinAlgEquiv' (↑c⁻¹ : Mat m R)
        left_inv := fun v => by
          change (Matrix.toLinAlgEquiv' (↑c⁻¹ : Mat m R) * Matrix.toLinAlgEquiv' (↑c : Mat m R)) v = v
          rw [← map_mul, Units.inv_mul, map_one]
          rfl
        right_inv := fun v => by
          change (Matrix.toLinAlgEquiv' (↑c : Mat m R) * Matrix.toLinAlgEquiv' (↑c⁻¹ : Mat m R)) v = v
          rw [← map_mul, Units.mul_inv, map_one]
          rfl }
    let f : (Fin m → R) ≃ₗ[R] MatrixModule B :=
      eR.trans (Module.AEval'.of (Matrix.toLinAlgEquiv' B))
    refine ⟨LinearEquiv.ofAEval (Matrix.toLinAlgEquiv' A) f ?_⟩
    intro v
    change Module.AEval'.of (Matrix.toLinAlgEquiv' B)
        ((Matrix.toLinAlgEquiv' (↑c : Mat m R) * Matrix.toLinAlgEquiv' A) v) =
      (X : R[X]) • Module.AEval'.of (Matrix.toLinAlgEquiv' B)
        (Matrix.toLinAlgEquiv' (↑c : Mat m R) v)
    rw [← map_mul, hc', map_mul, Module.AEval'.X_smul_of]
    rfl
  · rintro ⟨e⟩
    let e₀ : (Fin m → R) ≃ₗ[R] (Fin m → R) :=
      (Module.AEval'.of (Matrix.toLinAlgEquiv' A)).trans
        ((e.restrictScalars R).trans (Module.AEval'.of (Matrix.toLinAlgEquiv' B)).symm)
    let P : Mat m R := Matrix.toLinAlgEquiv'.symm e₀.toLinearMap
    let Q : Mat m R := Matrix.toLinAlgEquiv'.symm e₀.symm.toLinearMap
    have hPQ : P * Q = 1 := by
      apply Matrix.toLinAlgEquiv'.injective
      rw [map_mul, map_one]
      simp only [P, Q, AlgEquiv.apply_symm_apply]
      exact LinearMap.ext fun v => e₀.apply_symm_apply v
    have hQP : Q * P = 1 := by
      apply Matrix.toLinAlgEquiv'.injective
      rw [map_mul, map_one]
      simp only [P, Q, AlgEquiv.apply_symm_apply]
      exact LinearMap.ext fun v => e₀.symm_apply_apply v
    refine ⟨⟨P, Q, hPQ, hQP⟩, ?_⟩
    show P * A = B * P
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_mul]
    simp only [P, AlgEquiv.apply_symm_apply]
    refine LinearMap.ext fun v => ?_
    change e₀ (Matrix.toLinAlgEquiv' A v) = Matrix.toLinAlgEquiv' B (e₀ v)
    simp only [e₀, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← Module.AEval'.X_smul_of, map_smul, Module.AEval'.of_symm_X_smul]

private lemma part2 (n m : ℕ) (M : Type*) [AddCommGroup M] [Module (CoeffRing n) M]
    [Module (Polynomial (CoeffRing n)) M]
    [IsScalarTower (CoeffRing n) (Polynomial (CoeffRing n)) M] :
    (∃ A : Mat m (CoeffRing n), IsNilpotent A ∧
      Nonempty (MatrixModule A ≃ₗ[Polynomial (CoeffRing n)] M)) ↔
    Nonempty ((Fin m → CoeffRing n) ≃ₗ[CoeffRing n] M) ∧
      (X ^ m : Polynomial (CoeffRing n)) ∈ Module.annihilator (Polynomial (CoeffRing n)) M := by
  let R := CoeffRing n
  constructor
  · rintro ⟨A, hNil, ⟨e⟩⟩
    refine ⟨⟨(Module.AEval'.of (Matrix.toLinAlgEquiv' A)).trans (e.restrictScalars R)⟩, ?_⟩
    let φ : Module.End R (Fin m → R) := Matrix.toLinAlgEquiv' A
    have hNilφ : IsNilpotent φ := hNil.map Matrix.toLinAlgEquiv'
    have hcp : φ.charpoly = X ^ m := by
      have h := hNilφ.charpoly_eq_X_pow_finrank
      rwa [Module.finrank_fin_fun] at h
    have hpow : φ ^ m = 0 := by
      simpa only [hcp, map_pow, aeval_X] using φ.aeval_self_charpoly
    rw [Module.mem_annihilator]
    intro x
    let v : Fin m → R := (Module.AEval'.of φ).symm (e.symm x)
    have hx : x = e (Module.AEval'.of φ v) := by
      simp [v]
    rw [hx, ← map_smul, Module.AEval'.X_pow_smul_of, hpow, zero_smul, map_zero, map_zero]
  · rintro ⟨⟨e⟩, hAnn⟩
    let ψ : M →ₗ[R] M :=
      { toFun := fun x => (X : R[X]) • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun r x => by
          simp only [RingHom.id_apply]
          rw [← algebraMap_smul R[X] r x, ← mul_smul, mul_comm, mul_smul, algebraMap_smul] }
    let φ : Module.End R (Fin m → R) := e.symm.toLinearMap.comp (ψ.comp e.toLinearMap)
    let A : Mat m R := Matrix.toLinAlgEquiv'.symm φ
    have hAφ : Matrix.toLinAlgEquiv' A = φ := Matrix.toLinAlgEquiv'.apply_symm_apply φ
    have hpow : ∀ k : ℕ, ∀ v : Fin m → R, (φ ^ k) v = e.symm ((X ^ k : R[X]) • e v) := by
      intro k
      induction k with
      | zero =>
        intro v
        simp
      | succ k ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, ih]
        simp only [φ, ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_mk,
          AddHom.coe_mk, LinearEquiv.apply_symm_apply]
        rw [← mul_smul, ← pow_succ']
    have hφm : φ ^ m = 0 := by
      refine LinearMap.ext fun v => ?_
      rw [hpow m v, Module.mem_annihilator.mp hAnn (e v), map_zero]
      rfl
    refine ⟨A, ?_, ?_⟩
    · refine ⟨m, ?_⟩
      apply Matrix.toLinAlgEquiv'.injective
      rw [map_pow, map_zero, hAφ, hφm]
    · refine ⟨LinearEquiv.ofAEval (Matrix.toLinAlgEquiv' A) e ?_⟩
      intro v
      change e (Matrix.toLinAlgEquiv' A v) = (X : R[X]) • e v
      rw [hAφ]
      simp [φ, ψ]

private lemma coeff_single_mul_pencil_entry {S : Type*} [CommRing S]
    (t : Fin 2) (p : MvPolynomial (Fin 2) S) (a b : S) :
    MvPolynomial.coeff (Finsupp.single t 1)
        (p * (MvPolynomial.X 0 * MvPolynomial.C a + MvPolynomial.X 1 * MvPolynomial.C b)) =
      MvPolynomial.coeff 0 p * (if t = 0 then a else b) := by
  have h1 : ∀ (s : Fin 2) (c : S),
      MvPolynomial.coeff (Finsupp.single t 1) (p * (MvPolynomial.X s * MvPolynomial.C c)) =
        if s = t then MvPolynomial.coeff 0 p * c else 0 := by
    intro s c
    rw [show p * (MvPolynomial.X s * MvPolynomial.C c) = MvPolynomial.C c * (p * MvPolynomial.X s) by ring]
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul_X']
    by_cases hst : s = t
    · subst hst
      have hmem : s ∈ (Finsupp.single s 1).support := by simp
      rw [if_pos hmem, if_pos rfl, tsub_self, mul_comm]
    · have hmem : s ∉ (Finsupp.single t 1).support := by
        simp [hst]
      rw [if_neg hmem, if_neg hst, mul_zero]
  rw [mul_add, MvPolynomial.coeff_add, h1 0 a, h1 1 b]
  fin_cases t <;> simp

private lemma part3 (S : Type*) [CommRing S] (m : ℕ) (A B : Mat m S) :
    (Commute A B → IsNilpotent A → IsNilpotent B → IsNilpotent (pencil A B)) ∧
    ∀ A' B' : Mat m S, IsConj (pencil A B) (pencil A' B') ↔
      ∃ g : (Mat m S)ˣ, SemiconjBy (↑g) A A' ∧ SemiconjBy (↑g) B B' := by
  let T := MvPolynomial (Fin 2) S
  let Φ : Mat m S →+* Mat m T := (MvPolynomial.C (σ := Fin 2) (R := S)).mapMatrix
  constructor
  · intro hComm hA hB
    have hComm' : Commute (MvPolynomial.X (R := S) (0 : Fin 2) • Φ A)
        (MvPolynomial.X (R := S) (1 : Fin 2) • Φ B) := by
      show (MvPolynomial.X (R := S) (0 : Fin 2) • Φ A) * (MvPolynomial.X (R := S) (1 : Fin 2) • Φ B) =
        (MvPolynomial.X (R := S) (1 : Fin 2) • Φ B) * (MvPolynomial.X (R := S) (0 : Fin 2) • Φ A)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (MvPolynomial.X (0 : Fin 2)),
        ← map_mul, hComm.eq, map_mul]
    have hA' : IsNilpotent (MvPolynomial.X (R := S) (0 : Fin 2) • Φ A) := by
      obtain ⟨k, hk⟩ := hA
      exact ⟨k, by rw [_root_.smul_pow, ← map_pow, hk, map_zero, smul_zero]⟩
    have hB' : IsNilpotent (MvPolynomial.X (R := S) (1 : Fin 2) • Φ B) := by
      obtain ⟨k, hk⟩ := hB
      exact ⟨k, by rw [_root_.smul_pow, ← map_pow, hk, map_zero, smul_zero]⟩
    exact hComm'.isNilpotent_add hA' hB'
  · intro A' B'
    constructor
    · rintro ⟨G, hG⟩
      let Ψ : Mat m T →+* Mat m S := (MvPolynomial.constantCoeff (σ := Fin 2) (R := S)).mapMatrix
      let g : (Mat m S)ˣ := Units.map Ψ.toMonoidHom G
      refine ⟨g, ?_, ?_⟩
      · show (↑g : Mat m S) * A = A' * (↑g : Mat m S)
        ext i j
        have hij := congr_arg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1))
          (congr_fun (congr_fun hG.eq i) j)
        simp only [Matrix.mul_apply, MvPolynomial.coeff_sum] at hij ⊢
        have hlhs : ∀ k : Fin m,
            MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1) ((↑G : Mat m T) i k * pencil A B k j) =
              (↑g : Mat m S) i k * A k j := by
          intro k
          have hp : pencil A B k j =
              MvPolynomial.X 0 * MvPolynomial.C (A k j) + MvPolynomial.X 1 * MvPolynomial.C (B k j) := by
            simp [pencil]
          rw [hp, coeff_single_mul_pencil_entry 0]
          simp [g, Ψ, MvPolynomial.constantCoeff_eq]
        have hrhs : ∀ k : Fin m,
            MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1) (pencil A' B' i k * (↑G : Mat m T) k j) =
              A' i k * (↑g : Mat m S) k j := by
          intro k
          have hp : pencil A' B' i k =
              MvPolynomial.X 0 * MvPolynomial.C (A' i k) + MvPolynomial.X 1 * MvPolynomial.C (B' i k) := by
            simp [pencil]
          rw [hp, mul_comm, coeff_single_mul_pencil_entry 0]
          simp [g, Ψ, MvPolynomial.constantCoeff_eq, mul_comm]
        simpa only [hlhs, hrhs] using hij
      · show (↑g : Mat m S) * B = B' * (↑g : Mat m S)
        ext i j
        have hij := congr_arg (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1))
          (congr_fun (congr_fun hG.eq i) j)
        simp only [Matrix.mul_apply, MvPolynomial.coeff_sum] at hij ⊢
        have hlhs : ∀ k : Fin m,
            MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1) ((↑G : Mat m T) i k * pencil A B k j) =
              (↑g : Mat m S) i k * B k j := by
          intro k
          have hp : pencil A B k j =
              MvPolynomial.X 0 * MvPolynomial.C (A k j) + MvPolynomial.X 1 * MvPolynomial.C (B k j) := by
            simp [pencil]
          rw [hp, coeff_single_mul_pencil_entry 1]
          simp [g, Ψ, MvPolynomial.constantCoeff_eq]
        have hrhs : ∀ k : Fin m,
            MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1) (pencil A' B' i k * (↑G : Mat m T) k j) =
              B' i k * (↑g : Mat m S) k j := by
          intro k
          have hp : pencil A' B' i k =
              MvPolynomial.X 0 * MvPolynomial.C (A' i k) + MvPolynomial.X 1 * MvPolynomial.C (B' i k) := by
            simp [pencil]
          rw [hp, mul_comm, coeff_single_mul_pencil_entry 1]
          simp [g, Ψ, MvPolynomial.constantCoeff_eq, mul_comm]
        simpa only [hlhs, hrhs] using hij
    · rintro ⟨g, hA, hB⟩
      refine ⟨Units.map Φ.toMonoidHom g, ?_⟩
      show Φ (↑g : Mat m S) * pencil A B = pencil A' B' * Φ (↑g : Mat m S)
      dsimp only [pencil]
      rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
      change MvPolynomial.X (R := S) (0 : Fin 2) • (Φ (↑g : Mat m S) * Φ A) +
          MvPolynomial.X (R := S) (1 : Fin 2) • (Φ (↑g : Mat m S) * Φ B) =
        MvPolynomial.X (R := S) (0 : Fin 2) • (Φ A' * Φ (↑g : Mat m S)) +
          MvPolynomial.X (R := S) (1 : Fin 2) • (Φ B' * Φ (↑g : Mat m S))
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hA.eq, hB.eq]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_36288.main :=
  ⟨OMA.part1, OMA.part2, OMA.part3⟩
