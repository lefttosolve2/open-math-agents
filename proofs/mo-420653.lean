import OMAStatements.S_mo_420653

open OMA.S_mo_420653
open MvPolynomial

namespace OMA.P_mo_420653

variable {R : Type} [CommRing R] {n : ℕ}

lemma u_diag (i : Fin n) : uMat R n i i = 1 := by
  simp [uMat]

lemma v_diag (i : Fin n) : vMat R n i i = 1 := by
  simp [vMat]

lemma u_zero {i j : Fin n} (h : j < i) : uMat R n i j = 0 := by
  simp [uMat, not_lt_of_gt h, ne_of_gt h]

lemma v_zero {i j : Fin n} (h : i < j) : vMat R n i j = 0 := by
  simp [vMat, not_lt_of_gt h, ne_of_lt h]

lemma det_product : (uMat R n * vMat R n).det = 1 := by
  have hu : (uMat R n).IsUpperTriangular := by
    intro i j h
    exact u_zero h
  have hv : (vMat R n).IsLowerTriangular := by
    intro i j h
    exact v_zero h
  rw [Matrix.det_mul, Matrix.det_of_isUpperTriangular hu,
    Matrix.det_of_isLowerTriangular _ hv]
  simp [u_diag, v_diag]

lemma entries_mem (A : Subring (MvPolynomial (Idx n) R))
    (hprod : ∀ i j, (uMat R n * vMat R n) i j ∈ A) :
    ∀ (i j : Fin n), i < j → uMat R n i j ∈ A ∧ vMat R n j i ∈ A := by
  classical
  have hind : ∀ (d : ℕ) (i j : Fin n), n - j.val = d → i < j →
      uMat R n i j ∈ A ∧ vMat R n j i ∈ A := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i j hd hij
      have hterms : ∀ k : Fin n, k ≠ j →
          uMat R n i k * vMat R n k j ∈ A ∧
            uMat R n j k * vMat R n k i ∈ A := by
        intro k hne
        by_cases hjk : j < k
        · have hlt : n - k.val < d := by omega
          have hi := ih (n - k.val) hlt i k rfl (lt_trans hij hjk)
          have hj := ih (n - k.val) hlt j k rfl hjk
          exact ⟨A.mul_mem hi.1 hj.2, A.mul_mem hj.1 hi.2⟩
        · have hkj : k < j := lt_of_le_of_ne (le_of_not_gt hjk) hne
          rw [v_zero hkj, mul_zero, u_zero hkj, zero_mul]
          exact ⟨A.zero_mem, A.zero_mem⟩
      have hs₁ : (∑ k ∈ (Finset.univ.erase j), uMat R n i k * vMat R n k j) ∈ A :=
        A.sum_mem fun k hk => (hterms k (Finset.mem_erase.mp hk).1).1
      have hs₂ : (∑ k ∈ (Finset.univ.erase j), uMat R n j k * vMat R n k i) ∈ A :=
        A.sum_mem fun k hk => (hterms k (Finset.mem_erase.mp hk).1).2
      have ha := hprod i j
      have hb := hprod j i
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        v_diag, mul_one] at ha
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        u_diag, one_mul] at hb
      exact ⟨by simpa only [add_sub_cancel_right] using A.sub_mem ha hs₁,
        by simpa only [add_sub_cancel_right] using A.sub_mem hb hs₂⟩
  intro i j hij
  exact hind (n - j.val) i j rfl hij

end OMA.P_mo_420653

open OMA.P_mo_420653

theorem OMA.solution : type_of% @OMA.S_mo_420653.main := by
  classical
  intro R _ n S _ _ _
  constructor
  · let g : MvPolynomial (Fin n × Fin n) R →+* MvPolynomial (Idx n) R :=
      eval₂Hom C (fun p => (uMat R n * vMat R n) p.1 p.2)
    have hg : IsUnit (g (Matrix.det (Matrix.of fun i j : Fin n =>
        (X (i, j) : MvPolynomial (Fin n × Fin n) R)))) := by
      rw [g.map_det]
      have he : g.mapMatrix (Matrix.of fun i j : Fin n =>
          (X (i, j) : MvPolynomial (Fin n × Fin n) R)) = uMat R n * vMat R n := by
        apply Matrix.ext
        intro i j
        change g (X (i, j)) = _
        exact eval₂Hom_X' _ _ _
      rw [he, det_product]
      exact isUnit_one
    refine ⟨IsLocalization.Away.lift _ hg, ?_, ?_⟩
    · intro r
      rw [IsLocalization.Away.lift_eq]
      exact eval₂Hom_C _ _ _
    · intro i j
      rw [IsLocalization.Away.lift_eq]
      exact eval₂Hom_X' _ _ _
  · intro φ hC hX
    have hp : ∀ i j, (uMat R n * vMat R n) i j ∈ φ.range := by
      intro i j
      exact ⟨_, hX i j⟩
    have hv : ∀ k : Idx n, X k ∈ φ.range := by
      intro k
      rcases k with ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩
      · simpa only [uMat, dif_pos h] using (entries_mem φ.range hp i j h).1
      · simpa only [vMat, dif_pos h] using (entries_mem φ.range hp j i h).2
    have hall : Function.Surjective φ := by
      intro p
      change p ∈ φ.range
      induction p using MvPolynomial.induction_on with
      | C r => exact ⟨_, hC r⟩
      | add p q hp hq => exact φ.range.add_mem hp hq
      | mul_X p k hp => exact φ.range.mul_mem hp (hv k)
    exact ⟨hall, AlgebraicGeometry.IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom φ) hall⟩
