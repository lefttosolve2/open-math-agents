import OMAStatements.S_mo_420653

open OMA.S_mo_420653 MvPolynomial

namespace MO420653

lemma sum_pivot {n : ℕ} {A : Type} [CommRing A] (f : Fin n → A) (p : Fin n)
    (h : ∀ k, k < p → f k = 0) :
    ∑ k, f k = f p + ∑ k ∈ Finset.univ.filter (fun k => p < k), f k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => p < k), add_comm]
  congr 1
  rw [Finset.sum_eq_single p]
  · intro b hb hbp
    apply h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb
    exact lt_of_le_of_ne hb hbp
  · intro hp
    exact absurd (by simp) hp

lemma key {R : Type} [CommRing R] {n : ℕ} (T : Subalgebra R (MvPolynomial (Idx n) R))
    (hg : ∀ i j, (uMat R n * vMat R n) i j ∈ T) :
    ∀ i j, uMat R n i j ∈ T ∧ vMat R n i j ∈ T := by
  have main : ∀ d : ℕ, ∀ i j : Fin n, n - max (i : ℕ) j = d →
      uMat R n i j ∈ T ∧ vMat R n i j ∈ T := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i j hd
      have IH : ∀ i' j' : Fin n, max (i : ℕ) j < max (i' : ℕ) j' →
          uMat R n i' j' ∈ T ∧ vMat R n i' j' ∈ T := by
        intro i' j' h
        refine ih (n - max (i' : ℕ) j') ?_ i' j' rfl
        have := i'.isLt
        have := j'.isLt
        omega
      rcases lt_trichotomy i j with hij | hij | hij
      · have hv : vMat R n i j = 0 := by
          simp [vMat, not_lt.mpr hij.le, hij.ne]
        refine ⟨?_, hv ▸ T.zero_mem⟩
        have hs := sum_pivot (fun k => uMat R n i k * vMat R n k j) j (by
          intro k hk
          have : vMat R n k j = 0 := by simp [vMat, not_lt.mpr hk.le, hk.ne]
          simp [this])
        have e : uMat R n i j = (uMat R n * vMat R n) i j -
            ∑ k ∈ Finset.univ.filter (fun k => j < k), uMat R n i k * vMat R n k j := by
          rw [Matrix.mul_apply, hs]
          simp [vMat]
        rw [e]
        refine T.sub_mem (hg i j) (T.sum_mem fun k hk => T.mul_mem ?_ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (IH i k (by simp only [Fin.lt_def] at hk hij ⊢; omega)).1
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (IH k j (by simp only [Fin.lt_def] at hk hij ⊢; omega)).2
      · subst hij
        simp [uMat, vMat, T.one_mem]
      · have hu : uMat R n i j = 0 := by
          simp [uMat, not_lt.mpr hij.le, hij.ne']
        refine ⟨hu ▸ T.zero_mem, ?_⟩
        have hs := sum_pivot (fun k => uMat R n i k * vMat R n k j) i (by
          intro k hk
          have : uMat R n i k = 0 := by simp [uMat, not_lt.mpr hk.le, hk.ne']
          simp [this])
        have e : vMat R n i j = (uMat R n * vMat R n) i j -
            ∑ k ∈ Finset.univ.filter (fun k => i < k), uMat R n i k * vMat R n k j := by
          rw [Matrix.mul_apply, hs]
          simp [uMat]
        rw [e]
        refine T.sub_mem (hg i j) (T.sum_mem fun k hk => T.mul_mem ?_ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (IH i k (by simp only [Fin.lt_def] at hk hij ⊢; omega)).1
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (IH k j (by simp only [Fin.lt_def] at hk hij ⊢; omega)).2
  intro i j
  exact main _ i j rfl

lemma psi_surj {R : Type} [CommRing R] {n : ℕ} :
    Function.Surjective (MvPolynomial.aeval (R := R)
      (fun p : Fin n × Fin n => (uMat R n * vMat R n) p.1 p.2)) := by
  set ψ := MvPolynomial.aeval (R := R) (fun p : Fin n × Fin n => (uMat R n * vMat R n) p.1 p.2)
  have hk := key ψ.range (fun i j => ⟨X (i, j), by simp [ψ]⟩)
  have hX : ∀ x : Idx n, (X x : MvPolynomial (Idx n) R) ∈ ψ.range := by
    rintro (⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩)
    · have := (hk i j).1
      simpa [uMat, h] using this
    · have := (hk i j).2
      simpa [vMat, h] using this
  intro y
  have : y ∈ ψ.range := by
    induction y using MvPolynomial.induction_on with
    | C a => exact ψ.range.algebraMap_mem a
    | add p q hp hq => exact ψ.range.add_mem hp hq
    | mul_X p x hp => exact ψ.range.mul_mem hp (hX x)
  exact this

lemma det_uv {R : Type} [CommRing R] {n : ℕ} :
    Matrix.det (uMat R n * vMat R n) = 1 := by
  rw [Matrix.det_mul]
  have hu : (uMat R n).IsUpperTriangular := by
    intro i j h
    have h' : j < i := h
    simp [uMat, not_lt.mpr h'.le, h'.ne']
  have hv : (vMat R n).IsLowerTriangular := by
    intro i j h
    have h' : i < j := h
    simp [vMat, not_lt.mpr h'.le, h'.ne]
  rw [Matrix.det_of_isUpperTriangular hu, Matrix.det_of_isLowerTriangular _ hv]
  simp [uMat, vMat]

end MO420653

theorem OMA.solution : type_of% @OMA.S_mo_420653.main := by
  intro R _ n S _ _ _
  set g : Matrix (Fin n) (Fin n) (MvPolynomial (Idx n) R) := uMat R n * vMat R n with hgdef
  set ψ : MvPolynomial (Fin n × Fin n) R →+* MvPolynomial (Idx n) R :=
    (MvPolynomial.aeval (R := R) (fun p : Fin n × Fin n => g p.1 p.2)).toRingHom with hψ
  have hψX : ∀ i j, ψ (X (i, j)) = g i j := by intro i j; simp [hψ]
  have hψC : ∀ r : R, ψ (C r) = C r := by intro r; simp [hψ]
  have hunit : IsUnit (ψ (Matrix.det (Matrix.of fun i j : Fin n =>
      (X (i, j) : MvPolynomial (Fin n × Fin n) R)))) := by
    rw [RingHom.map_det]
    have : ψ.mapMatrix (Matrix.of fun i j : Fin n =>
        (X (i, j) : MvPolynomial (Fin n × Fin n) R)) = g := by
      ext i j; simp [hψX]
    rw [this, hgdef, MO420653.det_uv]
    exact isUnit_one
  have hsurj : Function.Surjective ψ := MO420653.psi_surj
  refine ⟨⟨IsLocalization.Away.lift _ hunit, ?_, ?_⟩, ?_⟩
  · intro r
    rw [IsLocalization.Away.lift_eq, hψC]
  · intro i j
    rw [IsLocalization.Away.lift_eq, hψX]
  · intro φ hC hX
    have hcomp : φ.comp (algebraMap (MvPolynomial (Fin n × Fin n) R) S) = ψ := by
      apply MvPolynomial.ringHom_ext
      · intro r; simpa [hψC] using hC r
      · intro p; simpa [hψX] using hX p.1 p.2
    have hs : Function.Surjective φ := by
      have : Function.Surjective (φ ∘ algebraMap (MvPolynomial (Fin n × Fin n) R) S) := by
        have h2 : (φ ∘ algebraMap (MvPolynomial (Fin n × Fin n) R) S) = ψ := by
          rw [← hcomp]; rfl
        rw [h2]; exact hsurj
      exact Function.Surjective.of_comp this
    exact ⟨hs, AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ hs⟩
