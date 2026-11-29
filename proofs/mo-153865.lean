import OMAStatements.S_mo_153865

open Matrix MvPolynomial OMA.S_mo_153865

private theorem kernel_mod {R : Type} [CommRing R] {n : ℕ} (J : Ideal R) (hJ : J ≠ ⊤)
    (A : Matrix (Fin n) (Fin n) R) (hdet : A.det ∈ J) :
    ∃ w : Fin n → R, (∃ i, w i ∉ J) ∧ ∀ i, (A *ᵥ w) i ∈ J := by
  classical
  let : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let q := Ideal.Quotient.mk J
  let B := A.map q
  have hd : B.det = 0 := by
    change (q.mapMatrix A).det = 0
    rw [← q.map_det]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hdet
  have hn : ¬ Function.Injective B.mulVec := by
    rw [Matrix.mulVec_injective_iff, Matrix.linearIndependent_col_iff,
      Matrix.nonsingular_iff_det_mem_nonZeroDivisors, hd]
    exact zero_notMem_nonZeroDivisors
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hn
  let v := x - y
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hB : B *ᵥ v = 0 := by simp [v, Matrix.mulVec_sub, hxy]
  choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
  have he : q ∘ w = v := funext hw
  refine ⟨w, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    refine ⟨i, fun h => hi ?_⟩
    rw [← hw i]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  · intro i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q ((A *ᵥ w) i) = 0
    rw [q.map_mulVec, he]
    exact congrFun hB i

theorem OMA.solution : type_of% @OMA.S_mo_153865.main := by
  classical
  intro K _ d n I M hI hd
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom _) (fun ij : Fin n × Fin n => M ij.1 ij.2)
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := fun i j => X (i,j)
  have hG : ev.mapMatrix G = M := by
    apply Matrix.ext
    intro i j
    change ev (X (i,j)) = M i j
    dsimp only [ev]
    rw [MvPolynomial.eval₂Hom_X']
  let J := I.comap ev
  have hJ : J ≠ ⊤ := by
    intro ht
    have ho : (1 : MvPolynomial (Fin n × Fin n) ℤ) ∈ J := by simp [ht]
    change ev 1 ∈ I at ho
    rw [map_one] at ho
    exact hI (I.eq_top_iff_one.mpr ho)
  have hdG : G.det ∈ J := by
    change ev G.det ∈ I
    rwa [ev.map_det, hG]
  obtain ⟨w,hw,hv⟩ := kernel_mod J hJ G hdG
  dsimp only
  let : Countable (MvPolynomial (Fin n × Fin n) ℤ) :=
    AddMonoidAlgebra.coeff_injective.countable
  refine ⟨exists_surjective_nat _, ?_⟩
  intro enum henum
  obtain ⟨k,hk⟩ := henum w
  let good (k : ℕ) := (∃ i, ev (enum k i) ∉ I) ∧ ∀ i, (M *ᵥ (ev ∘ enum k)) i ∈ I
  have hex : ∃ k, good k := by
    refine ⟨k, ?_⟩
    dsimp only [good]
    rw [hk]
    refine ⟨hw, fun i => ?_⟩
    have h := hv i
    change ev ((G *ᵥ w) i) ∈ I at h
    rw [ev.map_mulVec] at h
    exact (show G.map ev = M from hG) ▸ h
  exact ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
