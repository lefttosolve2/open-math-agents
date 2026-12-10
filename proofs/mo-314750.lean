import OMAStatements.S_mo_314750

open OMA.S_mo_314750
open scoped BigOperators Matrix

noncomputable section

private def reindexSU {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) : SU ι →* SU κ where
  toFun A := by
    let R := Matrix.reindexAlgEquiv ℂ ℂ e
    refine ⟨R A.val, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
    · apply Matrix.mem_unitaryGroup_iff.mpr
      have hstar : star (R A.val) = R (star A.val) := by
        ext i j
        rfl
      rw [hstar, ← map_mul, Matrix.mem_unitaryGroup_iff.mp A.prop.1, map_one]
    · rw [Matrix.det_reindexAlgEquiv]
      exact A.prop.2
  map_one' := Subtype.ext (map_one (Matrix.reindexAlgEquiv ℂ ℂ e))
  map_mul' a b := Subtype.ext (map_mul (Matrix.reindexAlgEquiv ℂ ℂ e) a.val b.val)

private def blockSU {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    SU ι →* SU (ι ⊕ κ) where
  toFun A := by
    refine ⟨Matrix.fromBlocks A.val 0 0 (1 : Matrix κ κ ℂ),
      Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
    · apply Matrix.mem_unitaryGroup_iff.mpr
      rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]
      have hA : A.val * A.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp A.prop.1
      simp [Matrix.fromBlocks_multiply, hA, Matrix.fromBlocks_one]
    · simpa using (show A.val.det = 1 from A.prop.2)
  map_one' := Subtype.ext Matrix.fromBlocks_one
  map_mul' a b := by
    apply Subtype.ext
    change Matrix.fromBlocks (a.val * b.val) 0 0 (1 : Matrix κ κ ℂ) =
      Matrix.fromBlocks a.val 0 0 1 * Matrix.fromBlocks b.val 0 0 1
    simp [Matrix.fromBlocks_multiply]

private def padSU {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (e : ι ⊕ κ ≃ ν) : SU ι →* SU ν :=
  (reindexSU e).comp blockSU

private theorem pad_inl {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (e : ι ⊕ κ ≃ ν) (A : SU ι) (i j : ι) :
    (padSU e A).val (e (.inl i)) (e (.inl j)) = A.val i j := by
  change Matrix.fromBlocks A.val 0 0 (1 : Matrix κ κ ℂ)
    (e.symm (e (.inl i))) (e.symm (e (.inl j))) = _
  simp

private theorem pad_inr_column {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (e : ι ⊕ κ ≃ ν) (A : SU ι) (i : ν) (j : κ) :
    (padSU e A).val i (e (.inr j)) = (1 : Matrix ν ν ℂ) i (e (.inr j)) := by
  obtain ⟨i, rfl⟩ := e.surjective i
  change Matrix.fromBlocks A.val 0 0 (1 : Matrix κ κ ℂ)
    (e.symm (e i)) (e.symm (e (.inr j))) = _
  cases i <;> simp [Matrix.one_apply]

private theorem padSU_injective {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (e : ι ⊕ κ ≃ ν) :
    Function.Injective (padSU e) := by
  intro a b h
  apply Subtype.ext
  ext i j
  rw [← pad_inl e a i j, ← pad_inl e b i j, h]

private def rotationMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-1 / 3, 2 / 3, 2 / 3; -2 / 3, 1 / 3, -2 / 3; -2 / 3, -2 / 3, 1 / 3]

private def planeRotation : SU (Fin 3) := by
  refine ⟨rotationMatrix, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, map_div₀, Complex.conj_ofNat]
  · norm_num [rotationMatrix, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail]

private def planeBlock : SU (Fin 2) →* SU (Fin 3) :=
  padSU (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)

private def planeAction : SU (Fin 2) →* SU (Fin 3) :=
  (MulAut.conj planeRotation).toMonoidHom.comp planeBlock

private def fixedVector (i : Fin 3) : ℂ := planeRotation.val i 2

private theorem fixedVector_ne_zero (i : Fin 3) : fixedVector i ≠ 0 := by
  change rotationMatrix i 2 ≠ 0
  fin_cases i <;> norm_num [rotationMatrix, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem plane_fixed (A : SU (Fin 2)) : (planeAction A).val *ᵥ fixedVector = fixedVector := by
  have hcomm : planeAction A * planeRotation = planeRotation * planeBlock A := by
    change (planeRotation * planeBlock A * planeRotation⁻¹) * planeRotation = _
    simp [mul_assoc]
  have hmatrix : (planeAction A).val * planeRotation.val = planeRotation.val * (planeBlock A).val :=
    congrArg Subtype.val hcomm
  have hbase (i : Fin 3) : (planeBlock A).val i 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) i 2 :=
    pad_inr_column (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3) A i (0 : Fin 1)
  funext i
  change ((planeAction A).val * planeRotation.val) i 2 = planeRotation.val i 2
  rw [hmatrix]
  simp [Matrix.mul_apply, hbase, Matrix.one_apply]

private def bits (n : ℕ) (t : Fin 3) : Qubits (n + 2) :=
  Fin.cons (if t = 0 then 0 else 1)
    (Fin.cons (if t = 1 then 0 else 1) (fun _ : Fin n => 0))

private theorem bits_injective (n : ℕ) : Function.Injective (bits n) := by
  intro i j h
  have h0 := congrFun h (0 : Fin (n + 2))
  have h1 := congrFun h (Fin.succ (0 : Fin (n + 1)))
  simp only [bits, Fin.cons_zero, Fin.cons_succ] at h0 h1
  fin_cases i <;> fin_cases j <;> simp_all

private theorem zero_not_bits (n : ℕ) : (fun _ => 0 : Qubits (n + 2)) ∉ Set.range (bits n) := by
  rintro ⟨i, hi⟩
  have h0 := congrFun hi (0 : Fin (n + 2))
  have h1 := congrFun hi (Fin.succ (0 : Fin (n + 1)))
  simp only [bits, Fin.cons_zero, Fin.cons_succ] at h0 h1
  fin_cases i <;> simp_all

private abbrev OtherStates (n : ℕ) := ((Set.range (bits n))ᶜ : Set (Qubits (n + 2)))

private def splitBits (n : ℕ) : Fin 3 ⊕ OtherStates n ≃ Qubits (n + 2) := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective (bits n) (bits_injective n)) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range (bits n)))

private theorem splitBits_inr (n : ℕ) (i : OtherStates n) : splitBits n (.inr i) = i.val := rfl

private theorem local_factors_diagonal {n : ℕ} (g : Fin n → SU (Fin 2))
    (hfirst : ∀ i : Qubits n, localProduct g i (fun _ => 0) =
      (1 : Matrix (Qubits n) (Qubits n) ℂ) i (fun _ => 0)) :
    ∀ (q : Fin n) {i j : Fin 2}, i ≠ j → (g q).val i j = 0 := by
  classical
  have h00 : ∏ p, (g p).val 0 0 = 1 := by
    simpa [localProduct, Matrix.one_apply] using hfirst (fun _ => 0)
  have h00ne (p : Fin n) : (g p).val 0 0 ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by rw [h00]; exact one_ne_zero) p (Finset.mem_univ p)
  intro q i j hij
  let v : Qubits n := fun p => if p = q then 1 else 0
  have hv : v ≠ (fun _ => 0) := by
    intro he
    have hq := congrFun he q
    norm_num [v] at hq
  have hp : ∏ p, (g p).val (v p) 0 = 0 := by
    simpa [localProduct, Matrix.one_apply, hv] using hfirst v
  obtain ⟨p, _, hp⟩ := Finset.prod_eq_zero_iff.mp hp
  have hpq : p = q := by
    by_contra hne
    exact h00ne p (by simpa [v, hne] using hp)
  subst p
  have h10 : (g q).val 1 0 = 0 := by simpa [v] using hp
  have hdet : (g q).val.det = 1 := (g q).prop.2
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have h11 : (g q).val 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hu := Matrix.mem_unitaryGroup_iff.mp (g q).prop.1
  have hu01 := congrFun (congrFun hu (0 : Fin 2)) (1 : Fin 2)
  have h01mul : (g q).val 0 1 * star ((g q).val 1 1) = 0 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, h10] using hu01
  have h01 : (g q).val 0 1 = 0 := (mul_eq_zero.mp h01mul).resolve_right (star_ne_zero.mpr h11)
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h10
  · exact (hij rfl).elim

private theorem local_is_diagonal {n : ℕ} (g : Fin n → SU (Fin 2))
    (h : ∀ (q : Fin n) {i j : Fin 2}, i ≠ j → (g q).val i j = 0)
    {i j : Qubits n} (hij : i ≠ j) : localProduct g i j = 0 := by
  have hp : ∃ p, i p ≠ j p := by
    by_contra! he
    exact hij (funext he)
  obtain ⟨p, hp⟩ := hp
  exact Finset.prod_eq_zero (Finset.mem_univ p) (h p hp)

private theorem exists_avoiding (n : ℕ) : ∃ f : SU (Fin 2) →* SU (Qubits (n + 2)),
    Function.Injective f ∧ ∀ x : SU (Fin 2), ∀ g : Fin (n + 2) → SU (Fin 2),
      (f x).val = localProduct g → f x = 1 := by
  classical
  let e := splitBits n
  let F := padSU e
  let f := F.comp planeAction
  refine ⟨f, (padSU_injective e).comp ((MulAut.conj planeRotation).injective.comp
    (padSU_injective (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3))), ?_⟩
  intro x g hx
  let z : OtherStates n := ⟨fun _ => 0, zero_not_bits n⟩
  have hfirst (i : Qubits (n + 2)) : localProduct g i (fun _ => 0) =
      (1 : Matrix (Qubits (n + 2)) (Qubits (n + 2)) ℂ) i (fun _ => 0) := by
    rw [← hx]
    have hcol := pad_inr_column e (planeAction x) i z
    have hz : e (.inr z) = fun _ => 0 := splitBits_inr n z
    rw [hz] at hcol
    exact hcol
  have hdiag {i j : Qubits (n + 2)} (hij : i ≠ j) : localProduct g i j = 0 :=
    local_is_diagonal g (local_factors_diagonal g hfirst) hij
  have hcoreOff (i j : Fin 3) (hij : i ≠ j) : (planeAction x).val i j = 0 := by
    rw [← pad_inl e (planeAction x) i j]
    change (f x).val (e (.inl i)) (e (.inl j)) = 0
    rw [hx]
    exact hdiag (fun h => hij (Sum.inl.inj (e.injective h)))
  have hcoreDiag (i : Fin 3) : (planeAction x).val i i = 1 := by
    have hfix := congrFun (plane_fixed x) i
    change ∑ j, (planeAction x).val i j * fixedVector j = fixedVector i at hfix
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hcoreOff i j hji.symm])
      (fun hi => (hi (Finset.mem_univ i)).elim)] at hfix
    exact mul_right_cancel₀ (fixedVector_ne_zero i) (hfix.trans (one_mul _).symm)
  apply Subtype.ext
  ext i j
  change (f x).val i j = (1 : Matrix (Qubits (n + 2)) (Qubits (n + 2)) ℂ) i j
  by_cases hij : i = j
  · subst j
    obtain ⟨a, rfl⟩ := e.surjective i
    cases a with
    | inl t =>
        change (F (planeAction x)).val (e (.inl t)) (e (.inl t)) = _
        simp [F, pad_inl, hcoreDiag]
    | inr t => exact pad_inr_column e (planeAction x) _ t
  · rw [hx, hdiag hij]
    simp [hij]

private def quarterTurnMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
private def phaseMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

private def quarterTurn : SU (Fin 2) := by
  refine ⟨quarterTurnMatrix, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quarterTurnMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.one_apply]
  · norm_num [quarterTurnMatrix, Matrix.det_fin_two]

private def phase : SU (Fin 2) := by
  refine ⟨phaseMatrix, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [phaseMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.one_apply, Complex.I_mul_I]
  · norm_num [phaseMatrix, Matrix.det_fin_two, Complex.I_mul_I]

private theorem su_noncommutative {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ a b : SU (Fin k), a * b = b * a) : False := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 2 + m := ⟨k - 2, by omega⟩
  let F := padSU (finSumFinEquiv : Fin 2 ⊕ Fin m ≃ Fin (2 + m))
  have hc : quarterTurn * phase = phase * quarterTurn :=
    padSU_injective (finSumFinEquiv : Fin 2 ⊕ Fin m ≃ Fin (2 + m)) (by
      change F (quarterTurn * phase) = F (phase * quarterTurn)
      simpa only [map_mul] using h (F quarterTurn) (F phase))
  have hi := congrArg (fun A : SU (Fin 2) => Complex.im (A.val 0 1)) hc
  change Complex.im ((quarterTurnMatrix * phaseMatrix) 0 1) =
    Complex.im ((phaseMatrix * quarterTurnMatrix) 0 1) at hi
  norm_num [quarterTurnMatrix, phaseMatrix, Matrix.mul_apply, Fin.sum_univ_two] at hi

private def oneQubit : Qubits 1 ≃ Fin 2 where
  toFun i := i 0
  invFun i _ := i
  left_inv i := by funext j; fin_cases j; rfl
  right_inv _ := rfl

private theorem one_is_local (A : SU (Qubits 1)) :
    A.val = localProduct (fun _ => reindexSU oneQubit A) := by
  ext i j
  simp only [localProduct, Fin.prod_univ_one]
  change _ = A.val (oneQubit.symm (oneQubit i)) (oneQubit.symm (oneQubit j))
  simp

theorem OMA.solution : type_of% @OMA.S_mo_314750.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    exact exists_avoiding m
  · intro n hn ⟨k, f, hk, hf, hscalar⟩
    apply su_noncommutative hk
    intro A B
    apply hf
    rw [map_mul, map_mul]
    apply Subtype.ext
    change (f A).val * (f B).val = (f B).val * (f A).val
    have hnCases : n = 0 ∨ n = 1 := by omega
    rcases hnCases with rfl | rfl
    · ext i j
      have hj : j = i := by funext q; exact Fin.elim0 q
      subst j
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro p _
      have hp : p = i := by funext q; exact Fin.elim0 q
      subst p
      exact mul_comm _ _
    · obtain ⟨a, ha⟩ := hscalar A _ (one_is_local (f A))
      obtain ⟨b, hb⟩ := hscalar B _ (one_is_local (f B))
      rw [ha, hb]
      simp [smul_smul, mul_comm a b]
