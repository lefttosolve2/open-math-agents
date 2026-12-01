import OMAStatements.S_mo_326055

noncomputable section
open MvPolynomial

private abbrev A := MvPolynomial (Fin 3) ℚ
private abbrev B := MvPolynomial (Fin 0) ℚ
private abbrev x : A := X 0
private abbrev y : A := X 1
private abbrev z : A := X 2
private abbrev a : A := (1-z)*x
private abbrev b : A := (1-z)*y
private def fs : Fin 3 → A := ![a,b,z]
private def phi : A →ₐ[ℚ] B := aeval 0
private abbrev J := Ideal.span (Set.range fs)

private theorem vars_mem (i : Fin 3) : X i ∈ J := by
  have ha : a ∈ J := Ideal.subset_span ⟨0,rfl⟩
  have hb : b ∈ J := Ideal.subset_span ⟨1,rfl⟩
  have hz : z ∈ J := Ideal.subset_span ⟨2,rfl⟩
  fin_cases i
  · change x ∈ J
    convert J.add_mem ha (J.mul_mem_left x hz) using 1 <;> unfold a <;> ring
  · change y ∈ J
    convert J.add_mem hb (J.mul_mem_left y hz) using 1 <;> unfold b <;> ring
  · exact hz

private theorem diff_mem (q : A) : q - C (constantCoeff q) ∈ J := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add u v hu hv => simpa only [map_add, add_sub_add_comm] using J.add_mem hu hv
  | mul_X u i hu => simpa using J.mul_mem_left u (vars_mem i)

private theorem ker_eq : J = RingHom.ker phi := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change phi (fs i) = 0
    fin_cases i <;> simp [fs,phi,a,b,x,y,z,aeval_X]
  · intro q hq
    change phi q = 0 at hq
    rw [phi, aeval_zero, MvPolynomial.algebraMap_eq] at hq
    have h : constantCoeff q = 0 := (C_injective (Fin 0) ℚ) (hq.trans (map_zero C).symm)
    simpa [h] using diff_mem q

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326055.main) := by
  intro H
  have surj : Function.Surjective phi := by
    intro q
    obtain ⟨r,rfl⟩ := C_surjective (R := ℚ) (Fin 0) q
    exact ⟨C r,aeval_C _ _⟩
  have mems (i : Fin 3) : fs i ∈ idealOfVars (Fin 3) ℚ := by
    have v (j : Fin 3) : (X j : A) ∈ idealOfVars (Fin 3) ℚ := Ideal.subset_span ⟨j,rfl⟩
    fin_cases i
    · exact (idealOfVars _ _).mul_mem_left _ (v 0)
    · exact (idealOfVars _ _).mul_mem_left _ (v 1)
    · exact v 2
  have reg := H ℚ 3 0 phi surj fs mems ker_eq
  have seqeq : List.ofFn fs = [a,b,z] := by simp [List.ofFn_succ, fs]
  change RingTheory.Sequence.IsRegular A (List.ofFn fs) at reg
  rw [seqeq] at reg
  have hh := reg.regular_mod_prev 1 (by decide)
  change IsSMulRegular (A ⧸ Ideal.ofList [a] • (⊤ : Ideal A)) b at hh
  rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at hh
  let I : Ideal A := Ideal.span {a}
  have hz' : b • (Submodule.Quotient.mk x : A ⧸ I) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    apply Ideal.mem_span_singleton.mpr
    exact ⟨y, by change b * x = a * y; unfold b a; ring⟩
  have hx := (isSMulRegular_iff_right_eq_zero_of_smul.mp hh) _ hz'
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero I).mp hx)
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ))) hu
  simpa [a,x,z] using he
