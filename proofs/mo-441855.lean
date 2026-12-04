import OMAStatements.S_mo_441855

open OMA.S_mo_441855
open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise

private theorem spin_neg (k : SU 2) (p : Point) : spin k (-p) = -spin k p := by
  have hm : pointMatrix (-p) = -pointMatrix p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pointMatrix]
  simp [spin, hm]

private theorem neg_configuration {n : ℕ} {centered : Bool} {x : Configuration n}
    (hx : x ∈ configurations n centered) : -x ∈ configurations n centered := by
  refine ⟨fun i j hij => hx.1 (neg_injective hij), fun hc => ?_⟩
  change (∑ i, -x i) = 0
  rw [Finset.sum_neg_distrib, hx.2 hc, neg_zero]

private def symmetricConfiguration (n : ℕ) : Configuration n :=
  fun i => ((i.val : ℝ) - (i.rev.val : ℝ), 0)

private theorem symmetric_reversal {n : ℕ} :
    symmetricConfiguration n ∘ Fin.revPerm = -symmetricConfiguration n := by
  funext i
  simp [symmetricConfiguration, neg_sub]

private theorem symmetric_mem (n : ℕ) (centered : Bool) :
    symmetricConfiguration n ∈ configurations n centered := by
  have hstrict : StrictMono (fun i : Fin n => (i.val : ℝ) - (i.rev.val : ℝ)) := by
    intro i j hij
    have hji : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have ha : (i.val : ℝ) < j.val := by exact_mod_cast hij
    have hb : (j.rev.val : ℝ) < i.rev.val := by exact_mod_cast hji
    linarith
  refine ⟨fun i j hij => hstrict.injective (congrArg Prod.fst hij), fun _ => ?_⟩
  have hsum := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (symmetricConfiguration n)
  have hpoint (i : Fin n) : symmetricConfiguration n (Fin.revPerm i) =
      -symmetricConfiguration n i := congrFun symmetric_reversal i
  simp_rw [hpoint, Finset.sum_neg_distrib] at hsum
  apply Prod.ext
  · exact CharZero.neg_eq_self_iff.mp (congrArg Prod.fst hsum)
  · exact CharZero.neg_eq_self_iff.mp (congrArg Prod.snd hsum)

private theorem flag_injective {n : ℕ} {p : FlagCoordinates n} (hp : IsFlag p) :
    Function.Injective p := by
  obtain ⟨u, hu⟩ := hp
  intro i j hij
  rw [hu i, hu j, conjugate, conjugate] at hij
  let A : CMatrix n := u
  change A * coordinateProjection i * star A = A * coordinateProjection j * star A at hij
  have hleft : star A * A = 1 := u.2.1
  have hstrip (B : CMatrix n) : star A * (A * B * star A) * A = B := by
    calc
      _ = (star A * A) * B * (star A * A) := by simp only [mul_assoc]
      _ = B := by rw [hleft, one_mul, mul_one]
  have hproj : coordinateProjection i = coordinateProjection j := by
    simpa only [hstrip] using congrArg (fun B : CMatrix n => star A * B * A) hij
  by_contra hne
  have hd := congrArg (fun B : CMatrix n => B i i) hproj
  simp [coordinateProjection, hne] at hd

private theorem centralizer_fixed {n : ℕ} [Nonempty (Fin n)] {rho : SU 2 →* SU n}
    (hrho : Principal rho) (u : U n)
    (hu : ∀ k : SU 2, Commute (u : CMatrix n) (rho k : CMatrix n)) (B : CMatrix n) :
    conjugate (u : CMatrix n) B = B := by
  let A : CMatrix n := u
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A.mulVecLin
  let E := Module.End.eigenspace A.mulVecLin c
  have hE : ∀ k : SU 2, ∀ v ∈ E, (rho k : CMatrix n).mulVec v ∈ E := by
    intro k v hv
    have hv' : A.mulVecLin v = c • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    change A.mulVec ((rho k : CMatrix n).mulVec v) = c • (rho k : CMatrix n).mulVec v
    rw [Matrix.mulVec_mulVec, (hu k).eq, ← Matrix.mulVec_mulVec]
    change (rho k : CMatrix n).mulVecLin (A.mulVecLin v) =
      c • (rho k : CMatrix n).mulVecLin v
    rw [hv', map_smul]
  have htop : E = ⊤ := (hrho E hE).resolve_left hc
  have hscalar : A = c • (1 : CMatrix n) := by
    apply Matrix.mulVec_injective
    funext v
    have hmem : v ∈ E := by simp [htop]
    have hv := Module.End.mem_eigenspace_iff.mp hmem
    simpa [Matrix.smul_mulVec] using hv
  have hcomm : A * B = B * A := by
    rw [hscalar, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  change A * B * star A = B
  rw [hcomm, mul_assoc, show A * star A = 1 from u.2.2, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_441855.main := by
  intro n hn rho hrho centered f hf
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hf.smooth.comp contDiff_id.neg.contDiffOn (fun _ hx => neg_configuration hx)
  · intro x hx
    exact hf.flags (-x) (neg_configuration hx)
  · intro x hx k i
    have hspin : -(fun j => spin k (x j)) = fun j => spin k ((-x) j) := by
      funext j
      exact (spin_neg k (x j)).symm
    rw [hspin]
    exact hf.spin_equivariant (-x) (neg_configuration hx) k i
  · intro x hx s i
    exact hf.perm_equivariant (-x) (neg_configuration hx) s i
  · rintro ⟨h, hcomm, hgauge⟩
    let i : Fin n := ⟨0, by omega⟩
    let _ : Nonempty (Fin n) := ⟨i⟩
    let x := symmetricConfiguration n
    have hx : x ∈ configurations n centered := symmetric_mem n centered
    have hrev : x ∘ Fin.revPerm = -x := symmetric_reversal
    have hfixed := centralizer_fixed hrho (h x) (hcomm x hx) (f x i)
    have heq : f x (i.rev) = f x i := by
      calc
        f x (i.rev) = f (x ∘ Fin.revPerm) i := (hf.perm_equivariant x hx Fin.revPerm i).symm
        _ = f (-x) i := congrArg (fun y => f y i) hrev
        _ = f x i := (hgauge x hx i).trans hfixed
    have hindex := flag_injective (hf.flags x hx) heq
    have hval := congrArg Fin.val hindex
    simp [i, Fin.val_rev] at hval
    omega
