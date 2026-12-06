import OMAStatements.S_mo_433281

namespace Mo433281Disproof

private abbrev V := ℕ →₀ ℚ
private noncomputable abbrev Q0 : QuadraticForm ℚ V := 0
private abbrev Cl := CliffordAlgebra Q0

private noncomputable def aug : Cl →ₐ[ℚ] ℚ :=
  CliffordAlgebra.lift Q0 ⟨0, fun _ => by simp⟩

private lemma aug_ι (v : V) : aug (CliffordAlgebra.ι Q0 v) = 0 := by
  simp [aug]

private noncomputable def projNotM (m : ℕ) : V →ₗ[ℚ] V where
  toFun v := v - v m • Finsupp.single m 1
  map_add' u v := by
    simp only [Finsupp.add_apply, add_smul]
    abel
  map_smul' r v := by
    simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, mul_smul]

private noncomputable def L (m : ℕ) : V →ₗ[ℚ] Matrix (Fin 2) (Fin 2) Cl where
  toFun v :=
    !![-CliffordAlgebra.ι Q0 (projNotM m v), algebraMap ℚ Cl (v m);
       0, CliffordAlgebra.ι Q0 (projNotM m v)]
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_add] <;> abel
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_smul, Algebra.smul_def]

private lemma L_sq (m : ℕ) (v : V) :
    L m v * L m v = algebraMap ℚ (Matrix (Fin 2) (Fin 2) Cl) (Q0 v) := by
  ext i j
  have hsq : CliffordAlgebra.ι Q0 (projNotM m v) * CliffordAlgebra.ι Q0 (projNotM m v) = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar]
    simp
  have hcomm : algebraMap ℚ Cl (v m) * CliffordAlgebra.ι Q0 (projNotM m v) =
      CliffordAlgebra.ι Q0 (projNotM m v) * algebraMap ℚ Cl (v m) :=
    Algebra.commutes (v m) (CliffordAlgebra.ι Q0 (projNotM m v))
  fin_cases i <;> fin_cases j <;>
    simp [L, Matrix.mul_apply, Fin.sum_univ_two, hsq, hcomm]

private noncomputable def phi (m : ℕ) : Cl →ₐ[ℚ] Matrix (Fin 2) (Fin 2) Cl :=
  CliffordAlgebra.lift Q0 ⟨L m, L_sq m⟩

private lemma phi_ι (m : ℕ) (v : V) : phi m (CliffordAlgebra.ι Q0 v) = L m v :=
  CliffordAlgebra.lift_ι_apply (L m) (L_sq m) v

private lemma exists_support (a : Cl) :
    ∃ S : Finset ℕ, ∀ m : ℕ, m ∉ S → (phi m a) 1 0 = 0 ∧ (phi m a) 1 1 = a := by
  refine CliffordAlgebra.induction ?_ ?_ ?_ ?_ a
  · intro r
    refine ⟨∅, fun m _ => ?_⟩
    rw [AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  · intro v
    refine ⟨v.support, fun m hm => ?_⟩
    have hvm : v m = 0 := Finsupp.notMem_support_iff.mp hm
    have hproj : projNotM m v = v := by
      simp [projNotM, hvm]
    rw [phi_ι]
    simp [L, hproj]
  · rintro x y ⟨Sx, hx⟩ ⟨Sy, hy⟩
    refine ⟨Sx ∪ Sy, fun m hm => ?_⟩
    have hmx : m ∉ Sx := fun h => hm (Finset.mem_union_left Sy h)
    have hmy : m ∉ Sy := fun h => hm (Finset.mem_union_right Sx h)
    rcases hx m hmx with ⟨hx10, hx11⟩
    rcases hy m hmy with ⟨hy10, hy11⟩
    rw [map_mul]
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx10, hx11, hy10, hy11]
  · rintro x y ⟨Sx, hx⟩ ⟨Sy, hy⟩
    refine ⟨Sx ∪ Sy, fun m hm => ?_⟩
    have hmx : m ∉ Sx := fun h => hm (Finset.mem_union_left Sy h)
    have hmy : m ∉ Sy := fun h => hm (Finset.mem_union_right Sx h)
    rcases hx m hmx with ⟨hx10, hx11⟩
    rcases hy m hmy with ⟨hy10, hy11⟩
    rw [map_add]
    simp [hx10, hx11, hy10, hy11]

private lemma eq_zero_of_mul_ι_eq_zero (a : Cl)
    (h : ∀ n : ℕ, CliffordAlgebra.ι Q0 (Finsupp.single n 1) * a = 0) : a = 0 := by
  obtain ⟨S, hS⟩ := exists_support a
  let m : ℕ := S.sup id + 1
  have hm : m ∉ S := by
    intro hmem
    have hle : m ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  rcases hS m hm with ⟨_, h11⟩
  have hproj : projNotM m (Finsupp.single m 1) = 0 := by
    simp [projNotM]
  have hphi_m : phi m (CliffordAlgebra.ι Q0 (Finsupp.single m 1)) = !![0, 1; 0, 0] := by
    rw [phi_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, hproj]
  have h0 : (phi m (CliffordAlgebra.ι Q0 (Finsupp.single m 1) * a)) 0 1 = 0 := by
    rw [h m, map_zero]
    rfl
  rw [map_mul, hphi_m] at h0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, one_mul, zero_add, h11] at h0
  exact h0

end Mo433281Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433281.main) := by
  intro hmain
  let _ : Module Mo433281Disproof.Cl ℚ := Module.compHom ℚ Mo433281Disproof.aug.toRingHom
  have _ : IsScalarTower ℚ Mo433281Disproof.Cl ℚ :=
    { smul_assoc := fun r c x => by
        change Mo433281Disproof.aug (r • c) * x = r * (Mo433281Disproof.aug c * x)
        rw [map_smul, smul_eq_mul, mul_assoc] }
  obtain ⟨e, _⟩ := hmain ℚ Mo433281Disproof.V Mo433281Disproof.Q0 ℚ
  let φ : ℚ →ₗ[Mo433281Disproof.Cl] Mo433281Disproof.Cl := e LinearMap.id
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hid : (LinearMap.id : Module.Dual ℚ ℚ) = 0 := e.injective (by simpa [φ] using h0)
    have h1 : (1 : ℚ) = 0 := by
      simpa using congrArg (fun f : Module.Dual ℚ ℚ => f 1) hid
    exact one_ne_zero h1
  have ha_zero : φ 1 = 0 := by
    apply Mo433281Disproof.eq_zero_of_mul_ι_eq_zero
    intro n
    have hact : CliffordAlgebra.ι Mo433281Disproof.Q0 (Finsupp.single n 1) • (1 : ℚ) = 0 := by
      change Mo433281Disproof.aug (CliffordAlgebra.ι Mo433281Disproof.Q0 (Finsupp.single n 1)) * 1 = 0
      rw [Mo433281Disproof.aug_ι, zero_mul]
    calc
      CliffordAlgebra.ι Mo433281Disproof.Q0 (Finsupp.single n 1) * φ 1
          = CliffordAlgebra.ι Mo433281Disproof.Q0 (Finsupp.single n 1) • φ 1 := rfl
      _ = φ (CliffordAlgebra.ι Mo433281Disproof.Q0 (Finsupp.single n 1) • (1 : ℚ)) :=
          (φ.map_smul _ _).symm
      _ = 0 := by rw [hact, map_zero]
  apply hφ_ne
  ext x
  have hx : x = x • (1 : ℚ) := by simp
  have hlin : φ x = (algebraMap ℚ Mo433281Disproof.Cl x) • φ 1 := by
    have hsmul : (algebraMap ℚ Mo433281Disproof.Cl x) • (1 : ℚ) = x := by
      change Mo433281Disproof.aug (algebraMap ℚ Mo433281Disproof.Cl x) * 1 = x
      simp
    calc
      φ x = φ ((algebraMap ℚ Mo433281Disproof.Cl x) • (1 : ℚ)) := by rw [hsmul]
      _ = (algebraMap ℚ Mo433281Disproof.Cl x) • φ 1 := φ.map_smul _ _
  rw [hlin, ha_zero, smul_zero]
  rfl
