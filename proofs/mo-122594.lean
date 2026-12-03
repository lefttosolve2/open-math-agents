import OMAStatements.S_mo_122594

/- Independent formalization of the standard special-orthogonal factorization.
Source: Davis, MathOverflow 122594; statement and plane-rotation strategy @pankajarm PR131343.
Prior mathematical discussion: D. Kleinbock and Jorge Vargas. No new mathematical result claimed.
The matrix exponential/determinant-square and invariant-plane series arguments below are our own Lean.
See the submission body for Mathlib and source credits. -/
open Matrix NormedSpace
open scoped BigOperators Norms.Operator

namespace OrthogonalFactorization
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exp_skew_special (A : Matrix ι ι ℝ) (hA : A.transpose = -A) :
    exp A ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  have hu : (exp A).transpose * exp A = 1 := by
    rw [← Matrix.exp_transpose, hA]
    rw [← Matrix.exp_add_of_commute (-A) A ((Commute.refl A).neg_left)]
    simp
  have ho : exp A ∈ Matrix.orthogonalGroup ι ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    exact hu
  have hs : (exp A).det ^ 2 = 1 := by
    have ht := congrArg Matrix.det hu
    simpa [Matrix.det_mul, pow_two] using ht
  have he : exp A = exp ((1/2:ℝ) • A) * exp ((1/2:ℝ) • A) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1
    module
  have hd : 0 ≤ (exp A).det := by
    rw [he, Matrix.det_mul]
    exact mul_self_nonneg _
  exact Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨ho, by nlinarith⟩

lemma pow_even_odd (A : Matrix ι ι ℝ) (e u : ι → ℝ) (t : ℝ)
    (he : A *ᵥ e = t • u) (hu : A *ᵥ u = -t • e) :
    ∀ m : ℕ, A^(2*m) *ᵥ e = ((-1:ℝ)^m*t^(2*m)) • e ∧
      A^(2*m+1) *ᵥ e = ((-1:ℝ)^m*t^(2*m+1)) • u := by
  intro m
  induction m with
  | zero => simp [he]
  | succ m ih =>
    have h2 : A ^ (2*(m+1)) *ᵥ e = ((-1:ℝ)^(m+1)*t^(2*(m+1))) • e := by
      rw [show 2*(m+1)=2*m+1+1 by omega, pow_succ', ← Matrix.mulVec_mulVec,
        ih.2, Matrix.mulVec_smul, hu, smul_smul]
      congr 1
      simp [pow_add, pow_succ]
      ring
    refine ⟨h2, ?_⟩
    rw [pow_succ', ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, he, smul_smul]
    congr 1
    rw [pow_succ t (2*(m+1))]
    ring

lemma exp_action (A : Matrix ι ι ℝ) (e u : ι → ℝ) (t : ℝ)
    (he : A *ᵥ e = t • u) (hu : A *ᵥ u = -t • e) :
    exp A *ᵥ e = Real.cos t • e + Real.sin t • u := by
  have hp := pow_even_odd A e u t he hu
  let L : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun B => B *ᵥ e
      map_add' := fun B C => Matrix.add_mulVec B C e
      map_smul' := fun c B => Matrix.smul_mulVec c B e }
  have hs := L.toContinuousLinearMap.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hc := (Real.hasSum_cos t).smul_const e
  have hn := (Real.hasSum_sin t).smul_const u
  have hs' : HasSum (fun m : ℕ => L ((m.factorial : ℝ)⁻¹ • A^m))
      (Real.cos t • e + Real.sin t • u) := by
    refine HasSum.even_add_odd ?_ ?_
    · convert hc using 1
      funext m
      rw [L.map_smul]
      change (↑(2*m).factorial : ℝ)⁻¹ • (A^(2*m) *ᵥ e) = _
      rw [(hp m).1, smul_smul]
      congr 1
      ring
    · convert hn using 1
      funext m
      rw [L.map_smul]
      change (↑(2*m+1).factorial : ℝ)⁻¹ • (A^(2*m+1) *ᵥ e) = _
      rw [(hp m).2, smul_smul]
      congr 1
      ring
  exact hs.unique hs'

def rotor (e u : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  t • (Matrix.vecMulVec u e - Matrix.vecMulVec e u)

lemma rotor_skew (e u : ι → ℝ) (t : ℝ) : (rotor e u t).transpose = -rotor e u t := by
  simp only [rotor, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_vecMulVec]
  module

lemma rotor_actions (e u : ι → ℝ) (t : ℝ)
    (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 1) (heo : e ⬝ᵥ u = 0) :
    rotor e u t *ᵥ e = t • u ∧ rotor e u t *ᵥ u = -t • e := by
  have hue : u ⬝ᵥ e = 0 := (dotProduct_comm _ _).trans heo
  constructor
  · simp [rotor, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, he, hue]
  · simp [rotor, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hu, heo]

lemma rotor_supported (n : ℕ) (u : Fin (n+1) → ℝ) (t : ℝ) :
    let e : Fin (n+1) → ℝ := Pi.single (Fin.last n) 1
    (rotor e u t).transpose = -rotor e u t ∧
      ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → rotor e u t i j = 0 := by
  dsimp only
  refine ⟨rotor_skew _ _ _, ?_⟩
  intro i j hi hj
  simp [rotor, Matrix.vecMulVec, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]

lemma unit_vector_rotor (n : ℕ) (hn : 0 < n) (v : Fin (n+1) → ℝ)
    (hv : v ⬝ᵥ v = 1) :
    ∃ A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      (A.transpose = -A ∧ ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → A i j = 0) ∧
      exp A *ᵥ (Pi.single (Fin.last n) 1) = v := by
  let e : Fin (n+1) → ℝ := Pi.single (Fin.last n) 1
  let c : ℝ := v (Fin.last n)
  let w : Fin (n+1) → ℝ := v - c • e
  have he : e ⬝ᵥ e = 1 := by simp [e, single_dotProduct]
  have hev : e ⬝ᵥ v = c := by simp [e, single_dotProduct, c]
  have hve : v ⬝ᵥ e = c := (dotProduct_comm _ _).trans hev
  have hw : w ⬝ᵥ w = 1-c^2 := by
    simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      he, hev, hve, hv, smul_eq_mul]
    ring
  have hew : e ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hev, he]
  have hc : c^2 ≤ 1 := by
    have h := Finset.single_le_sum (fun (i : Fin (n+1)) (_ : i ∈ Finset.univ) =>
      mul_self_nonneg (v i)) (Finset.mem_univ (Fin.last n))
    change c*c ≤ v ⬝ᵥ v at h
    nlinarith
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg (c+1)]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg (c-1)]
  let s : ℝ := Real.sqrt (1-c^2)
  have hs2 : s^2 = 1-c^2 := Real.sq_sqrt (by linarith)
  by_cases hs : s=0
  · have hw0 : w = 0 := dotProduct_self_eq_zero.mp (by rw [hw]; nlinarith)
    have hvce : v = c • e := sub_eq_zero.mp hw0
    have hcroot : c=1 ∨ c=-1 := by
      have h : c^2 = 1 := by nlinarith
      exact sq_eq_one_iff.mp h
    rcases hcroot with hcp | hcm
    · refine ⟨0, ⟨by simp, by simp⟩, ?_⟩
      simpa only [NormedSpace.exp_zero, Matrix.one_mulVec, hvce, hcp, one_smul, e]
    · let u : Fin (n+1) → ℝ := Pi.single 0 1
      have hi : (0 : Fin (n+1)) ≠ Fin.last n := by
        intro h
        have h' := congrArg Fin.val h
        simp at h'
        omega
      have hu : u ⬝ᵥ u = 1 := by simp [u, single_dotProduct]
      have heu : e ⬝ᵥ u = 0 := by
        change (Pi.single (Fin.last n) (1:ℝ)) ⬝ᵥ (Pi.single 0 (1:ℝ)) = 0
        rw [single_dotProduct]
        simp [Pi.single_apply, hi, hi.symm]
      have ha := rotor_actions e u Real.pi he hu heu
      refine ⟨rotor e u Real.pi, rotor_supported n u Real.pi, ?_⟩
      rw [exp_action _ _ _ _ ha.1 ha.2]
      simp [hvce, hcm]
  · let u : Fin (n+1) → ℝ := s⁻¹ • w
    have hu : u ⬝ᵥ u = 1 := by
      simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw]
      rw [← hs2]
      field_simp [hs]
      <;> ring
    have heu : e ⬝ᵥ u = 0 := by simp [u, dotProduct_smul, hew]
    have ha := rotor_actions e u (Real.arccos c) he hu heu
    refine ⟨rotor e u (Real.arccos c), rotor_supported n u (Real.arccos c), ?_⟩
    rw [exp_action _ _ _ _ ha.1 ha.2, Real.cos_arccos hc1 hc2, Real.sin_arccos]
    change c • e + s • (s⁻¹ • w) = v
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
    dsimp only [w]
    module

lemma H_le_special (n : ℕ) :
    OMA.S_mo_122594.H n ≤ Matrix.specialOrthogonalGroup (Fin (n+1)) ℝ := by
  apply Submonoid.closure_le.mpr
  rintro B ⟨A, hA, rfl⟩
  exact exp_skew_special A hA.1

lemma transpose_special {k : Matrix ι ι ℝ}
    (hk : k ∈ Matrix.specialOrthogonalGroup ι ℝ) :
    k.transpose ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  exact ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hk.1, by simpa using hk.2⟩

lemma whole_factorization (n : ℕ) (k : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    k ∈ Matrix.specialOrthogonalGroup (Fin (n+1)) ℝ ↔
      ∃ h ∈ OMA.S_mo_122594.H n, ∃ m ∈ OMA.S_mo_122594.M n, k=h*m := by
  constructor
  · intro hk
    by_cases hn : n=0
    · subst n
      have hk1 : k=1 := by
        ext i j
        fin_cases i
        fin_cases j
        simpa [Matrix.det_fin_one] using hk.2
      refine ⟨1, one_mem _, k, ⟨hk, ?_⟩, by simp⟩
      rw [hk1]
      exact Matrix.one_mulVec _
    · have hnp : 0<n := Nat.pos_of_ne_zero hn
      let e : Fin (n+1) → ℝ := Pi.single (Fin.last n) 1
      let v : Fin (n+1) → ℝ := k *ᵥ e
      have hv : v ⬝ᵥ v = 1 := by
        have hktk := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hk.1
        have hcol := congrArg (fun B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ =>
          B (Fin.last n) (Fin.last n)) hktk
        simpa [v, e, Matrix.mulVec_single, Matrix.mul_apply, dotProduct,
          Matrix.transpose_apply] using hcol
      obtain ⟨A, hA, hAv⟩ := unit_vector_rotor n hnp v hv
      have hh : exp A ∈ OMA.S_mo_122594.H n :=
        Submonoid.subset_closure ⟨A, hA, rfl⟩
      have hspecial := exp_skew_special A hA.1
      have hmult : (exp A).transpose * exp A = 1 :=
        (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hspecial.1
      have hmult' : exp A * (exp A).transpose = 1 :=
        (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hspecial.1
      refine ⟨exp A, hh, (exp A).transpose*k, ⟨?_, ?_⟩, ?_⟩
      · exact (Matrix.specialOrthogonalGroup _ ℝ).mul_mem
          (transpose_special hspecial) hk
      · change ((exp A).transpose*k) *ᵥ e = e
        rw [← Matrix.mulVec_mulVec]
        change (exp A).transpose *ᵥ v = e
        rw [← hAv, Matrix.mulVec_mulVec, hmult, Matrix.one_mulVec]
      · rw [← mul_assoc, hmult', one_mul]
  · rintro ⟨h, hh, m, hm, rfl⟩
    exact (Matrix.specialOrthogonalGroup _ ℝ).mul_mem (H_le_special n hh) hm.1

end OrthogonalFactorization

theorem OMA.solution : type_of% @OMA.S_mo_122594.main := by
  intro n k
  exact OrthogonalFactorization.whole_factorization n k
