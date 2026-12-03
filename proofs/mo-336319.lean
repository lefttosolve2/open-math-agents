import OMAStatements.S_mo_336319

namespace OMA.P_mo_336319

open OMA.S_mo_336319

private def h : L :=
  ⟨Matrix.diagonal ![1, -1], by
    change Matrix.trace (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace_diagonal, Fin.sum_univ_two]⟩

private lemma e_val (i j : Fin 2) : e.1 i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  change (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) i j = _
  simp only [Matrix.single_apply, eq_comm (a := (0 : Fin 2)), eq_comm (a := (1 : Fin 2))]

private lemma e_ne_zero : e ≠ 0 := by
  intro h0
  have h1 := congrFun (congrFun (congrArg Subtype.val h0) 0) 1
  rw [e_val] at h1
  simp at h1

private lemma bracket_h_e : ⁅h, e⁆ = (2 : ℂ) • e := by
  apply Subtype.ext
  ext i j
  change (h.1 * e.1 - e.1 * h.1) i j = 2 * e.1 i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, h, Matrix.diagonal_apply, e_val]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma bracket_e_eq_zero_iff (x : L) : ⁅e, x⁆ = 0 ↔ ∃ a : ℂ, x = a • e := by
  constructor
  · intro hbr
    have h00 := congrFun (congrFun (congrArg Subtype.val hbr) 0) 0
    have h01 := congrFun (congrFun (congrArg Subtype.val hbr) 0) 1
    change (e.1 * x.1 - x.1 * e.1) 0 0 = 0 at h00
    change (e.1 * x.1 - x.1 * e.1) 0 1 = 0 at h01
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, e_val] at h00 h01
    norm_num at h00 h01
    have htr : x.1 0 0 + x.1 1 1 = 0 := by
      have h2 : Matrix.trace x.1 = 0 := x.2
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h2
    have hx00 : x.1 0 0 = 0 := by
      have : x.1 1 1 = x.1 0 0 := sub_eq_zero.mp h01
      linear_combination (htr - this) / 2
    have hx11 : x.1 1 1 = 0 := by linear_combination htr - hx00
    refine ⟨x.1 0 1, ?_⟩
    apply Subtype.ext
    ext i j
    change x.1 i j = x.1 0 1 * e.1 i j
    rw [e_val]
    fin_cases i <;> fin_cases j <;> simp [hx00, hx11, h00]
  · rintro ⟨a, rfl⟩
    simp

/-- Apply `∏_{k ∈ l} (D - μ k • id)` to an element of a vector space. -/
private noncomputable def applyProd {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : W →ₗ[ℂ] W) (μ : ℕ → ℂ) (l : List ℕ) : Module.End ℂ W :=
  (l.map (fun k => D - μ k • LinearMap.id)).prod

private lemma applyProd_eigenvector {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : W →ₗ[ℂ] W) (μ : ℕ → ℂ) (l : List ℕ) {w : W} {lam : ℂ} (hw : D w = lam • w) :
    applyProd D μ l w = (l.map (fun k => lam - μ k)).prod • w := by
  induction l with
  | nil => simp [applyProd]
  | cons a t ih =>
    simp only [applyProd, List.map_cons, List.prod_cons, Module.End.mul_apply] at ih ⊢
    rw [ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, hw,
      smul_smul, ← sub_smul]
    congr 1
    ring

private lemma applyProd_eq_zero_of_mem {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : W →ₗ[ℂ] W) (μ : ℕ → ℂ) {l : List ℕ} {k : ℕ} (hk : k ∈ l) {w : W}
    (hw : D w = μ k • w) :
    applyProd D μ l w = 0 := by
  rw [applyProd_eigenvector D μ l hw]
  have hmem : (0 : ℂ) ∈ l.map (fun j => μ k - μ j) :=
    List.mem_map.mpr ⟨k, hk, sub_self (μ k)⟩
  rw [List.prod_eq_zero hmem, zero_smul]

theorem solution : type_of% @OMA.S_mo_336319.main := by
  constructor
  · intro y
    constructor
    · intro hy
      have h1 : ⁅e, y.1⁆ = 0 := congrArg Prod.fst hy
      have h2 : ⁅e, y.2⁆ = 0 := congrArg Prod.snd hy
      obtain ⟨a, ha⟩ := (bracket_e_eq_zero_iff y.1).mp h1
      obtain ⟨b, hb⟩ := (bracket_e_eq_zero_iff y.2).mp h2
      exact ⟨a, b, Prod.ext ha hb⟩
    · rintro ⟨a, b, rfl⟩
      apply Prod.ext
      · exact (bracket_e_eq_zero_iff (a • e)).mpr ⟨a, rfl⟩
      · exact (bracket_e_eq_zero_iff (b • e)).mpr ⟨b, rfl⟩
  · intro V _ _ _ _ hinj hmem
    let r := LieModule.toEnd ℂ (L × L) V
    let H : Module.End ℂ V := r (h, h)
    let A : Module.End ℂ V := r (e, e)
    let E₁ : Module.End ℂ V := r (e, 0)
    have hHA : H * A - A * H = (2 : ℂ) • A := by
      have hpair : ⁅((h, h) : L × L), (e, e)⁆ = (2 : ℂ) • ((e, e) : L × L) := by
        apply Prod.ext <;> exact bracket_h_e
      ext v
      change ⁅((h, h) : L × L), ⁅((e, e) : L × L), v⁆⁆ - ⁅((e, e) : L × L), ⁅((h, h) : L × L), v⁆⁆ =
        (2 : ℂ) • ⁅((e, e) : L × L), v⁆
      rw [leibniz_lie, add_sub_cancel_right, hpair, smul_lie]
    have hHE1 : H * E₁ - E₁ * H = (2 : ℂ) • E₁ := by
      have hpair : ⁅((h, h) : L × L), (e, 0)⁆ = (2 : ℂ) • ((e, 0) : L × L) := by
        apply Prod.ext
        · exact bracket_h_e
        · simp
      ext v
      change ⁅((h, h) : L × L), ⁅((e, 0) : L × L), v⁆⁆ - ⁅((e, 0) : L × L), ⁅((h, h) : L × L), v⁆⁆ =
        (2 : ℂ) • ⁅((e, 0) : L × L), v⁆
      rw [leibniz_lie, add_sub_cancel_right, hpair, smul_lie]
    let adH : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V :=
      { toFun := fun T => H * T - T * H
        map_add' := fun T₁ T₂ => by simp [mul_add, add_mul, sub_add_sub_comm]
        map_smul' := fun c T => by simp [smul_sub] }
    have hadH_pow : ∀ k : ℕ, adH (A ^ k) = (2 * (k : ℂ)) • A ^ k := by
      intro k
      induction k with
      | zero => simp [adH]
      | succ k ih =>
        change H * A ^ (k + 1) - A ^ (k + 1) * H = (2 * ((k + 1 : ℕ) : ℂ)) • A ^ (k + 1)
        have hstep : H * A ^ (k + 1) - A ^ (k + 1) * H =
            (H * A - A * H) * A ^ k + A * (H * A ^ k - A ^ k * H) := by
          rw [pow_succ']
          noncomm_ring
        rw [hstep, hHA]
        change (2 : ℂ) • A * A ^ k + A * adH (A ^ k) = _
        rw [ih, smul_mul_assoc, mul_smul_comm, ← pow_succ', ← add_smul]
        congr 1
        push_cast
        ring
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, hp⟩ := hmem
    let N : ℕ := max (p.natDegree + 1) 2
    have hE1_sum : E₁ = ∑ k ∈ Finset.range N, p.coeff k • A ^ k := by
      have hp' : Polynomial.aeval A p = E₁ := hp
      rw [← hp', Polynomial.aeval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
    let l : List ℕ := ((Finset.range N).erase 1).toList
    let μ : ℕ → ℂ := fun k => 2 * (k : ℂ)
    have h1_mem : 1 ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hL : applyProd adH μ l E₁ = (l.map (fun k => (2 : ℂ) - μ k)).prod • E₁ :=
      applyProd_eigenvector adH μ l hHE1
    have hR : applyProd adH μ l E₁ = (l.map (fun k => (2 : ℂ) - μ k)).prod • (p.coeff 1 • A) := by
      rw [hE1_sum, map_sum]
      rw [Finset.sum_eq_single 1]
      · have hT1 : adH (p.coeff 1 • A ^ 1) = (2 : ℂ) • (p.coeff 1 • A ^ 1) := by
          rw [map_smul, hadH_pow 1, pow_one, Nat.cast_one, mul_one, smul_comm]
        simpa [pow_one] using applyProd_eigenvector adH μ l hT1
      · intro k hk hk1
        have hkl : k ∈ l := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hk1, hk⟩)
        have hTk : adH (p.coeff k • A ^ k) = μ k • (p.coeff k • A ^ k) := by
          rw [map_smul, hadH_pow k, smul_comm]
        exact applyProd_eq_zero_of_mem adH μ hkl hTk
      · intro hnot; exact absurd h1_mem hnot
    have hprod_ne : (l.map (fun k => (2 : ℂ) - μ k)).prod ≠ 0 := by
      intro h0
      rw [List.prod_eq_zero_iff] at h0
      rcases List.mem_map.mp h0 with ⟨k, hkl, hk0⟩
      have hk1 : k ≠ 1 := (Finset.mem_erase.mp (Finset.mem_toList.mp hkl)).1
      have hkc : (k : ℂ) = (1 : ℕ) := by
        dsimp only [μ] at hk0
        push_cast
        linear_combination -hk0 / 2
      exact hk1 (Nat.cast_injective hkc)
    have heq_smul : (l.map (fun k => (2 : ℂ) - μ k)).prod • E₁ =
        (l.map (fun k => (2 : ℂ) - μ k)).prod • (p.coeff 1 • A) := hL.symm.trans hR
    have hE1_eq : E₁ = p.coeff 1 • A := by
      have hmul := congrArg ((l.map (fun k => (2 : ℂ) - μ k)).prod⁻¹ • ·) heq_smul
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hprod_ne, one_smul, one_smul] at hmul
      exact hmul
    have hr_eq : r (e, 0) = r (p.coeff 1 • (e, e)) := by
      rw [map_smul]
      exact hE1_eq
    have hpair_eq : ((e, 0) : L × L) = p.coeff 1 • (e, e) := hinj hr_eq
    have hfst : e = p.coeff 1 • e := congrArg Prod.fst hpair_eq
    have hsnd : (0 : L) = p.coeff 1 • e := congrArg Prod.snd hpair_eq
    exact e_ne_zero (hfst.trans hsnd.symm)

end OMA.P_mo_336319

theorem OMA.solution : type_of% @OMA.S_mo_336319.main :=
  OMA.P_mo_336319.solution
