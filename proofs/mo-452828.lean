import OMAStatements.S_mo_452828

open OMA.S_mo_452828 Polynomial

namespace OMA.P_mo_452828

lemma pow_Isq (n : ℕ) : Isq ^ n = Ideal.span {(X : ℂ[X]) ^ (2 * n)} := by
  rw [Isq, Ideal.span_singleton_pow, ← pow_mul]

lemma mem_Isq_pow (a : ℂ[X]) (n : ℕ) : a ∈ Isq ^ n ↔ X ^ (2 * n) ∣ a := by
  rw [pow_Isq, Ideal.mem_span_singleton]

lemma mem_Isq (a : ℂ[X]) : a ∈ Isq ↔ X ^ 2 ∣ a := by
  rw [Isq, Ideal.mem_span_singleton]

/-- The `n`-th coefficient of an element of the Rees algebra is divisible by `x^(2n)`. -/
lemma coeff_dvd (p : reesAlgebra Isq) (n : ℕ) : X ^ (2 * n) ∣ (p : ℂ[X][X]).coeff n :=
  (mem_Isq_pow _ n).mp ((mem_reesAlgebra_iff Isq _).mp p.2 n)

/-- A derivation maps `(x^(k+1))` into `(x^k)`. -/
lemma der_dvd (δ : Derivation ℂ ℂ[X] ℂ[X]) (k : ℕ) (a : ℂ[X]) (h : X ^ (k + 1) ∣ a) :
    X ^ k ∣ δ a := by
  obtain ⟨g, rfl⟩ := h
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  apply dvd_add
  · exact Dvd.dvd.mul_right (pow_dvd_pow X (Nat.le_succ k)) _
  · exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right _ _) _) _

lemma coeff_mul_one (P Q : ℂ[X][X]) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

/-- The preimage in `R(I)` of the maximal admissible ideal. -/
noncomputable def P0 : Ideal (reesAlgebra Isq) where
  carrier := {p | X ^ 2 ∣ (p : ℂ[X][X]).coeff 0 ∧ X ^ 3 ∣ (p : ℂ[X][X]).coeff 1}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    refine ⟨?_, ?_⟩
    · rw [Subalgebra.coe_add, coeff_add]
      exact dvd_add ha0 hb0
    · rw [Subalgebra.coe_add, coeff_add]
      exact dvd_add ha1 hb1
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · rw [ZeroMemClass.coe_zero, coeff_zero]
      exact dvd_zero _
    · rw [ZeroMemClass.coe_zero, coeff_zero]
      exact dvd_zero _
  smul_mem' := by
    rintro c p ⟨hp0, hp1⟩
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, Subalgebra.coe_mul, mul_coeff_zero]
      exact Dvd.dvd.mul_left hp0 _
    · rw [smul_eq_mul, Subalgebra.coe_mul, coeff_mul_one]
      apply dvd_add (Dvd.dvd.mul_left hp1 _)
      have hc1 : X ^ 2 ∣ (c : ℂ[X][X]).coeff 1 := by simpa using coeff_dvd c 1
      have h4 : X ^ 2 * X ^ 2 ∣ (c : ℂ[X][X]).coeff 1 * (p : ℂ[X][X]).coeff 0 :=
        mul_dvd_mul hc1 hp0
      rw [← pow_add] at h4
      exact dvd_trans (pow_dvd_pow X (by norm_num)) h4

lemma mem_P0 (p : reesAlgebra Isq) :
    p ∈ P0 ↔ X ^ 2 ∣ (p : ℂ[X][X]).coeff 0 ∧ X ^ 3 ∣ (p : ℂ[X][X]).coeff 1 := Iff.rfl

lemma IR_le : IR ≤ P0 := by
  rw [IR, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, mem_P0, Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply]
  refine ⟨?_, ?_⟩
  · rw [coeff_C_zero]
    simpa using (mem_Isq a).mp ha
  · rw [coeff_C_succ]
    exact dvd_zero _

/-- The maximal admissible ideal. -/
noncomputable def J0 : Ideal Abar := Ideal.map (Ideal.Quotient.mk IR) P0

lemma mem_J0 (p : reesAlgebra Isq) : Ideal.Quotient.mk IR p ∈ J0 ↔ p ∈ P0 := by
  rw [J0, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    sup_eq_left.mpr IR_le]

/-- The element of `R(I)` representing `δ̄` of the class of `p`. -/
lemma exists_q (δ : Derivation ℂ ℂ[X] ℂ[X]) (p : reesAlgebra Isq) :
    ∃ q : reesAlgebra Isq, ∀ n, (q : ℂ[X][X]).coeff n = δ ((p : ℂ[X][X]).coeff (n + 1)) := by
  set P : ℂ[X][X] := (p : ℂ[X][X]) with hP
  set Q : ℂ[X][X] := ∑ n ∈ Finset.range P.natDegree, monomial n (δ (P.coeff (n + 1))) with hQdef
  have hQ : ∀ m, Q.coeff m = δ (P.coeff (m + 1)) := by
    intro m
    rw [hQdef, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [Finset.mem_range, not_lt] at hm
      rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hmem : Q ∈ reesAlgebra Isq := by
    rw [mem_reesAlgebra_iff]
    intro i
    rw [hQ, mem_Isq_pow]
    have h1 : X ^ (2 * i + 1) ∣ δ (P.coeff (i + 1)) := by
      apply der_dvd δ (2 * i + 1)
      have := coeff_dvd p (i + 1)
      rwa [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at this
    exact dvd_trans (pow_dvd_pow X (by omega)) h1
  exact ⟨⟨Q, hmem⟩, hQ⟩

lemma adm_J0 : Admissible J0 := by
  refine ⟨fun p hp => ?_, fun δ p q hq hp => ?_⟩
  · rw [mem_J0] at hp
    exact (mem_Isq _).mpr hp.1
  · rw [mem_J0] at hp ⊢
    refine ⟨?_, ?_⟩
    · rw [hq 0]
      exact der_dvd δ 2 _ hp.2
    · rw [hq 1]
      apply der_dvd δ 3 _
      simpa using coeff_dvd p 2

lemma le_J0 (J' : Ideal Abar) (hJ : Admissible J') : J' ≤ J0 := by
  intro y hy
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [mem_J0]
  have h0 : X ^ 2 ∣ (p : ℂ[X][X]).coeff 0 := (mem_Isq _).mp (hJ.1 p hy)
  obtain ⟨q, hq⟩ := exists_q derivative' p
  have hq0 : X ^ 2 ∣ (q : ℂ[X][X]).coeff 0 := (mem_Isq _).mp (hJ.1 q (hJ.2 derivative' p q hq hy))
  rw [hq 0] at hq0
  have hp1 : X ^ 2 ∣ (p : ℂ[X][X]).coeff 1 := by simpa using coeff_dvd p 1
  refine ⟨h0, ?_⟩
  rw [X_pow_dvd_iff] at hq0 hp1 ⊢
  intro d hd
  rcases (show d < 2 ∨ d = 2 by omega) with h | rfl
  · exact hp1 d h
  · have h2 := hq0 1 (by norm_num)
    rw [derivative'_apply, coeff_derivative] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · norm_num at h3

/-- Coordinates on `R(I) / P0`. -/
noncomputable def φ : reesAlgebra Isq →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun p := ![((p : ℂ[X][X]).coeff 0).coeff 0, ((p : ℂ[X][X]).coeff 0).coeff 1,
    ((p : ℂ[X][X]).coeff 1).coeff 2]
  map_add' a b := by
    ext i
    fin_cases i <;> simp
  map_smul' c a := by
    ext i
    fin_cases i <;> simp

lemma φ_surj : Function.Surjective φ := by
  intro w
  let P : ℂ[X][X] := C (C (w 0) + C (w 1) * X) + monomial 1 (C (w 2) * X ^ 2)
  have hmem : P ∈ reesAlgebra Isq := by
    rw [mem_reesAlgebra_iff]
    intro i
    rcases i with _ | _ | i
    · rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · simp only [P, coeff_add, coeff_C, coeff_monomial]
      simp only [zero_add, one_ne_zero, if_false, if_true, pow_one]
      exact (mem_Isq _).mpr (dvd_mul_left _ _)
    · simp only [P, coeff_add, coeff_C, coeff_monomial]
      simp
  refine ⟨⟨P, hmem⟩, ?_⟩
  ext i
  fin_cases i <;> simp [φ, P, coeff_C, coeff_monomial, coeff_X]

lemma ker_eq : ∀ p : reesAlgebra Isq, p ∈ P0 ↔ φ p = 0 := by
  intro p
  rw [mem_P0]
  constructor
  · rintro ⟨h0, h1⟩
    rw [X_pow_dvd_iff] at h0 h1
    ext i
    fin_cases i
    · simpa [φ] using h0 0 (by norm_num)
    · simpa [φ] using h0 1 (by norm_num)
    · simpa [φ] using h1 2 (by norm_num)
  · intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at e0 e1 e2
    have hp1 : X ^ 2 ∣ (p : ℂ[X][X]).coeff 1 := by simpa using coeff_dvd p 1
    rw [X_pow_dvd_iff] at hp1
    refine ⟨?_, ?_⟩
    · rw [X_pow_dvd_iff]
      intro d hd
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · simpa using e0
      · simpa using e1
    · rw [X_pow_dvd_iff]
      intro d hd
      rcases (show d < 2 ∨ d = 2 by omega) with h' | rfl
      · exact hp1 d h'
      · simpa using e2

end OMA.P_mo_452828

open OMA.P_mo_452828

theorem OMA.solution : type_of% @OMA.S_mo_452828.main := by
  refine ⟨J0, adm_J0, le_J0, ?_⟩
  let π : reesAlgebra Isq →ₗ[ℂ] Abar ⧸ J0 :=
    (Submodule.Quotient.restrictScalarsEquiv ℂ J0).toLinearMap.comp
      ((Submodule.mkQ (J0.restrictScalars ℂ)).comp (Ideal.Quotient.mkₐ ℂ IR).toLinearMap)
  have hπp : ∀ p, π p = Submodule.Quotient.mk (Ideal.Quotient.mk IR p) := fun _ => rfl
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective J0 y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨p, hπp p⟩
  have hker : LinearMap.ker π = LinearMap.ker φ := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← ker_eq, ← mem_J0, hπp]
    exact Submodule.Quotient.mk_eq_zero J0
  let e : (Abar ⧸ J0) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    ((π.quotKerEquivOfSurjective hπ).symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans
      (φ.quotKerEquivOfSurjective φ_surj)
  exact e.finrank_eq.trans (Module.finrank_fin_fun ℂ)
