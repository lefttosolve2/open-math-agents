import OMAStatements.S_mo_223780
import Mathlib

namespace OMA.P223780

open OMA.S_mo_223780

/-- integer product of the numerators -/
def Q (k : ℕ) (u : List (Fin 3)) : Mat ℤ := (u.map (numerator k)).prod

/-- cast of integer matrices to rational matrices as a ring homomorphism -/
def cst : Mat ℤ →+* Mat ℚ := (Int.castRingHom ℚ).mapMatrix

/-- reduction mod 5 -/
def red : Mat ℤ →+* Mat (ZMod 5) := (Int.castRingHom (ZMod 5)).mapMatrix

lemma approx_eq (k : ℕ) (i : Fin 3) :
    approxMat k i = (500 * (k : ℚ))⁻¹ • cst (numerator k i) := by
  ext a b
  simp [approxMat, cst, div_eq_inv_mul]

lemma prod_approx (k : ℕ) (u : List (Fin 3)) :
    (u.map (approxMat k)).prod = ((500 * (k : ℚ)) ^ u.length)⁻¹ • cst (Q k u) := by
  induction u with
  | nil => simp [Q]
  | cons i u ih =>
    rw [List.map_cons, List.prod_cons, ih, approx_eq]
    simp only [Q, List.map_cons, List.prod_cons, map_mul, List.length_cons]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, mul_inv]
    ring_nf

lemma red_numerator (k : ℕ) (i : Fin 3) : red (numerator k i) = red (tag i) := by
  ext a b
  have h5 : (5 : ZMod 5) = 0 := by decide
  simp only [red, numerator, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_mul, eq_intCast]
  push_cast
  rw [h5]
  simp

lemma red_apply (A : Mat ℤ) (a b : Fin 2) : red A a b = ((A a b : ℤ) : ZMod 5) := rfl

lemma tag_mul (i j : Fin 3) : tag i * tag j = tag i := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tag, Matrix.mul_apply, Fin.sum_univ_two]

lemma red_Q (k : ℕ) (u : List (Fin 3)) (i : Fin 3) : red (Q k (i :: u)) = red (tag i) := by
  induction u generalizing i with
  | nil => simp [Q, red_numerator]
  | cons j u ih =>
    have : Q k (i :: j :: u) = numerator k i * Q k (j :: u) := by simp [Q]
    rw [this, map_mul, ih, red_numerator, ← map_mul, tag_mul]

lemma red_smul (m : ℤ) (A : Mat ℤ) : red (m • A) = (m : ZMod 5) • red A := by
  ext a b
  simp only [red, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    eq_intCast, Int.cast_mul]

lemma five_dvd_of_zero (p : ℤ) (h : (p : ZMod 5) = 0) : (5 : ℤ) ∣ p := by
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd p 5).1 h

lemma head_eq (k : ℕ) (u v : List (Fin 3)) (p q : ℤ) (hp : ¬ ((5 : ℤ) ∣ p ∧ (5 : ℤ) ∣ q))
    (h : q • Q k u = p • Q k v) : u.head? = v.head? := by
  have hr : (q : ZMod 5) • red (Q k u) = (p : ZMod 5) • red (Q k v) := by
    have := congrArg red h
    rwa [red_smul, red_smul] at this
  rcases u with _ | ⟨i, u'⟩ <;> rcases v with _ | ⟨j, v'⟩
  · rfl
  · exfalso
    rw [red_Q] at hr
    have e00 := congrFun (congrFun hr 0) 0
    have e11 := congrFun (congrFun hr 1) 1
    simp [Q, tag, red_apply] at e00 e11
    exact hp ⟨five_dvd_of_zero p (e00.symm.trans e11), five_dvd_of_zero q e11⟩
  · exfalso
    rw [red_Q] at hr
    have e00 := congrFun (congrFun hr 0) 0
    have e11 := congrFun (congrFun hr 1) 1
    simp [Q, tag, red_apply] at e00 e11
    exact hp ⟨five_dvd_of_zero p e11.symm, five_dvd_of_zero q (e00.trans e11.symm)⟩
  · rw [red_Q, red_Q] at hr
    have e00 := congrFun (congrFun hr 0) 0
    have e10 := congrFun (congrFun hr 1) 0
    simp [tag, red_apply] at e00 e10
    have hfin : ∀ i j : Fin 3, ((i.val : ℕ) : ZMod 5) = (j.val : ZMod 5) → i = j := by decide
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    by_cases hq : (q : ZMod 5) = 0
    · exact absurd ⟨five_dvd_of_zero p (e00.symm.trans hq), five_dvd_of_zero q hq⟩ hp
    · rw [← e00] at e10
      have := mul_left_cancel₀ hq e10
      simp [hfin i j this]

lemma det_numerator (k : ℕ) (hk : 0 < k) (i : Fin 3) : (numerator k i).det ≠ 0 := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  fin_cases i <;>
    simp [numerator, C, tag, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply] <;>
    nlinarith

lemma det_approx (k : ℕ) (hk : 0 < k) (i : Fin 3) : (approxMat k i).det ≠ 0 := by
  rw [approx_eq, Matrix.det_smul]
  have h1 : (cst (numerator k i)).det = (((numerator k i).det : ℤ) : ℚ) := by
    unfold cst
    rw [← RingHom.map_det]
    simp
  rw [h1]
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have := det_numerator k hk i
  have h2 : (((numerator k i).det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast this
  simp only [Fintype.card_fin]
  positivity

lemma head_of_prod (k : ℕ) (hk : 0 < k) (u v : List (Fin 3)) (c : ℚ) (hc : c ≠ 0)
    (h : (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod) : u.head? = v.head? := by
  rw [prod_approx, prod_approx] at h
  have hk' : (500 * (k : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < k := by exact_mod_cast hk
    positivity
  set ρ : ℚ := 500 * (k : ℚ) with hρ
  set d : ℚ := ρ ^ u.length * c * (ρ ^ v.length)⁻¹ with hd
  have h1 : cst (Q k u) = d • cst (Q k v) := by
    have := congrArg (fun A => ρ ^ u.length • A) h
    simp only [smul_smul, smul_eq_mul] at this
    rw [mul_inv_cancel₀ (pow_ne_zero _ hk'), one_smul] at this
    rw [this]
    congr 1
    rw [hd]
    ring
  have h2 : cst ((d.den : ℤ) • Q k u) = cst (d.num • Q k v) := by
    have e1 : cst ((d.den : ℤ) • Q k u) = (d.den : ℚ) • cst (Q k u) := by
      ext a b
      simp only [cst, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        eq_intCast, Int.cast_mul, Int.cast_natCast]
    have e2 : cst (d.num • Q k v) = (d.num : ℚ) • cst (Q k v) := by
      ext a b
      simp only [cst, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        eq_intCast, Int.cast_mul, Int.cast_natCast]
    rw [e1, e2, h1, smul_smul, mul_comm, Rat.mul_den_eq_num]
  have h3 : (d.den : ℤ) • Q k u = d.num • Q k v := by
    have := Matrix.map_injective (Int.cast_injective (α := ℚ)) h2
    exact this
  apply head_eq k u v d.num (d.den : ℤ) _ h3
  rintro ⟨h5, h6⟩
  have h7 := d.reduced
  have : (5 : ℕ) ∣ Nat.gcd d.num.natAbs d.den := Nat.dvd_gcd (by omega) (by omega)
  rw [h7] at this
  omega

lemma free (k : ℕ) (hk : 0 < k) :
    ∀ (u v : List (Fin 3)) (c : ℚ), c ≠ 0 →
      (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod → u = v := by
  intro u
  induction u with
  | nil =>
    intro v c hc h
    have := head_of_prod k hk [] v c hc h
    cases v with
    | nil => rfl
    | cons j v' => simp at this
  | cons i u ih =>
    intro v c hc h
    have hh := head_of_prod k hk (i :: u) v c hc h
    cases v with
    | nil => simp at hh
    | cons j v' =>
      have hij : i = j := by simpa using hh
      subst hij
      have hu : IsUnit (approxMat k i) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_approx k hk i))
      simp only [List.map_cons, List.prod_cons] at h
      rw [← Matrix.mul_smul] at h
      have := (hu.mul_right_inj).1 h
      rw [ih v' c hc this]

end OMA.P223780

theorem OMA.solution : type_of% @OMA.S_mo_223780.main := by
  intro ε hε
  have htag : ∀ i a b, |((OMA.S_mo_223780.tag i a b : ℤ) : ℚ)| ≤ 2 := by
    intro i a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [OMA.S_mo_223780.tag] <;> norm_num
  refine ⟨⌈1 / ε⌉₊ + 1, Nat.succ_pos _, ?_, ?_, ?_⟩
  · intro i a b
    have hk : (1 / ε) < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℚ) := by
      push_cast
      linarith [Nat.le_ceil (1 / ε)]
    set k : ℕ := ⌈1 / ε⌉₊ + 1 with hkdef
    have hkpos : (0 : ℚ) < k := by exact_mod_cast Nat.succ_pos _
    have hdiff : OMA.S_mo_223780.approxMat k i a b - OMA.S_mo_223780.fern i a b
        = ((OMA.S_mo_223780.tag i a b : ℤ) : ℚ) / (500 * k) := by
      simp only [OMA.S_mo_223780.approxMat, OMA.S_mo_223780.fern, OMA.S_mo_223780.numerator,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 500 * k), div_lt_iff₀ (by positivity)]
    have h2 := htag i a b
    have h3 : 1 < ε * k := by
      rw [div_lt_iff₀ hε] at hk
      linarith
    nlinarith
  · exact fun i => OMA.P223780.det_approx _ (Nat.succ_pos _) i
  · exact fun u v c hc h => OMA.P223780.free _ (Nat.succ_pos _) u v c hc h
