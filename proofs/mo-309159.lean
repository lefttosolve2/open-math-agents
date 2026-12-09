import OMAStatements.S_mo_309159

open OMA.S_mo_309159 Matrix

namespace MO309159

variable {k : ℕ}

/-- Kronecker delta on `Fin k`. -/
def dl (a b : Fin k) : ℝ := if a = b then 1 else 0

/-- The second compound matrix (the `2 × 2` minors) of `A`. -/
def cmp (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Pairs k) (Pairs k) ℝ := fun x y =>
  A x.1.1 y.1.1 * A x.1.2 y.1.2 - A x.1.1 y.1.2 * A x.1.2 y.1.1

/-- The additive compound matrix of `Y`: the matrix of `A ↦ Y A + A Yᵀ` on skew matrices. -/
def acmp (Y : Matrix (Fin k) (Fin k) ℝ) : Matrix (Pairs k) (Pairs k) ℝ := fun x y =>
  (Y x.1.1 y.1.1 * dl x.1.2 y.1.2 + dl x.1.1 y.1.1 * Y x.1.2 y.1.2)
    - (Y x.1.1 y.1.2 * dl x.1.2 y.1.1 + dl x.1.1 y.1.2 * Y x.1.2 y.1.1)

/-- The mixed compound of two matrices. -/
def mix (A B : Matrix (Fin k) (Fin k) ℝ) : Matrix (Pairs k) (Pairs k) ℝ := fun x y =>
  A x.1.1 y.1.1 * B x.1.2 y.1.2 - A x.1.1 y.1.2 * B x.1.2 y.1.1
    + (B x.1.1 y.1.1 * A x.1.2 y.1.2 - B x.1.1 y.1.2 * A x.1.2 y.1.1)

lemma sum_pairs (u G : Fin k → Fin k → ℝ) (hG : ∀ a b, G a b = - G b a) :
    ∑ x : Pairs k, (u x.1.1 x.1.2 - u x.1.2 x.1.1) * G x.1.1 x.1.2
      = ∑ a, ∑ b, u a b * G a b := by
  have hdiag : ∀ a, G a a = 0 := fun a => by have := hG a a; linarith
  have h1 : ∑ x : Pairs k, (u x.1.1 x.1.2 - u x.1.2 x.1.1) * G x.1.1 x.1.2
      = ∑ y : Fin k × Fin k,
          if y.1 < y.2 then (u y.1 y.2 - u y.2 y.1) * G y.1 y.2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun y : Fin k × Fin k => y.1 < y.2) _ (fun y => by simp)
      (fun y : Fin k × Fin k => (u y.1 y.2 - u y.2 y.1) * G y.1 y.2)).symm
  have hswap : ∑ y : Fin k × Fin k, (if y.2 < y.1 then u y.1 y.2 * G y.1 y.2 else 0)
      = ∑ y : Fin k × Fin k, (if y.1 < y.2 then u y.2 y.1 * G y.2 y.1 else 0) :=
    (Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun y => rfl)).symm
  have h2 : ∑ y : Fin k × Fin k,
        (if y.1 < y.2 then (u y.1 y.2 - u y.2 y.1) * G y.1 y.2 else 0)
      = ∑ y : Fin k × Fin k, (if y.1 < y.2 then u y.1 y.2 * G y.1 y.2 else 0)
        + ∑ y : Fin k × Fin k, (if y.2 < y.1 then u y.1 y.2 * G y.1 y.2 else 0) := by
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs with h
    · rw [hG y.2 y.1]; ring
    · simp
  have h3 : ∑ y : Fin k × Fin k, (if y.1 < y.2 then u y.1 y.2 * G y.1 y.2 else 0)
        + ∑ y : Fin k × Fin k, (if y.2 < y.1 then u y.1 y.2 * G y.1 y.2 else 0)
      = ∑ y : Fin k × Fin k, u y.1 y.2 * G y.1 y.2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rcases lt_trichotomy y.1 y.2 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h, hdiag]
    · simp [h, not_lt.mpr h.le]
  rw [h1, h2, h3, ← Fintype.sum_prod_type']

lemma cmp_mul (A B : Matrix (Fin k) (Fin k) ℝ) : cmp A * cmp B = cmp (A * B) := by
  ext x y
  rw [Matrix.mul_apply]
  have h := sum_pairs (fun c d => A x.1.1 c * A x.1.2 d)
    (fun c d => B c y.1.1 * B d y.1.2 - B c y.1.2 * B d y.1.1) (fun a b => by ring)
  have e1 : ∑ z : Pairs k, cmp A x z * cmp B z y
      = ∑ z : Pairs k, (A x.1.1 z.1.1 * A x.1.2 z.1.2 - A x.1.1 z.1.2 * A x.1.2 z.1.1)
          * (B z.1.1 y.1.1 * B z.1.2 y.1.2 - B z.1.1 y.1.2 * B z.1.2 y.1.1) := rfl
  rw [e1, h]
  simp only [cmp, Matrix.mul_apply, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => by ring))

lemma cmp_one : cmp (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  ext x y
  obtain ⟨⟨a, b⟩, hab⟩ := x
  obtain ⟨⟨c, d⟩, hcd⟩ := y
  simp only [cmp, Matrix.one_apply, Subtype.mk.injEq, Prod.mk.injEq]
  have key : (if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) = 0 := by
    by_cases h1 : a = d
    · by_cases h2 : b = c
      · exfalso
        rw [h1, h2] at hab
        exact lt_asymm hcd hab
      · simp [h2]
    · simp [h1]
  rw [key, sub_zero]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]

lemma acmp_diag (d : Fin k → ℝ) :
    acmp (diagonal d) = diagonal (fun x : Pairs k => d x.1.1 + d x.1.2) := by
  ext x y
  obtain ⟨⟨a, b⟩, hab⟩ := x
  obtain ⟨⟨c, e⟩, hce⟩ := y
  simp only [acmp, dl, diagonal_apply, Subtype.mk.injEq, Prod.mk.injEq]
  have hne : ¬ (a = e ∧ b = c) := by
    rintro ⟨h1, h2⟩
    rw [h1, h2] at hab
    exact lt_asymm hce hab
  have z1 : (if a = e then d a else 0) * (if b = c then (1 : ℝ) else 0) = 0 := by
    by_cases h3 : a = e
    · have h4 : b ≠ c := fun h4 => hne ⟨h3, h4⟩
      simp [h4]
    · simp [h3]
  have z2 : (if a = e then (1 : ℝ) else 0) * (if b = c then d b else 0) = 0 := by
    by_cases h3 : a = e
    · have h4 : b ≠ c := fun h4 => hne ⟨h3, h4⟩
      simp [h4]
    · simp [h3]
  rw [z1, z2, add_zero, sub_zero]
  by_cases h1 : a = c <;> by_cases h2 : b = e <;> simp [h1, h2]

lemma M_eq (Y : Matrix (Fin k) (Fin k) ℝ) (hY : ∀ i j, Y i j = Y j i) : M k Y = acmp Y := by
  ext x y
  obtain ⟨⟨i, a⟩, hia⟩ := x
  obtain ⟨⟨j, b⟩, hjb⟩ := y
  simp only [M, acmp, lowerBlock, dl]
  rcases lt_trichotomy i j with h | h | h
  · -- block above the diagonal
    have hne : i ≠ j := h.ne
    have hnlt : ¬ j < i := not_lt.mpr h.le
    have hib : i ≠ b := (h.trans hjb).ne
    rw [if_neg hne, if_neg hnlt]
    simp only [hne, hib, if_false, zero_mul, add_zero]
    rcases lt_trichotomy a j with ha | ha | ha
    · have hab : a ≠ b := (ha.trans hjb).ne
      have haj : a ≠ j := ha.ne
      simp [ha, hab, haj]
    · subst ha
      have hab : a ≠ b := hjb.ne
      simp [hab, hY b i]
    · have haj : a ≠ j := ha.ne'
      simp only [not_lt.mpr ha.le, haj, if_false, mul_zero, sub_zero]
      by_cases hab : b = a
      · subst hab
        simp [hY i j]
      · have hab' : a ≠ b := fun e => hab e.symm
        simp [hab, hab']
  · -- diagonal block
    subst h
    have hai : a ≠ i := hia.ne'
    have hib : i ≠ b := hjb.ne
    simp only [if_true, hai, hib, if_false, mul_zero, zero_mul, add_zero, one_mul, sub_zero]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  · -- block below the diagonal
    have hne : i ≠ j := h.ne'
    have haj : a ≠ j := (h.trans hia).ne'
    rw [if_neg hne, if_pos h]
    simp only [hne, haj, if_false, mul_zero, zero_mul, add_zero]
    rcases lt_trichotomy b i with hb | hb | hb
    · have hab : a ≠ b := (hb.trans hia).ne'
      have hib : i ≠ b := hb.ne'
      simp [hb, hab, hib]
    · subst hb
      have hab : a ≠ b := hia.ne'
      simp [hab]
    · have hib : i ≠ b := hb.ne
      have hbi : b ≠ i := hb.ne'
      simp only [not_lt.mpr hb.le, hbi, hib, if_false, zero_mul]
      by_cases hab : a = b
      · simp [hab]
      · simp [hab]

lemma sum_dl_left (f : Fin k → ℝ) (a : Fin k) : ∑ d, dl a d * f d = f a := by
  simp [dl]

lemma acmp_mul_cmp (Y Q : Matrix (Fin k) (Fin k) ℝ) : acmp Y * cmp Q = mix (Y * Q) Q := by
  ext x y
  rw [Matrix.mul_apply]
  have h := sum_pairs (fun c d => Y x.1.1 c * dl x.1.2 d + dl x.1.1 c * Y x.1.2 d)
    (fun c d => Q c y.1.1 * Q d y.1.2 - Q c y.1.2 * Q d y.1.1) (fun a b => by ring)
  have e1 : ∑ z : Pairs k, acmp Y x z * cmp Q z y
      = ∑ z : Pairs k,
          ((Y x.1.1 z.1.1 * dl x.1.2 z.1.2 + dl x.1.1 z.1.1 * Y x.1.2 z.1.2)
            - (Y x.1.1 z.1.2 * dl x.1.2 z.1.1 + dl x.1.1 z.1.2 * Y x.1.2 z.1.1))
          * (Q z.1.1 y.1.1 * Q z.1.2 y.1.2 - Q z.1.1 y.1.2 * Q z.1.2 y.1.1) := rfl
  rw [e1, h]
  have e2 : ∑ a, ∑ b, (Y x.1.1 a * dl x.1.2 b + dl x.1.1 a * Y x.1.2 b)
        * (Q a y.1.1 * Q b y.1.2 - Q a y.1.2 * Q b y.1.1)
      = ∑ a, Y x.1.1 a * (Q a y.1.1 * Q x.1.2 y.1.2 - Q a y.1.2 * Q x.1.2 y.1.1)
        + ∑ b, Y x.1.2 b * (Q x.1.1 y.1.1 * Q b y.1.2 - Q x.1.1 y.1.2 * Q b y.1.1) := by
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sum_dl_left (fun b => Y x.1.1 a * (Q a y.1.1 * Q b y.1.2 - Q a y.1.2 * Q b y.1.1))
        x.1.2]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← sum_dl_left (fun a => Y x.1.2 b * (Q a y.1.1 * Q b y.1.2 - Q a y.1.2 * Q b y.1.1))
        x.1.1]
      exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [e2]
  simp only [mix, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun c _ => by ring)

lemma cmp_mul_acmp (Q D : Matrix (Fin k) (Fin k) ℝ) : cmp Q * acmp D = mix (Q * D) Q := by
  ext x y
  rw [Matrix.mul_apply]
  have h := sum_pairs (fun c d => D c y.1.1 * dl d y.1.2 + dl c y.1.1 * D d y.1.2)
    (fun c d => Q x.1.1 c * Q x.1.2 d - Q x.1.1 d * Q x.1.2 c) (fun a b => by ring)
  have e1 : ∑ z : Pairs k, cmp Q x z * acmp D z y
      = ∑ z : Pairs k,
          ((D z.1.1 y.1.1 * dl z.1.2 y.1.2 + dl z.1.1 y.1.1 * D z.1.2 y.1.2)
            - (D z.1.2 y.1.1 * dl z.1.1 y.1.2 + dl z.1.2 y.1.1 * D z.1.1 y.1.2))
          * (Q x.1.1 z.1.1 * Q x.1.2 z.1.2 - Q x.1.1 z.1.2 * Q x.1.2 z.1.1) :=
    Finset.sum_congr rfl (fun z _ => by simp only [cmp, acmp]; ring)
  rw [e1, h]
  have hsym : ∀ a b : Fin k, dl a b = dl b a := fun a b => by
    simp only [dl]
    by_cases hab : a = b
    · simp [hab]
    · have hba : b ≠ a := fun e => hab e.symm
      simp [hab, hba]
  have e2 : ∑ a, ∑ b, (D a y.1.1 * dl b y.1.2 + dl a y.1.1 * D b y.1.2)
        * (Q x.1.1 a * Q x.1.2 b - Q x.1.1 b * Q x.1.2 a)
      = ∑ a, D a y.1.1 * (Q x.1.1 a * Q x.1.2 y.1.2 - Q x.1.1 y.1.2 * Q x.1.2 a)
        + ∑ b, D b y.1.2 * (Q x.1.1 y.1.1 * Q x.1.2 b - Q x.1.1 b * Q x.1.2 y.1.1) := by
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sum_dl_left (fun b => D a y.1.1 * (Q x.1.1 a * Q x.1.2 b - Q x.1.1 b * Q x.1.2 a))
        y.1.2]
      exact Finset.sum_congr rfl (fun b _ => by rw [hsym b y.1.2]; ring)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← sum_dl_left (fun a => D b y.1.2 * (Q x.1.1 a * Q x.1.2 b - Q x.1.1 b * Q x.1.2 a))
        y.1.1]
      exact Finset.sum_congr rfl (fun a _ => by rw [hsym a y.1.1]; ring)
  rw [e2]
  simp only [mix, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun c _ => by ring)

end MO309159

open MO309159 in
theorem OMA.solution : type_of% @OMA.S_mo_309159.main := by
  intro k Y hY
  have hsymm : ∀ i j, Y i j = Y j i := fun i j => by
    have h := hY.apply j i
    simpa using h
  have hspec := hY.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hspec
  have hUU : star (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
      * (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) = 1 :=
    Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have hUU' : (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
      * star (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) = 1 :=
    Unitary.coe_mul_star_self hY.eigenvectorUnitary
  generalize (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) = U at hspec hUU hUU'
  generalize hY.eigenvalues = d at hspec ⊢
  have hYU : Y * U = U * diagonal d := by
    calc Y * U = U * diagonal d * star U * U := by rw [← hspec]
      _ = U * diagonal d := by rw [Matrix.mul_assoc (U * diagonal d), hUU, Matrix.mul_one]
  have hcomm : acmp Y * cmp U = cmp U * acmp (diagonal d) := by
    rw [acmp_mul_cmp, cmp_mul_acmp, hYU]
  have hinv : cmp U * cmp (star U) = 1 := by rw [cmp_mul, hUU', cmp_one]
  have hdet : (cmp U).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [M_eq Y hsymm]
  have h1 := congrArg Matrix.det hcomm
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (cmp U).det] at h1
  rw [mul_right_cancel₀ hdet h1, acmp_diag, Matrix.det_diagonal]
