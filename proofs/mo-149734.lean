import OMAStatements.S_mo_149734

namespace OMA.X_mo_149734
open OMA.S_mo_149734 LaurentPolynomial

lemma coeff_T_mul (n : ℤ) (a : L) (k : ℤ) : (T n * a).coeff k = a.coeff (k - n) := by
  have := AddMonoidAlgebra.coeff_single_mul_apply a (1:ℚ) n k
  rw [one_mul] at this
  have e : -n + k = k - n := by ring
  rw [e] at this
  exact this

lemma split (a : L) : ∃ b c : L, (∀ k : ℤ, k < 0 → b.coeff k = 0) ∧
    (∀ k : ℤ, -1 < k → c.coeff k = 0) ∧ a = b + c := by
  refine ⟨AddMonoidAlgebra.ofCoeff (a.coeff.filter (fun k => 0 ≤ k)),
    AddMonoidAlgebra.ofCoeff (a.coeff.filter (fun k => ¬ 0 ≤ k)), ?_, ?_, ?_⟩
  · intro k hk
    simp [not_le.mpr hk]
  · intro k hk
    have : 0 ≤ k := by omega
    simp [this]
  · apply LaurentPolynomial.ext
    intro k
    by_cases h : 0 ≤ k <;> simp [Finsupp.filter_apply, h]

noncomputable def i : Sec 1 →ₗ[L] Sec 2 where
  toFun a := fun j => if j = 0 then a 0 else T 1 * a 0
  map_add' a b := by
    funext j
    by_cases h : j = 0 <;> simp [h, mul_add]
  map_smul' c a := by
    funext j
    by_cases h : j = 0 <;> simp [h, mul_left_comm]

noncomputable def p : Sec 2 →ₗ[L] Sec 1 where
  toFun b := fun _ => T 1 * b 0 - b 1
  map_add' a b := by
    funext j
    simp [mul_add]; ring
  map_smul' c a := by
    funext j
    simp [mul_left_comm, mul_sub]

lemma i_zero (a : Sec 1) : i a 0 = a 0 := by simp [i]
lemma i_one (a : Sec 1) : i a 1 = T 1 * a 0 := by simp [i]
lemma p_apply (b : Sec 2) (j : Fin 1) : p b j = T 1 * b 0 - b 1 := rfl

lemma ses : SES (fun _ : Fin 1 => (-2 : ℤ)) (fun _ : Fin 2 => (-1 : ℤ)) (fun _ : Fin 1 => (0 : ℤ)) i p := by
  intro t v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha j k hk
    have ha0 := ha 0
    cases v
    · simp only [Bool.false_eq_true, if_false] at hk ha0
      fin_cases j
      · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, i_zero]; exact ha0 k hk
      · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, i_one, coeff_T_mul]
        exact ha0 _ (by omega)
    · simp only [if_true] at hk ha0
      fin_cases j
      · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, i_zero]; exact ha0 k (by omega)
      · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, i_one, coeff_T_mul]
        exact ha0 _ (by omega)
  · intro b hb j k hk
    have hb0 := hb 0
    have hb1 := hb 1
    rw [p_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_mul]
    cases v
    · simp only [Bool.false_eq_true, if_false] at hk hb0 hb1
      rw [hb0 _ (by omega), hb1 _ hk, sub_zero]
    · simp only [if_true] at hk hb0 hb1
      rw [hb0 _ (by omega), hb1 _ (by omega), sub_zero]
  · intro a a' h
    have := congrFun h 0
    rw [i_zero, i_zero] at this
    funext j
    rw [Subsingleton.elim j 0]; exact this
  · intro b hb
    constructor
    · intro hp
      have h1 : T 1 * b 0 = b 1 := by
        have := congrFun hp 0
        rw [p_apply] at this
        exact sub_eq_zero.mp this
      refine ⟨fun _ => b 0, ?_, ?_⟩
      · intro j k hk
        have hb0 := hb 0
        have hb1 := hb 1
        cases v
        · simp only [Bool.false_eq_true, if_false] at hk hb0 hb1
          exact hb0 k hk
        · simp only [if_true] at hk hb0 hb1
          have := hb1 (k+1) (by omega)
          rw [← h1, coeff_T_mul] at this
          simpa using this
      · funext j
        fin_cases j
        · exact i_zero _
        · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, i_one]; exact h1
    · rintro ⟨a, -, rfl⟩
      funext j
      rw [p_apply, i_zero, i_one, sub_self]; rfl
  · intro c hc
    have hc0 := hc 0
    cases v
    · simp only [Bool.false_eq_true, if_false] at hc0
      refine ⟨fun j => if j = 0 then 0 else - c 0, ?_, ?_⟩
      · intro j k hk
        simp only [Bool.false_eq_true, if_false] at hk
        by_cases hj : j = 0
        · simp [hj]
        · simp [hj, hc0 k hk]
      · funext j
        rw [p_apply, Subsingleton.elim j 0]
        simp
    · simp only [if_true] at hc0
      refine ⟨fun j => if j = 0 then T (-1) * c 0 else 0, ?_, ?_⟩
      · intro j k hk
        simp only [if_true] at hk
        by_cases hj : j = 0
        · simp only [hj, if_true]
          rw [coeff_T_mul]
          exact hc0 _ (by omega)
        · simp [hj]
      · funext j
        rw [p_apply, Subsingleton.elim j 0]
        simp only [if_true]
        rw [← mul_assoc, ← T_add]
        simp

lemma reg_of (r : ℕ) (d : Fin r → ℤ) (m : ℤ) (h : ∀ j, -1 ≤ d j + (m - 1)) : reg d m := by
  intro a
  choose b c hb hc habc using fun j => split (a j)
  refine ⟨b, c, ?_, ?_, ?_⟩
  · intro j k hk
    simp only [Bool.false_eq_true, if_false] at hk
    exact hb j k hk
  · intro j k hk
    simp only [if_true] at hk
    exact hc j k (by have := h j; omega)
  · funext j
    exact habc j

lemma not_reg : ¬ reg (fun _ : Fin 1 => (-2 : ℤ)) 1 := by
  intro h
  obtain ⟨b, c, hb, hc, habc⟩ := h (fun _ => T (-1))
  have h1 := hb 0 (-1)
  have h2 := hc 0 (-1)
  simp only [Bool.false_eq_true, if_false, if_true] at h1 h2
  have h3 := congrArg (fun x : L => x.coeff (-1)) (congrFun habc 0)
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h3
  rw [h1 (by norm_num), h2 (by norm_num)] at h3
  simp at h3

end OMA.X_mo_149734

open OMA.S_mo_149734 OMA.X_mo_149734 LaurentPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149734.main) := by
  intro h
  refine not_reg (h (fun _ : Fin 1 => (-2 : ℤ)) (fun _ : Fin 2 => (-1 : ℤ)) (fun _ : Fin 1 => (0 : ℤ)) i p 1 ses ?_ ?_)
  · exact reg_of _ _ _ (fun j => by norm_num)
  · exact reg_of _ _ _ (fun j => by norm_num)
