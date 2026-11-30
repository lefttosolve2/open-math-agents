import OMAStatements.S_mo_251464

namespace OMA.X_mo_251464

open MvPolynomial

abbrev R : Type := MvPolynomial (Fin 3) ℚ

noncomputable def Y : R := X 0
noncomputable def Z : R := X 1
noncomputable def W : R := X 2
noncomputable def a : R := 1 + W
noncomputable def b : R := 1 + Z * a
noncomputable def c : R := 1 + Y * a * b

/-- The three generators `a b Y, a c Z, b c W`. -/
noncomputable def f : Fin 3 → R := ![a * b * Y, a * c * Z, b * c * W]

/-- Kill the first `k` variables. -/
noncomputable def ψ (k : ℕ) : R →ₐ[ℚ] R := aeval fun i : Fin 3 => if (i : ℕ) < k then 0 else X i

noncomputable def P (k : ℕ) : Ideal R := RingHom.ker (ψ k)

instance (k : ℕ) : (P k).IsPrime := RingHom.ker_isPrime _

theorem ψ_X (k : ℕ) (i : Fin 3) : ψ k (X i) = if (i : ℕ) < k then 0 else X i := by
  simp [ψ]

theorem P_mono (k : ℕ) : P k ≤ P (k + 1) := by
  intro p hp
  have hcomp : (ψ (k + 1)).comp (ψ k) = ψ (k + 1) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, ψ_X]
    by_cases h : (i : ℕ) < k
    · rw [if_pos h, if_pos (by omega), map_zero]
    · rw [if_neg h, ψ_X]
  change ψ (k + 1) p = 0
  rw [← hcomp, AlgHom.comp_apply]
  change ψ k p = 0 at hp
  rw [hp, map_zero]

theorem P_lt (k : ℕ) (hk : k < 3) : P k < P (k + 1) := by
  refine lt_of_le_of_ne (P_mono k) fun h => ?_
  have h1 : (X ⟨k, hk⟩ : R) ∈ P (k + 1) := by
    change ψ (k + 1) (X ⟨k, hk⟩) = 0
    rw [ψ_X, if_pos (by simp)]
  rw [← h] at h1
  change ψ k (X ⟨k, hk⟩) = 0 at h1
  rw [ψ_X, if_neg (by simp)] at h1
  exact X_ne_zero _ h1

theorem bot_lt_P1 : (⊥ : Ideal R) < P 1 := by
  refine bot_lt_iff_ne_bot.2 fun h => ?_
  have h1 : (X 0 : R) ∈ P 1 := by
    change ψ 1 (X 0) = 0
    rw [ψ_X, if_pos (by simp)]
  rw [h, Ideal.mem_bot] at h1
  exact X_ne_zero _ h1

theorem height_P3 : 3 ≤ (P 3).height := by
  have h0 := Ideal.height_add_one_le_of_lt_of_isPrime bot_lt_P1
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (P_lt 1 (by norm_num))
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (P_lt 2 (by norm_num))
  have hb : (0 : ℕ∞) ≤ (⊥ : Ideal R).height := bot_le
  calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ (⊥ : Ideal R).height + 1 + 1 + 1 := by gcongr
    _ ≤ (P 1).height + 1 + 1 := by gcongr
    _ ≤ (P 2).height + 1 := by gcongr
    _ ≤ (P 3).height := h2

/-- A prime containing all three variables contains `P 3`. -/
theorem P3_le (Q : Ideal R) (hY : Y ∈ Q) (hZ : Z ∈ Q) (hW : W ∈ Q) : P 3 ≤ Q := by
  intro p hp
  have hcomp : (Ideal.Quotient.mkₐ ℚ Q).comp (ψ 3) = Ideal.Quotient.mkₐ ℚ Q := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, ψ_X, if_pos i.isLt, map_zero]
    symm
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    fin_cases i
    · exact hY
    · exact hZ
    · exact hW
  have : Ideal.Quotient.mkₐ ℚ Q p = 0 := by
    rw [← hcomp, AlgHom.comp_apply]
    change ψ 3 p = 0 at hp
    rw [hp, map_zero]
  rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this

theorem gens_mem (Q : Ideal R) [hQ : Q.IsPrime] (h : Ideal.span (Set.range f) ≤ Q) :
    Y ∈ Q ∧ Z ∈ Q ∧ W ∈ Q := by
  have g0 : a * b * Y ∈ Q := h (Ideal.subset_span ⟨0, rfl⟩)
  have g1 : a * c * Z ∈ Q := h (Ideal.subset_span ⟨1, rfl⟩)
  have g2 : b * c * W ∈ Q := h (Ideal.subset_span ⟨2, rfl⟩)
  have one_nm : (1 : R) ∉ Q := fun h1 => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1)
  have hab : a ∈ Q → b ∉ Q := fun ha hb => one_nm (by
    have : b - Z * a = 1 := by unfold b; ring
    rw [← this]; exact Q.sub_mem hb (Q.mul_mem_left _ ha))
  have hcab : a * b ∈ Q → c ∉ Q := fun hab hc => one_nm (by
    have : c - Y * (a * b) = 1 := by unfold c; ring
    rw [← this]; exact Q.sub_mem hc (Q.mul_mem_left _ hab))
  have hWa : W ∈ Q → a ∉ Q := fun hw ha => one_nm (by
    have : a - W = 1 := by unfold a; ring
    rw [← this]; exact Q.sub_mem ha hw)
  have hZb : Z ∈ Q → a ∉ Q → b ∉ Q := fun hz _ hb => one_nm (by
    have : b - a * Z = 1 := by unfold b; ring
    rw [← this]; exact Q.sub_mem hb (Q.mul_mem_left _ hz))
  have hYc : Y ∈ Q → c ∉ Q := fun hy hc => one_nm (by
    have : c - (a * b) * Y = 1 := by unfold c; ring
    rw [← this]; exact Q.sub_mem hc (Q.mul_mem_left _ hy))
  have ha : a ∉ Q := by
    intro ha
    have hb := hab ha
    have hc := hcab (Q.mul_mem_right _ ha)
    rcases hQ.mem_or_mem g2 with h' | hw
    · rcases hQ.mem_or_mem h' with h'' | h''
      · exact hb h''
      · exact hc h''
    · exact hWa hw ha
  have hb : b ∉ Q := by
    intro hb
    have hc := hcab (Q.mul_mem_left _ hb)
    rcases hQ.mem_or_mem g1 with h' | hz
    · rcases hQ.mem_or_mem h' with h'' | h''
      · exact ha h''
      · exact hc h''
    · exact hZb hz ha hb
  have hc : c ∉ Q := by
    intro hc
    rcases hQ.mem_or_mem g0 with h' | hy
    · rcases hQ.mem_or_mem h' with h'' | h''
      · exact ha h''
      · exact hb h''
    · exact hYc hy hc
  refine ⟨?_, ?_, ?_⟩
  · rcases hQ.mem_or_mem g0 with h' | hy
    · rcases hQ.mem_or_mem h' with h'' | h''
      · exact absurd h'' ha
      · exact absurd h'' hb
    · exact hy
  · rcases hQ.mem_or_mem g1 with h' | hz
    · rcases hQ.mem_or_mem h' with h'' | h''
      · exact absurd h'' ha
      · exact absurd h'' hc
    · exact hz
  · rcases hQ.mem_or_mem g2 with h' | hw
    · rcases hQ.mem_or_mem h' with h'' | h''
      · exact absurd h'' hb
      · exact absurd h'' hc
    · exact hw

theorem I_le_P3 : Ideal.span (Set.range f) ≤ P 3 := by
  rw [Ideal.span_le]
  have hY : Y ∈ P 3 := by change ψ 3 (X 0) = 0; rw [ψ_X, if_pos (by simp)]
  have hZ : Z ∈ P 3 := by change ψ 3 (X 1) = 0; rw [ψ_X, if_pos (by simp)]
  have hW : W ∈ P 3 := by change ψ 3 (X 2) = 0; rw [ψ_X, if_pos (by simp)]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact (P 3).mul_mem_left _ hY
  · exact (P 3).mul_mem_left _ hZ
  · exact (P 3).mul_mem_left _ hW

theorem height_I : (Ideal.span (Set.range f)).height = 3 := by
  apply le_antisymm
  · obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le I_le_P3
    have hspan : Ideal.span ((Finset.univ.image f : Finset R) : Set R) =
        Ideal.span (Set.range f) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have hQ' : Q ∈ (Ideal.span ((Finset.univ.image f : Finset R) : Set R)).minimalPrimes := by
      rw [hspan]; exact hQ
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQ'
    have h2 : ((Finset.univ.image f).card : ℕ∞) ≤ 3 := by
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := f)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    rw [Ideal.height_eq_inf_minimalPrimes]
    exact (iInf₂_le Q hQ).trans (h1.trans h2)
  · rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q hQ => ?_
    have : Q.IsPrime := hQ.1.1
    obtain ⟨hY, hZ, hW⟩ := gens_mem Q hQ.1.2
    exact height_P3.trans (Ideal.height_mono (P3_le Q hY hZ hW))

theorem not_unit_of_eval (p : R) (v : Fin 3 → ℚ) (h : eval v p = 0) : ¬ IsUnit p := by
  intro hu
  have := hu.map (eval v)
  rw [h] at this
  exact not_isUnit_zero this

theorem J_le (l : Fin 3) : (Ideal.span (f '' {i | i ≠ l})).height ≤ 1 := by
  fin_cases l
  · refine (Ideal.height_mono (Ideal.span_le.2 ?_)).trans
      (Ideal.height_span_singleton_le_one (x := c) (not_unit_of_eval c ![-1, 0, 0] ?_))
    · rintro _ ⟨i, hi, rfl⟩
      fin_cases i
      · exact absurd rfl hi
      · exact Ideal.mem_span_singleton.2 ⟨a * Z, by simp [f]; ring⟩
      · exact Ideal.mem_span_singleton.2 ⟨b * W, by simp [f]; ring⟩
    · simp [c, a, b, Y, Z, W]
  · refine (Ideal.height_mono (Ideal.span_le.2 ?_)).trans
      (Ideal.height_span_singleton_le_one (x := b) (not_unit_of_eval b ![0, -1, 0] ?_))
    · rintro _ ⟨i, hi, rfl⟩
      fin_cases i
      · exact Ideal.mem_span_singleton.2 ⟨a * Y, by simp [f]; ring⟩
      · exact absurd rfl hi
      · exact Ideal.mem_span_singleton.2 ⟨c * W, by simp [f]; ring⟩
    · simp [a, b, Z, W]
  · refine (Ideal.height_mono (Ideal.span_le.2 ?_)).trans
      (Ideal.height_span_singleton_le_one (x := a) (not_unit_of_eval a ![0, 0, -1] ?_))
    · rintro _ ⟨i, hi, rfl⟩
      fin_cases i
      · exact Ideal.mem_span_singleton.2 ⟨b * Y, by simp [f]; ring⟩
      · exact Ideal.mem_span_singleton.2 ⟨c * Z, by simp [f]; ring⟩
      · exact absurd rfl hi
    · simp [a, W]

end OMA.X_mo_251464

open OMA.X_mo_251464 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251464.main) := by
  intro h
  obtain ⟨l, hl⟩ := h ℚ 3 3 f (by norm_num) (by rw [height_I]; rfl)
  have := J_le l
  rw [hl] at this
  norm_num at this
