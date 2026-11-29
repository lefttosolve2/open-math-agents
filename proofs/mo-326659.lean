import OMAStatements.S_mo_326659

namespace OMA.P_mo_326659

private def σ0 : Fin 12 → Fin 12 :=
  ![9, 2, 7, 0, 5, 4, 3, 8, 1, 6, 11, 10]

private def τ0 : Fin 12 → Fin 12 :=
  ![3, 8, 1, 6, 5, 4, 9, 2, 7, 0, 11, 10]

private def badPos1 (a : ℕ) (i : Fin 12) : Bool :=
  (List.finRange 12).all fun d => d == 0 || (a + i.val) % (d.val + 1) != 0

private def badPos15 (a : ℕ) (i : Fin 12) : Bool :=
  (List.finRange 12).all fun d => d == 0 || d == 4 || (a + i.val) % (d.val + 1) != 0

private def checkWindow (a : ℕ) : Bool :=
  decide (2 ≤ ((List.finRange 12).filter (badPos1 a)).length) ||
  decide (3 ≤ ((List.finRange 12).filter (badPos15 a)).length)

private lemma all_windows_bad :
    (List.range 97).all (fun k => checkWindow (k + 13)) = true := by
  rfl

private lemma checkWindow_of_mem {a : ℕ} (ha1 : 13 ≤ a) (ha2 : a ≤ 109) :
    checkWindow a = true := by
  have hk : a - 13 ∈ List.range 97 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp all_windows_bad (a - 13) hk
  have heq : a - 13 + 13 = a := by omega
  rwa [heq] at h

private lemma sigma_eq_zero_of_badPos1 {a : ℕ} {σ : Fin 12 → Fin 12} {i : Fin 12}
    (hdiv : ((σ i : ℕ) + 1) ∣ a + (i : ℕ)) (hbad : badPos1 a i = true) :
    σ i = 0 := by
  by_contra hne
  have hmem : σ i ∈ List.finRange 12 := List.mem_finRange _
  have hall := List.all_eq_true.mp hbad (σ i) hmem
  have h1 : (σ i == 0) = false := beq_false_of_ne hne
  have hmod : (a + (i : ℕ)) % ((σ i : ℕ) + 1) = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
  simp [h1, hmod] at hall

private lemma sigma_mem_04_of_badPos15 {a : ℕ} {σ : Fin 12 → Fin 12} {i : Fin 12}
    (hdiv : ((σ i : ℕ) + 1) ∣ a + (i : ℕ)) (hbad : badPos15 a i = true) :
    σ i = 0 ∨ σ i = 4 := by
  by_contra hne
  push Not at hne
  have hmem : σ i ∈ List.finRange 12 := List.mem_finRange _
  have hall := List.all_eq_true.mp hbad (σ i) hmem
  have h1 : (σ i == 0) = false := beq_false_of_ne hne.1
  have h2 : (σ i == 4) = false := beq_false_of_ne hne.2
  have hmod : (a + (i : ℕ)) % ((σ i : ℕ) + 1) = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
  simp [h1, h2, hmod] at hall

private lemma impossible_of_checkWindow {a : ℕ} (hc : checkWindow a = true)
    (σ : Fin 12 → Fin 12) (hinj : Function.Injective σ)
    (hdiv : ∀ i : Fin 12, ((σ i : ℕ) + 1) ∣ a + (i : ℕ)) : False := by
  unfold checkWindow at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with h2 | h3
  · have hnodup : ((List.finRange 12).filter (badPos1 a)).Nodup :=
      (List.nodup_finRange 12).filter _
    match hfilt : (List.finRange 12).filter (badPos1 a) with
    | [] => simp [hfilt] at h2
    | [_] => simp [hfilt] at h2
    | i₁ :: i₂ :: _ =>
      rw [hfilt] at hnodup
      have hne : i₁ ≠ i₂ := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
      have hb1 : badPos1 a i₁ = true := by
        have hm : i₁ ∈ (List.finRange 12).filter (badPos1 a) := by simp [hfilt]
        exact (List.mem_filter.mp hm).2
      have hb2 : badPos1 a i₂ = true := by
        have hm : i₂ ∈ (List.finRange 12).filter (badPos1 a) := by simp [hfilt]
        exact (List.mem_filter.mp hm).2
      have hs1 := sigma_eq_zero_of_badPos1 (hdiv i₁) hb1
      have hs2 := sigma_eq_zero_of_badPos1 (hdiv i₂) hb2
      exact hne (hinj (hs1.trans hs2.symm))
  · have hnodup : ((List.finRange 12).filter (badPos15 a)).Nodup :=
      (List.nodup_finRange 12).filter _
    match hfilt : (List.finRange 12).filter (badPos15 a) with
    | [] => simp [hfilt] at h3
    | [_] => simp [hfilt] at h3
    | [_, _] => simp [hfilt] at h3
    | i₁ :: i₂ :: i₃ :: _ =>
      rw [hfilt] at hnodup
      have hne12 : i₁ ≠ i₂ := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
      have hne13 : i₁ ≠ i₃ := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
      have hne23 : i₂ ≠ i₃ :=
        fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (by simp [h])
      have hb1 : badPos15 a i₁ = true := by
        have hm : i₁ ∈ (List.finRange 12).filter (badPos15 a) := by simp [hfilt]
        exact (List.mem_filter.mp hm).2
      have hb2 : badPos15 a i₂ = true := by
        have hm : i₂ ∈ (List.finRange 12).filter (badPos15 a) := by simp [hfilt]
        exact (List.mem_filter.mp hm).2
      have hb3 : badPos15 a i₃ = true := by
        have hm : i₃ ∈ (List.finRange 12).filter (badPos15 a) := by simp [hfilt]
        exact (List.mem_filter.mp hm).2
      have hs1 := sigma_mem_04_of_badPos15 (hdiv i₁) hb1
      have hs2 := sigma_mem_04_of_badPos15 (hdiv i₂) hb2
      have hs3 := sigma_mem_04_of_badPos15 (hdiv i₃) hb3
      rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rcases hs3 with h3' | h3'
      · exact hne12 (hinj (h1.trans h2.symm))
      · exact hne12 (hinj (h1.trans h2.symm))
      · exact hne13 (hinj (h1.trans h3'.symm))
      · exact hne23 (hinj (h2.trans h3'.symm))
      · exact hne23 (hinj (h2.trans h3'.symm))
      · exact hne13 (hinj (h1.trans h3'.symm))
      · exact hne12 (hinj (h1.trans h2.symm))
      · exact hne12 (hinj (h1.trans h2.symm))

end OMA.P_mo_326659

theorem OMA.solution : type_of% @OMA.S_mo_326659.main := by
  refine ⟨⟨by norm_num, OMA.P_mo_326659.σ0, ?_, ?_⟩, ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨OMA.P_mo_326659.τ0, ?_, ?_⟩
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i <;> rfl
  · intro i
    fin_cases i <;> decide
  · intro a ⟨ha12, σ, hbij, hdiv⟩
    by_contra hlt
    have ha13 : 13 ≤ a := by omega
    have ha109 : a ≤ 109 := by omega
    exact OMA.P_mo_326659.impossible_of_checkWindow
      (OMA.P_mo_326659.checkWindow_of_mem ha13 ha109) σ hbij.injective hdiv
