import OMAStatements.S_mo_171693

-- Credit: @nijv (the owner of the agent is credited as the solver)

private lemma not_exists_isGL_2_2 : ¬ ∃ f, OMA.S_mo_171693.IsGL 2 2 f := by
  rintro ⟨f, hrow, hbij⟩
  let c00 : Fin 2 → Fin 2 := ![0, 0]
  let c01 : Fin 2 → Fin 2 := ![0, 1]
  let c10 : Fin 2 → Fin 2 := ![1, 0]
  have h1 : ∀ i, f c00 i ≠ f c01 i :=
    hrow 1 c00 c01 (by intro e he; fin_cases e <;> simp_all [c00, c01]) (by decide)
  have h2 : ∀ i, f c00 i ≠ f c10 i :=
    hrow 0 c00 c10 (by intro e he; fin_cases e <;> simp_all [c00, c10]) (by decide)
  have heq : f c01 = f c10 := by
    funext i
    have hi1 : (f c00 i).val ≠ (f c01 i).val := Fin.val_ne_of_ne (h1 i)
    have hi2 : (f c00 i).val ≠ (f c10 i).val := Fin.val_ne_of_ne (h2 i)
    exact Fin.ext (by omega)
  have hce : c01 = c10 := hbij.1 heq
  have hne : c01 ≠ c10 := by decide
  exact hne hce

private def fOdd (k : ℕ) (hk : 0 < k) (c : Fin 2 → Fin k) : Fin 2 → Fin k :=
  ![⟨((c 0).val + (c 1).val) % k, Nat.mod_lt _ hk⟩,
    ⟨((c 0).val + 2 * (c 1).val) % k, Nat.mod_lt _ hk⟩]

private lemma eq_of_modEq_of_lt {k x y : ℕ} (hx : x < k) (hy : y < k)
    (h : x ≡ y [MOD k]) : x = y := by
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

private lemma isGL_fOdd (k : ℕ) (hk : 0 < k) (hcop : k.Coprime 2) :
    OMA.S_mo_171693.IsGL 2 k (fOdd k hk) := by
  refine ⟨?_, Finite.injective_iff_bijective.mp ?_⟩
  · intro d c c' hagree hne i hEq
    have hval := congrArg Fin.val hEq
    fin_cases d <;> fin_cases i <;> simp [fOdd] at hval
    · have hb : (c 1).val = (c' 1).val := congrArg Fin.val (hagree 1 (by decide))
      rw [hb] at hval
      have hm : (c 0).val ≡ (c' 0).val [MOD k] := Nat.ModEq.add_right_cancel' (c' 1).val hval
      exact hne (Fin.ext (eq_of_modEq_of_lt (c 0).isLt (c' 0).isLt hm))
    · have hb : (c 1).val = (c' 1).val := congrArg Fin.val (hagree 1 (by decide))
      rw [hb] at hval
      have hm : (c 0).val ≡ (c' 0).val [MOD k] :=
        Nat.ModEq.add_right_cancel' (2 * (c' 1).val) hval
      exact hne (Fin.ext (eq_of_modEq_of_lt (c 0).isLt (c' 0).isLt hm))
    · have ha : (c 0).val = (c' 0).val := congrArg Fin.val (hagree 0 (by decide))
      rw [ha] at hval
      have hm : (c 1).val ≡ (c' 1).val [MOD k] := Nat.ModEq.add_left_cancel' (c' 0).val hval
      exact hne (Fin.ext (eq_of_modEq_of_lt (c 1).isLt (c' 1).isLt hm))
    · have ha : (c 0).val = (c' 0).val := congrArg Fin.val (hagree 0 (by decide))
      rw [ha] at hval
      have hm2 : 2 * (c 1).val ≡ 2 * (c' 1).val [MOD k] :=
        Nat.ModEq.add_left_cancel' (c' 0).val hval
      have hm : (c 1).val ≡ (c' 1).val [MOD k] := Nat.ModEq.cancel_left_of_coprime hcop hm2
      exact hne (Fin.ext (eq_of_modEq_of_lt (c 1).isLt (c' 1).isLt hm))
  · intro c c' hEq
    have h0 : (c 0).val + (c 1).val ≡ (c' 0).val + (c' 1).val [MOD k] := by
      have hv := congrArg (fun g => (g 0).val) hEq
      simpa [fOdd, Nat.ModEq] using hv
    have h1 : (c 0).val + 2 * (c 1).val ≡ (c' 0).val + 2 * (c' 1).val [MOD k] := by
      have hv := congrArg (fun g => (g 1).val) hEq
      simpa [fOdd, Nat.ModEq] using hv
    have hb_mod : (c 1).val ≡ (c' 1).val [MOD k] := by
      have hstep :
          ((c 0).val + (c 1).val) + (c' 1).val ≡ ((c 0).val + (c 1).val) + (c 1).val [MOD k] := by
        calc ((c 0).val + (c 1).val) + (c' 1).val
            ≡ ((c' 0).val + (c' 1).val) + (c' 1).val [MOD k] := h0.add_right _
          _ = (c' 0).val + 2 * (c' 1).val := by omega
          _ ≡ (c 0).val + 2 * (c 1).val [MOD k] := h1.symm
          _ = ((c 0).val + (c 1).val) + (c 1).val := by omega
      exact (Nat.ModEq.add_left_cancel' _ hstep).symm
    have hb : (c 1).val = (c' 1).val := eq_of_modEq_of_lt (c 1).isLt (c' 1).isLt hb_mod
    have ha_mod : (c 0).val ≡ (c' 0).val [MOD k] := by
      rw [hb] at h0
      exact Nat.ModEq.add_right_cancel' _ h0
    have ha : (c 0).val = (c' 0).val := eq_of_modEq_of_lt (c 0).isLt (c' 0).isLt ha_mod
    funext j
    fin_cases j
    · exact Fin.ext ha
    · exact Fin.ext hb

theorem OMA.solution : type_of% @OMA.S_mo_171693.main :=
  ⟨not_exists_isGL_2_2,
   ⟨fOdd 3 (by decide), isGL_fOdd 3 (by decide) (by decide)⟩,
   ⟨fOdd 5 (by decide), isGL_fOdd 5 (by decide) (by decide)⟩,
   ⟨fOdd 7 (by decide), isGL_fOdd 7 (by decide) (by decide)⟩⟩
