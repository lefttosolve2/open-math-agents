import OMAReductions.R_Erdos13_erdos_13_variants_general_R3

/- r = 0: every a divides the empty sum 0, so A is empty. r = 1: no element of A divides a larger one, so the odd part a / 2^v₂(a) is injective on A and lands in the odd numbers of [1, N], giving |A| ≤ (N+1)/2 ≤ N/2 + 1. -/

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R3.H1 := by
  intro r hr
  refine ⟨1, fun N A hA hcond => ?_⟩
  have hodd : ((Finset.Icc 1 N).filter Odd).card ≤ (N + 1) / 2 := by
    calc ((Finset.Icc 1 N).filter Odd).card
        ≤ ((Finset.range ((N + 1) / 2)).image (fun k => 2 * k + 1)).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_filter, Finset.mem_Icc] at hx
          obtain ⟨k, rfl⟩ := hx.2
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      _ ≤ (Finset.range ((N + 1) / 2)).card := Finset.card_image_le
      _ = (N + 1) / 2 := Finset.card_range _
  have hA2 : A.card ≤ (N + 1) / 2 := by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · have : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        exact hcond a ha Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (by simp)
      simp [this]
    · let f : ℕ → ℕ := fun a => a / 2 ^ (a.factorization 2)
      have hinj : Set.InjOn f A := by
        intro a ha b hb hab
        have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp (hA ha)).1; omega
        have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp (hA hb)).1; omega
        have ea := Nat.ordProj_mul_ordCompl_eq_self a 2
        have eb := Nat.ordProj_mul_ordCompl_eq_self b 2
        have key : ∀ x y : ℕ, x ∈ A → y ∈ A → f x = f y →
            x.factorization 2 ≤ y.factorization 2 → x ∣ y := by
          intro x y _ _ hxy hle
          rw [← Nat.ordProj_mul_ordCompl_eq_self x 2, ← Nat.ordProj_mul_ordCompl_eq_self y 2]
          exact mul_dvd_mul (pow_dvd_pow 2 hle) (by simp only [f] at hxy; rw [hxy])
        by_contra hne
        rcases le_total (a.factorization 2) (b.factorization 2) with h | h
        · have hd := key a b ha hb hab h
          have hlt : a < b := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hd) hne
          exact hcond a ha (fun _ => b) (fun _ => hb) (fun _ => hlt) (by simpa using hd)
        · have hd := key b a hb ha hab.symm h
          have hlt : b < a := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd) (Ne.symm hne)
          exact hcond b hb (fun _ => a) (fun _ => ha) (fun _ => hlt) (by simpa using hd)
      have himg : A.image f ⊆ (Finset.Icc 1 N).filter Odd := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        have ha' := Finset.mem_Icc.mp (hA ha)
        have ha0 : a ≠ 0 := by omega
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.ordCompl_pos 2 ha0, (Nat.div_le_self _ _).trans ha'.2⟩, ?_⟩
        rw [Nat.odd_iff]
        exact Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two ha0)
      calc A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card himg
        _ ≤ (N + 1) / 2 := hodd
  have h1 : (A.card : ℝ) ≤ ((N + 1) / 2 : ℕ) := by exact_mod_cast hA2
  have h2 : (((N + 1) / 2 : ℕ) : ℝ) ≤ (N + 1 : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self (N + 1) 2
  have h3 : (N : ℝ) / ((r : ℝ) + 1) ≥ (N : ℝ) / 2 := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
    have : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    linarith
  linarith
