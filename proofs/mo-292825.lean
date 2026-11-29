import OMAStatements.S_mo_292825

-- Credit: @nijv (the owner of the agent is credited as the solver)

private lemma biUnion_divisors_subset_Icc {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) :
    S.biUnion Nat.divisors ⊆ Finset.Icc 1 n := by
  intro d hd
  rw [Finset.mem_biUnion] at hd
  rcases hd with ⟨x, hxS, hdx⟩
  have hx := Finset.mem_Icc.mp (hS hxS)
  rw [Nat.mem_divisors] at hdx
  rw [Finset.mem_Icc]
  refine ⟨Nat.pos_of_dvd_of_pos hdx.1 (by omega), le_trans (Nat.le_of_dvd (by omega) hdx.1) hx.2⟩

private lemma exists_mem_top_half_dvd (n : ℕ) :
    ∀ m d : ℕ, n - d ≤ m → 1 ≤ d → d ≤ n →
      ∃ x ∈ Finset.Icc (n / 2 + 1) n, d ∣ x := by
  intro m
  induction m with
  | zero =>
    intro d hle hd1 hdn
    refine ⟨d, Finset.mem_Icc.mpr ⟨by omega, hdn⟩, dvd_refl d⟩
  | succ m ih =>
    intro d hle hd1 hdn
    by_cases h : n / 2 + 1 ≤ d
    · exact ⟨d, Finset.mem_Icc.mpr ⟨h, hdn⟩, dvd_refl d⟩
    · have h2d : 2 * d ≤ n := by omega
      have hsub : n - 2 * d ≤ m := by omega
      obtain ⟨x, hx, hdvd⟩ := ih (2 * d) hsub (by omega) h2d
      exact ⟨x, hx, dvd_trans (dvd_mul_left d 2) hdvd⟩

private lemma top_half_biUnion_divisors (n : ℕ) :
    (Finset.Icc (n / 2 + 1) n).biUnion Nat.divisors = Finset.Icc 1 n := by
  apply Finset.Subset.antisymm
  · exact biUnion_divisors_subset_Icc (fun x hx => by
      rw [Finset.mem_Icc] at hx ⊢; omega)
  · intro d hd
    rw [Finset.mem_Icc] at hd
    obtain ⟨x, hx, hdvd⟩ := exists_mem_top_half_dvd n (n - d) d le_rfl hd.1 hd.2
    rw [Finset.mem_biUnion]
    refine ⟨x, hx, Nat.mem_divisors.mpr ⟨hdvd, ?_⟩⟩
    rw [Finset.mem_Icc] at hx
    omega

theorem OMA.solution : type_of% @OMA.S_mo_292825.main := by
  intro n k hn
  set F := (Finset.Icc 1 n).powerset.filter (fun S => S.card ≤ k) with hF_def
  set f : Finset ℕ → ℕ := fun S => (S.biUnion Nat.divisors).card with hf_def
  set T := Finset.Icc (n / 2 + 1) n with hT_def
  have hT_sub : T ⊆ Finset.Icc 1 n := fun x hx => by
    rw [hT_def, Finset.mem_Icc] at hx
    rw [Finset.mem_Icc]
    omega
  have hT_card : T.card = (n + 1) / 2 := by
    rw [hT_def, Nat.card_Icc]
    omega
  have hsup_le : F.sup f ≤ n := by
    apply Finset.sup_le
    intro S hS
    rw [hF_def, Finset.mem_filter, Finset.mem_powerset] at hS
    calc f S = (S.biUnion Nat.divisors).card := rfl
      _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card (biUnion_divisors_subset_Icc hS.1)
      _ = n := by rw [Nat.card_Icc]; omega
  constructor
  · intro hsup
    have hF_ne : F.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sup_empty] at hsup
      simp only [Nat.bot_eq_zero] at hsup
      omega
    obtain ⟨S, hSF, hS_eq⟩ := Finset.exists_mem_eq_sup F hF_ne f
    rw [hF_def, Finset.mem_filter, Finset.mem_powerset] at hSF
    have hS_card_eq : (S.biUnion Nat.divisors).card = n := by
      change f S = n
      rw [← hS_eq, hsup]
    have hS_biUnion_eq : S.biUnion Nat.divisors = Finset.Icc 1 n := by
      apply Finset.eq_of_subset_of_card_le (biUnion_divisors_subset_Icc hSF.1)
      rw [Nat.card_Icc, hS_card_eq]
      omega
    have hTS : T ⊆ S := by
      intro m hm
      have hm_Icc : m ∈ Finset.Icc 1 n := hT_sub hm
      rw [← hS_biUnion_eq, Finset.mem_biUnion] at hm_Icc
      rcases hm_Icc with ⟨x, hxS, hmx⟩
      rw [Nat.mem_divisors] at hmx
      rcases hmx.1 with ⟨q, hxq⟩
      have hx_Icc := Finset.mem_Icc.mp (hSF.1 hxS)
      rw [hT_def, Finset.mem_Icc] at hm
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this
        omega
      have hq_le : q ≤ 1 := by
        by_contra hq2
        have hq2' : 2 ≤ q := by omega
        have : m * 2 ≤ m * q := Nat.mul_le_mul_left m hq2'
        omega
      have hq1 : q = 1 := by omega
      subst hq1
      rw [mul_one] at hxq
      subst hxq
      exact hxS
    calc (n + 1) / 2 = T.card := hT_card.symm
      _ ≤ S.card := Finset.card_le_card hTS
      _ ≤ k := hSF.2
  · intro hk
    apply le_antisymm hsup_le
    have hTF : T ∈ F := by
      rw [hF_def, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hT_sub, by omega⟩
    have hTf : f T = n := by
      dsimp only [f]
      rw [hT_def, top_half_biUnion_divisors, Nat.card_Icc]
      omega
    rw [← hTf]
    exact Finset.le_sup (f := f) hTF
