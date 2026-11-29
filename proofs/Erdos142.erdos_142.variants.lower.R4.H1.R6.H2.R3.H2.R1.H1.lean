import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1

/-! Lifting E : Finset (ZMod m) via z ↦ z.val + 1 into Icc 1 m preserves k-AP-freeness. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1.H1 := by
  intro k m hk hm E hfree
  have : NeZero m := ⟨by omega⟩
  let S : Finset ℕ := E.image (fun z : ZMod m => z.val + 1)
  have hcard : S.card = E.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    dsimp only at hxy
    exact ZMod.val_injective m (by omega)
  have hsub : S ⊆ Finset.Icc 1 m := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    have hlt : z.val < m := ZMod.val_lt z
    rw [Finset.mem_Icc]
    omega
  have hap : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t htS htap
    by_contra hnot
    have hk_gt1 : 1 < (k : ℕ∞) := lt_of_not_ge hnot
    obtain ⟨a, d, hcard_t, hteq⟩ := htap
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have htsub : t ⊆ {a} := by
        intro x hx
        rw [hteq] at hx
        obtain ⟨n, _, rfl⟩ := hx
        simp
      have hsub_t : Subsingleton t := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        have hx' : x = a := by simpa using htsub hx
        have hy' : y = a := by simpa using htsub hy
        exact Subtype.ext (hx'.trans hy'.symm)⟩
      have hle : ENat.card t ≤ 1 := (ENat.card_le_one_iff_subsingleton t).mpr hsub_t
      rw [hcard_t] at hle
      exact absurd hle (not_le_of_gt hk_gt1)
    have h0_mem : a ∈ S := by
      have : a ∈ t := by
        rw [hteq]
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
      exact Finset.mem_coe.mp (htS this)
    have h1_mem : a + d ∈ S := by
      have : a + d ∈ t := by
        rw [hteq]
        exact ⟨1, by exact_mod_cast (show 1 < k by omega), by simp⟩
      exact Finset.mem_coe.mp (htS this)
    have ha_ge1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub h0_mem)).1
    have had_lem : a + d ≤ m := (Finset.mem_Icc.mp (hsub h1_mem)).2
    have hd_ltm : d < m := by omega
    have hd_nz : (d : ZMod m) ≠ 0 := by
      intro h0
      have hdvd : m ∣ d := (ZMod.natCast_eq_zero_iff d m).mp h0
      have := Nat.le_of_dvd hd_pos hdvd
      omega
    apply hfree
    refine ⟨((a - 1 : ℕ) : ZMod m), (d : ZMod m), hd_nz, ?_⟩
    intro i hi
    have hmem_t : a + i * d ∈ t := by
      rw [hteq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
    have hmem_S : a + i * d ∈ S := Finset.mem_coe.mp (htS hmem_t)
    obtain ⟨z, hzE, hzval⟩ := Finset.mem_image.mp hmem_S
    have hzeq : ((a - 1 : ℕ) : ZMod m) + (i : ZMod m) * (d : ZMod m) = z := by
      have hnat : a - 1 + i * d = z.val := by omega
      have hcast := congrArg (fun u : ℕ => (u : ZMod m)) hnat
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hcast
      exact hcast
    rwa [hzeq]
  have hbdd : BddAbove {Finset.card T | (T : Finset ℕ) (_ : T ⊆ Finset.Icc 1 m) (_ : (T : Set ℕ).IsAPOfLengthFree k)} := by
    refine ⟨m, ?_⟩
    rintro c ⟨T, hT, -, rfl⟩
    exact (Finset.card_le_card hT).trans (by simp)
  rw [← hcard]
  exact le_csSup hbdd ⟨S, hsub, hap, rfl⟩
