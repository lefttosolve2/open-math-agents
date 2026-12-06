import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R4_H2_R1

private theorem explicit_free {S : Finset ℕ} {k : ℕ}
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) (hk : 1 < k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S := by
  rintro ⟨a, d, hd, hAP⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro x y hxy
    have h' : a + x * d = a + y * d := hxy
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have hT : (((Finset.range k).image (fun n : ℕ => a + n * d) : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
    refine ⟨a, d, ?_⟩
    unfold Set.IsAPOfLengthWith
    refine ⟨?_, ?_⟩
    · have hc := Set.encard_coe_eq_coe_finsetCard ((Finset.range k).image (fun n : ℕ => a + n * d))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc
      exact hc
    · ext x
      constructor
      · intro hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact ⟨n, by exact_mod_cast Finset.mem_range.mp hn, by simp⟩
      · rintro ⟨n, hn, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (by exact_mod_cast hn), by simp⟩)
  have hk1 : (k : ℕ∞) ≤ 1 := hfree _ (by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (hAP n (Finset.mem_range.mp hn))) hT
  have hk2 : k ≤ 1 := by exact_mod_cast hk1
  omega

private theorem popular_difference {N : ℕ} (S : Finset ℕ) (hN : 2 ≤ N)
    (hS : S ⊆ Finset.Icc 1 N) :
    ∃ d ∈ Finset.Icc 1 (N - 1),
      S.card * (S.card - 1) ≤ 2 * (N - 1) * (S.filter (fun x => x + d ∈ S)).card := by
  classical
  let L := S.offDiag.filter (fun q => q.1 < q.2)
  let U := S.offDiag.filter (fun q => ¬ q.1 < q.2)
  have hswap : L.card = U.card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨x, y⟩
    simp only [L, U, Finset.mem_filter, Finset.mem_offDiag, Equiv.prodComm_apply, Prod.swap_prod_mk]
    grind
  have hdouble : 2 * L.card = S.card * (S.card - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S.offDiag) (fun q => q.1 < q.2)
    change L.card + U.card = _ at hpart
    rw [← hswap, Finset.offDiag_card] at hpart
    simpa [two_mul, Nat.mul_sub, Nat.mul_one] using hpart
  let I := Finset.Icc 1 (N - 1)
  let f := fun d : ℕ => (S.filter (fun x => x + d ∈ S)).card
  have hmaps : ∀ q ∈ L, q.2 - q.1 ∈ I := by
    intro q hq
    obtain ⟨ho, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp ho
    have hxmin := (Finset.mem_Icc.mp (hS hx)).1
    have hymax := (Finset.mem_Icc.mp (hS hy)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfib (d : ℕ) (hd : d ∈ I) :
      (L.filter (fun q => q.2 - q.1 = d)).card = f d := by
    have hdpos := (Finset.mem_Icc.mp hd).1
    apply Finset.card_nbij' Prod.fst (fun x => (x, x + d))
    · rintro ⟨x, y⟩ hxy
      simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hxy
      obtain ⟨⟨⟨hx, hy, _⟩, hlt⟩, he⟩ := hxy
      exact Finset.mem_filter.mpr ⟨hx, by rwa [show x + d = y by omega]⟩
    · intro x hx
      obtain ⟨hx, hxd⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨hx, hxd, by dsimp; omega⟩, by dsimp; omega⟩, by simp⟩
    · rintro ⟨x, y⟩ hxy
      simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hxy
      change (x, x + d) = (x, y)
      congr 1 <;> omega
    · exact fun _ _ => rfl
  have hsum : L.card = ∑ d ∈ I, f d :=
    (Finset.card_eq_sum_card_fiberwise hmaps).trans (Finset.sum_congr rfl hfib)
  obtain ⟨d, hd, hmax⟩ := I.exists_max_image f
    ⟨1, Finset.mem_Icc.mpr ⟨by decide, by omega⟩⟩
  have hle : L.card ≤ (N - 1) * f d := by
    rw [hsum]
    simpa [I, Nat.card_Icc] using I.sum_le_card_nsmul f (f d) hmax
  exact ⟨d, hd, by rw [← hdouble, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hle⟩

private theorem no_fiber_run {S : Finset ℕ} {k d : ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ x : ℕ, ¬ ∀ i : ℕ, i < k - 1 → x + i * d ∈ S.filter (fun z => z + d ∈ S) := by
  intro x hrun
  apply explicit_free hfree (by omega)
  refine ⟨x, d, hd, fun i hi => ?_⟩
  by_cases h : i < k - 1
  · exact (Finset.mem_filter.mp (hrun i h)).1
  · have he : i = (k - 2) + 1 := by omega
    simpa [he, Nat.succ_mul, Nat.add_assoc] using
      (Finset.mem_filter.mp (hrun (k - 2) (by omega))).2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R4_H2_R1.H1 := by
  intro k N S hk hN hS hfree _
  obtain ⟨d, hd, hpop⟩ := popular_difference S (by omega) hS
  exact ⟨d, hd, hpop, no_fiber_run hfree (by omega) (Finset.mem_Icc.mp hd).1⟩
