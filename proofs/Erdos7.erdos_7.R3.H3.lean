import OMAReductions.R_Erdos7_erdos_7_R3

-- Step Erdos7.erdos_7.R3.H3: hypothesis H3 of reduction Erdos7.erdos_7.R3
-- Credit: @josephabickel

namespace Erdos7R3H3Proof

theorem erdos7_R3_H3 : OMA.R_Erdos7_erdos_7_R3.H3 := by
  classical
  dsimp only [OMA.R_Erdos7_erdos_7_R3.H3]
  intro p F ⟨⟨hp, hp3, hcov, hmod, hcard2, _, huniq⟩, hp0F, hp1F⟩
  have hfilt_eq : F.filter (fun c => c.1 = p) = {(p, (0 : ℤ)), (p, (1 : ℤ))} := by
    have hsub : {(p, (0 : ℤ)), (p, (1 : ℤ))} ⊆ F.filter (fun c => c.1 = p) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp0F, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hp1F, rfl⟩
    have hcard_pair : ({(p, (0 : ℤ)), (p, (1 : ℤ))} : Finset (ℕ × ℤ)).card = 2 :=
      Finset.card_pair (by intro h; cases h)
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let B : Finset (ℕ × ℤ) := F.filter (fun c => ¬ p ∣ c.1)
  let L : Fin p → Finset (ℕ × ℤ) := fun ξ =>
    (F.filter (fun c => p ∣ c.1 ∧ c.1 ≠ p ∧ (p : ℤ) ∣ c.2 - (ξ.val : ℤ))).image
      (fun c => (c.1 / p, c.2))
  have hBprop : ∀ c ∈ B, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1 := by
    intro c hc
    have h1 := Finset.mem_filter.mp hc
    have hm := hmod c h1.1
    exact ⟨hm.1, hm.2.1, h1.2⟩
  have hLprop : ∀ ξ : Fin p, ∀ c ∈ L ξ, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1 := by
    intro ξ c hc
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
    have ha' := Finset.mem_filter.mp ha
    have haF : a ∈ F := ha'.1
    have hpa : p ∣ a.1 := ha'.2.1
    have hne : a.1 ≠ p := ha'.2.2.1
    have hm := hmod a haF
    have hmul : p * (a.1 / p) = a.1 := Nat.mul_div_cancel' hpa
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      match hm0 : a.1 / p with
      | 0 => rw [hm0, mul_zero] at hmul; have := hm.1; omega
      | 1 => rw [hm0, mul_one] at hmul; exact absurd hmul.symm hne
      | _ + 2 => omega
    · dsimp only
      have hodd : Odd (p * (a.1 / p)) := by rw [hmul]; exact hm.2.1
      exact (Nat.odd_mul.mp hodd).2
    · intro hpdiv
      rcases hpdiv with ⟨q, hq⟩
      dsimp only at hq
      have hpp : p * p ∣ a.1 := ⟨q, by rw [← hmul, hq]; ring⟩
      have hunit : IsUnit p := hm.2.2 p hpp
      exact hp.ne_one (Nat.isUnit_iff.mp hunit)
  refine ⟨B, L, hp, hp3, hBprop, hLprop, ?_, ?_, ?_⟩
  · -- Covering for 2 ≤ ξ.val
    intro ξ hξ2 z
    let M : ℕ := (∏ c ∈ B, c.1) * (∏ c ∈ L ξ, c.1)
    have hcop_B : Nat.Coprime p (∏ c ∈ B, c.1) :=
      Nat.Coprime.prod_right fun c hc => hp.coprime_iff_not_dvd.mpr (hBprop c hc).2.2
    have hcop_L : Nat.Coprime p (∏ c ∈ L ξ, c.1) :=
      Nat.Coprime.prod_right fun c hc => hp.coprime_iff_not_dvd.mpr (hLprop ξ c hc).2.2
    have hcop_pM : IsCoprime (p : ℤ) (M : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hcop_B.mul_right hcop_L)
    obtain ⟨s, t, hbez⟩ := hcop_pM
    -- s * p + t * M = 1
    let z' : ℤ := z * s * (p : ℤ) + (ξ.val : ℤ) * t * (M : ℤ)
    have hz'_M : (M : ℤ) ∣ z' - z := by
      refine ⟨(ξ.val : ℤ) * t - z * t, ?_⟩
      dsimp only [z']
      linear_combination z * hbez
    have hz'_p : (p : ℤ) ∣ z' - (ξ.val : ℤ) := by
      refine ⟨z * s - (ξ.val : ℤ) * s, ?_⟩
      dsimp only [z']
      linear_combination (ξ.val : ℤ) * hbez
    obtain ⟨a, haF, hadvd⟩ := hcov z'
    have hne_p : a.1 ≠ p := by
      intro hap
      have ha_filt : a ∈ F.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨haF, hap⟩
      rw [hfilt_eq, Finset.mem_insert, Finset.mem_singleton] at ha_filt
      rcases ha_filt with rfl | rfl
      · have hdiv_xi : (p : ℤ) ∣ (ξ.val : ℤ) := by
          have : (ξ.val : ℤ) = (z' - 0) - (z' - (ξ.val : ℤ)) := by ring
          rw [this]
          exact dvd_sub hadvd hz'_p
        have hle := Int.le_of_dvd (by omega) hdiv_xi
        have hlt := ξ.isLt
        omega
      · have hdiv_xi1 : (p : ℤ) ∣ (ξ.val : ℤ) - 1 := by
          have : (ξ.val : ℤ) - 1 = (z' - 1) - (z' - (ξ.val : ℤ)) := by ring
          rw [this]
          exact dvd_sub hadvd hz'_p
        have hle := Int.le_of_dvd (by omega) hdiv_xi1
        have hlt := ξ.isLt
        omega
    by_cases hpa : p ∣ a.1
    · have hp_div_a2 : (p : ℤ) ∣ a.2 - (ξ.val : ℤ) := by
        have hpa' : (p : ℤ) ∣ (a.1 : ℤ) := Int.ofNat_dvd.mpr hpa
        have h1 : (p : ℤ) ∣ z' - a.2 := hpa'.trans hadvd
        have heq : a.2 - (ξ.val : ℤ) = (z' - (ξ.val : ℤ)) - (z' - a.2) := by ring
        rw [heq]
        exact dvd_sub hz'_p h1
      have hcL : (a.1 / p, a.2) ∈ L ξ :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hpa, hne_p, hp_div_a2⟩, rfl⟩
      right
      refine ⟨(a.1 / p, a.2), hcL, ?_⟩
      have hdvd_M : a.1 / p ∣ M :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Prod.fst hcL) _
      have h1 : ((a.1 / p : ℕ) : ℤ) ∣ z' - z := (Int.ofNat_dvd.mpr hdvd_M).trans hz'_M
      have h2 : ((a.1 / p : ℕ) : ℤ) ∣ z' - a.2 :=
        (Int.ofNat_dvd.mpr (Nat.div_dvd_of_dvd hpa)).trans hadvd
      have heq : z - a.2 = (z' - a.2) - (z' - z) := by ring
      rw [heq]
      exact dvd_sub h2 h1
    · have haB : a ∈ B := Finset.mem_filter.mpr ⟨haF, hpa⟩
      left
      refine ⟨a, haB, ?_⟩
      have hdvd_M : a.1 ∣ M :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem Prod.fst haB) _
      have h1 : (a.1 : ℤ) ∣ z' - z := (Int.ofNat_dvd.mpr hdvd_M).trans hz'_M
      have heq : z - a.2 = (z' - a.2) - (z' - z) := by ring
      rw [heq]
      exact dvd_sub hadvd h1
  · -- Distinctness of B
    intro c hc d hd hcd
    have hc' := Finset.mem_filter.mp hc
    have hd' := Finset.mem_filter.mp hd
    have hnep : c.1 ≠ p := fun h => hc'.2 (h ▸ dvd_refl p)
    exact huniq c hc'.1 d hd'.1 hcd hnep
  · -- Distinctness of L across ξ, η
    intro ξ η c hc d hd hcd
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨b, hb, rfl⟩
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hab1 : a.1 = b.1 := by
      have ha_eq : p * (a.1 / p) = a.1 := Nat.mul_div_cancel' ha'.2.1
      have hb_eq : p * (b.1 / p) = b.1 := Nat.mul_div_cancel' hb'.2.1
      dsimp only at hcd
      rw [← ha_eq, ← hb_eq, hcd]
    have hab : a = b := huniq a ha'.1 b hb'.1 hab1 ha'.2.2.1
    subst hab
    have hdiff : (p : ℤ) ∣ (η.val : ℤ) - (ξ.val : ℤ) := by
      have heq : (η.val : ℤ) - (ξ.val : ℤ) = (a.2 - (ξ.val : ℤ)) - (a.2 - (η.val : ℤ)) := by ring
      rw [heq]
      exact dvd_sub ha'.2.2.2 hb'.2.2.2
    have hxi_eq : ξ = η := by
      apply Fin.ext
      rcases hdiff with ⟨k, hk⟩
      have hξlt := ξ.isLt
      have hηlt := η.isLt
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
    exact ⟨hxi_eq, rfl⟩

end Erdos7R3H3Proof

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H3 :=
  Erdos7R3H3Proof.erdos7_R3_H3
