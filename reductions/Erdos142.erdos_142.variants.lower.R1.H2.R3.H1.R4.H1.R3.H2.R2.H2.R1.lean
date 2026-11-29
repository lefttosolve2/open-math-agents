import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R2.H2
-- Credit: @malotho

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N →
    0 < S.card → 10 * S.card ≤ 9 * N →
    ∃ a : ℕ, (∀ j ∈ Finset.Icc 1 1, a + 1 * j ∈ Finset.Icc 1 N) ∧
      (1 + (1 / 9 : ℝ)) * ((S.card : ℝ) / (N : ℝ)) ≤
        ((((Finset.Icc 1 1).image (fun j => a + 1 * j)) ∩ S).card : ℝ)

def H2 : Prop :=
  ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      2 < (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ)

/-- A point of a nonempty set gives a progression of density one. -/
theorem singleton_window : H1 := by
  intro N S hN hS hpos hdensity
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hxN := hS hx
  have hx1 := (Finset.mem_Icc.mp hxN).1
  have hax : x - 1 + 1 = x := by omega
  have hs : Finset.Icc (1 : ℕ) 1 = {1} := by simp
  have hxs : ({x} : Finset ℕ) ∩ S = {x} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, hx⟩
  refine ⟨x - 1, ?_, ?_⟩
  · intro j hj
    rw [hs] at hj
    have hj1 := Finset.mem_singleton.mp hj
    simpa [hj1, hax] using hxN
  · rw [hs]
    simp only [Finset.image_singleton, one_mul, hax, hxs, Finset.card_singleton, Nat.cast_one]
    have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hcard : (10 : ℝ) * (S.card : ℝ) ≤ 9 * (N : ℝ) := by exact_mod_cast hdensity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).2
    linarith

/-- At density above 9/20, two elements at least 2 lie in the same block of three. -/
theorem close_pair {N : ℕ} {S : Finset ℕ} (hN : 16 ≤ N)
    (hS : S ⊆ Finset.Icc 1 N) (hd : 9 * N < 20 * S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y ≤ 2 * x := by
  classical
  by_contra! h
  let T := S.erase 1
  have bounds {x : ℕ} (hx : x ∈ T) : 2 ≤ x ∧ x ≤ N := by
    have ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    have := Finset.mem_Icc.mp (hS hxS)
    omega
  have hinj : Set.InjOn (fun x : ℕ => (x - 2) / 3) (↑T : Set ℕ) := by
    intro x hx y hy he
    change x ∈ T at hx
    change y ∈ T at hy
    change (x - 2) / 3 = (y - 2) / 3 at he
    have := bounds hx
    have := bounds hy
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · have := h x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      omega
    · exact hxy
    · have := h y (Finset.mem_of_mem_erase hy) x (Finset.mem_of_mem_erase hx) hyx
      omega
  have hsub : T.image (fun x => (x - 2) / 3) ⊆ Finset.range ((N - 2) / 3 + 1) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    have := bounds hx
    rw [Finset.mem_range]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  have herase : S.card ≤ T.card + 1 := by
    by_cases h1 : 1 ∈ S
    · change S.card ≤ (S.erase 1).card + 1
      rw [Finset.card_erase_add_one h1]
    · simp [T, Finset.erase_eq_of_notMem h1]
  omega

/-- A length-two progression gives the same uniform gain as the singleton case. -/
theorem two_point_window (N : ℕ) (S : Finset ℕ) (hN : 16 ≤ N)
    (hS : S ⊆ Finset.Icc 1 N) (hpos : 0 < S.card) (hdensity : 10 * S.card ≤ 9 * N) :
    ∃ a d : ℕ, 0 < d ∧ (∀ j ∈ Finset.Icc 1 2, a + d * j ∈ Finset.Icc 1 N) ∧
      (1 + (1 / 9 : ℝ)) * ((S.card : ℝ) / (N : ℝ)) * 2 ≤
        ((((Finset.Icc 1 2).image (fun j => a + d * j)) ∩ S).card : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hstep (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ N) (h2x : y ≤ 2*x)
      (hc : (1 + (1 / 9 : ℝ)) * ((S.card : ℝ) / (N : ℝ)) * 2 ≤
        ((({x, y} : Finset ℕ) ∩ S).card : ℝ)) :
      ∃ a d : ℕ, 0 < d ∧ (∀ j ∈ Finset.Icc 1 2, a + d * j ∈ Finset.Icc 1 N) ∧
        (1 + (1 / 9 : ℝ)) * ((S.card : ℝ) / (N : ℝ)) * 2 ≤
          ((((Finset.Icc 1 2).image (fun j => a + d * j)) ∩ S).card : ℝ) := by
    have h1 : x - (y-x) + (y-x) * 1 = x := by omega
    have h2 : x - (y-x) + (y-x) * 2 = y := by omega
    have hi : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    refine ⟨x - (y-x), y-x, by omega, ?_, ?_⟩
    · intro j hj
      rw [hi, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rw [h1, Finset.mem_Icc]; omega
      · rw [h2, Finset.mem_Icc]; omega
    · rwa [hi, Finset.image_insert, Finset.image_singleton, h1, h2]
  have hreal (b : ℝ) (hb : (20 : ℝ) * (S.card : ℝ) ≤ 9 * (N : ℝ) * b) :
      (1 + (1 / 9 : ℝ)) * ((S.card : ℝ) / (N : ℝ)) * 2 ≤ b := by
    rw [mul_comm _ (2 : ℝ), ← mul_assoc, ← mul_div_assoc]
    apply (div_le_iff₀ hn).mpr
    linarith only [hb]
  by_cases hd : 20 * S.card ≤ 9 * N
  · obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have ⟨hz1, hzN⟩ := Finset.mem_Icc.mp (hS hz)
    let x := min z (N-1)
    have hx : 1 ≤ x := by dsimp [x]; omega
    have hxy : x + 1 ≤ N := by dsimp [x]; omega
    have hhit : z ∈ ({x, x+1} : Finset ℕ) ∩ S := by
      refine Finset.mem_inter.mpr ⟨?_, hz⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      dsimp [x]
      omega
    have hcard : (1 : ℝ) ≤ ((({x, x+1} : Finset ℕ) ∩ S).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨z, hhit⟩)
    apply hstep x (x+1) hx (by omega) hxy (by omega)
    exact (hreal 1 (by rw [mul_one]; exact_mod_cast hd)).trans hcard
  · obtain ⟨x, hx, y, hy, hxy, h2x⟩ := close_pair hN hS (by omega)
    have hfull : ({x, y} : Finset ℕ) ∩ S = {x, y} := by
      apply Finset.inter_eq_left.mpr
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    apply hstep x y (Finset.mem_Icc.mp (hS hx)).1 hxy (Finset.mem_Icc.mp (hS hy)).2 h2x
    rw [hfull]
    have hcard : ({x, y} : Finset ℕ).card = 2 := by simp [ne_of_lt hxy]
    rw [hcard]
    change (1 + (1 / 9 : ℝ)) * ((S.card : ℝ) / (N : ℝ)) * 2 ≤ 2
    apply hreal 2
    have hcast : (10 : ℝ) * (S.card : ℝ) ≤ 9 * (N : ℝ) := by exact_mod_cast hdensity
    linarith

/-- In the sparse regime a consecutive interval through one point suffices. -/
theorem sparse_window (N M : ℕ) (S : Finset ℕ) (hM : 1 ≤ M) (hMN : M ≤ N)
    (hS : S ⊆ Finset.Icc 1 N) (hpos : 0 < S.card)
    (hsparse : 10 * S.card * M ≤ 9 * N) :
    ∃ a : ℕ, (∀ j ∈ Finset.Icc 1 M, a + 1 * j ∈ Finset.Icc 1 N) ∧
      (1 + (1 / 9 : ℝ)) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
        ((((Finset.Icc 1 M).image (fun j => a + 1 * j)) ∩ S).card : ℝ) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hS hx)
  let a := min (x - 1) (N - M)
  have ha : a ≤ x - 1 := min_le_left _ _
  have haN : a ≤ N - M := min_le_right _ _
  refine ⟨a, ?_, ?_⟩
  · intro j hj
    have ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
    rw [Finset.mem_Icc, one_mul]
    omega
  · have hxhit : x ∈ ((Finset.Icc 1 M).image (fun j => a + 1 * j)) ∩ S := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x - a, ?_, ?_⟩, hx⟩
      · rw [Finset.mem_Icc]
        dsimp [a]
        omega
      · rw [one_mul]
        omega
    have hcard : (1 : ℝ) ≤ ((((Finset.Icc 1 M).image (fun j => a + 1 * j)) ∩ S).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨x, hxhit⟩)
    refine le_trans ?_ hcard
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hh : (10 : ℝ) * (S.card : ℝ) * (M : ℝ) ≤ 9 * (N : ℝ) := by
      exact_mod_cast hsparse
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_iff₀ hn).mpr
    nlinarith only [hh]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2.H2 := by
  intro _short long
  obtain ⟨A, B, c0, hA, hB, hc0, hlong⟩ := long
  let c : ℝ := min c0 (1 / 9)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have hc₀ : c ≤ c0 := min_le_left _ _
  have hc₁ : c ≤ 1 / 9 := min_le_right _ _
  refine ⟨A, B, c, hA, hB, hc, ?_⟩
  intro N S hN hS hfree hpos hdensity _hthreshold
  have hδ : 0 ≤ (S.card : ℝ) / (N : ℝ) := by positivity
  by_cases hlength₂ : 2 < (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B)
  · obtain ⟨a, d, M, hd, hM, hinside, hlength, hcount⟩ :=
      hlong N S hN hS hfree hpos hdensity hlength₂
    refine ⟨a, d, M, hd, hM, hinside, hlength, ?_⟩
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 1 + c ≤ 1 + c0 by linarith) hδ)
      (show 0 ≤ (M : ℝ) by positivity)).trans hcount
  · obtain ⟨a, d, hd, hinside, hcount⟩ := two_point_window N S hN hS hpos hdensity
    refine ⟨a, d, 2, hd, by decide, hinside, ?_, ?_⟩
    · simpa only [Nat.cast_ofNat] using le_of_not_gt hlength₂
    · simpa only [Nat.cast_ofNat] using
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show 1 + c ≤ 1 + (1 / 9 : ℝ) by linarith) hδ)
          (show 0 ≤ (2 : ℝ) by norm_num)).trans hcount

theorem of_long (h : H2) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2.H2 :=
  main singleton_window h

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2_H2_R1
