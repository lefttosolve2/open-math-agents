import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1

-- Problem: Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H2
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H2 := by
  classical
  intro k M p hp
  dsimp only
  intro hk hM hMp α A hα hA hthresh
  have : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  set V : Finset (ZMod p × ZMod p) :=
    (Finset.univ : Finset (ZMod p)) ×ˢ ((Finset.univ : Finset (ZMod p)).erase 0)
  let S : ZMod p × ZMod p → Finset ℕ := fun w =>
    (Finset.Icc 1 M).filter (fun t => w.1 + (t : ZMod p) * w.2 ∈ A)
  set G : Finset (ZMod p × ZMod p) :=
    V.filter (fun w => (α / 2) * (M : ℝ) < ((S w).card : ℝ))
  have hVcard : (V.card : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    have h0 : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)) := Finset.mem_univ 0
    have hcard : V.card = p * (p - 1) := by
      rw [Finset.card_product, Finset.card_erase_of_mem h0, Finset.card_univ, ZMod.card]
    rw [hcard, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hsum : ∑ w ∈ V, ((S w).card : ℝ) = (M : ℝ) * ((p : ℝ) - 1) * (A.card : ℝ) := by
    have hnat : ∑ w ∈ V, (S w).card = M * (p - 1) * A.card := by
      have h1 : ∀ w : ZMod p × ZMod p,
          (S w).card = ∑ t ∈ Finset.Icc 1 M, if w.1 + (t : ZMod p) * w.2 ∈ A then 1 else 0 := by
        intro w
        dsimp only [S]
        rw [Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hinner : ∀ t ∈ Finset.Icc 1 M,
          (∑ w ∈ V, if w.1 + (t : ZMod p) * w.2 ∈ A then 1 else 0) = (p - 1) * A.card := by
        intro t _
        rw [Finset.sum_product, Finset.sum_comm]
        have hby_y : ∀ y ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            (∑ x : ZMod p, if x + (t : ZMod p) * y ∈ A then 1 else 0) = A.card := by
          intro y _
          have heq := Fintype.sum_equiv (Equiv.addRight ((t : ZMod p) * y))
            (fun x : ZMod p => if x + (t : ZMod p) * y ∈ A then 1 else 0)
            (fun z : ZMod p => if z ∈ A then 1 else 0)
            (fun x => rfl)
          rw [heq]
          simp [Finset.sum_boole]
        rw [Finset.sum_congr rfl hby_y, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
          Finset.card_univ, ZMod.card, smul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        smul_eq_mul, mul_assoc]
    have hcast : (∑ w ∈ V, ((S w).card : ℝ)) = ((M * (p - 1) * A.card : ℕ) : ℝ) := by
      rw [← hnat]
      push_cast
      rfl
    rw [hcast]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hG_lb : (α / 2) * (p : ℝ) * ((p : ℝ) - 1) ≤ (G.card : ℝ) := by
    have hsplit : ∑ w ∈ V, ((S w).card : ℝ) =
        ∑ w ∈ G, ((S w).card : ℝ) +
          ∑ w ∈ V.filter (fun w => ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ)), ((S w).card : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not V _ _).symm
    have hbad_le :
        (∑ w ∈ V.filter (fun w => ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ)), ((S w).card : ℝ)) ≤
          (V.card : ℝ) * ((α / 2) * (M : ℝ)) := by
      have h1 : (∑ w ∈ V.filter (fun w => ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ)), ((S w).card : ℝ)) ≤
          ∑ _w ∈ V.filter (fun w => ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ)), ((α / 2) * (M : ℝ)) :=
        Finset.sum_le_sum fun w hw => not_lt.mp (Finset.mem_filter.mp hw).2
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hsub : (V.filter (fun w => ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ))).card ≤ V.card :=
        Finset.card_filter_le _ _
      have hsubR : ((V.filter (fun w => ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ))).card : ℝ) ≤ (V.card : ℝ) := by
        exact_mod_cast hsub
      exact le_trans h1 (mul_le_mul_of_nonneg_right hsubR (by positivity))
    have hgood_le : (∑ w ∈ G, ((S w).card : ℝ)) ≤ (G.card : ℝ) * (M : ℝ) := by
      have h1 : (∑ w ∈ G, ((S w).card : ℝ)) ≤ ∑ _w ∈ G, (M : ℝ) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hle : (S w).card ≤ M := by
          have := Finset.card_le_card (Finset.filter_subset (fun t : ℕ => w.1 + (t : ZMod p) * w.2 ∈ A) (Finset.Icc 1 M))
          simpa using this
        exact_mod_cast hle
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have hsum_lb : α * (M : ℝ) * (p : ℝ) * ((p : ℝ) - 1) ≤ ∑ w ∈ V, ((S w).card : ℝ) := by
      rw [hsum]
      have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
        linarith
      have hmul := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ (M : ℝ) * ((p : ℝ) - 1) by positivity)
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have htot : (α / 2) * (p : ℝ) * ((p : ℝ) - 1) * (M : ℝ) ≤ (G.card : ℝ) * (M : ℝ) := by
      rw [hVcard] at hbad_le
      linarith
    exact le_of_mul_le_mul_right htot hMpos
  set APs : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun u : ZMod p × ZMod p =>
      u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have hex : ∀ w : ZMod p × ZMod p, w ∈ G →
      ∃ ad : ℕ × ℕ, 0 < ad.2 ∧ ∀ i < k, ad.1 + i * ad.2 ∈ S w := by
    intro w hw
    have hgt : (α / 2) * (M : ℝ) < ((S w).card : ℝ) := (Finset.mem_filter.mp hw).2
    obtain ⟨a, d, hd, hmem⟩ := hthresh (S w) (Finset.filter_subset _ _) hgt
    exact ⟨(a, d), hd, hmem⟩
  let pick : ZMod p × ZMod p → ℕ × ℕ := fun w =>
    if hw : w ∈ G then Classical.choose (hex w hw) else (0, 0)
  have hpick_spec : ∀ w (hw : w ∈ G),
      0 < (pick w).2 ∧ ∀ i < k, (pick w).1 + i * (pick w).2 ∈ S w := by
    intro w hw
    simp only [pick, dif_pos hw]
    exact Classical.choose_spec (hex w hw)
  let φ : ZMod p × ZMod p → (ZMod p × ZMod p) × (ℕ × ℕ) := fun w =>
    ((w.1 + ((pick w).1 : ZMod p) * w.2, ((pick w).2 : ZMod p) * w.2), pick w)
  have hφ_mem : ∀ w ∈ G, φ w ∈ APs ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M) := by
    intro w hw
    have hwV : w ∈ V := (Finset.mem_filter.mp hw).1
    have hw2 : w.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hwV).2).1
    obtain ⟨hd_pos, hmem⟩ := hpick_spec w hw
    have ha_mem : (pick w).1 ∈ Finset.Icc 1 M := by
      have := hmem 0 (by omega)
      simp only [zero_mul, add_zero] at this
      exact (Finset.mem_filter.mp this).1
    have had_mem : (pick w).1 + (pick w).2 ∈ Finset.Icc 1 M := by
      have := hmem 1 (by omega)
      simp only [one_mul] at this
      exact (Finset.mem_filter.mp this).1
    have hd_lt_M : (pick w).2 < M := by
      have h1 := (Finset.mem_Icc.mp ha_mem).1
      have h2 := (Finset.mem_Icc.mp had_mem).2
      omega
    have hd_Icc : (pick w).2 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hd_pos, le_of_lt hd_lt_M⟩
    have hd_ne0 : ((pick w).2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ (pick w).2 := (ZMod.natCast_eq_zero_iff (pick w).2 p).mp hz
      have hle : p ≤ (pick w).2 := Nat.le_of_dvd hd_pos hdvd
      omega
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨ha_mem, hd_Icc⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hd_ne0 hw2, ?_⟩
    intro i
    have hi_S := (Finset.mem_filter.mp (hmem i.val i.isLt)).2
    have hcalc : w.1 + ((pick w).1 : ZMod p) * w.2 + (i.val : ZMod p) * (((pick w).2 : ZMod p) * w.2) =
        w.1 + (((pick w).1 + i.val * (pick w).2 : ℕ) : ZMod p) * w.2 := by
      push_cast
      ring
    rwa [hcalc]
  have hφ_inj : Set.InjOn φ (G : Set (ZMod p × ZMod p)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hp_eq : pick w₁ = pick w₂ := congrArg Prod.snd heq
    have hu_eq : (w₁.1 + ((pick w₁).1 : ZMod p) * w₁.2, ((pick w₁).2 : ZMod p) * w₁.2) =
        (w₂.1 + ((pick w₂).1 : ZMod p) * w₂.2, ((pick w₂).2 : ZMod p) * w₂.2) :=
      congrArg Prod.fst heq
    have h1 := congrArg Prod.fst hu_eq
    have h2 := congrArg Prod.snd hu_eq
    rw [hp_eq] at h1 h2
    obtain ⟨hd_pos, hmem⟩ := hpick_spec w₂ hw₂
    have ha_mem : (pick w₂).1 ∈ Finset.Icc 1 M := by
      have := hmem 0 (by omega)
      simp only [zero_mul, add_zero] at this
      exact (Finset.mem_filter.mp this).1
    have had_mem : (pick w₂).1 + (pick w₂).2 ∈ Finset.Icc 1 M := by
      have := hmem 1 (by omega)
      simp only [one_mul] at this
      exact (Finset.mem_filter.mp this).1
    have hd_lt_M : (pick w₂).2 < M := by
      have := (Finset.mem_Icc.mp ha_mem).1
      have := (Finset.mem_Icc.mp had_mem).2
      omega
    have hd_ne0 : ((pick w₂).2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ (pick w₂).2 := (ZMod.natCast_eq_zero_iff (pick w₂).2 p).mp hz
      have hle : p ≤ (pick w₂).2 := Nat.le_of_dvd hd_pos hdvd
      omega
    have hw2_eq : w₁.2 = w₂.2 := mul_left_cancel₀ hd_ne0 h2
    rw [hw2_eq] at h1
    have hw1_eq : w₁.1 = w₂.1 := add_right_cancel h1
    exact Prod.ext hw1_eq hw2_eq
  have hG_ub : (G.card : ℝ) ≤ (M : ℝ) ^ 2 * (APs.card : ℝ) := by
    have hcard_le : G.card ≤ (APs ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).card := by
      rw [← Finset.card_image_of_injOn hφ_inj]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
    have hprod_card : (APs ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).card = M ^ 2 * APs.card := by
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
      ring
    rw [hprod_card] at hcard_le
    exact_mod_cast hcard_le
  exact le_trans hG_lb hG_ub
