import OMAStatements.S_mo_349735

-- Problem: MathOverflow 349735 — Lattice-point estimate for Gaussian integers in an angular strip
-- Upstream: statements/mo-349735.lean (declaration OMA.S_mo_349735.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

namespace MO349735Proof

open OMA.S_mo_349735

lemma card_filter_linear_le (I : Finset ℤ) (a b M : ℝ) (ha : 0 < |a|) (hM : 0 ≤ M) :
    (I.filter (fun u : ℤ => |(u : ℝ) * a - b| ≤ M)).card ≤ ⌊2 * M / |a|⌋₊ + 1 := by
  set S : Finset ℤ := I.filter (fun u : ℤ => |(u : ℝ) * a - b| ≤ M)
  by_cases hne : S.Nonempty
  · let umin : ℤ := S.min' hne
    have hmin_mem : umin ∈ S := S.min'_mem hne
    have hmin_cond : |(umin : ℝ) * a - b| ≤ M := (Finset.mem_filter.mp hmin_mem).2
    have hsub : S ⊆ Finset.Icc umin (umin + (⌊2 * M / |a|⌋₊ : ℤ)) := by
      intro u hu
      rw [Finset.mem_Icc]
      have hge : umin ≤ u := S.min'_le u hu
      have hu_cond : |(u : ℝ) * a - b| ≤ M := (Finset.mem_filter.mp hu).2
      have hdiff_mul : ((u - umin : ℤ) : ℝ) * |a| ≤ 2 * M := by
        have h1 : |((u : ℝ) - (umin : ℝ)) * a| = |((u : ℝ) * a - b) - ((umin : ℝ) * a - b)| := by
          congr 1; ring
        have h2 : |((u : ℝ) * a - b) - ((umin : ℝ) * a - b)| ≤ 2 * M := by
          calc |((u : ℝ) * a - b) - ((umin : ℝ) * a - b)|
              ≤ |(u : ℝ) * a - b| + |(umin : ℝ) * a - b| := abs_sub _ _
            _ ≤ M + M := add_le_add hu_cond hmin_cond
            _ = 2 * M := by ring
        rw [abs_mul, abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hge : (0 : ℝ) ≤ (u : ℝ) - (umin : ℝ))] at h1
        push_cast
        linarith
      have hdiff_le : ((u - umin : ℤ) : ℝ) ≤ 2 * M / |a| := (le_div_iff₀ ha).mpr hdiff_mul
      have hnat_le : (u - umin).toNat ≤ ⌊2 * M / |a|⌋₊ := by
        apply Nat.le_floor
        have hcast : ((u - umin).toNat : ℝ) = ((u - umin : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hge)
        rw [hcast]
        exact hdiff_le
      have hzu : u - umin ≤ (⌊2 * M / |a|⌋₊ : ℤ) := by
        have := Int.toNat_of_nonneg (sub_nonneg.mpr hge)
        omega
      exact ⟨hge, by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have hEq : (umin + (⌊2 * M / |a|⌋₊ : ℤ) + 1 - umin).toNat = ⌊2 * M / |a|⌋₊ + 1 := by omega
    rw [hEq] at hcard
    exact hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

end MO349735Proof

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := by
  intro T₁ T₂ M k hT₁ hT₂ hM _
  classical
  unfold OMA.S_mo_349735.count
  set B : ℤ := (⌊2 * T₁⌋₊ : ℤ)
  set I : Finset ℤ := Finset.Icc (-B) B
  have hI_card : I.card = 2 * ⌊2 * T₁⌋₊ + 1 := by
    rw [Int.card_Icc]
    dsimp only [B]
    omega
  have hslice : ∀ z ∈ OMA.S_mo_349735.annulus T₂,
      ((OMA.S_mo_349735.annulus T₁).filter
        (fun x : GaussianInt => |((x : ℂ) * (z : ℂ) ^ k).re| ≤ M)).card ≤
      (2 * ⌊2 * T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) := by
    intro z hz
    have hz_norm : T₂ < ‖(z : ℂ)‖ := by
      unfold OMA.S_mo_349735.annulus at hz
      exact (Finset.mem_filter.mp hz).2.1
    set w : ℂ := (z : ℂ) ^ k
    have hw_norm : T₂ ^ k < ‖w‖ := by
      rw [norm_pow]
      exact pow_lt_pow_left₀ hz_norm hT₂.le (by omega)
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hmax_gt : T₂ ^ k / Real.sqrt 2 < max |w.re| |w.im| := by
      have hsq : ‖w‖ ^ 2 ≤ 2 * (max |w.re| |w.im|) ^ 2 := by
        rw [← hw_sq]
        have h1 : w.re ^ 2 ≤ (max |w.re| |w.im|) ^ 2 := by
          rw [← sq_abs w.re]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
        have h2 : w.im ^ 2 ≤ (max |w.re| |w.im|) ^ 2 := by
          rw [← sq_abs w.im]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
        linarith
      have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_iff₀ hrt2]
      have h1 : T₂ ^ k < Real.sqrt 2 * max |w.re| |w.im| := by
        have hlt_sq : (T₂ ^ k) ^ 2 < (Real.sqrt 2 * max |w.re| |w.im|) ^ 2 := by
          calc (T₂ ^ k) ^ 2 < ‖w‖ ^ 2 := pow_lt_pow_left₀ hw_norm (pow_nonneg hT₂.le k) (by decide)
            _ ≤ 2 * (max |w.re| |w.im|) ^ 2 := hsq
            _ = (Real.sqrt 2 * max |w.re| |w.im|) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [pow_nonneg hT₂.le k,
          mul_nonneg hrt2.le (le_trans (abs_nonneg w.re) (le_max_left |w.re| |w.im|))]
      linarith
    have hann_sub : (OMA.S_mo_349735.annulus T₁).filter
        (fun x : GaussianInt => |((x : ℂ) * w).re| ≤ M) ⊆
        ((I ×ˢ I).filter (fun p : ℤ × ℤ => |(p.1 : ℝ) * w.re - (p.2 : ℝ) * w.im| ≤ M)).image
          (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hx_ann : x ∈ OMA.S_mo_349735.annulus T₁ := hx.1
      unfold OMA.S_mo_349735.annulus at hx_ann
      have hx_img := (Finset.mem_filter.mp hx_ann).1
      rw [Finset.mem_image] at hx_img
      obtain ⟨p, hp, rfl⟩ := hx_img
      rw [Finset.mem_image]
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
      have hre : ((⟨p.1, p.2⟩ : GaussianInt) : ℂ).re = (p.1 : ℝ) := by simp
      have him : ((⟨p.1, p.2⟩ : GaussianInt) : ℂ).im = (p.2 : ℝ) := by simp
      have hmul_re : (((⟨p.1, p.2⟩ : GaussianInt) : ℂ) * w).re = (p.1 : ℝ) * w.re - (p.2 : ℝ) * w.im := by
        rw [Complex.mul_re, hre, him]
      rw [← hmul_re]
      exact hx.2
    have hcard_le : ((OMA.S_mo_349735.annulus T₁).filter
        (fun x : GaussianInt => |((x : ℂ) * w).re| ≤ M)).card ≤
        ((I ×ˢ I).filter (fun p : ℤ × ℤ => |(p.1 : ℝ) * w.re - (p.2 : ℝ) * w.im| ≤ M)).card :=
      le_trans (Finset.card_le_card hann_sub) Finset.card_image_le
    refine le_trans hcard_le ?_
    have hT2k_pos : 0 < T₂ ^ k := pow_pos hT₂ k
    have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    by_cases hcmp : |w.im| ≤ |w.re|
    · have ha_gt : T₂ ^ k / Real.sqrt 2 < |w.re| := by rwa [max_eq_left hcmp] at hmax_gt
      have ha_pos : 0 < |w.re| := lt_trans (div_pos hT2k_pos hrt2) ha_gt
      have hfloor_le : ⌊2 * M / |w.re|⌋₊ ≤ ⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ := by
        apply Nat.floor_mono
        have h1 : 2 * M / |w.re| ≤ 2 * M / (T₂ ^ k / Real.sqrt 2) :=
          div_le_div_of_nonneg_left (by linarith) (div_pos hT2k_pos hrt2) ha_gt.le
        have h2 : 2 * M / (T₂ ^ k / Real.sqrt 2) = 2 * Real.sqrt 2 * M / T₂ ^ k := by
          field_simp [hT2k_pos.ne', hrt2.ne']
        linarith
      have hfib : ((I ×ˢ I).filter (fun p : ℤ × ℤ => |(p.1 : ℝ) * w.re - (p.2 : ℝ) * w.im| ≤ M)).card =
          ∑ v ∈ I, (I.filter (fun u : ℤ => |(u : ℝ) * w.re - (v : ℝ) * w.im| ≤ M)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := I)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
        refine Finset.sum_congr rfl fun v hv => ?_
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨hp.1.1.1, hp.2 ▸ hp.1.2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
        · intro u hu
          simp only [Finset.mem_filter] at hu
          exact ⟨(u, v), by simp [Finset.mem_filter, Finset.mem_product, hu.1, hv, hu.2], rfl⟩
      rw [hfib]
      calc ∑ v ∈ I, (I.filter (fun u : ℤ => |(u : ℝ) * w.re - (v : ℝ) * w.im| ≤ M)).card
          ≤ ∑ _v ∈ I, (⌊2 * M / |w.re|⌋₊ + 1) :=
            Finset.sum_le_sum fun v _ => MO349735Proof.card_filter_linear_le I w.re ((v : ℝ) * w.im) M ha_pos hM
        _ = I.card * (⌊2 * M / |w.re|⌋₊ + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * ⌊2 * T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) := by
            rw [hI_card]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hfloor_le 1)
    · have hb_gt : T₂ ^ k / Real.sqrt 2 < |w.im| := by
        rw [max_eq_right (le_of_not_ge hcmp)] at hmax_gt; exact hmax_gt
      have hb_pos : 0 < |w.im| := lt_trans (div_pos hT2k_pos hrt2) hb_gt
      have hfloor_le : ⌊2 * M / |w.im|⌋₊ ≤ ⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ := by
        apply Nat.floor_mono
        have h1 : 2 * M / |w.im| ≤ 2 * M / (T₂ ^ k / Real.sqrt 2) :=
          div_le_div_of_nonneg_left (by linarith) (div_pos hT2k_pos hrt2) hb_gt.le
        have h2 : 2 * M / (T₂ ^ k / Real.sqrt 2) = 2 * Real.sqrt 2 * M / T₂ ^ k := by
          field_simp [hT2k_pos.ne', hrt2.ne']
        linarith
      have hfib : ((I ×ˢ I).filter (fun p : ℤ × ℤ => |(p.1 : ℝ) * w.re - (p.2 : ℝ) * w.im| ≤ M)).card =
          ∑ u ∈ I, (I.filter (fun v : ℤ => |(v : ℝ) * w.im - (u : ℝ) * w.re| ≤ M)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := I)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
        refine Finset.sum_congr rfl fun u hu => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          refine ⟨hp.1.1.2, ?_⟩
          rw [abs_sub_comm, ← hp.2]
          exact hp.1.2
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
        · intro v hv
          simp only [Finset.mem_filter] at hv
          refine ⟨(u, v), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨hu, hv.1⟩, by rw [abs_sub_comm]; exact hv.2⟩, trivial⟩
      rw [hfib]
      calc ∑ u ∈ I, (I.filter (fun v : ℤ => |(v : ℝ) * w.im - (u : ℝ) * w.re| ≤ M)).card
          ≤ ∑ _u ∈ I, (⌊2 * M / |w.im|⌋₊ + 1) :=
            Finset.sum_le_sum fun u _ => MO349735Proof.card_filter_linear_le I w.im ((u : ℝ) * w.re) M hb_pos hM
        _ = I.card * (⌊2 * M / |w.im|⌋₊ + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * ⌊2 * T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1) := by
            rw [hI_card]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hfloor_le 1)
  calc ∑ z ∈ OMA.S_mo_349735.annulus T₂,
        ((OMA.S_mo_349735.annulus T₁).filter
          (fun x : GaussianInt => |((x : ℂ) * (z : ℂ) ^ k).re| ≤ M)).card
      ≤ ∑ _z ∈ OMA.S_mo_349735.annulus T₂,
        ((2 * ⌊2 * T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1)) :=
          Finset.sum_le_sum hslice
    _ = (OMA.S_mo_349735.annulus T₂).card *
        ((2 * ⌊2 * T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊ + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
