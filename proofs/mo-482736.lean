import OMAStatements.S_mo_482736

open OMA.S_mo_482736

private lemma isPisot2_iff (a b : ℤ) : IsPisot2 a b ↔ a ≤ b ∧ b ≤ -a - 2 := by
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, hpoly⟩
    have h0 := hpoly 0
    have h1 := hpoly 1
    have hm1 := hpoly (-1)
    have hsum : (x₁ : ℂ) + x₂ = -(a : ℂ) := by
      linear_combination h1 - h0
    have hr2_eq : x₂ = ((-((a : ℝ) + x₁) : ℝ) : ℂ) := by
      push_cast
      linear_combination hsum
    let r₂ : ℝ := -((a : ℝ) + x₁)
    have hr2_abs : |r₂| < 1 := by
      rw [hr2_eq, Complex.norm_real, Real.norm_eq_abs] at hx₂
      exact hx₂
    have hr2_lo : -1 < r₂ := (abs_lt.mp hr2_abs).1
    have hr2_hi : r₂ < 1 := (abs_lt.mp hr2_abs).2
    have h1R : (1 : ℝ) + (a : ℝ) + (b : ℝ) = (1 - x₁) * (1 - r₂) := by
      apply Complex.ofReal_injective
      push_cast
      rw [← hr2_eq]
      linear_combination h1
    have hm1R : (1 : ℝ) - (a : ℝ) + (b : ℝ) = (1 + x₁) * (1 + r₂) := by
      apply Complex.ofReal_injective
      push_cast
      rw [← hr2_eq]
      linear_combination hm1
    have hneg : (1 : ℝ) + (a : ℝ) + (b : ℝ) < 0 := by
      rw [h1R]
      nlinarith
    have hpos : (0 : ℝ) < (1 : ℝ) - (a : ℝ) + (b : ℝ) := by
      rw [hm1R]
      nlinarith
    have hnegZ : 1 + a + b < 0 := by exact_mod_cast hneg
    have hposZ : 0 < 1 - a + b := by exact_mod_cast hpos
    omega
  · rintro ⟨hab1, hab2⟩
    have haR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab1
    have hbR : (b : ℝ) ≤ -(a : ℝ) - 2 := by exact_mod_cast hab2
    let Δ : ℝ := (a : ℝ) ^ 2 - 4 * (b : ℝ)
    have hΔpos : 0 < Δ := by
      dsimp only [Δ]
      nlinarith [sq_nonneg ((a : ℝ) + 2)]
    let s : ℝ := Real.sqrt Δ
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔpos
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔpos)
    let x₁ : ℝ := (-(a : ℝ) + s) / 2
    let r₂ : ℝ := (-(a : ℝ) - s) / 2
    have hx₁ : 1 < x₁ := by
      dsimp only [x₁]
      have hsq : ((a : ℝ) + 2) ^ 2 < s ^ 2 := by rw [hs_sq]; dsimp only [Δ]; nlinarith
      have habs : |(a : ℝ) + 2| < s := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hs_pos)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      linarith [(abs_lt.mp habs).2]
    have hr₂_hi : r₂ < 1 := by
      dsimp only [r₂]
      have hsq : (-(a : ℝ) - 2) ^ 2 < s ^ 2 := by rw [hs_sq]; dsimp only [Δ]; nlinarith
      have habs : |-(a : ℝ) - 2| < s := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hs_pos)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      linarith [(abs_lt.mp habs).2]
    have hr₂_lo : -1 < r₂ := by
      dsimp only [r₂]
      have h2a : 0 < 2 - (a : ℝ) := by linarith
      have hsq : s ^ 2 < (2 - (a : ℝ)) ^ 2 := by rw [hs_sq]; dsimp only [Δ]; nlinarith
      have hlt : s < 2 - (a : ℝ) := by
        rw [← Real.sqrt_sq (le_of_lt hs_pos), ← Real.sqrt_sq (le_of_lt h2a)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      linarith
    refine ⟨x₁, (r₂ : ℂ), hx₁, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hr₂_lo, hr₂_hi⟩
    · intro z
      have hsum : x₁ + r₂ = -(a : ℝ) := by dsimp only [x₁, r₂]; ring
      have hprod : x₁ * r₂ = (b : ℝ) := by
        dsimp only [x₁, r₂]
        have : (-(a : ℝ) + s) * (-(a : ℝ) - s) = (a : ℝ) ^ 2 - s ^ 2 := by ring
        nlinarith [hs_sq]
      have hsumC : (x₁ : ℂ) + (r₂ : ℂ) = -(a : ℂ) := by exact_mod_cast hsum
      have hprodC : (x₁ : ℂ) * (r₂ : ℂ) = (b : ℂ) := by exact_mod_cast hprod
      linear_combination z * hsumC - hprodC

private lemma card_pisot_box (M : ℕ) (hM : 1 ≤ M) :
    Set.ncard {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2} = (M - 1) ^ 2 := by
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(M - 1 : ℤ)) (-1)).sigma (fun a => Finset.Icc a (-a - 2)) |>.map
      ⟨fun x => (x.1, x.2), fun x y h => by
        cases x; cases y; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (by simp [h.2])⟩
  have hset : {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2} = (S : Set (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, isPisot2_iff, Finset.mem_coe, S, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_Icc]
    constructor
    · rintro ⟨ha, _, hab1, hab2⟩
      refine ⟨⟨a, b⟩, ⟨⟨?_, ?_⟩, ⟨hab1, hab2⟩⟩, rfl⟩
      · have := (abs_lt.mp ha).1; dsimp only; omega
      · dsimp only; omega
    · rintro ⟨⟨a', b'⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, heq⟩
      dsimp only at ha1 ha2 hb1 hb2 heq ⊢
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      dsimp only
      refine ⟨abs_lt.mpr ⟨by omega, by omega⟩, abs_lt.mpr ⟨by omega, by omega⟩, hb1, hb2⟩
  rw [hset, Set.ncard_coe_finset]
  simp only [S, Finset.card_map, Finset.card_sigma, Int.card_Icc]
  have hsum : ∑ a ∈ Finset.Icc (-(M - 1 : ℤ)) (-1), (-a - 2 + 1 - a).toNat =
      ∑ k ∈ Finset.range (M - 1), (2 * k + 1) := by
    refine Finset.sum_bij (fun a _ => (-a - 1).toNat) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_Icc] at ha₁ ha₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨-(k : ℤ) - 1, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      omega
  rw [hsum]
  clear hsum hset S
  generalize M - 1 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_482736.main := by
  have hlim : Filter.Tendsto (fun M : ℕ => (((M : ℝ) - 1) ^ 2) / (2 * (M : ℝ) - 1) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
    have hinv : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Filter.Tendsto (fun M : ℕ => (1 - (1 : ℝ) / (M : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).pow 2
      rwa [show ((1 : ℝ) - 0) ^ 2 = 1 by norm_num] at h
    have hden : Filter.Tendsto (fun M : ℕ => (2 - (1 : ℝ) / (M : ℝ)) ^ 2) Filter.atTop (nhds 4) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ)).sub hinv).pow 2
      rwa [show ((2 : ℝ) - 0) ^ 2 = 4 by norm_num] at h
    have hq := hnum.div hden (by norm_num)
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp only [Pi.div_apply]
    field_simp [hM0]
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  rw [card_pisot_box M hM]
  push_cast [Nat.cast_sub hM]
  rfl
