import OMAStatements.S_mo_448401

-- Problem: MathOverflow 448401 — Retracts in the integral Heisenberg group
-- Upstream: statements/mo-448401.lean (declaration OMA.S_mo_448401.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

namespace MO448401Proof

open OMA.S_mo_448401

lemma e_one {G : Type} [Group G] (e : G ≃ ℤ × ℤ × ℤ)
    (hmul : ∀ g h : G, e (g * h) =
      ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1, (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1)) :
    e 1 = (0, 0, 0) := by
  have h := hmul 1 1
  rw [one_mul] at h
  rcases h1 : e 1 with ⟨a, b, c⟩
  rw [h1] at h
  simp only [Prod.mk.injEq] at h
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb
  have hc : c = 0 := by linarith
  subst hc
  rfl

lemma e_inv {G : Type} [Group G] (e : G ≃ ℤ × ℤ × ℤ)
    (hmul : ∀ g h : G, e (g * h) =
      ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1, (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1))
    (g : G) :
    e g⁻¹ = (-(e g).1, -(e g).2.1, -(e g).2.2 + (e g).1 * (e g).2.1) := by
  have h := hmul g g⁻¹
  rw [mul_inv_cancel, e_one e hmul] at h
  rcases h1 : e g with ⟨a, b, c⟩
  rcases h2 : e g⁻¹ with ⟨a', b', c'⟩
  rw [h1, h2] at h
  simp only [Prod.mk.injEq] at h ⊢
  refine ⟨by linarith, by linarith, ?_⟩
  have ha' : a' = -a := by linarith
  have hb' : b' = -b := by linarith
  subst ha' hb'
  linarith

lemma e_comm {G : Type} [Group G] (e : G ≃ ℤ × ℤ × ℤ)
    (hmul : ∀ g h : G, e (g * h) =
      ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1, (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1))
    (g h : G) :
    e (g * h * g⁻¹ * h⁻¹) = (0, 0, (e g).1 * (e h).2.1 - (e g).2.1 * (e h).1) := by
  rw [hmul, hmul, hmul, e_inv e hmul g, e_inv e hmul h]
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma e_zpow_central {G : Type} [Group G] (e : G ≃ ℤ × ℤ × ℤ)
    (hmul : ∀ g h : G, e (g * h) =
      ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1, (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1))
    (k : ℤ) :
    e (e.symm (0, 0, 1) ^ k) = (0, 0, k) := by
  have hpow : ∀ n : ℕ, e (e.symm (0, 0, 1) ^ n) = (0, 0, (n : ℤ)) := by
    intro n
    induction n with
    | zero => rw [pow_zero, e_one e hmul]; rfl
    | succ n ih =>
      rw [pow_succ, hmul, ih, Equiv.apply_symm_apply]
      simp only [Prod.mk.injEq]
      exact ⟨by ring, by ring, by push_cast; ring⟩
  cases k with
  | ofNat n =>
    simpa using hpow n
  | negSucc n =>
    rw [zpow_negSucc, e_inv e hmul, hpow (n + 1)]
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by push_cast; omega⟩

lemma e_zpow_ab {G : Type} [Group G] (e : G ≃ ℤ × ℤ × ℤ)
    (hmul : ∀ g h : G, e (g * h) =
      ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1, (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1))
    (g : G) (k : ℤ) :
    (e (g ^ k)).1 = k * (e g).1 ∧ (e (g ^ k)).2.1 = k * (e g).2.1 := by
  have hnat : ∀ n : ℕ, (e (g ^ n)).1 = (n : ℤ) * (e g).1 ∧ (e (g ^ n)).2.1 = (n : ℤ) * (e g).2.1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, e_one e hmul]; simp
    | succ n ih =>
      rw [pow_succ, hmul]
      exact ⟨by push_cast; linarith [ih.1], by push_cast; linarith [ih.2]⟩
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, e_inv e hmul, Int.negSucc_eq]
    have := hnat (n + 1)
    exact ⟨by push_cast at this ⊢; linarith [this.1], by push_cast at this ⊢; linarith [this.2]⟩

lemma e_gen {G : Type} [Group G] (e : G ≃ ℤ × ℤ × ℤ)
    (hmul : ∀ g h : G, e (g * h) =
      ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1, (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1))
    (g : G) :
    g = e.symm (1, 0, 0) ^ (e g).1 * e.symm (0, 1, 0) ^ (e g).2.1 *
      e.symm (0, 0, 1) ^ ((e g).2.2 - (e g).1 * (e g).2.1) := by
  have hX : ∀ k : ℤ, e (e.symm (1, 0, 0) ^ k) = (k, 0, 0) := by
    intro k
    have hnat : ∀ n : ℕ, e (e.symm (1, 0, 0) ^ n) = ((n : ℤ), 0, 0) := by
      intro n
      induction n with
      | zero => rw [pow_zero, e_one e hmul]; rfl
      | succ n ih =>
        rw [pow_succ, hmul, ih, Equiv.apply_symm_apply]
        simp only [Prod.mk.injEq]
        exact ⟨by push_cast; ring, by ring, by ring⟩
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [zpow_negSucc, e_inv e hmul, hnat (n + 1)]
      simp only [Prod.mk.injEq]
      exact ⟨by push_cast; omega, by ring, by ring⟩
  have hY : ∀ k : ℤ, e (e.symm (0, 1, 0) ^ k) = (0, k, 0) := by
    intro k
    have hnat : ∀ n : ℕ, e (e.symm (0, 1, 0) ^ n) = (0, (n : ℤ), 0) := by
      intro n
      induction n with
      | zero => rw [pow_zero, e_one e hmul]; rfl
      | succ n ih =>
        rw [pow_succ, hmul, ih, Equiv.apply_symm_apply]
        simp only [Prod.mk.injEq]
        exact ⟨by ring, by push_cast; ring, by ring⟩
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [zpow_negSucc, e_inv e hmul, hnat (n + 1)]
      simp only [Prod.mk.injEq]
      exact ⟨by ring, by push_cast; omega, by ring⟩
  apply e.injective
  rw [hmul, hmul, hX, hY, e_zpow_central e hmul]
  rcases e g with ⟨x, y, z⟩
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

end MO448401Proof

theorem OMA.solution : type_of% @OMA.S_mo_448401.main := by
  intro G _ e hmul
  rintro ⟨H₁, H₂, ⟨r₁, hr₁_mem, hr₁_fix⟩, ⟨r₂, hr₂_mem, hr₂_fix⟩, hbot1, h12, h2top⟩
  let X : G := e.symm (1, 0, 0)
  let Y : G := e.symm (0, 1, 0)
  let Z : G := e.symm (0, 0, 1)
  have hcommXY : X * Y * X⁻¹ * Y⁻¹ = Z := by
    apply e.injective
    rw [MO448401Proof.e_comm e hmul]
    simp [X, Y, Z]
  -- Analyze the retraction r₂ onto H₂ < ⊤
  set a : ℤ := (e (r₂ X)).1
  set b : ℤ := (e (r₂ X)).2.1
  set c : ℤ := (e (r₂ Y)).1
  set d : ℤ := (e (r₂ Y)).2.1
  have hr₂Z : r₂ Z = Z ^ (a * d - b * c) := by
    apply e.injective
    have h1 : r₂ Z = r₂ X * r₂ Y * (r₂ X)⁻¹ * (r₂ Y)⁻¹ := by
      rw [← hcommXY, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [h1, MO448401Proof.e_comm e hmul, MO448401Proof.e_zpow_central e hmul]
  have hr₂_idem : ∀ g : G, r₂ (r₂ g) = r₂ g := fun g => hr₂_fix (r₂ g) (hr₂_mem g)
  have hdet_idem : (a * d - b * c) ^ 2 = a * d - b * c := by
    have h1 : r₂ (r₂ Z) = r₂ Z := hr₂_idem Z
    rw [hr₂Z, map_zpow, hr₂Z, ← zpow_mul] at h1
    have h2 := congrArg e h1
    rw [MO448401Proof.e_zpow_central e hmul, MO448401Proof.e_zpow_central e hmul] at h2
    simp only [Prod.mk.injEq] at h2
    nlinarith
  have hlin : ∀ g : G,
      (e (r₂ g)).1 = a * (e g).1 + c * (e g).2.1 ∧
      (e (r₂ g)).2.1 = b * (e g).1 + d * (e g).2.1 := by
    intro g
    have hr2g : r₂ g = r₂ X ^ (e g).1 * r₂ Y ^ (e g).2.1 *
        r₂ Z ^ ((e g).2.2 - (e g).1 * (e g).2.1) := by
      conv_lhs => rw [MO448401Proof.e_gen e hmul g]
      simp [X, Y, Z, map_mul, map_zpow]
    rw [hr2g, hmul, hmul, hr₂Z, ← zpow_mul, MO448401Proof.e_zpow_central e hmul]
    have h1 := MO448401Proof.e_zpow_ab e hmul (r₂ X) (e g).1
    have h2 := MO448401Proof.e_zpow_ab e hmul (r₂ Y) (e g).2.1
    constructor <;> dsimp only [a, b, c, d] at * <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- Show a*d - b*c = 0 (since det = 1 forces H₂ = ⊤)
  have hdet0 : a * d - b * c = 0 := by
    have hcases : a * d - b * c = 0 ∨ a * d - b * c = 1 := by
      have : (a * d - b * c) * (a * d - b * c - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]
    rcases hcases with h0 | h1
    · exact h0
    · exfalso
      have hM_X := hlin (r₂ X)
      have hM_Y := hlin (r₂ Y)
      rw [hr₂_idem X] at hM_X
      rw [hr₂_idem Y] at hM_Y
      have ha1 : a = 1 := by nlinarith [hM_X.1, hM_X.2, hM_Y.1, hM_Y.2]
      have hd1 : d = 1 := by nlinarith [hM_X.1, hM_X.2, hM_Y.1, hM_Y.2]
      have hb0 : b = 0 := by nlinarith [hM_X.1, hM_X.2, hM_Y.1, hM_Y.2]
      have hc0 : c = 0 := by nlinarith [hM_X.1, hM_X.2, hM_Y.1, hM_Y.2]
      have hZ_mem : Z ∈ H₂ := by
        have : r₂ Z = Z := by rw [hr₂Z, h1, zpow_one]
        rw [← this]; exact hr₂_mem Z
      have hX_mem : X ∈ H₂ := by
        have heq : X = r₂ X * Z ^ (-(e (r₂ X)).2.2) := by
          apply e.injective
          rw [hmul, MO448401Proof.e_zpow_central e hmul]
          simp only [X, Equiv.apply_symm_apply, Prod.mk.injEq]
          exact ⟨by linarith, by linarith, by ring⟩
        rw [heq]
        exact H₂.mul_mem (hr₂_mem X) (H₂.zpow_mem hZ_mem _)
      have hY_mem : Y ∈ H₂ := by
        have heq : Y = r₂ Y * Z ^ (-(e (r₂ Y)).2.2) := by
          apply e.injective
          rw [hmul, MO448401Proof.e_zpow_central e hmul]
          simp only [Y, Equiv.apply_symm_apply, Prod.mk.injEq]
          exact ⟨by linarith, by linarith, by ring⟩
        rw [heq]
        exact H₂.mul_mem (hr₂_mem Y) (H₂.zpow_mem hZ_mem _)
      apply h2top.ne
      rw [eq_top_iff]
      intro g _
      rw [MO448401Proof.e_gen e hmul g]
      exact H₂.mul_mem (H₂.mul_mem (H₂.zpow_mem hX_mem _) (H₂.zpow_mem hY_mem _)) (H₂.zpow_mem hZ_mem _)
  -- Hence r₂ Z = 1, and every element of H₂ is uniquely determined by its (x, y) projection
  have hr₂Z1 : r₂ Z = 1 := by rw [hr₂Z, hdet0, zpow_zero]
  have hproj_inj : ∀ g h : G, g ∈ H₂ → h ∈ H₂ →
      (e g).1 = (e h).1 → (e g).2.1 = (e h).2.1 → g = h := by
    intro g h hg hh h1 h2
    have hdiff : e (g * h⁻¹) = (0, 0, (e g).2.2 - (e h).2.2) := by
      rw [hmul, MO448401Proof.e_inv e hmul]
      simp only [Prod.mk.injEq]
      exact ⟨by linarith, by linarith, by rw [h1]; ring⟩
    have hgh_eq : g * h⁻¹ = Z ^ ((e g).2.2 - (e h).2.2) := by
      apply e.injective
      rw [hdiff, MO448401Proof.e_zpow_central e hmul]
    have hgh_H2 : g * h⁻¹ ∈ H₂ := H₂.mul_mem hg (H₂.inv_mem hh)
    have hfix : r₂ (g * h⁻¹) = g * h⁻¹ := hr₂_fix _ hgh_H2
    rw [hgh_eq, map_zpow, hr₂Z1, one_zpow] at hfix
    rw [← hgh_eq] at hfix
    exact eq_of_mul_inv_eq_one hfix.symm
  -- Also trace a + d must be 1 (otherwise H₂ = ⊥), so any two elements of H₂ are collinear in ℤ²
  have hM_X := hlin (r₂ X)
  have hM_Y := hlin (r₂ Y)
  rw [hr₂_idem X] at hM_X
  rw [hr₂_idem Y] at hM_Y
  have htr1 : a + d = 1 := by
    have ha_eq : a * (a + d - 1) = 0 := by nlinarith [hM_X.1, hdet0]
    have hb_eq : b * (a + d - 1) = 0 := by nlinarith [hM_X.2, hdet0]
    have hc_eq : c * (a + d - 1) = 0 := by nlinarith [hM_Y.1, hdet0]
    have hd_eq : d * (a + d - 1) = 0 := by nlinarith [hM_Y.2, hdet0]
    by_contra hne
    have hsub : a + d - 1 ≠ 0 := sub_ne_zero.mpr hne
    have ha0 : a = 0 := (mul_eq_zero.mp ha_eq).resolve_right hsub
    have hb0 : b = 0 := (mul_eq_zero.mp hb_eq).resolve_right hsub
    have hc0 : c = 0 := (mul_eq_zero.mp hc_eq).resolve_right hsub
    have hd0 : d = 0 := (mul_eq_zero.mp hd_eq).resolve_right hsub
    obtain ⟨h1, hh1_mem, hh1_ne⟩ := SetLike.exists_of_lt hbot1
    have hh1_H2 : h1 ∈ H₂ := h12.le hh1_mem
    have hfix := hlin h1
    rw [hr₂_fix h1 hh1_H2, ha0, hb0, hc0, hd0] at hfix
    have h1eq : h1 = 1 := hproj_inj h1 1 hh1_H2 H₂.one_mem
      (by rw [MO448401Proof.e_one e hmul]; linarith [hfix.1])
      (by rw [MO448401Proof.e_one e hmul]; linarith [hfix.2])
    exact hh1_ne (by simpa using h1eq)
  have hcollinear : ∀ g h : G, g ∈ H₂ → h ∈ H₂ →
      (e g).1 * (e h).2.1 = (e h).1 * (e g).2.1 := by
    intro g h hg hh
    have hlg := hlin g; rw [hr₂_fix g hg] at hlg
    have hlh := hlin h; rw [hr₂_fix h hh] at hlh
    have hgx : d * (e g).1 = c * (e g).2.1 := by linear_combination (e g).1 * htr1 + hlg.1
    have hgy : a * (e g).2.1 = b * (e g).1 := by linear_combination (e g).2.1 * htr1 + hlg.2
    have hhx : d * (e h).1 = c * (e h).2.1 := by linear_combination (e h).1 * htr1 + hlh.1
    have hhy : a * (e h).2.1 = b * (e h).1 := by linear_combination (e h).2.1 * htr1 + hlh.2
    have ha_mul : a * ((e g).1 * (e h).2.1 - (e h).1 * (e g).2.1) = 0 := by
      calc a * ((e g).1 * (e h).2.1 - (e h).1 * (e g).2.1)
          = (e g).1 * (a * (e h).2.1) - (e h).1 * (a * (e g).2.1) := by ring
        _ = (e g).1 * (b * (e h).1) - (e h).1 * (b * (e g).1) := by rw [hhy, hgy]
        _ = 0 := by ring
    have hd_mul : d * ((e g).1 * (e h).2.1 - (e h).1 * (e g).2.1) = 0 := by
      calc d * ((e g).1 * (e h).2.1 - (e h).1 * (e g).2.1)
          = (d * (e g).1) * (e h).2.1 - (d * (e h).1) * (e g).2.1 := by ring
        _ = (c * (e g).2.1) * (e h).2.1 - (c * (e h).2.1) * (e g).2.1 := by rw [hgx, hhx]
        _ = 0 := by ring
    linear_combination ha_mul + hd_mul - ((e g).1 * (e h).2.1 - (e h).1 * (e g).2.1) * htr1
  -- Now pick h1 ∈ H₁ \ {1} and h2 ∈ H₂ \ H₁ and derive r₁ h2 = h2!
  obtain ⟨h1, hh1_H1, hh1_not_bot⟩ := SetLike.exists_of_lt hbot1
  obtain ⟨h2, hh2_H2, hh2_not_H1⟩ := SetLike.exists_of_lt h12
  have hh1_H2 : h1 ∈ H₂ := h12.le hh1_H1
  have hcol : (e h1).1 * (e h2).2.1 = (e h2).1 * (e h1).2.1 := hcollinear h1 h2 hh1_H2 hh2_H2
  have hpow1 : h1 ^ (e h2).1 = h2 ^ (e h1).1 := by
    apply hproj_inj _ _ (H₂.zpow_mem hh1_H2 _) (H₂.zpow_mem hh2_H2 _)
    · rw [(MO448401Proof.e_zpow_ab e hmul h1 _).1, (MO448401Proof.e_zpow_ab e hmul h2 _).1]; ring
    · rw [(MO448401Proof.e_zpow_ab e hmul h1 _).2, (MO448401Proof.e_zpow_ab e hmul h2 _).2]; linarith
  have hpow2 : h1 ^ (e h2).2.1 = h2 ^ (e h1).2.1 := by
    apply hproj_inj _ _ (H₂.zpow_mem hh1_H2 _) (H₂.zpow_mem hh2_H2 _)
    · rw [(MO448401Proof.e_zpow_ab e hmul h1 _).1, (MO448401Proof.e_zpow_ab e hmul h2 _).1]; linarith
    · rw [(MO448401Proof.e_zpow_ab e hmul h1 _).2, (MO448401Proof.e_zpow_ab e hmul h2 _).2]; ring
  have hr1_h2_H2 : r₁ h2 ∈ H₂ := h12.le (hr₁_mem h2)
  have hEq1 : (r₁ h2) ^ (e h1).1 = h2 ^ (e h1).1 := by
    rw [← map_zpow, ← hpow1, map_zpow, hr₁_fix h1 hh1_H1, hpow1]
  have hEq2 : (r₁ h2) ^ (e h1).2.1 = h2 ^ (e h1).2.1 := by
    rw [← map_zpow, ← hpow2, map_zpow, hr₁_fix h1 hh1_H1, hpow2]
  have hproj_nz : (e h1).1 ≠ 0 ∨ (e h1).2.1 ≠ 0 := by
    by_contra hboth
    push_neg at hboth
    have h1eq : h1 = 1 := hproj_inj h1 1 hh1_H2 H₂.one_mem
      (by rw [MO448401Proof.e_one e hmul]; exact hboth.1)
      (by rw [MO448401Proof.e_one e hmul]; exact hboth.2)
    exact hh1_not_bot (by simpa using h1eq)
  have hr1_eq : r₁ h2 = h2 := by
    rcases hproj_nz with hx1 | hy1
    · have hc1 := congrArg (fun g => (e g).1) hEq1
      have hc2 := congrArg (fun g => (e g).2.1) hEq1
      rw [(MO448401Proof.e_zpow_ab e hmul (r₁ h2) _).1, (MO448401Proof.e_zpow_ab e hmul h2 _).1] at hc1
      rw [(MO448401Proof.e_zpow_ab e hmul (r₁ h2) _).2, (MO448401Proof.e_zpow_ab e hmul h2 _).2] at hc2
      exact hproj_inj _ _ hr1_h2_H2 hh2_H2 (mul_left_cancel₀ hx1 hc1) (mul_left_cancel₀ hx1 hc2)
    · have hc1 := congrArg (fun g => (e g).1) hEq2
      have hc2 := congrArg (fun g => (e g).2.1) hEq2
      rw [(MO448401Proof.e_zpow_ab e hmul (r₁ h2) _).1, (MO448401Proof.e_zpow_ab e hmul h2 _).1] at hc1
      rw [(MO448401Proof.e_zpow_ab e hmul (r₁ h2) _).2, (MO448401Proof.e_zpow_ab e hmul h2 _).2] at hc2
      exact hproj_inj _ _ hr1_h2_H2 hh2_H2 (mul_left_cancel₀ hy1 hc1) (mul_left_cancel₀ hy1 hc2)
  exact hh2_not_H1 (hr1_eq ▸ hr₁_mem h2)
