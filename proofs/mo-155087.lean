import OMAStatements.S_mo_155087

namespace OMA.P_mo_155087

open OMA.S_mo_155087

private lemma AGL1_ext {p : ℕ} {g h : AGL1 p}
    (hs : g.scale = h.scale) (ht : g.shift = h.shift) : g = h := by
  cases g; cases h; simp_all

private lemma SL2F5_ext {g h : SL2F5}
    (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) : g = h := by
  cases g; cases h; simp_all

private lemma zmod_eq_zero_iff_dvd {p : ℕ} (z : ℤ) : (z : ZMod p) = 0 ↔ (p : ℤ) ∣ z :=
  ZMod.intCast_zmod_eq_zero_iff_dvd z p

private lemma gamma0_ad_mod {p : ℕ} {g : SL2Z} (hg : InGamma0 p g) :
    (g.a : ZMod p) * (g.d : ZMod p) = 1 := by
  have hc0 : (g.c : ZMod p) = 0 := (zmod_eq_zero_iff_dvd g.c).mpr hg
  have hdet : ((g.a * g.d - g.b * g.c : ℤ) : ZMod p) = (1 : ZMod p) := by
    rw [g.det_eq]
    exact Int.cast_one
  push_cast at hdet
  rw [hc0, mul_zero, sub_zero] at hdet
  exact hdet

private lemma gamma0_da_mod {p : ℕ} {g : SL2Z} (hg : InGamma0 p g) :
    (g.d : ZMod p) * (g.a : ZMod p) = 1 := by
  rw [mul_comm]; exact gamma0_ad_mod hg

private lemma dvd_sq_mul_iff {p : ℕ} (hp : 0 < p) (z : ℤ) :
    ((p * p : ℕ) : ℤ) ∣ (p : ℤ) * z ↔ (p : ℤ) ∣ z := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    push_cast at hk
    have h1 : (p : ℤ) * z = (p : ℤ) * ((p : ℤ) * k) := by
      calc (p : ℤ) * z = (p : ℤ) * (p : ℤ) * k := hk
        _ = (p : ℤ) * ((p : ℤ) * k) := by ring
    exact mul_left_cancel₀ hpz h1
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    push_cast
    rw [hk]
    ring

private lemma part1 (p : ℕ) (hp : Nat.Prime p) :
    (∀ x : ZMod p, InGamma0 p (leftCosetRep p x)) ∧
    (∀ g : SL2Z, InGamma0 p g →
      ∃! x : ZMod p, InGamma0 (p * p) (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) g)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun x => ⟨-(x.val : ℤ), by dsimp only [leftCosetRep]; ring⟩, ?_⟩
  intro g hg
  let c₀ : ℤ := g.c / (p : ℤ)
  have hgc : g.c = (p : ℤ) * c₀ := (Int.mul_ediv_cancel' hg).symm
  have hiff : ∀ x : ZMod p,
      InGamma0 (p * p) (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) g) ↔
      x * (g.a : ZMod p) + (c₀ : ZMod p) = 0 := by
    intro x
    have hc_eq : (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) g).c =
        (p : ℤ) * ((x.val : ℤ) * g.a + c₀) := by
      dsimp only [SL2Z.mul, SL2Z.inv, leftCosetRep]
      rw [hgc]
      ring
    dsimp only [InGamma0]
    rw [hc_eq, dvd_sq_mul_iff hp.pos, ← zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have had : (g.a : ZMod p) * (g.d : ZMod p) = 1 := gamma0_ad_mod hg
  have hda : (g.d : ZMod p) * (g.a : ZMod p) = 1 := gamma0_da_mod hg
  refine ⟨-(g.d : ZMod p) * (c₀ : ZMod p), (hiff _).mpr ?_, ?_⟩
  · calc (-(g.d : ZMod p) * (c₀ : ZMod p)) * (g.a : ZMod p) + (c₀ : ZMod p)
        = -((g.d : ZMod p) * (g.a : ZMod p)) * (c₀ : ZMod p) + (c₀ : ZMod p) := by ring
      _ = -1 * (c₀ : ZMod p) + (c₀ : ZMod p) := by rw [hda]
      _ = 0 := by ring
  · intro x hx
    have h0 := (hiff x).mp hx
    calc x = x * ((g.a : ZMod p) * (g.d : ZMod p)) := by rw [had, mul_one]
      _ = (x * (g.a : ZMod p) + (c₀ : ZMod p)) * (g.d : ZMod p) -
            (g.d : ZMod p) * (c₀ : ZMod p) := by ring
      _ = 0 * (g.d : ZMod p) - (g.d : ZMod p) * (c₀ : ZMod p) := by rw [h0]
      _ = -(g.d : ZMod p) * (c₀ : ZMod p) := by ring

private def phiMap (p : ℕ) [NeZero p] (g : SL2Z) : AGL1 p :=
  if h : (g.d : ZMod p) * (g.a : ZMod p) = 1 then
    { scale :=
        { val := (g.d : ZMod p) ^ 2
          inv := (g.a : ZMod p) ^ 2
          val_inv := by
            calc (g.d : ZMod p) ^ 2 * (g.a : ZMod p) ^ 2
                = ((g.d : ZMod p) * (g.a : ZMod p)) ^ 2 := by ring
              _ = 1 ^ 2 := by rw [h]
              _ = 1 := by ring
          inv_val := by
            calc (g.a : ZMod p) ^ 2 * (g.d : ZMod p) ^ 2
                = ((g.d : ZMod p) * (g.a : ZMod p)) ^ 2 := by ring
              _ = 1 ^ 2 := by rw [h]
              _ = 1 := by ring }
      shift := -(g.d : ZMod p) * ((g.c / (p : ℤ)) : ZMod p) }
  else
    AGL1.one p

private lemma phiMap_gamma0 {p : ℕ} [NeZero p] {g : SL2Z} (hg : InGamma0 p g) :
    ((phiMap p g).scale : ZMod p) = (g.d : ZMod p) ^ 2 ∧
    (phiMap p g).shift = -(g.d : ZMod p) * ((g.c / (p : ℤ)) : ZMod p) := by
  have hda : (g.d : ZMod p) * (g.a : ZMod p) = 1 := gamma0_da_mod hg
  unfold phiMap
  rw [dif_pos hda]
  exact ⟨rfl, rfl⟩

private lemma part2 (p : ℕ) (hp : Nat.Prime p) :
    ∃ Φ : SL2Z → AGL1 p,
      Φ SL2Z.one = AGL1.one p ∧
      (∀ g₁ g₂ : SL2Z, InGamma0 p g₁ → InGamma0 p g₂ →
        Φ (SL2Z.mul g₁ g₂) = AGL1.mul (Φ g₁) (Φ g₂)) ∧
      (∀ g : SL2Z, InGamma0 p g → ∀ x : ZMod p,
        InGamma0 (p * p)
          (SL2Z.mul (SL2Z.inv (leftCosetRep p (AGL1.act (Φ g) x)))
            (SL2Z.mul g (leftCosetRep p x)))) ∧
      (∀ g : SL2Z, InGamma0 p g →
        (Φ g = AGL1.one p ↔
          ∀ h : SL2Z, InGamma0 p h →
            InGamma0 (p * p) (SL2Z.mul (SL2Z.inv h) (SL2Z.mul g h)))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨phiMap p, ?_, ?_, ?_, ?_⟩
  · -- Φ 1 = 1
    have h1 : InGamma0 p SL2Z.one := ⟨0, by simp [SL2Z.one]⟩
    have hspec := phiMap_gamma0 h1
    apply AGL1_ext
    · apply Units.ext
      rw [hspec.1]
      simp [SL2Z.one, AGL1.one]
    · rw [hspec.2]
      simp [SL2Z.one, AGL1.one]
  · -- Homomorphism on Γ_0(p)
    intro g₁ g₂ hg₁ hg₂
    have hmul_in : InGamma0 p (SL2Z.mul g₁ g₂) := by
      dsimp only [InGamma0, SL2Z.mul] at *
      exact dvd_add (dvd_mul_of_dvd_left hg₁ _) (dvd_mul_of_dvd_right hg₂ _)
    have hs1 := phiMap_gamma0 hg₁
    have hs2 := phiMap_gamma0 hg₂
    have hs12 := phiMap_gamma0 hmul_in
    let c₁ : ℤ := g₁.c / (p : ℤ)
    let c₂ : ℤ := g₂.c / (p : ℤ)
    have hc1_eq : g₁.c = (p : ℤ) * c₁ := (Int.mul_ediv_cancel' hg₁).symm
    have hc2_eq : g₂.c = (p : ℤ) * c₂ := (Int.mul_ediv_cancel' hg₂).symm
    have hc1_mod : (g₁.c : ZMod p) = 0 := (zmod_eq_zero_iff_dvd g₁.c).mpr hg₁
    have hd12 : ((SL2Z.mul g₁ g₂).d : ZMod p) = (g₁.d : ZMod p) * (g₂.d : ZMod p) := by
      dsimp only [SL2Z.mul]
      push_cast
      rw [hc1_mod, zero_mul, zero_add]
    have hc12_div : (SL2Z.mul g₁ g₂).c / (p : ℤ) = c₁ * g₂.a + g₁.d * c₂ := by
      have hmul_c : (SL2Z.mul g₁ g₂).c = (p : ℤ) * (c₁ * g₂.a + g₁.d * c₂) := by
        dsimp only [SL2Z.mul]
        rw [hc1_eq, hc2_eq]
        ring
      rw [hmul_c, Int.mul_ediv_cancel_left _ hpz]
    apply AGL1_ext
    · apply Units.ext
      dsimp only [AGL1.mul]
      rw [Units.val_mul, hs12.1, hs1.1, hs2.1, hd12]
      ring
    · dsimp only [AGL1.mul]
      rw [hs12.2, hs1.1, hs1.2, hs2.2, hd12, hc12_div]
      push_cast
      have hda2 : (g₂.d : ZMod p) * (g₂.a : ZMod p) = 1 := gamma0_da_mod hg₂
      calc -((g₁.d : ZMod p) * (g₂.d : ZMod p)) *
            ((c₁ : ZMod p) * (g₂.a : ZMod p) + (g₁.d : ZMod p) * (c₂ : ZMod p))
          = -(g₁.d : ZMod p) * (c₁ : ZMod p) * ((g₂.d : ZMod p) * (g₂.a : ZMod p)) +
            (g₁.d : ZMod p) ^ 2 * (-(g₂.d : ZMod p) * (c₂ : ZMod p)) := by ring
        _ = -(g₁.d : ZMod p) * (c₁ : ZMod p) * 1 +
            (g₁.d : ZMod p) ^ 2 * (-(g₂.d : ZMod p) * (c₂ : ZMod p)) := by rw [hda2]
        _ = (g₁.d : ZMod p) ^ 2 * (-(g₂.d : ZMod p) * (c₂ : ZMod p)) +
            -(g₁.d : ZMod p) * (c₁ : ZMod p) := by ring
  · -- Permutation action on left cosets Γ_0(p) / Γ_0(p^2)
    intro g hg x
    let y : ZMod p := AGL1.act (phiMap p g) x
    let c₀ : ℤ := g.c / (p : ℤ)
    have hs := phiMap_gamma0 hg
    have hy : y = (g.d : ZMod p) ^ 2 * x - (g.d : ZMod p) * (c₀ : ZMod p) := by
      dsimp only [y, AGL1.act]
      rw [hs.1, hs.2]
      ring
    have hgc : g.c = (p : ℤ) * c₀ := (Int.mul_ediv_cancel' hg).symm
    have hc_eq : (SL2Z.mul (SL2Z.inv (leftCosetRep p y)) (SL2Z.mul g (leftCosetRep p x))).c =
        (p : ℤ) * ((y.val : ℤ) * g.a + c₀ - g.d * (x.val : ℤ)) -
        ((p * p : ℕ) : ℤ) * ((y.val : ℤ) * g.b * (x.val : ℤ)) := by
      dsimp only [SL2Z.mul, SL2Z.inv, leftCosetRep]
      push_cast
      rw [hgc]
      ring
    dsimp only [InGamma0]
    rw [hc_eq]
    apply dvd_sub _ (dvd_mul_right _ _)
    rw [dvd_sq_mul_iff hp.pos, ← zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hy]
    have hda : (g.d : ZMod p) * (g.a : ZMod p) = 1 := gamma0_da_mod hg
    calc ((g.d : ZMod p) ^ 2 * x - (g.d : ZMod p) * (c₀ : ZMod p)) * (g.a : ZMod p) +
          (c₀ : ZMod p) - (g.d : ZMod p) * x
        = (g.d : ZMod p) * ((g.d : ZMod p) * (g.a : ZMod p)) * x -
          ((g.d : ZMod p) * (g.a : ZMod p)) * (c₀ : ZMod p) +
          (c₀ : ZMod p) - (g.d : ZMod p) * x := by ring
      _ = (g.d : ZMod p) * 1 * x - 1 * (c₀ : ZMod p) +
          (c₀ : ZMod p) - (g.d : ZMod p) * x := by rw [hda]
      _ = 0 := by ring
  · -- Kernel = normal core of Γ_0(p^2) in Γ_0(p)
    intro g hg
    let c₀ : ℤ := g.c / (p : ℤ)
    have hs := phiMap_gamma0 hg
    have hgc : g.c = (p : ℤ) * c₀ := (Int.mul_ediv_cancel' hg).symm
    have hda : (g.d : ZMod p) * (g.a : ZMod p) = 1 := gamma0_da_mod hg
    have had : (g.a : ZMod p) * (g.d : ZMod p) = 1 := gamma0_ad_mod hg
    constructor
    · intro hker h hh
      have hscale : (g.d : ZMod p) ^ 2 = 1 := by
        have := congrArg (fun u : AGL1 p => (u.scale : ZMod p)) hker
        rw [hs.1] at this
        simpa [AGL1.one] using this
      have hshift : -(g.d : ZMod p) * (c₀ : ZMod p) = 0 := by
        have := congrArg AGL1.shift hker
        rw [hs.2] at this
        simpa [AGL1.one] using this
      have hc0_mod : (c₀ : ZMod p) = 0 := by
        calc (c₀ : ZMod p)
            = 1 * (c₀ : ZMod p) := (one_mul _).symm
          _ = ((g.a : ZMod p) * (g.d : ZMod p)) * (c₀ : ZMod p) := by rw [had]
          _ = -(g.a : ZMod p) * (-(g.d : ZMod p) * (c₀ : ZMod p)) := by ring
          _ = -(g.a : ZMod p) * 0 := by rw [hshift]
          _ = 0 := by ring
      have hda_eq : (g.d : ZMod p) = (g.a : ZMod p) := by
        calc (g.d : ZMod p) = (g.d : ZMod p) * ((g.d : ZMod p) * (g.a : ZMod p)) := by
              rw [hda, mul_one]
          _ = (g.d : ZMod p) ^ 2 * (g.a : ZMod p) := by ring
          _ = 1 * (g.a : ZMod p) := by rw [hscale]
          _ = (g.a : ZMod p) := by ring
      let ch : ℤ := h.c / (p : ℤ)
      have hhc : h.c = (p : ℤ) * ch := (Int.mul_ediv_cancel' hh).symm
      have hconj_c : (SL2Z.mul (SL2Z.inv h) (SL2Z.mul g h)).c =
          (p : ℤ) * (h.a * ch * (g.d - g.a) + h.a ^ 2 * c₀) -
          ((p * p : ℕ) : ℤ) * (ch ^ 2 * g.b) := by
        dsimp only [SL2Z.mul, SL2Z.inv]
        push_cast
        rw [hgc, hhc]
        ring
      dsimp only [InGamma0]
      rw [hconj_c]
      apply dvd_sub _ (dvd_mul_right _ _)
      rw [dvd_sq_mul_iff hp.pos, ← zmod_eq_zero_iff_dvd]
      push_cast
      rw [hda_eq, hc0_mod]
      ring
    · intro hcore
      have h1 : InGamma0 (p * p) (SL2Z.mul (SL2Z.inv SL2Z.one) (SL2Z.mul g SL2Z.one)) :=
        hcore SL2Z.one ⟨0, by simp [SL2Z.one]⟩
      have h1_c : (SL2Z.mul (SL2Z.inv SL2Z.one) (SL2Z.mul g SL2Z.one)).c = (p : ℤ) * c₀ := by
        dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one]
        rw [hgc]
        ring
      dsimp only [InGamma0] at h1
      rw [h1_c, dvd_sq_mul_iff hp.pos, ← zmod_eq_zero_iff_dvd] at h1
      let hL : SL2Z := leftCosetRep p 1
      have hhL : InGamma0 p hL := ⟨-((1 : ZMod p).val : ℤ), by dsimp only [hL, leftCosetRep]; ring⟩
      have h2 := hcore hL hhL
      have h1val : ((1 : ZMod p).val : ZMod p) = 1 := ZMod.natCast_zmod_val 1
      have h2_c : (SL2Z.mul (SL2Z.inv hL) (SL2Z.mul g hL)).c =
          (p : ℤ) * (((1 : ZMod p).val : ℤ) * (g.a - g.d) + c₀) -
          ((p * p : ℕ) : ℤ) * (((1 : ZMod p).val : ℤ) ^ 2 * g.b) := by
        dsimp only [hL, SL2Z.mul, SL2Z.inv, leftCosetRep]
        push_cast
        rw [hgc]
        ring
      dsimp only [InGamma0] at h2
      rw [h2_c] at h2
      have h2' : ((p * p : ℕ) : ℤ) ∣
          (p : ℤ) * (((1 : ZMod p).val : ℤ) * (g.a - g.d) + c₀) := by
        have := dvd_add h2 (dvd_mul_right ((p * p : ℕ) : ℤ) (((1 : ZMod p).val : ℤ) ^ 2 * g.b))
        simpa [sub_add_cancel] using this
      rw [dvd_sq_mul_iff hp.pos, ← zmod_eq_zero_iff_dvd] at h2'
      push_cast at h2'
      rw [h1val, h1, one_mul, add_zero] at h2'
      have hda_eq : (g.d : ZMod p) = (g.a : ZMod p) := (sub_eq_zero.mp h2').symm
      apply AGL1_ext
      · apply Units.ext
        rw [hs.1]
        dsimp only [AGL1.one]
        rw [Units.val_one]
        calc (g.d : ZMod p) ^ 2 = (g.d : ZMod p) * (g.d : ZMod p) := by ring
          _ = (g.d : ZMod p) * (g.a : ZMod p) := by rw [hda_eq]
          _ = 1 := hda
      · rw [hs.2, h1, mul_zero]
        rfl

private lemma part3 (p : ℕ) (hp : Nat.Prime p) :
    (∀ g h : AGL1 p, (AGL1.comm g h).scale = 1) ∧
    (∀ g₁ h₁ g₂ h₂ : AGL1 p,
      AGL1.comm (AGL1.comm g₁ h₁) (AGL1.comm g₂ h₂) = AGL1.one p) ∧
    (∃ e : AGL1 p ≃ Fin (p * (p - 1)), Function.Bijective e) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hscale_comm : ∀ g h : AGL1 p, (AGL1.comm g h).scale = 1 := by
    intro g h
    dsimp only [AGL1.comm, AGL1.mul, AGL1.inv]
    rw [mul_assoc, mul_comm h.scale, ← mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
  refine ⟨hscale_comm, ?_, ?_⟩
  · intro g₁ h₁ g₂ h₂
    let u := AGL1.comm g₁ h₁
    let v := AGL1.comm g₂ h₂
    have hu : u.scale = 1 := hscale_comm g₁ h₁
    have hv : v.scale = 1 := hscale_comm g₂ h₂
    change AGL1.comm u v = AGL1.one p
    apply AGL1_ext
    · exact hscale_comm u v
    · dsimp only [AGL1.comm, AGL1.mul, AGL1.inv, AGL1.one]
      rw [hu, hv]
      simp only [inv_one, mul_one, Units.val_one, one_mul]
      ring
  · have hgt1 : 1 < p := hp.one_lt
    -- Constructive bijection ZMod p ≃ Fin p
    let e1 : ZMod p ≃ Fin p :=
      { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        invFun := fun i => (i.val : ZMod p)
        left_inv := fun x => ZMod.natCast_zmod_val x
        right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
    -- Constructive bijection (ZMod p)ˣ ≃ Fin (p - 1)
    let e2 : (ZMod p)ˣ ≃ Fin (p - 1) :=
      { toFun := fun u =>
          ⟨(u : ZMod p).val - 1, by
            have hne0 : (u : ZMod p) ≠ 0 := by
              intro h0
              have := u.val_inv
              rw [h0, zero_mul] at this
              have h10 : (1 : ZMod p) ≠ 0 := by
                intro h1
                have := congrArg ZMod.val h1
                rw [ZMod.val_one, ZMod.val_zero] at this
                omega
              exact h10 this.symm
            have hv_pos : 0 < (u : ZMod p).val := by
              by_contra hle
              have hv0 : (u : ZMod p).val = 0 := by omega
              apply hne0
              rw [← ZMod.natCast_zmod_val (u : ZMod p), hv0]
              exact Nat.cast_zero
            have hv_lt : (u : ZMod p).val < p := ZMod.val_lt (u : ZMod p)
            omega⟩
        invFun := fun i =>
          ZMod.unitOfCoprime (i.val + 1) (by
            have hlt : i.val + 1 < p := by omega
            have hpos1 : 0 < i.val + 1 := by omega
            have hndvd : ¬ p ∣ (i.val + 1) := Nat.not_dvd_of_pos_of_lt hpos1 hlt
            exact (hp.coprime_iff_not_dvd.mpr hndvd).symm)
        left_inv := fun u => by
          apply Units.ext
          dsimp only
          rw [ZMod.coe_unitOfCoprime]
          have hne0 : (u : ZMod p) ≠ 0 := by
            intro h0
            have := u.val_inv
            rw [h0, zero_mul] at this
            have h10 : (1 : ZMod p) ≠ 0 := by
              intro h1
              have := congrArg ZMod.val h1
              rw [ZMod.val_one, ZMod.val_zero] at this
              omega
            exact h10 this.symm
          have hv_pos : 0 < (u : ZMod p).val := by
            by_contra hle
            have hv0 : (u : ZMod p).val = 0 := by omega
            apply hne0
            rw [← ZMod.natCast_zmod_val (u : ZMod p), hv0]
            exact Nat.cast_zero
          rw [Nat.sub_add_cancel hv_pos, ZMod.natCast_zmod_val]
        right_inv := fun i => by
          apply Fin.ext
          dsimp only
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (by omega : i.val + 1 < p)]
          omega }
    let eAGL : AGL1 p ≃ ZMod p × (ZMod p)ˣ :=
      { toFun := fun g => (g.shift, g.scale)
        invFun := fun q => ⟨q.2, q.1⟩
        left_inv := fun g => by cases g; rfl
        right_inv := fun q => by cases q; rfl }
    let eProd : Fin p × Fin (p - 1) ≃ Fin (p * (p - 1)) :=
      { toFun := fun q =>
          ⟨q.1.val * (p - 1) + q.2.val, by
            have h1 : q.1.val + 1 ≤ p := q.1.isLt
            have h2 : q.2.val < p - 1 := q.2.isLt
            have hmul : (q.1.val + 1) * (p - 1) ≤ p * (p - 1) :=
              Nat.mul_le_mul_right (p - 1) h1
            have hstep : q.1.val * (p - 1) + q.2.val < (q.1.val + 1) * (p - 1) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact Nat.lt_of_lt_of_le hstep hmul⟩
        invFun := fun k =>
          (⟨k.val / (p - 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm p (p - 1)))⟩,
           ⟨k.val % (p - 1), Nat.mod_lt k.val (by omega)⟩)
        left_inv := fun q => by
          apply Prod.ext
          · apply Fin.ext
            dsimp only
            rw [Nat.mul_comm q.1.val (p - 1), Nat.mul_add_div (by omega : 0 < p - 1),
              Nat.div_eq_of_lt q.2.isLt, Nat.add_zero]
          · apply Fin.ext
            dsimp only
            rw [Nat.mul_comm q.1.val (p - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
        right_inv := fun k => by
          apply Fin.ext
          dsimp only
          rw [Nat.mul_comm (k.val / (p - 1)), Nat.div_add_mod] }
    let e : AGL1 p ≃ Fin (p * (p - 1)) :=
      (eAGL.trans (Equiv.prodCongr e1 e2)).trans eProd
    exact ⟨e, e.bijective⟩

private def f5T (k : ZMod 5) : SL2F5 where
  a := 1
  b := k
  c := 0
  d := 1
  det_eq := by ring

private def f5U (k : ZMod 5) : SL2F5 where
  a := 1
  b := 0
  c := k
  d := 1
  det_eq := by ring

private def f5S : SL2F5 where
  a := 0
  b := 1
  c := -1
  d := 0
  det_eq := by decide

private def f5Sinv : SL2F5 where
  a := 0
  b := -1
  c := 1
  d := 0
  det_eq := by decide

private def f5D : SL2F5 where
  a := 2
  b := 0
  c := 0
  d := 3
  det_eq := by decide

private def f5Dinv : SL2F5 where
  a := 3
  b := 0
  c := 0
  d := 2
  det_eq := by decide

private lemma part4 :
    (∃ g : SL2F5, g ≠ SL2F5.one) ∧
    ∀ (H : SL2F5 → Prop),
      (∀ g h : SL2F5, H (SL2F5.comm g h)) →
      (∀ g h : SL2F5, H g → H h → H (SL2F5.mul g h)) →
      ∀ g : SL2F5, H g := by
  refine ⟨⟨f5T 1, fun h => by
    have hb := congrArg SL2F5.b h
    exact (by decide : (1 : ZMod 5) ≠ 0) hb⟩, ?_⟩
  intro H hcomm hmul
  have hT1 : H (f5T 1) := by
    have heq : SL2F5.comm f5D (f5T 2) = f5T 1 := by
      apply SL2F5_ext <;> decide
    rw [← heq]
    exact hcomm f5D (f5T 2)
  have hU1 : H (f5U 1) := by
    have heq : SL2F5.comm f5Dinv (f5U 2) = f5U 1 := by
      apply SL2F5_ext <;> decide
    rw [← heq]
    exact hcomm f5Dinv (f5U 2)
  have hTmul : ∀ x y : ZMod 5, SL2F5.mul (f5T x) (f5T y) = f5T (x + y) := by
    intro x y; apply SL2F5_ext <;> dsimp only [SL2F5.mul, f5T] <;> ring
  have hUmul : ∀ x y : ZMod 5, SL2F5.mul (f5U x) (f5U y) = f5U (x + y) := by
    intro x y; apply SL2F5_ext <;> dsimp only [SL2F5.mul, f5U] <;> ring
  have hTall : ∀ k : ZMod 5, H (f5T k) := by
    have hT2 : H (f5T 2) := by
      have : f5T 2 = SL2F5.mul (f5T 1) (f5T 1) := by rw [hTmul]; rfl
      rw [this]; exact hmul _ _ hT1 hT1
    have hT3 : H (f5T 3) := by
      have : f5T 3 = SL2F5.mul (f5T 2) (f5T 1) := by rw [hTmul]; rfl
      rw [this]; exact hmul _ _ hT2 hT1
    have hT4 : H (f5T 4) := by
      have : f5T 4 = SL2F5.mul (f5T 3) (f5T 1) := by rw [hTmul]; rfl
      rw [this]; exact hmul _ _ hT3 hT1
    have hT0 : H (f5T 0) := by
      have : f5T 0 = SL2F5.mul (f5T 4) (f5T 1) := by rw [hTmul]; rfl
      rw [this]; exact hmul _ _ hT4 hT1
    intro k
    fin_cases k
    · exact hT0
    · exact hT1
    · exact hT2
    · exact hT3
    · exact hT4
  have hUall : ∀ k : ZMod 5, H (f5U k) := by
    have hU2 : H (f5U 2) := by
      have : f5U 2 = SL2F5.mul (f5U 1) (f5U 1) := by rw [hUmul]; rfl
      rw [this]; exact hmul _ _ hU1 hU1
    have hU3 : H (f5U 3) := by
      have : f5U 3 = SL2F5.mul (f5U 2) (f5U 1) := by rw [hUmul]; rfl
      rw [this]; exact hmul _ _ hU2 hU1
    have hU4 : H (f5U 4) := by
      have : f5U 4 = SL2F5.mul (f5U 3) (f5U 1) := by rw [hUmul]; rfl
      rw [this]; exact hmul _ _ hU3 hU1
    have hU0 : H (f5U 0) := by
      have : f5U 0 = SL2F5.mul (f5U 4) (f5U 1) := by rw [hUmul]; rfl
      rw [this]; exact hmul _ _ hU4 hU1
    intro k
    fin_cases k
    · exact hU0
    · exact hU1
    · exact hU2
    · exact hU3
    · exact hU4
  have hS : H f5S := by
    have heq : f5S = SL2F5.mul (SL2F5.mul (f5T 1) (f5U 4)) (f5T 1) := by
      apply SL2F5_ext <;> decide
    rw [heq]
    exact hmul _ _ (hmul _ _ (hTall 1) (hUall 4)) (hTall 1)
  have hSinv : H f5Sinv := by
    have heq : f5Sinv = SL2F5.mul (SL2F5.mul (f5T 4) (f5U 1)) (f5T 4) := by
      apply SL2F5_ext <;> decide
    rw [heq]
    exact hmul _ _ (hmul _ _ (hTall 4) (hUall 1)) (hTall 4)
  have hdiag : ∀ (u v : ZMod 5) (huv : u * v = 1),
      H ⟨u, 0, 0, v, by rw [huv]; ring⟩ := by
    intro u v huv
    have huv' : u * -v = -1 := by
      calc u * -v = -(u * v) := by ring
        _ = -1 := by rw [huv]
    have hvu' : -v * u = -1 := by
      calc -v * u = -(u * v) := by ring
        _ = -1 := by rw [huv]
    have heq : (⟨u, 0, 0, v, by rw [huv]; ring⟩ : SL2F5) =
        SL2F5.mul (SL2F5.mul (SL2F5.mul (f5T u) (f5U (-v))) (f5T u)) f5Sinv := by
      apply SL2F5_ext
      · dsimp only [SL2F5.mul, f5T, f5U, f5Sinv]
        simp only [mul_zero, add_zero, zero_add, mul_one]
        rw [huv']
        ring
      · dsimp only [SL2F5.mul, f5T, f5U, f5Sinv]
        simp only [mul_zero, add_zero, zero_add, mul_one]
        rw [huv']
        ring
      · dsimp only [SL2F5.mul, f5T, f5U, f5Sinv]
        simp only [mul_zero, add_zero, zero_add, mul_one, one_mul]
        rw [hvu']
        ring
      · dsimp only [SL2F5.mul, f5T, f5U, f5Sinv]
        ring
    rw [heq]
    exact hmul _ _ (hmul _ _ (hmul _ _ (hTall u) (hUall (-v))) (hTall u)) hSinv
  have hnz_inv : ∀ x : ZMod 5, x ≠ 0 → ∃ y : ZMod 5, x * y = 1 := by
    intro x hx
    fin_cases x
    · exact absurd rfl hx
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
  have hcase_a : ∀ g : SL2F5, g.a ≠ 0 → H g := by
    intro g hga
    rcases hnz_inv g.a hga with ⟨ainv, hainv⟩
    let D : SL2F5 := ⟨g.a, 0, 0, ainv, by rw [hainv]; ring⟩
    have hD : H D := hdiag g.a ainv hainv
    have heq : g = SL2F5.mul (SL2F5.mul (f5U (g.c * ainv)) D) (f5T (g.b * ainv)) := by
      apply SL2F5_ext
      · dsimp only [SL2F5.mul, f5U, f5T, D]; ring
      · dsimp only [SL2F5.mul, f5U, f5T, D]
        simp only [mul_zero, zero_mul, add_zero, mul_one, one_mul]
        calc g.b = (g.a * ainv) * g.b := by rw [hainv, one_mul]
          _ = g.a * (g.b * ainv) := by ring
      · dsimp only [SL2F5.mul, f5U, f5T, D]
        simp only [mul_zero, add_zero, zero_add, mul_one, one_mul]
        calc g.c = (g.a * ainv) * g.c := by rw [hainv, one_mul]
          _ = g.c * ainv * g.a := by ring
      · dsimp only [SL2F5.mul, f5U, f5T, D]
        simp only [mul_zero, add_zero, zero_add, mul_one, one_mul]
        have hdet := g.det_eq
        calc g.d = (g.a * ainv) * g.d := by rw [hainv, one_mul]
          _ = (g.a * g.d - g.b * g.c) * ainv + g.c * ainv * g.b * 1 := by ring
          _ = (g.a * g.d - g.b * g.c) * ainv + g.c * ainv * g.b * (g.a * ainv) := by rw [hainv]
          _ = 1 * ainv + g.c * ainv * g.b * (g.a * ainv) := by rw [hdet]
          _ = g.c * ainv * g.a * (g.b * ainv) + ainv := by ring
    rw [heq]
    exact hmul _ _ (hmul _ _ (hUall (g.c * ainv)) hD) (hTall (g.b * ainv))
  intro g
  by_cases hga : g.a = 0
  · have hgc : g.c ≠ 0 := by
      intro hc0
      have hdet := g.det_eq
      rw [hga, hc0] at hdet
      exact (by decide : (0 : ZMod 5) ≠ 1) (by simpa using hdet)
    let g' := SL2F5.mul f5S g
    have hg'a : g'.a ≠ 0 := by
      dsimp only [g', SL2F5.mul, f5S]
      simpa using hgc
    have hg_eq : g = SL2F5.mul f5Sinv g' := by
      apply SL2F5_ext <;> dsimp only [g', SL2F5.mul, f5S, f5Sinv] <;> ring
    rw [hg_eq]
    exact hmul _ _ hSinv (hcase_a g' hg'a)
  · exact hcase_a g hga

private lemma part5 (p : ℕ) (hp : Nat.Prime p) :
    genusX0Prime p = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
  constructor
  · intro hg
    unfold genusX0Prime at hg
    by_cases hle3 : p ≤ 3
    · have hge2 : 2 ≤ p := hp.two_le
      omega
    · rw [if_neg hle3] at hg
      have hndvd2 : ¬ 2 ∣ p := by
        intro h2
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
        omega
      have hndvd3 : ¬ 3 ∣ p := by
        intro h3
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
        omega
      have hm2 : p % 2 = 1 := by omega
      have hm3 : p % 3 ≠ 0 := by omega
      have hm12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
      rcases hm12 with h1 | h5 | h7 | h11
      · rw [if_pos h1] at hg; omega
      · rw [if_neg (by omega), if_pos h5] at hg; omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos h7] at hg; omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hg; omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem main_proved : type_of% @OMA.S_mo_155087.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.P_mo_155087

theorem OMA.solution : type_of% @OMA.S_mo_155087.main :=
  OMA.P_mo_155087.main_proved
