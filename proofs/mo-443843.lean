import OMAStatements.S_mo_443843

open OMA.S_mo_443843

namespace OMA_mo_443843_Proof

/-- Concrete 3-dimensional `sl₂(ℂ)` with coordinates `(e, h, f)`. -/
structure SL2 where
  e : ℂ
  h : ℂ
  f : ℂ

private lemma SL2.ext {x y : SL2} (he : x.e = y.e) (hh : x.h = y.h) (hf : x.f = y.f) : x = y := by
  cases x; cases y; congr

private lemma G.ext {x y : SL2 × SL2}
    (he1 : x.1.e = y.1.e) (hh1 : x.1.h = y.1.h) (hf1 : x.1.f = y.1.f)
    (he2 : x.2.e = y.2.e) (hh2 : x.2.h = y.2.h) (hf2 : x.2.f = y.2.f) : x = y :=
  Prod.ext (SL2.ext he1 hh1 hf1) (SL2.ext he2 hh2 hf2)

instance : Zero SL2 := ⟨⟨0, 0, 0⟩⟩
instance : Add SL2 := ⟨fun x y => ⟨x.e + y.e, x.h + y.h, x.f + y.f⟩⟩
instance : Neg SL2 := ⟨fun x => ⟨-x.e, -x.h, -x.f⟩⟩
instance : Sub SL2 := ⟨fun x y => ⟨x.e - y.e, x.h - y.h, x.f - y.f⟩⟩
instance : SMul ℂ SL2 := ⟨fun c x => ⟨c * x.e, c * x.h, c * x.f⟩⟩

@[simp] lemma zero_e : (0 : SL2).e = 0 := rfl
@[simp] lemma zero_h : (0 : SL2).h = 0 := rfl
@[simp] lemma zero_f : (0 : SL2).f = 0 := rfl
@[simp] lemma add_e (x y : SL2) : (x + y).e = x.e + y.e := rfl
@[simp] lemma add_h (x y : SL2) : (x + y).h = x.h + y.h := rfl
@[simp] lemma add_f (x y : SL2) : (x + y).f = x.f + y.f := rfl
@[simp] lemma neg_e (x : SL2) : (-x).e = -x.e := rfl
@[simp] lemma neg_h (x : SL2) : (-x).h = -x.h := rfl
@[simp] lemma neg_f (x : SL2) : (-x).f = -x.f := rfl
@[simp] lemma sub_e (x y : SL2) : (x - y).e = x.e - y.e := rfl
@[simp] lemma sub_h (x y : SL2) : (x - y).h = x.h - y.h := rfl
@[simp] lemma sub_f (x y : SL2) : (x - y).f = x.f - y.f := rfl
@[simp] lemma smul_e (c : ℂ) (x : SL2) : (c • x).e = c * x.e := rfl
@[simp] lemma smul_h (c : ℂ) (x : SL2) : (c • x).h = c * x.h := rfl
@[simp] lemma smul_f (c : ℂ) (x : SL2) : (c • x).f = c * x.f := rfl

instance : AddCommGroup SL2 where
  add_assoc a b c := by first | (apply SL2.ext <;> simp [add_assoc]) | (apply G.ext <;> simp [add_assoc])
  zero_add a := by first | (apply SL2.ext <;> simp) | (apply G.ext <;> simp)
  add_zero a := by first | (apply SL2.ext <;> simp) | (apply G.ext <;> simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by first | (apply SL2.ext <;> simp) | (apply G.ext <;> simp)
  add_comm a b := by first | (apply SL2.ext <;> simp [add_comm]) | (apply G.ext <;> simp [add_comm])
  sub_eq_add_neg a b := by first | (apply SL2.ext <;> simp [sub_eq_add_neg]) | (apply G.ext <;> simp [sub_eq_add_neg])

instance : Module ℂ SL2 where
  one_smul a := by first | (apply SL2.ext <;> simp) | (apply G.ext <;> simp)
  mul_smul c d a := by first | (apply SL2.ext <;> simp [mul_assoc]) | (apply G.ext <;> simp [mul_assoc])
  smul_zero c := by first | (apply SL2.ext <;> simp) | (apply G.ext <;> simp)
  smul_add c a b := by first | (apply SL2.ext <;> simp [mul_add]) | (apply G.ext <;> simp [mul_add])
  add_smul c d a := by first | (apply SL2.ext <;> simp [add_mul]) | (apply G.ext <;> simp [add_mul])
  zero_smul a := by first | (apply SL2.ext <;> simp) | (apply G.ext <;> simp)

instance : Bracket SL2 SL2 :=
  ⟨fun x y => ⟨2 * (x.h * y.e - x.e * y.h), x.e * y.f - x.f * y.e, 2 * (x.f * y.h - x.h * y.f)⟩⟩

@[simp] lemma bracket_e (x y : SL2) : ⁅x, y⁆.e = 2 * (x.h * y.e - x.e * y.h) := rfl
@[simp] lemma bracket_h (x y : SL2) : ⁅x, y⁆.h = x.e * y.f - x.f * y.e := rfl
@[simp] lemma bracket_f (x y : SL2) : ⁅x, y⁆.f = 2 * (x.f * y.h - x.h * y.f) := rfl

instance : LieRing SL2 where
  add_lie x y z := by first | (apply SL2.ext <;> simp <;> ring) | (apply G.ext <;> simp <;> ring)
  lie_add x y z := by first | (apply SL2.ext <;> simp <;> ring) | (apply G.ext <;> simp <;> ring)
  lie_self x := by first | (apply SL2.ext <;> simp <;> ring) | (apply G.ext <;> simp <;> ring)
  leibniz_lie x y z := by first | (apply SL2.ext <;> simp <;> ring) | (apply G.ext <;> simp <;> ring)

instance : LieAlgebra ℂ SL2 where
  lie_smul c x y := by first | (apply SL2.ext <;> simp <;> ring) | (apply G.ext <;> simp <;> ring)

private def sl2Equiv : SL2 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.e, x.h, x.f]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by apply SL2.ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

instance : FiniteDimensional ℂ SL2 :=
  Module.Finite.equiv sl2Equiv.symm

abbrev G := SL2 × SL2

private def E₀ : SL2 := ⟨1, 0, 0⟩
private def H₀ : SL2 := ⟨0, 1, 0⟩
private def F₀ : SL2 := ⟨0, 0, 1⟩

private def E₁ : G := (E₀, 0)
private def H₁ : G := (H₀, 0)
private def F₁ : G := (F₀, 0)
private def E₂ : G := (0, E₀)
private def H₂ : G := (0, H₀)
private def F₂ : G := (0, F₀)

/-- `ad(x)^3 = 4(h^2 + e*f) • ad(x)` in `sl₂(ℂ)`. -/
private lemma sl2_ad_cube (x y : SL2) :
    ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = (4 * (x.h ^ 2 + x.e * x.f)) • ⁅x, y⁆ := by
  first | (apply SL2.ext <;> simp <;> ring) | (apply G.ext <;> simp <;> ring)

private lemma sl2_ad_odd_pow (x : SL2) :
    ∀ k : ℕ, ∀ y : SL2,
      (LieModule.toEnd ℂ SL2 SL2 x ^ (2 * k + 1)) y =
        ((4 * (x.h ^ 2 + x.e * x.f)) ^ k) • ⁅x, y⁆
  | 0, y => by simp
  | k + 1, y => by
    have hpow : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
    rw [hpow, pow_add, Module.End.mul_apply, sl2_ad_odd_pow x k y]
    simp only [pow_two, Module.End.mul_apply, LieModule.toEnd_apply_apply, map_smul, lie_smul]
    rw [sl2_ad_cube, smul_smul, pow_succ']
    ring_nf

private lemma sl2_ad_nilpotent_det (x : SL2)
    (h : IsNilpotent (LieModule.toEnd ℂ SL2 SL2 x)) :
    x.h ^ 2 + x.e * x.f = 0 := by
  obtain ⟨k, hk⟩ := h
  by_contra hne
  have hodd : (LieModule.toEnd ℂ SL2 SL2 x ^ (2 * k + 1)) = 0 := by
    have hge : k ≤ 2 * k + 1 := by omega
    rw [← Nat.add_sub_of_le hge, pow_add, hk, zero_mul]
  have h4 : (4 * (x.h ^ 2 + x.e * x.f)) ^ k ≠ 0 :=
    pow_ne_zero k (mul_ne_zero (by norm_num) hne)
  have hall : ∀ y : SL2, ⁅x, y⁆ = 0 := by
    intro y
    have h0 : (LieModule.toEnd ℂ SL2 SL2 x ^ (2 * k + 1)) y = 0 := by rw [hodd]; rfl
    rw [sl2_ad_odd_pow] at h0
    exact (smul_eq_zero.mp h0).resolve_left h4
  have h1 := congr_arg SL2.e (hall E₀)
  have h2 := congr_arg SL2.h (hall F₀)
  have h3 := congr_arg SL2.h (hall E₀)
  simp [E₀, F₀] at h1 h2 h3
  have hh : x.h = 0 := h1
  have he : x.e = 0 := h2
  have hf : x.f = 0 := h3
  apply hne
  simp [hh, he, hf]

private lemma prod_ad_nilpotent_fst (p : G)
    (h : IsNilpotent (LieModule.toEnd ℂ G G p)) :
    IsNilpotent (LieModule.toEnd ℂ SL2 SL2 p.1) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  ext y
  have hpow : ∀ m : ℕ, ∀ z : SL2,
      ((LieModule.toEnd ℂ G G p ^ m) (z, 0)).1 = (LieModule.toEnd ℂ SL2 SL2 p.1 ^ m) z := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change ⁅p.1, ((LieModule.toEnd ℂ G G p ^ m) (z, 0)).1⁆ = _
      rw [ih z]
      rfl
  rw [← hpow k y, hk]
  rfl

private lemma prod_ad_nilpotent_snd (p : G)
    (h : IsNilpotent (LieModule.toEnd ℂ G G p)) :
    IsNilpotent (LieModule.toEnd ℂ SL2 SL2 p.2) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  ext y
  have hpow : ∀ m : ℕ, ∀ z : SL2,
      ((LieModule.toEnd ℂ G G p ^ m) (0, z)).2 = (LieModule.toEnd ℂ SL2 SL2 p.2 ^ m) z := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change ⁅p.2, ((LieModule.toEnd ℂ G G p ^ m) (0, z)).2⁆ = _
      rw [ih z]
      rfl
  rw [← hpow k y, hk]
  rfl

/-- Maximal unipotent subalgebra `n = ℂ·E₁ ⊕ ℂ·E₂` of `G = sl₂ × sl₂`. -/
private def nSub : LieSubalgebra ℂ G where
  carrier := {p : G | p.1.h = 0 ∧ p.1.f = 0 ∧ p.2.h = 0 ∧ p.2.f = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb => by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  smul_mem' := fun c _ ha => by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
  lie_mem' := fun ha hb => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

private lemma nSub_unipotent : Unipotent nSub := by
  intro ⟨p, hp⟩
  refine ⟨3, ?_⟩
  apply LinearMap.ext
  rintro ⟨y₁, y₂⟩
  apply Prod.ext
  · change ⁅p.1, ⁅p.1, ⁅p.1, y₁⁆⁆⁆ = 0
    rw [sl2_ad_cube]
    simp [hp.1, hp.2.1]
  · change ⁅p.2, ⁅p.2, ⁅p.2, y₂⁆⁆⁆ = 0
    rw [sl2_ad_cube]
    simp [hp.2.2.1, hp.2.2.2]

private lemma nSub_maximal : Maximal Unipotent nSub := by
  refine ⟨nSub_unipotent, ?_⟩
  intro m hm hnm p hp
  have h1 : E₁ ∈ m := hnm (by simp [nSub, E₁, E₀])
  have h2 : E₂ ∈ m := hnm (by simp [nSub, E₂, E₀])
  have hp0 : p.1.h ^ 2 + p.1.e * p.1.f = 0 :=
    sl2_ad_nilpotent_det p.1 (prod_ad_nilpotent_fst p (hm ⟨p, hp⟩))
  have hp1 : p.1.h ^ 2 + (p.1.e + 1) * p.1.f = 0 := by
    have hmem : p + E₁ ∈ m := m.add_mem hp h1
    have hd := sl2_ad_nilpotent_det (p + E₁).1 (prod_ad_nilpotent_fst (p + E₁) (hm ⟨p + E₁, hmem⟩))
    simpa [E₁, E₀] using hd
  have hf1 : p.1.f = 0 := by linear_combination hp1 - hp0
  have hh1 : p.1.h = 0 := by
    have : p.1.h ^ 2 = 0 := by rw [hf1, mul_zero, add_zero] at hp0; exact hp0
    exact eq_zero_of_pow_eq_zero this
  have hq0 : p.2.h ^ 2 + p.2.e * p.2.f = 0 :=
    sl2_ad_nilpotent_det p.2 (prod_ad_nilpotent_snd p (hm ⟨p, hp⟩))
  have hq1 : p.2.h ^ 2 + (p.2.e + 1) * p.2.f = 0 := by
    have hmem : p + E₂ ∈ m := m.add_mem hp h2
    have hd := sl2_ad_nilpotent_det (p + E₂).2 (prod_ad_nilpotent_snd (p + E₂) (hm ⟨p + E₂, hmem⟩))
    simpa [E₂, E₀] using hd
  have hf2 : p.2.f = 0 := by linear_combination hq1 - hq0
  have hh2 : p.2.h = 0 := by
    have : p.2.h ^ 2 = 0 := by rw [hf2, mul_zero, add_zero] at hq0; exact hq0
    exact eq_zero_of_pow_eq_zero this
  exact ⟨hh1, hf1, hh2, hf2⟩

/-- `G = sl₂ × sl₂` has trivial radical. -/
private lemma ideal_contains_fst {I : LieIdeal ℂ G} (p : G) (hp : p ∈ I) (h1 : p.1 ≠ 0) :
    E₁ ∈ I ∧ H₁ ∈ I ∧ F₁ ∈ I := by
  have hE : E₁ ∈ I := by
    by_cases hf : p.1.f ≠ 0
    · have hmem : ⁅E₁, ⁅E₁, p⁆⁆ ∈ I := I.lie_mem (I.lie_mem hp)
      have heq : ⁅E₁, ⁅E₁, p⁆⁆ = (-2 * p.1.f) • E₁ := by
        first | (apply SL2.ext <;> simp [E₁, E₀] <;> ring) | (apply G.ext <;> simp [E₁, E₀] <;> ring)
      rw [heq] at hmem
      have hne : (-2 * p.1.f : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hf
      have := I.smul_mem (-2 * p.1.f)⁻¹ hmem
      rwa [inv_smul_smul₀ hne] at this
    · push_neg at hf
      by_cases hh : p.1.h ≠ 0
      · have hmem : ⁅E₁, p⁆ ∈ I := I.lie_mem hp
        have heq : ⁅E₁, p⁆ = (-2 * p.1.h) • E₁ := by
          first | (apply SL2.ext <;> simp [E₁, E₀, hf] <;> ring) | (apply G.ext <;> simp [E₁, E₀, hf] <;> ring)
        rw [heq] at hmem
        have hne : (-2 * p.1.h : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hh
        have := I.smul_mem (-2 * p.1.h)⁻¹ hmem
        rwa [inv_smul_smul₀ hne] at this
      · push_neg at hh
        have he : p.1.e ≠ 0 := by
          intro he0; apply h1; apply SL2.ext <;> simp [he0, hh, hf]
        have hmem : ⁅H₁, p⁆ ∈ I := I.lie_mem hp
        have heq : ⁅H₁, p⁆ = (2 * p.1.e) • E₁ := by
          first | (apply SL2.ext <;> simp [H₁, E₁, H₀, E₀, hh, hf]) | (apply G.ext <;> simp [H₁, E₁, H₀, E₀, hh, hf])
        rw [heq] at hmem
        have hne : (2 * p.1.e : ℂ) ≠ 0 := mul_ne_zero (by norm_num) he
        have := I.smul_mem (2 * p.1.e)⁻¹ hmem
        rwa [inv_smul_smul₀ hne] at this
  have hH : H₁ ∈ I := by
    have hmem : ⁅F₁, E₁⁆ ∈ I := I.lie_mem hE
    have heq : ⁅F₁, E₁⁆ = (-1 : ℂ) • H₁ := by first | (apply SL2.ext <;> simp [F₁, E₁, H₁, F₀, E₀, H₀]) | (apply G.ext <;> simp [F₁, E₁, H₁, F₀, E₀, H₀])
    rw [heq] at hmem
    have := I.smul_mem (-1 : ℂ) hmem
    simpa [smul_smul] using this
  have hF : F₁ ∈ I := by
    have hmem : ⁅F₁, H₁⁆ ∈ I := I.lie_mem hH
    have heq : ⁅F₁, H₁⁆ = (2 : ℂ) • F₁ := by first | (apply SL2.ext <;> simp [F₁, H₁, F₀, H₀]) | (apply G.ext <;> simp [F₁, H₁, F₀, H₀])
    rw [heq] at hmem
    have := I.smul_mem (2 : ℂ)⁻¹ hmem
    simpa [smul_smul] using this
  exact ⟨hE, hH, hF⟩

private lemma ideal_contains_snd {I : LieIdeal ℂ G} (p : G) (hp : p ∈ I) (h2 : p.2 ≠ 0) :
    E₂ ∈ I ∧ H₂ ∈ I ∧ F₂ ∈ I := by
  have hE : E₂ ∈ I := by
    by_cases hf : p.2.f ≠ 0
    · have hmem : ⁅E₂, ⁅E₂, p⁆⁆ ∈ I := I.lie_mem (I.lie_mem hp)
      have heq : ⁅E₂, ⁅E₂, p⁆⁆ = (-2 * p.2.f) • E₂ := by
        first | (apply SL2.ext <;> simp [E₂, E₀] <;> ring) | (apply G.ext <;> simp [E₂, E₀] <;> ring)
      rw [heq] at hmem
      have hne : (-2 * p.2.f : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hf
      have := I.smul_mem (-2 * p.2.f)⁻¹ hmem
      rwa [inv_smul_smul₀ hne] at this
    · push_neg at hf
      by_cases hh : p.2.h ≠ 0
      · have hmem : ⁅E₂, p⁆ ∈ I := I.lie_mem hp
        have heq : ⁅E₂, p⁆ = (-2 * p.2.h) • E₂ := by
          first | (apply SL2.ext <;> simp [E₂, E₀, hf] <;> ring) | (apply G.ext <;> simp [E₂, E₀, hf] <;> ring)
        rw [heq] at hmem
        have hne : (-2 * p.2.h : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hh
        have := I.smul_mem (-2 * p.2.h)⁻¹ hmem
        rwa [inv_smul_smul₀ hne] at this
      · push_neg at hh
        have he : p.2.e ≠ 0 := by
          intro he0; apply h2; apply SL2.ext <;> simp [he0, hh, hf]
        have hmem : ⁅H₂, p⁆ ∈ I := I.lie_mem hp
        have heq : ⁅H₂, p⁆ = (2 * p.2.e) • E₂ := by
          first | (apply SL2.ext <;> simp [H₂, E₂, H₀, E₀, hh, hf]) | (apply G.ext <;> simp [H₂, E₂, H₀, E₀, hh, hf])
        rw [heq] at hmem
        have hne : (2 * p.2.e : ℂ) ≠ 0 := mul_ne_zero (by norm_num) he
        have := I.smul_mem (2 * p.2.e)⁻¹ hmem
        rwa [inv_smul_smul₀ hne] at this
  have hH : H₂ ∈ I := by
    have hmem : ⁅F₂, E₂⁆ ∈ I := I.lie_mem hE
    have heq : ⁅F₂, E₂⁆ = (-1 : ℂ) • H₂ := by first | (apply SL2.ext <;> simp [F₂, E₂, H₂, F₀, E₀, H₀]) | (apply G.ext <;> simp [F₂, E₂, H₂, F₀, E₀, H₀])
    rw [heq] at hmem
    have := I.smul_mem (-1 : ℂ) hmem
    simpa [smul_smul] using this
  have hF : F₂ ∈ I := by
    have hmem : ⁅F₂, H₂⁆ ∈ I := I.lie_mem hH
    have heq : ⁅F₂, H₂⁆ = (2 : ℂ) • F₂ := by first | (apply SL2.ext <;> simp [F₂, H₂, F₀, H₀]) | (apply G.ext <;> simp [F₂, H₂, F₀, H₀])
    rw [heq] at hmem
    have := I.smul_mem (2 : ℂ)⁻¹ hmem
    simpa [smul_smul] using this
  exact ⟨hE, hH, hF⟩

private lemma not_solvable_of_sl2_triple {I : LieIdeal ℂ G} {e h f : G}
    (he : e ∈ I) (hh : h ∈ I) (hf : f ∈ I)
    (hhe : ⁅h, e⁆ = (2 : ℂ) • e) (hhf : ⁅h, f⁆ = (-2 : ℂ) • f) (hef : ⁅e, f⁆ = h)
    (hne : h ≠ 0) : ¬ LieAlgebra.IsSolvable I := by
  intro hsol
  have hmem : ∀ k : ℕ, ∃ a : ℕ, 0 < a ∧
      (a • (⟨e, he⟩ : I)) ∈ LieAlgebra.derivedSeries ℤ I k ∧
      (a • (⟨h, hh⟩ : I)) ∈ LieAlgebra.derivedSeries ℤ I k ∧
      (a • (⟨f, hf⟩ : I)) ∈ LieAlgebra.derivedSeries ℤ I k := by
    intro k
    induction k with
    | zero => exact ⟨1, Nat.one_pos, trivial, trivial, trivial⟩
    | succ k ih =>
      obtain ⟨a, ha, ihe, ihh, ihf⟩ := ih
      refine ⟨2 * a * a, by positivity, ?_, ?_, ?_⟩
      · have h1 : ⁅a • (⟨h, hh⟩ : I), a • (⟨e, he⟩ : I)⁆ ∈ LieAlgebra.derivedSeries ℤ I (k + 1) := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact LieSubmodule.lie_mem_lie ihh ihe
        have heq : ⁅a • (⟨h, hh⟩ : I), a • (⟨e, he⟩ : I)⁆ = (2 * a * a) • (⟨e, he⟩ : I) := by
          apply Subtype.ext
          change ⁅(a : ℕ) • h, (a : ℕ) • e⁆ = (2 * a * a : ℕ) • e
          simp only [← Nat.cast_smul_eq_nsmul ℂ, lie_smul, smul_lie, hhe, smul_smul]
          push_cast; ring_nf
        rw [← heq]; exact h1
      · have h3 : ⁅a • (⟨e, he⟩ : I), a • (⟨f, hf⟩ : I)⁆ ∈ LieAlgebra.derivedSeries ℤ I (k + 1) := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact LieSubmodule.lie_mem_lie ihe ihf
        have h3' := (LieAlgebra.derivedSeries ℤ I (k + 1)).smul_mem (2 : ℤ) h3
        have heq : (2 : ℤ) • ⁅a • (⟨e, he⟩ : I), a • (⟨f, hf⟩ : I)⁆ = (2 * a * a) • (⟨h, hh⟩ : I) := by
          apply Subtype.ext
          change (2 : ℤ) • ⁅(a : ℕ) • e, (a : ℕ) • f⁆ = (2 * a * a : ℕ) • h
          simp only [← Int.cast_smul_eq_zsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, lie_smul, smul_lie, hef, smul_smul]
          push_cast; ring_nf
        rw [← heq]; exact h3'
      · have h2 : ⁅a • (⟨f, hf⟩ : I), a • (⟨h, hh⟩ : I)⁆ ∈ LieAlgebra.derivedSeries ℤ I (k + 1) := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact LieSubmodule.lie_mem_lie ihf ihh
        have hfh : ⁅f, h⁆ = (2 : ℂ) • f := by rw [← lie_skew, hhf, neg_smul, neg_neg]
        have heq : ⁅a • (⟨f, hf⟩ : I), a • (⟨h, hh⟩ : I)⁆ = (2 * a * a) • (⟨f, hf⟩ : I) := by
          apply Subtype.ext
          change ⁅(a : ℕ) • f, (a : ℕ) • h⁆ = (2 * a * a : ℕ) • f
          simp only [← Nat.cast_smul_eq_nsmul ℂ, lie_smul, smul_lie, hfh, smul_smul]
          push_cast; ring_nf
        rw [← heq]; exact h2
  obtain ⟨k, hk⟩ := hsol
  obtain ⟨a, ha, _, hh0, _⟩ := hmem k
  rw [hk, LieSubmodule.mem_bot] at hh0
  have hval : (a : ℂ) • h = 0 := by
    have := congr_arg Subtype.val hh0
    simpa [← Nat.cast_smul_eq_nsmul ℂ] using this
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha)
  exact hne ((smul_eq_zero.mp hval).resolve_left ha0)

private lemma G_radical_eq_bot : LieAlgebra.radical ℂ G = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  by_contra hp0
  have hsol : LieAlgebra.IsSolvable (LieAlgebra.radical ℂ G) := inferInstance
  by_cases h1 : p.1 ≠ 0
  · obtain ⟨hE, hH, hF⟩ := ideal_contains_fst p hp h1
    exact not_solvable_of_sl2_triple hE hH hF
      (by apply G.ext <;> simp [H₁, E₁, H₀, E₀])
      (by apply G.ext <;> simp [H₁, F₁, H₀, F₀])
      (by apply G.ext <;> simp [E₁, F₁, H₁, E₀, F₀, H₀])
      (by intro h; have := congr_arg (fun q : G => q.1.h) h; simp [H₁, H₀] at this)
      hsol
  · push_neg at h1
    have h2 : p.2 ≠ 0 := by intro h2; apply hp0; exact Prod.ext h1 h2
    obtain ⟨hE, hH, hF⟩ := ideal_contains_snd p hp h2
    exact not_solvable_of_sl2_triple hE hH hF
      (by apply G.ext <;> simp [H₂, E₂, H₀, E₀])
      (by apply G.ext <;> simp [H₂, F₂, H₀, F₀])
      (by apply G.ext <;> simp [E₂, F₂, H₂, E₀, F₀, H₀])
      (by intro h; have := congr_arg (fun q : G => q.2.h) h; simp [H₂, H₀] at this)
      hsol

/-! ### Elementary self-contained Weyl theorem for `sl₂(ℂ)` -/

section SL2Rep

/-- An `sl₂`-triple of linear endomorphisms on a `ℂ`-vector space `M`. -/
private structure SL2Triple (M : Type*) [AddCommGroup M] [Module ℂ M] where
  E : Module.End ℂ M
  H : Module.End ℂ M
  F : Module.End ℂ M
  hHE : H * E - E * H = (2 : ℂ) • E
  hHF : H * F - F * H = (-2 : ℂ) • F
  hEF : E * F - F * E = H

private def SL2Triple.casimir {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M) :
    Module.End ℂ M :=
  T.H * T.H + (2 : ℂ) • T.H + (4 : ℂ) • (T.F * T.E)

private lemma SL2Triple.HE_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M) :
    T.H * T.E = T.E * T.H + (2 : ℂ) • T.E := eq_add_of_sub_eq' T.hHE

private lemma SL2Triple.HF_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M) :
    T.H * T.F = T.F * T.H - (2 : ℂ) • T.F := by
  have := eq_add_of_sub_eq' T.hHF
  rw [this, neg_smul, ← sub_eq_add_neg]

private lemma SL2Triple.EF_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M) :
    T.E * T.F = T.F * T.E + T.H := eq_add_of_sub_eq' T.hEF

private lemma SL2Triple.casimir_comm_E {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M) :
    T.casimir * T.E = T.E * T.casimir := by
  ext x
  have h1 : ∀ y : M, T.H (T.E y) = T.E (T.H y) + (2 : ℂ) • T.E y := fun y => by
    have := LinearMap.congr_fun T.HE_eq y
    simpa [Module.End.mul_apply] using this
  have h2 : ∀ y : M, T.E (T.F y) = T.F (T.E y) + T.H y := fun y => by
    have := LinearMap.congr_fun T.EF_eq y
    simpa [Module.End.mul_apply] using this
  simp only [SL2Triple.casimir, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, h1, h2]
  module

private lemma SL2Triple.casimir_comm_H {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M) :
    T.casimir * T.H = T.H * T.casimir := by
  ext x
  have h1 : ∀ y : M, T.H (T.E y) = T.E (T.H y) + (2 : ℂ) • T.E y := fun y => by
    have := LinearMap.congr_fun T.HE_eq y
    simpa [Module.End.mul_apply] using this
  have h2 : ∀ y : M, T.H (T.F y) = T.F (T.H y) - (2 : ℂ) • T.F y := fun y => by
    have := LinearMap.congr_fun T.HF_eq y
    simpa [Module.End.mul_apply] using this
  simp only [SL2Triple.casimir, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, h1, h2]
  module

private lemma SL2Triple.casimir_comm_F {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M) :
    T.casimir * T.F = T.F * T.casimir := by
  ext x
  have h1 : ∀ y : M, T.H (T.F y) = T.F (T.H y) - (2 : ℂ) • T.F y := fun y => by
    have := LinearMap.congr_fun T.HF_eq y
    simpa [Module.End.mul_apply] using this
  have h2 : ∀ y : M, T.E (T.F y) = T.F (T.E y) + T.H y := fun y => by
    have := LinearMap.congr_fun T.EF_eq y
    simpa [Module.End.mul_apply] using this
  simp only [SL2Triple.casimir, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, map_sub, h1, h2]
  module

private lemma SL2Triple.H_E_pow {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M)
    {v : M} {μ : ℂ} (hv : T.H v = μ • v) :
    ∀ r : ℕ, T.H ((T.E ^ r) v) = (μ + 2 * (r : ℂ)) • ((T.E ^ r) v)
  | 0 => by simpa using hv
  | r + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    have h1 := LinearMap.congr_fun T.HE_eq ((T.E ^ r) v)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at h1
    rw [h1, T.H_E_pow hv r, map_smul]
    push_cast
    module

private lemma SL2Triple.H_F_pow {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M)
    {v : M} {μ : ℂ} (hv : T.H v = μ • v) :
    ∀ r : ℕ, T.H ((T.F ^ r) v) = (μ - 2 * (r : ℂ)) • ((T.F ^ r) v)
  | 0 => by simpa using hv
  | r + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    have h1 := LinearMap.congr_fun T.HF_eq ((T.F ^ r) v)
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at h1
    rw [h1, T.H_F_pow hv r, map_smul]
    push_cast
    module

private lemma SL2Triple.E_F_pow {M : Type*} [AddCommGroup M] [Module ℂ M] (T : SL2Triple M)
    {v : M} {μ : ℂ} (hv : T.H v = μ • v) (he : T.E v = 0) :
    ∀ r : ℕ, T.E ((T.F ^ (r + 1)) v) = (((r + 1 : ℕ) : ℂ) * (μ - (r : ℂ))) • ((T.F ^ r) v)
  | 0 => by
    simp only [Nat.zero_add, pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, sub_zero,
      Nat.cast_one, one_mul]
    have h1 := LinearMap.congr_fun T.EF_eq v
    simp only [Module.End.mul_apply, LinearMap.add_apply] at h1
    rw [h1, he, map_zero, zero_add, hv]
  | r + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    have h1 := LinearMap.congr_fun T.EF_eq ((T.F ^ (r + 1)) v)
    simp only [Module.End.mul_apply, LinearMap.add_apply] at h1
    rw [h1, T.E_F_pow hv he r, T.H_F_pow hv (r + 1), map_smul]
    have hF : T.F ((T.F ^ r) v) = (T.F ^ (r + 1)) v := by rw [pow_succ', Module.End.mul_apply]
    rw [hF, ← add_smul]
    congr 1
    push_cast
    ring

private lemma no_infinite_eigenvectors {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M]
    (A : Module.End ℂ M) (u : ℕ → M) (c : ℕ → ℂ)
    (hc : Function.Injective c) (hu : ∀ i, u i ≠ 0) (heig : ∀ i, A (u i) = c i • u i) :
    False := by
  let N := Module.finrank ℂ M + 1
  have hc' : Function.Injective (fun i : Fin N => c i) := fun i j h => Fin.ext (hc h)
  have hind := Module.End.eigenvectors_linearIndependent' A (fun i : Fin N => c i) hc'
    (fun i => u i) (fun i => Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (heig i), hu i⟩)
  have hle := hind.fintype_card_le_finrank
  simp [N] at hle

private lemma no_weight_neg_two {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (T : SL2Triple M) {v : M} (hv0 : v ≠ 0) (hH : T.H v = (-2 : ℂ) • v) (hE : T.E v = 0) :
    False := by
  have hFne : ∀ r : ℕ, (T.F ^ r) v ≠ 0 := by
    intro r
    induction r with
    | zero => simpa using hv0
    | succ r ih =>
      intro hzero
      have h1 := T.E_F_pow hH hE r
      rw [hzero, map_zero] at h1
      have hcoeff : (((r + 1 : ℕ) : ℂ) * ((-2 : ℂ) - (r : ℂ))) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast Nat.succ_ne_zero r
        · intro h
          have hre := congr_arg Complex.re h
          simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat, Complex.natCast_re,
            Complex.zero_re] at hre
          linarith
      exact ih ((smul_eq_zero.mp h1.symm).resolve_left hcoeff)
  exact no_infinite_eigenvectors T.H (fun r : ℕ => (T.F ^ r) v)
    (fun r : ℕ => (-2 : ℂ) - 2 * (r : ℂ))
    (fun r₁ r₂ h => by
      have hre := congr_arg Complex.re h
      simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
      have hnat : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
      exact Nat.cast_injective hnat)
    hFne (T.H_F_pow hH)

/-- Restrict an `sl₂`-triple to an invariant submodule. -/
private def SL2Triple.restrict {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : SL2Triple M) (W : Submodule ℂ M)
    (hE : ∀ w ∈ W, T.E w ∈ W) (hH : ∀ w ∈ W, T.H w ∈ W) (hF : ∀ w ∈ W, T.F w ∈ W) :
    SL2Triple W where
  E := T.E.restrict hE
  H := T.H.restrict hH
  F := T.F.restrict hF
  hHE := by ext ⟨w, hw⟩; exact LinearMap.congr_fun T.hHE w
  hHF := by ext ⟨w, hw⟩; exact LinearMap.congr_fun T.hHF w
  hEF := by ext ⟨w, hw⟩; exact LinearMap.congr_fun T.hEF w

/-- Descend an `sl₂`-triple to a quotient by an invariant submodule. -/
private def SL2Triple.quotient {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : SL2Triple M) (W : Submodule ℂ M)
    (hE : ∀ w ∈ W, T.E w ∈ W) (hH : ∀ w ∈ W, T.H w ∈ W) (hF : ∀ w ∈ W, T.F w ∈ W) :
    SL2Triple (M ⧸ W) where
  E := W.mapQ W T.E (fun w hw => hE w hw)
  H := W.mapQ W T.H (fun w hw => hH w hw)
  F := W.mapQ W T.F (fun w hw => hF w hw)
  hHE := by
    apply Submodule.linearMap_qext
    ext x
    change Submodule.Quotient.mk ((T.H * T.E - T.E * T.H) x) =
      Submodule.Quotient.mk (((2 : ℂ) • T.E) x)
    rw [T.hHE]
  hHF := by
    apply Submodule.linearMap_qext
    ext x
    change Submodule.Quotient.mk ((T.H * T.F - T.F * T.H) x) =
      Submodule.Quotient.mk (((-2 : ℂ) • T.F) x)
    rw [T.hHF]
  hEF := by
    apply Submodule.linearMap_qext
    ext x
    change Submodule.Quotient.mk ((T.E * T.F - T.F * T.E) x) =
      Submodule.Quotient.mk (T.H x)
    rw [T.hEF]

/-- If the Casimir operator is nilpotent on a finite-dimensional `sl₂`-module, then `E = H = F = 0`. -/
private lemma sl2_nilpotent_casimir_eq_zero :
    ∀ n : ℕ, ∀ (M : Type*) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M],
      Module.finrank ℂ M = n →
      ∀ (T : SL2Triple M), IsNilpotent T.casimir →
        T.E = 0 ∧ T.H = 0 ∧ T.F = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ hdim T hnil
    by_cases hn0 : n = 0
    · subst hn0
      haveI : Subsingleton M := Module.finrank_zero_iff.mp hdim
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · haveI : Nontrivial M := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
      obtain ⟨lam₀, hlam₀⟩ := Module.End.exists_eigenvalue T.H
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam₀
      have hHv₀ : T.H v₀ = lam₀ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀_mem
      -- Find largest r with E^r v₀ ≠ 0
      have hex0 : ∃ r : ℕ, (T.E ^ r) v₀ = 0 := by
        by_contra hall
        push_neg at hall
        exact no_infinite_eigenvectors T.H (fun r : ℕ => (T.E ^ r) v₀)
          (fun r : ℕ => lam₀ + 2 * (r : ℂ))
          (fun r₁ r₂ h => by
            have hre := congr_arg Complex.re h
            simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
              Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
            have hnat : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
            exact Nat.cast_injective hnat)
          hall (T.H_E_pow hHv₀)
      classical
      let r₀ := Nat.find hex0
      have hr₀_pos : 0 < r₀ := by
        by_contra h0
        have hr0 : Nat.find hex0 = 0 := Nat.eq_zero_of_not_pos h0
        have := Nat.find_spec hex0
        rw [hr0] at this
        exact hv₀_ne this
      let v : M := (T.E ^ (r₀ - 1)) v₀
      have hv_ne : v ≠ 0 := Nat.find_min hex0 (by omega)
      have hEv : T.E v = 0 := by
        have h1 : T.E v = (T.E ^ r₀) v₀ := by
          change T.E ((T.E ^ (r₀ - 1)) v₀) = (T.E ^ r₀) v₀
          rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hr₀_pos]
        rw [h1]
        exact Nat.find_spec hex0
      let μ : ℂ := lam₀ + 2 * ((r₀ - 1 : ℕ) : ℂ)
      have hHv : T.H v = μ • v := T.H_E_pow hHv₀ (r₀ - 1)
      have hCv : T.casimir v = (μ ^ 2 + 2 * μ) • v := by
        simp only [SL2Triple.casimir, LinearMap.add_apply, Module.End.mul_apply,
          LinearMap.smul_apply, hHv, hEv, map_zero, map_smul, smul_zero, add_zero, smul_smul]
        rw [← add_smul]
        congr 1
        ring
      have hCpow : ∀ k : ℕ, (T.casimir ^ k) v = (μ ^ 2 + 2 * μ) ^ k • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ', Module.End.mul_apply, ihk, map_smul, hCv, smul_smul, pow_succ']
          ring_nf
      obtain ⟨k, hk⟩ := hnil
      have hμ_eq : μ ^ 2 + 2 * μ = 0 := by
        have h0 : (T.casimir ^ k) v = 0 := by rw [hk]; rfl
        rw [hCpow k] at h0
        exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hv_ne)
      have hμ_cases : μ = 0 ∨ μ = -2 := by
        have : μ * (μ + 2) = 0 := by linear_combination hμ_eq
        rcases mul_eq_zero.mp this with h0 | h2
        · exact Or.inl h0
        · exact Or.inr (by linear_combination h2)
      have hμ0 : μ = 0 := by
        rcases hμ_cases with h0 | h2
        · exact h0
        · exfalso
          rw [h2] at hHv
          exact no_weight_neg_two T hv_ne hHv hEv
      rw [hμ0, zero_smul] at hHv
      have hFv : T.F v = 0 := by
        by_contra hFv_ne
        have hHFv : T.H (T.F v) = (-2 : ℂ) • (T.F v) := by
          have := T.H_F_pow (v := v) (μ := 0) (by simpa using hHv) 1
          simpa using this
        have hEFv : T.E (T.F v) = 0 := by
          have := T.E_F_pow (v := v) (μ := 0) (by simpa using hHv) hEv 0
          simpa using this
        exact no_weight_neg_two T hFv_ne hHFv hEFv
      -- L = span ℂ {v} is 1-dim invariant submodule
      let L : Submodule ℂ M := Submodule.span ℂ {v}
      have hL_E : ∀ w ∈ L, T.E w ∈ L := by
        intro w hw
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        simp [hEv]
      have hL_H : ∀ w ∈ L, T.H w ∈ L := by
        intro w hw
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        simp [hHv]
      have hL_F : ∀ w ∈ L, T.F w ∈ L := by
        intro w hw
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        simp [hFv]
      have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
      have hQ_dim : Module.finrank ℂ (M ⧸ L) = n - 1 := by
        have hadd := Submodule.finrank_quotient_add_finrank L
        omega
      let TQ : SL2Triple (M ⧸ L) := T.quotient L hL_E hL_H hL_F
      have hQ_nil : IsNilpotent TQ.casimir := by
        refine ⟨k, ?_⟩
        apply Submodule.linearMap_qext
        ext x
        have hpow : ∀ m : ℕ, ∀ y : M,
            (TQ.casimir ^ m) (Submodule.Quotient.mk y) =
              Submodule.Quotient.mk ((T.casimir ^ m) y) := by
          intro m
          induction m with
          | zero => intro y; rfl
          | succ m ihm =>
            intro y
            rw [pow_succ', Module.End.mul_apply, ihm y, pow_succ', Module.End.mul_apply]
            rfl
        simp only [LinearMap.comp_apply, LinearMap.zero_apply]
        change (TQ.casimir ^ k) (Submodule.Quotient.mk x) = 0
        rw [hpow k x, hk]
        rfl
      obtain ⟨hQE, hQH, hQF⟩ := ih (n - 1) (by omega) (M ⧸ L) hQ_dim TQ hQ_nil
      have hE_in_L : ∀ x : M, T.E x ∈ L := fun x => by
        have h0 : TQ.E (Submodule.Quotient.mk x) = 0 := by rw [hQE]; rfl
        exact (Submodule.Quotient.mk_eq_zero L).mp h0
      have hF_in_L : ∀ x : M, T.F x ∈ L := fun x => by
        have h0 : TQ.F (Submodule.Quotient.mk x) = 0 := by rw [hQF]; rfl
        exact (Submodule.Quotient.mk_eq_zero L).mp h0
      have hE_on_L : ∀ w ∈ L, T.E w = 0 := fun w hw => by
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        simp [hEv]
      have hF_on_L : ∀ w ∈ L, T.F w = 0 := fun w hw => by
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        simp [hFv]
      have hH_zero : T.H = 0 := by
        ext x
        rw [← T.hEF]
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply]
        rw [hE_on_L _ (hF_in_L x), hF_on_L _ (hE_in_L x), sub_self]
      have hE_zero : T.E = 0 := by
        have h2E : (2 : ℂ) • T.E = 0 := by rw [← T.hHE, hH_zero]; simp
        exact (smul_eq_zero.mp h2E).resolve_left (by norm_num)
      have hF_zero : T.F = 0 := by
        have h2F : (-2 : ℂ) • T.F = 0 := by rw [← T.hHF, hH_zero]; simp
        exact (smul_eq_zero.mp h2F).resolve_left (by norm_num)
      exact ⟨hE_zero, hH_zero, hF_zero⟩

/-- Elementary Fitting split with `1 ≤ k`: `ker(A^k) ⊔ range(A^k) = ⊤`. -/
private lemma exists_pos_ker_sup_range_eq_top {P : Type*} [AddCommGroup P] [Module ℂ P]
    [FiniteDimensional ℂ P] (A : Module.End ℂ P) :
    ∃ k : ℕ, 1 ≤ k ∧ LinearMap.ker (A ^ k) ⊔ LinearMap.range (A ^ k) = ⊤ := by
  have hmono : ∀ m : ℕ, LinearMap.ker (A ^ m) ≤ LinearMap.ker (A ^ (m + 1)) := by
    intro m x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [pow_succ', Module.End.mul_apply, hx, map_zero]
  have hex : ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (LinearMap.ker (A ^ (k + 1))) = Module.finrank ℂ (LinearMap.ker (A ^ k)) := by
    by_contra hall
    push_neg at hall
    have hgrow : ∀ m : ℕ, m ≤ Module.finrank ℂ (LinearMap.ker (A ^ (m + 1))) := by
      intro m
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ihm =>
        have hle := Submodule.finrank_mono (hmono (m + 1))
        have hne := hall (m + 1) (by omega)
        omega
    have hle : Module.finrank ℂ (LinearMap.ker (A ^ (Module.finrank ℂ P + 2))) ≤ Module.finrank ℂ P :=
      Submodule.finrank_le _
    have hgt : Module.finrank ℂ P + 1 ≤
        Module.finrank ℂ (LinearMap.ker (A ^ (Module.finrank ℂ P + 2))) :=
      hgrow (Module.finrank ℂ P + 1)
    omega
  obtain ⟨k, hk1, hkeq⟩ := hex
  have hker_step : LinearMap.ker (A ^ (k + 1)) = LinearMap.ker (A ^ k) :=
    (Submodule.eq_of_le_of_finrank_eq (hmono k) hkeq.symm).symm
  have hker_all : ∀ j : ℕ, LinearMap.ker (A ^ (k + j)) = LinearMap.ker (A ^ k) := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        have h1 : A x ∈ LinearMap.ker (A ^ (k + j)) := by
          rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ]
          exact hx
        rw [ihj, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ] at h1
        have h2 : x ∈ LinearMap.ker (A ^ (k + 1)) := h1
        rwa [hker_step] at h2
      · rw [← ihj]
        exact hmono (k + j)
  have hdisj : Disjoint (LinearMap.ker (A ^ k)) (LinearMap.range (A ^ k)) := by
    rw [Submodule.disjoint_def]
    intro x hxker hxran
    obtain ⟨y, rfl⟩ := hxran
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add] at hxker
    have hy : y ∈ LinearMap.ker (A ^ (k + k)) := hxker
    rw [hker_all k, LinearMap.mem_ker] at hy
    exact hy
  refine ⟨k, hk1, ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (A ^ k)) (LinearMap.range (A ^ k))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (A ^ k)
  omega

/-- Fitting decomposition split for a codimension-trivial `sl₂`-extension. -/
private lemma sl2_split_trivial_quotient {P : Type*} [AddCommGroup P] [Module ℂ P]
    [FiniteDimensional ℂ P] (T : SL2Triple P) (V : Submodule ℂ P)
    (hE : ∀ p : P, T.E p ∈ V) (hH : ∀ p : P, T.H p ∈ V) (hF : ∀ p : P, T.F p ∈ V)
    (p : P) :
    ∃ v ∈ V, T.E (p - v) = 0 ∧ T.H (p - v) = 0 ∧ T.F (p - v) = 0 := by
  have hC_in_V : ∀ q : P, T.casimir q ∈ V := fun q => by
    simp only [SL2Triple.casimir, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply]
    exact V.add_mem (V.add_mem (hH _) (V.smul_mem _ (hH _))) (V.smul_mem _ (hF _))
  have hCpow_comm_E : ∀ m : ℕ, T.casimir ^ m * T.E = T.E * T.casimir ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, mul_assoc, T.casimir_comm_E, ← mul_assoc, ihm, mul_assoc]
  have hCpow_comm_H : ∀ m : ℕ, T.casimir ^ m * T.H = T.H * T.casimir ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, mul_assoc, T.casimir_comm_H, ← mul_assoc, ihm, mul_assoc]
  have hCpow_comm_F : ∀ m : ℕ, T.casimir ^ m * T.F = T.F * T.casimir ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, mul_assoc, T.casimir_comm_F, ← mul_assoc, ihm, mul_assoc]
  obtain ⟨k, hk1, hsup⟩ := exists_pos_ker_sup_range_eq_top T.casimir
  have hmem_sup : p ∈ LinearMap.ker (T.casimir ^ k) ⊔ LinearMap.range (T.casimir ^ k) := by
    rw [hsup]; trivial
  rw [Submodule.mem_sup] at hmem_sup
  obtain ⟨p₀, hp₀, p₁, hp₁, hp_eq⟩ := hmem_sup
  have hp₁_in_V : p₁ ∈ V := by
    obtain ⟨q, rfl⟩ := hp₁
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, pow_succ', Module.End.mul_apply]
    exact hC_in_V _
  let K : Submodule ℂ P := LinearMap.ker (T.casimir ^ k)
  have hKE : ∀ w ∈ K, T.E w ∈ K := fun w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    have h1 := LinearMap.congr_fun (hCpow_comm_E k) w
    simp only [Module.End.mul_apply] at h1
    rw [h1, hw, map_zero]
  have hKH : ∀ w ∈ K, T.H w ∈ K := fun w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    have h1 := LinearMap.congr_fun (hCpow_comm_H k) w
    simp only [Module.End.mul_apply] at h1
    rw [h1, hw, map_zero]
  have hKF : ∀ w ∈ K, T.F w ∈ K := fun w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    have h1 := LinearMap.congr_fun (hCpow_comm_F k) w
    simp only [Module.End.mul_apply] at h1
    rw [h1, hw, map_zero]
  let TK : SL2Triple K := T.restrict K hKE hKH hKF
  have hK_nil : IsNilpotent TK.casimir := by
    refine ⟨k, ?_⟩
    ext ⟨w, hw⟩
    have hpow : ∀ m : ℕ, ∀ z : K, ((TK.casimir ^ m) z : P) = (T.casimir ^ m) (z : P) := by
      intro m
      induction m with
      | zero => intro z; rfl
      | succ m ihm =>
        intro z
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change T.casimir ((TK.casimir ^ m) z : P) = _
        rw [ihm z]
    change ((TK.casimir ^ k) ⟨w, hw⟩ : P) = 0
    rw [hpow k ⟨w, hw⟩]
    exact hw
  obtain ⟨hE0, hH0, hF0⟩ := sl2_nilpotent_casimir_eq_zero (Module.finrank ℂ K) K rfl TK hK_nil
  have hp_sub : p - p₁ = p₀ := by rw [← hp_eq]; abel
  refine ⟨p₁, hp₁_in_V, ?_, ?_, ?_⟩
  · rw [hp_sub]
    have := congr_arg Subtype.val (LinearMap.congr_fun hE0 ⟨p₀, hp₀⟩)
    simpa [TK, SL2Triple.restrict] using this
  · rw [hp_sub]
    have := congr_arg Subtype.val (LinearMap.congr_fun hH0 ⟨p₀, hp₀⟩)
    simpa [TK, SL2Triple.restrict] using this
  · rw [hp_sub]
    have := congr_arg Subtype.val (LinearMap.congr_fun hF0 ⟨p₀, hp₀⟩)
    simpa [TK, SL2Triple.restrict] using this

/-- Hom-space `sl₂`-triple on `M →ₗ[ℂ] W`. -/
private def homSL2Triple {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : SL2Triple M) (W : Submodule ℂ M)
    (hE : ∀ w ∈ W, T.E w ∈ W) (hH : ∀ w ∈ W, T.H w ∈ W) (hF : ∀ w ∈ W, T.F w ∈ W) :
    SL2Triple (M →ₗ[ℂ] W) :=
  let TW := T.restrict W hE hH hF
  { E :=
      { toFun := fun f => TW.E.comp f - f.comp T.E
        map_add' := fun f g => by ext x; simp; abel
        map_smul' := fun c f => by ext x; simp [smul_sub] }
    H :=
      { toFun := fun f => TW.H.comp f - f.comp T.H
        map_add' := fun f g => by ext x; simp; abel
        map_smul' := fun c f => by ext x; simp [smul_sub] }
    F :=
      { toFun := fun f => TW.F.comp f - f.comp T.F
        map_add' := fun f g => by ext x; simp; abel
        map_smul' := fun c f => by ext x; simp [smul_sub] }
    hHE := by
      apply LinearMap.ext; intro f; apply LinearMap.ext; intro x
      have h1 := LinearMap.congr_fun TW.hHE (f x)
      have h2 := LinearMap.congr_fun T.hHE x
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearMap.smul_apply, map_sub] at h1 h2 ⊢
      have hf2 := congr_arg f h2
      simp only [map_sub, map_smul] at hf2
      have hcomb := congr_arg₂ (· - ·) h1 hf2
      rw [← sub_eq_zero] at hcomb ⊢
      rw [← hcomb]
      module
    hHF := by
      apply LinearMap.ext; intro f; apply LinearMap.ext; intro x
      have h1 := LinearMap.congr_fun TW.hHF (f x)
      have h2 := LinearMap.congr_fun T.hHF x
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearMap.smul_apply, map_sub] at h1 h2 ⊢
      have hf2 := congr_arg f h2
      simp only [map_sub, map_smul] at hf2
      have hcomb := congr_arg₂ (· - ·) h1 hf2
      rw [← sub_eq_zero] at hcomb ⊢
      rw [← hcomb]
      module
    hEF := by
      apply LinearMap.ext; intro f; apply LinearMap.ext; intro x
      have h1 := LinearMap.congr_fun TW.hEF (f x)
      have h2 := LinearMap.congr_fun T.hEF x
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, map_sub] at h1 h2 ⊢
      have hf2 := congr_arg f h2
      simp only [map_sub] at hf2
      have hcomb := congr_arg₂ (· - ·) h1 hf2
      rw [← sub_eq_zero] at hcomb ⊢
      rw [← hcomb]
      module }

/-- Weyl's theorem for `sl₂`: every invariant submodule has an `E`-equivariant retraction,
hence `W ∩ im(E) ⊆ E(W)`. -/
private lemma sl2_image_inter {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (T : SL2Triple M) (W : Submodule ℂ M)
    (hE : ∀ w ∈ W, T.E w ∈ W) (hH : ∀ w ∈ W, T.H w ∈ W) (hF : ∀ w ∈ W, T.F w ∈ W)
    {x : M} (hx : T.E x ∈ W) :
    ∃ w ∈ W, T.E w = T.E x := by
  let TH := homSL2Triple T W hE hH hF
  let P : Submodule ℂ (M →ₗ[ℂ] W) :=
    { carrier := {f | ∃ c : ℂ, ∀ w : W, f (w : M) = c • w}
      zero_mem' := ⟨0, fun w => by simp⟩
      add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, fun w => by simp [h₁ w, h₂ w, add_smul]⟩
      smul_mem' := fun a _ ⟨c, hc⟩ => ⟨a * c, fun w => by simp [hc w, mul_smul]⟩ }
  let V : Submodule ℂ P :=
    { carrier := {f : P | ∀ w : W, f.1 (w : M) = 0}
      zero_mem' := fun w => rfl
      add_mem' := fun {a b} ha hb w => by
        change a.1 (w : M) + b.1 (w : M) = 0
        rw [ha w, hb w, add_zero]
      smul_mem' := fun c {a} ha w => by
        change c • a.1 (w : M) = 0
        rw [ha w, smul_zero] }
  have hPE : ∀ f ∈ P, TH.E f ∈ P := by
    rintro f ⟨c, hc⟩
    refine ⟨0, fun w => ?_⟩
    change (T.restrict W hE hH hF).E (f w) - f (T.E w) = 0 • w
    rw [hc w, hc ⟨T.E w, hE w w.2⟩, map_smul, zero_smul]
    exact sub_self _
  have hPH : ∀ f ∈ P, TH.H f ∈ P := by
    rintro f ⟨c, hc⟩
    refine ⟨0, fun w => ?_⟩
    change (T.restrict W hE hH hF).H (f w) - f (T.H w) = 0 • w
    rw [hc w, hc ⟨T.H w, hH w w.2⟩, map_smul, zero_smul]
    exact sub_self _
  have hPF : ∀ f ∈ P, TH.F f ∈ P := by
    rintro f ⟨c, hc⟩
    refine ⟨0, fun w => ?_⟩
    change (T.restrict W hE hH hF).F (f w) - f (T.F w) = 0 • w
    rw [hc w, hc ⟨T.F w, hF w w.2⟩, map_smul, zero_smul]
    exact sub_self _
  let TP : SL2Triple P := TH.restrict P hPE hPH hPF
  have hE_in_V : ∀ f : P, TP.E f ∈ V := by
    rintro ⟨f, ⟨c, hc⟩⟩ w
    change (T.restrict W hE hH hF).E (f w) - f (T.E w) = 0
    rw [hc w, hc ⟨T.E w, hE w w.2⟩, map_smul]
    exact sub_self _
  have hH_in_V : ∀ f : P, TP.H f ∈ V := by
    rintro ⟨f, ⟨c, hc⟩⟩ w
    change (T.restrict W hE hH hF).H (f w) - f (T.H w) = 0
    rw [hc w, hc ⟨T.H w, hH w w.2⟩, map_smul]
    exact sub_self _
  have hF_in_V : ∀ f : P, TP.F f ∈ V := by
    rintro ⟨f, ⟨c, hc⟩⟩ w
    change (T.restrict W hE hH hF).F (f w) - f (T.F w) = 0
    rw [hc w, hc ⟨T.F w, hF w w.2⟩, map_smul]
    exact sub_self _
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let f₀ : M →ₗ[ℂ] W := Submodule.linearProjOfIsCompl W W' hW'
  have hf₀_mem : f₀ ∈ P := ⟨1, fun w => by
    rw [one_smul]
    exact Submodule.linearProjOfIsCompl_apply_left hW' w⟩
  obtain ⟨v, hvV, hEv, _, _⟩ := sl2_split_trivial_quotient TP V hE_in_V hH_in_V hF_in_V ⟨f₀, hf₀_mem⟩
  let π : M →ₗ[ℂ] W := f₀ - v.1
  have hπ_id : ∀ w : W, π (w : M) = w := fun w => by
    change f₀ (w : M) - v.1 (w : M) = w
    rw [hvV w, sub_zero]
    exact Submodule.linearProjOfIsCompl_apply_left hW' w
  have hπ_E : ∀ y : M, T.E (π y : M) = (π (T.E y) : M) := fun y => by
    have h0 : ((TP.E (⟨f₀, hf₀_mem⟩ - v)).1 : M →ₗ[ℂ] W) y = 0 := by
      rw [hEv]; rfl
    have hsub : (T.restrict W hE hH hF).E (π y) - π (T.E y) = 0 := h0
    have heq := sub_eq_zero.mp hsub
    exact congr_arg Subtype.val heq
  refine ⟨(π x : M), (π x).2, ?_⟩
  rw [hπ_E x]
  have := congr_arg Subtype.val (hπ_id ⟨T.E x, hx⟩)
  exact this

end SL2Rep

/-! ### The 3-dimensional nilpotent `nSub`-module `N` -/

abbrev N3 := Fin 3 → ℂ

private def rhoFun (x : nSub) : Module.End ℂ N3 where
  toFun v := ![0, 0, x.1.1.e * v 0 + x.1.2.e * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

private lemma rhoFun_mul_eq_zero (x y : nSub) : rhoFun x * rhoFun y = 0 := by
  ext v i
  fin_cases i <;> simp [rhoFun]

private def rhoHom : nSub →ₗ⁅ℂ⁆ Module.End ℂ N3 where
  toFun := rhoFun
  map_add' x y := by ext v i; fin_cases i <;> simp [rhoFun] <;> ring
  map_smul' c x := by ext v i; fin_cases i <;> simp [rhoFun] <;> ring
  map_lie' {x y} := by
    have hxy : ⁅x, y⁆ = 0 := by
      apply Subtype.ext
      apply G.ext <;> simp [x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2]
    rw [hxy]
    have h0 : rhoFun 0 = 0 := by ext v i; fin_cases i <;> simp [rhoFun]
    rw [h0]
    change 0 = rhoFun x * rhoFun y - rhoFun y * rhoFun x
    rw [rhoFun_mul_eq_zero, rhoFun_mul_eq_zero, sub_self]

private lemma rhoHom_nilpotent (x : nSub) : IsNilpotent (rhoHom x) :=
  ⟨2, by rw [pow_two]; exact rhoFun_mul_eq_zero x x⟩

end OMA_mo_443843_Proof

open OMA_mo_443843_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main) := by
  intro hmain
  obtain ⟨M, _, _, _, σ, j, p, hpj, heq⟩ :=
    hmain G G_radical_eq_bot nSub nSub_maximal N3 rhoHom rhoHom_nilpotent
  let E₁n : nSub := ⟨E₁, by simp [nSub, E₁, E₀]⟩
  let E₂n : nSub := ⟨E₂, by simp [nSub, E₂, E₀]⟩
  let T : SL2Triple M :=
    { E := σ E₁
      H := σ H₁
      F := σ F₁
      hHE := by
        have h := σ.map_lie H₁ E₁
        have hbr : ⁅H₁, E₁⁆ = (2 : ℂ) • E₁ := by first | (apply SL2.ext <;> simp [H₁, E₁, H₀, E₀]) | (apply G.ext <;> simp [H₁, E₁, H₀, E₀])
        rw [hbr, map_smul] at h
        exact h.symm
      hHF := by
        have h := σ.map_lie H₁ F₁
        have hbr : ⁅H₁, F₁⁆ = (-2 : ℂ) • F₁ := by first | (apply SL2.ext <;> simp [H₁, F₁, H₀, F₀]) | (apply G.ext <;> simp [H₁, F₁, H₀, F₀])
        rw [hbr, map_smul] at h
        exact h.symm
      hEF := by
        have h := σ.map_lie E₁ F₁
        have hbr : ⁅E₁, F₁⁆ = H₁ := by first | (apply SL2.ext <;> simp [E₁, F₁, H₁, E₀, F₀, H₀]) | (apply G.ext <;> simp [E₁, F₁, H₁, E₀, F₀, H₀])
        rw [hbr] at h
        exact h.symm }
  have hcommE : σ E₁ * σ E₂ = σ E₂ * σ E₁ := by
    have h := σ.map_lie E₁ E₂
    have hbr : ⁅E₁, E₂⁆ = 0 := by first | (apply SL2.ext <;> simp [E₁, E₂, E₀]) | (apply G.ext <;> simp [E₁, E₂, E₀])
    rw [hbr, map_zero] at h
    exact sub_eq_zero.mp h.symm
  have hcommH : σ H₁ * σ E₂ = σ E₂ * σ H₁ := by
    have h := σ.map_lie H₁ E₂
    have hbr : ⁅H₁, E₂⁆ = 0 := by first | (apply SL2.ext <;> simp [H₁, E₂, H₀, E₀]) | (apply G.ext <;> simp [H₁, E₂, H₀, E₀])
    rw [hbr, map_zero] at h
    exact sub_eq_zero.mp h.symm
  have hcommF : σ F₁ * σ E₂ = σ E₂ * σ F₁ := by
    have h := σ.map_lie F₁ E₂
    have hbr : ⁅F₁, E₂⁆ = 0 := by first | (apply SL2.ext <;> simp [F₁, E₂, F₀, E₀]) | (apply G.ext <;> simp [F₁, E₂, F₀, E₀])
    rw [hbr, map_zero] at h
    exact sub_eq_zero.mp h.symm
  let W : Submodule ℂ M := LinearMap.range (σ E₂)
  have hWE : ∀ w ∈ W, T.E w ∈ W := by
    rintro _ ⟨u, rfl⟩
    refine ⟨σ E₁ u, ?_⟩
    exact (LinearMap.congr_fun hcommE u).symm
  have hWH : ∀ w ∈ W, T.H w ∈ W := by
    rintro _ ⟨u, rfl⟩
    refine ⟨σ H₁ u, ?_⟩
    exact (LinearMap.congr_fun hcommH u).symm
  have hWF : ∀ w ∈ W, T.F w ∈ W := by
    rintro _ ⟨u, rfl⟩
    refine ⟨σ F₁ u, ?_⟩
    exact (LinearMap.congr_fun hcommF u).symm
  let v₀ : N3 := ![1, 0, 0]
  let v₁ : N3 := ![0, 1, 0]
  let v₂ : N3 := ![0, 0, 1]
  have h1 : σ E₁ (j v₀) = j v₂ := by
    have h := LinearMap.congr_fun (heq E₁n).1 v₀
    simp only [LinearMap.comp_apply] at h
    rw [h]
    congr 1
    ext i; fin_cases i <;> simp [rhoHom, rhoFun, E₁n, E₁, E₀, v₀, v₂]
  have h2 : σ E₂ (j v₁) = j v₂ := by
    have h := LinearMap.congr_fun (heq E₂n).1 v₁
    simp only [LinearMap.comp_apply] at h
    rw [h]
    congr 1
    ext i; fin_cases i <;> simp [rhoHom, rhoFun, E₂n, E₂, E₀, v₁, v₂]
  have hmemW : T.E (j v₀) ∈ W := ⟨j v₁, by change σ E₂ (j v₁) = σ E₁ (j v₀); rw [h1, h2]⟩
  obtain ⟨w, ⟨u, rfl⟩, hw⟩ := sl2_image_inter T W hWE hWH hWF hmemW
  have hEq : σ E₁ (σ E₂ u) = j v₂ := by
    change T.E (σ E₂ u) = j v₂
    rw [hw]
    exact h1
  have hpv₂ : p (j v₂) = v₂ := LinearMap.congr_fun hpj v₂
  have hp1 := LinearMap.congr_fun (heq E₁n).2 (σ E₂ u)
  have hp2 := LinearMap.congr_fun (heq E₂n).2 u
  simp only [LinearMap.comp_apply] at hp1 hp2
  have hzero : v₂ = 0 := by
    calc v₂ = p (j v₂) := hpv₂.symm
      _ = p (σ E₁ (σ E₂ u)) := by rw [hEq]
      _ = rhoHom E₁n (p (σ E₂ u)) := hp1
      _ = rhoHom E₁n (rhoHom E₂n (p u)) := by rw [hp2]
      _ = (rhoFun E₁n * rhoFun E₂n) (p u) := rfl
      _ = 0 := by rw [rhoFun_mul_eq_zero]; rfl
  have h10 : (1 : ℂ) = 0 := by
    have := congr_fun hzero 2
    simpa [v₂] using this
  exact one_ne_zero h10
