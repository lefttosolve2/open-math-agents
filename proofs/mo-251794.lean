import OMAStatements.S_mo_251794
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-251794`: Projective norm of `a * m` can be strictly smaller than the twisted infimum

Let `Y := ℓ¹(ℂ³)`, `V := {z ∈ Y | z₀ + z₁ + z₂ = 0}`, and `W := {w ∈ Y | w₀ - w₁ = w₂}`.
Equip `A := ℂ × Y × V` with the nilpotent Banach algebra product
`(λ₁, y₁, v₁) * (λ₂, y₂, v₂) = (0, λ₁ • v₂, 0)` and `B := W` with zero multiplication.
With `a = (1, 0, 0) ∈ A`, the element `m = (0, 0, v₁) ⊗ u₁ + (0, 0, v₂) ⊗ u₂` where
`v₁ = (1, 0, -1)`, `v₂ = (0, 1, -1)`, `u₁ = (2, -1, 3)`, `u₂ = (-1, 2, -3)` satisfies
`a * m = (0, e₀, 0) ⊗ u₁ + (0, e₁, 0) ⊗ u₂ + (0, e₂, 0) ⊗ (-u₁ - u₂)`, giving
`projNorm (fun n => a * x n) y ≤ 1 * 6 + 1 * 6 + 1 * 2 = 14`.
On the other hand, the bounded bilinear functional `Φ ((λ, y, v), w) = 4 * (v₀ w₀ + v₁ w₁)`
satisfies `‖Φ c d‖ ≤ ‖a * c‖ * ‖d‖` for all `c ∈ A, d ∈ B` and `Φ(m) = 16`, so
`16 ≤ twisted a x y`.
-/

open OMA.S_mo_251794

private abbrev Y := PiLp 1 (fun _ : Fin 3 => ℂ)

private def mkY (z₀ z₁ z₂ : ℂ) : Y :=
  WithLp.toLp 1 (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => z₀
    | ⟨1, _⟩ => z₁
    | ⟨2, _⟩ => z₂)

private lemma norm_mkY (z₀ z₁ z₂ : ℂ) : ‖mkY z₀ z₁ z₂‖ = ‖z₀‖ + ‖z₁‖ + ‖z₂‖ := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
  rfl

private def V : Submodule ℂ Y where
  carrier := {z : Y | z 0 + z 1 + z 2 = 0}
  add_mem' := fun {x y} hx hy => by
    change (x + y) 0 + (x + y) 1 + (x + y) 2 = 0
    change x 0 + x 1 + x 2 = 0 at hx
    change y 0 + y 1 + y 2 = 0 at hy
    simp only [PiLp.add_apply]
    linear_combination hx + hy
  zero_mem' := by
    change (0 : Y) 0 + (0 : Y) 1 + (0 : Y) 2 = 0
    simp only [PiLp.zero_apply, add_zero]
  smul_mem' := fun c {x} hx => by
    change (c • x) 0 + (c • x) 1 + (c • x) 2 = 0
    change x 0 + x 1 + x 2 = 0 at hx
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination c * hx

private def W : Submodule ℂ Y where
  carrier := {w : Y | w 0 - w 1 = w 2}
  add_mem' := fun {x y} hx hy => by
    change (x + y) 0 - (x + y) 1 = (x + y) 2
    change x 0 - x 1 = x 2 at hx
    change y 0 - y 1 = y 2 at hy
    simp only [PiLp.add_apply]
    linear_combination hx + hy
  zero_mem' := by
    change (0 : Y) 0 - (0 : Y) 1 = (0 : Y) 2
    simp only [PiLp.zero_apply, sub_zero]
  smul_mem' := fun c {x} hx => by
    change (c • x) 0 - (c • x) 1 = (c • x) 2
    change x 0 - x 1 = x 2 at hx
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination c * hx

private lemma key_bound (v : ↥V) (w : ↥W) :
    ‖(4 : ℂ) * (v.1 0 * w.1 0 + v.1 1 * w.1 1)‖ ≤ ‖v.1‖ * ‖w.1‖ := by
  have hv : v.1 0 + v.1 1 + v.1 2 = 0 := v.2
  have hw : w.1 0 - w.1 1 = w.1 2 := w.2
  set v₀ := v.1 0
  set v₁ := v.1 1
  set v₂ := v.1 2
  set w₀ := w.1 0
  set w₁ := w.1 1
  set w₂ := w.1 2
  set a := ‖v₀‖
  set b := ‖v₁‖
  set c := ‖v₂‖
  set p := ‖w₀‖
  set q := ‖w₁‖
  set r := ‖w₂‖
  set M := ‖v₀ * w₀ + v₁ * w₁‖
  have hnv : ‖v.1‖ = a + b + c := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
  have hnw : ‖w.1‖ = p + q + r := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
  rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, hnv, hnw]
  have hM1 : M ≤ a * p + b * q := by
    calc M ≤ ‖v₀ * w₀‖ + ‖v₁ * w₁‖ := norm_add_le _ _
      _ = a * p + b * q := by simp only [norm_mul, a, b, p, q]
  have hM2 : M ≤ b * r + c * p := by
    have eq2 : v₀ * w₀ + v₁ * w₁ = -(v₁ * w₂ + v₂ * w₀) := by
      linear_combination w₀ * hv - v₁ * hw
    calc M = ‖v₁ * w₂ + v₂ * w₀‖ := by rw [show M = ‖v₀ * w₀ + v₁ * w₁‖ from rfl, eq2, norm_neg]
      _ ≤ ‖v₁ * w₂‖ + ‖v₂ * w₀‖ := norm_add_le _ _
      _ = b * r + c * p := by simp only [norm_mul, b, r, c, p]
  have hM3 : M ≤ c * q + a * r := by
    have eq3 : v₀ * w₀ + v₁ * w₁ = v₀ * w₂ - v₂ * w₁ := by
      linear_combination w₁ * hv + v₀ * hw
    calc M = ‖v₀ * w₂ - v₂ * w₁‖ := by rw [show M = ‖v₀ * w₀ + v₁ * w₁‖ from rfl, eq3]
      _ ≤ ‖v₀ * w₂‖ + ‖v₂ * w₁‖ := norm_sub_le _ _
      _ = c * q + a * r := by simp only [norm_mul, a, r, c, q]; ring
  have ha : a ≤ b + c := by
    have eq : v₀ = -(v₁ + v₂) := by linear_combination hv
    calc a = ‖v₁ + v₂‖ := by rw [show a = ‖v₀‖ from rfl, eq, norm_neg]
      _ ≤ b + c := norm_add_le v₁ v₂
  have hb : b ≤ c + a := by
    have eq : v₁ = -(v₂ + v₀) := by linear_combination hv
    calc b = ‖v₂ + v₀‖ := by rw [show b = ‖v₁‖ from rfl, eq, norm_neg]
      _ ≤ c + a := norm_add_le v₂ v₀
  have hc : c ≤ a + b := by
    have eq : v₂ = -(v₀ + v₁) := by linear_combination hv
    calc c = ‖v₀ + v₁‖ := by rw [show c = ‖v₂‖ from rfl, eq, norm_neg]
      _ ≤ a + b := norm_add_le v₀ v₁
  have hp : p ≤ q + r := by
    have eq : w₀ = w₁ + w₂ := by linear_combination hw
    calc p = ‖w₁ + w₂‖ := by rw [show p = ‖w₀‖ from rfl, eq]
      _ ≤ q + r := norm_add_le w₁ w₂
  have hq : q ≤ r + p := by
    have eq : w₁ = w₀ - w₂ := by linear_combination -hw
    have hle : q ≤ p + r := by
      calc q = ‖w₀ - w₂‖ := by rw [show q = ‖w₁‖ from rfl, eq]
        _ ≤ p + r := norm_sub_le w₀ w₂
    linarith
  have hr : r ≤ p + q := by
    have eq : w₂ = w₀ - w₁ := by linear_combination -hw
    calc r = ‖w₀ - w₁‖ := by rw [show r = ‖w₂‖ from rfl, eq]
      _ ≤ p + q := norm_sub_le w₀ w₁
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have hr0 : 0 ≤ r := norm_nonneg _
  by_cases hpqr : p + q + r = 0
  · have hpz : p = 0 := by linarith
    have hqz : q = 0 := by linarith
    rw [hpz, hqz] at hM1
    nlinarith
  · have hpos : 0 < p + q + r := by
      have : 0 ≤ p + q + r := by linarith
      exact lt_of_le_of_ne this (Ne.symm hpqr)
    have hid : (a + b + c) * (p + q + r) ^ 2 -
        4 * (r * (a * p + b * q) + q * (b * r + c * p) + p * (c * q + a * r)) =
        (b + c - a) * (p + r - q) ^ 2 + (c + a - b) * (q + r - p) ^ 2 +
        (a + b - c) * (p + q - r) ^ 2 := by ring
    have h1 : 0 ≤ (b + c - a) * (p + r - q) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (c + a - b) * (q + r - p) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ (a + b - c) * (p + q - r) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h4 : 4 * M * (p + q + r) ≤ (a + b + c) * (p + q + r) * (p + q + r) := by nlinarith
    exact le_of_mul_le_mul_right h4 hpos

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251794.main) := by
  intro hmain
  have hV_closed : IsClosed (V : Set Y) :=
    isClosed_eq
      (((PiLp.continuous_apply 1 (fun _ : Fin 3 => ℂ) 0).add
        (PiLp.continuous_apply 1 (fun _ : Fin 3 => ℂ) 1)).add
        (PiLp.continuous_apply 1 (fun _ : Fin 3 => ℂ) 2))
      continuous_const
  have hW_closed : IsClosed (W : Set Y) :=
    isClosed_eq
      ((PiLp.continuous_apply 1 (fun _ : Fin 3 => ℂ) 0).sub
        (PiLp.continuous_apply 1 (fun _ : Fin 3 => ℂ) 1))
      (PiLp.continuous_apply 1 (fun _ : Fin 3 => ℂ) 2)
  have : CompleteSpace ↥V := hV_closed.isComplete.completeSpace_coe
  have : CompleteSpace ↥W := hW_closed.isComplete.completeSpace_coe
  let A := ℂ × Y × ↥V
  let B := ↥W
  have hnorm0 : ∀ z : Y, ‖((0 : ℂ), z, (0 : ↥V))‖ = ‖z‖ := fun z => by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
      max_eq_left (norm_nonneg z), max_eq_right (norm_nonneg z)]
  have hnorm_v : ∀ p : A, ‖p.2.2.1‖ ≤ ‖p‖ := fun p => by
    change ‖p.2.2‖ ≤ ‖p‖
    calc ‖p.2.2‖ ≤ max ‖p.2.1‖ ‖p.2.2‖ := le_max_right _ _
      _ = ‖p.2‖ := (Prod.norm_def _).symm
      _ ≤ max ‖p.1‖ ‖p.2‖ := le_max_right _ _
      _ = ‖p‖ := (Prod.norm_def _).symm
  let instNA : NormedAddCommGroup A := inferInstance
  let instNB : NormedAddCommGroup B := inferInstance
  let instRingA : NonUnitalNormedRing A :=
    { instNA with
      mul := fun p q => ((0 : ℂ), p.1 • q.2.2.1, (0 : ↥V))
      left_distrib := fun p q r =>
        Prod.ext (add_zero 0).symm (Prod.ext (smul_add p.1 q.2.2.1 r.2.2.1) (add_zero 0).symm)
      right_distrib := fun p q r =>
        Prod.ext (add_zero 0).symm (Prod.ext (add_smul p.1 q.1 r.2.2.1) (add_zero 0).symm)
      zero_mul := fun p =>
        Prod.ext rfl (Prod.ext (zero_smul ℂ p.2.2.1) rfl)
      mul_zero := fun p =>
        Prod.ext rfl (Prod.ext (smul_zero p.1) rfl)
      mul_assoc := fun p q r =>
        Prod.ext rfl (Prod.ext (by change (0 : ℂ) • r.2.2.1 = p.1 • (0 : Y); rw [zero_smul, smul_zero]) rfl)
      norm_mul_le := fun p q => by
        change ‖((0 : ℂ), p.1 • q.2.2.1, (0 : ↥V))‖ ≤ ‖p‖ * ‖q‖
        rw [hnorm0, norm_smul]
        have h1 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        exact mul_le_mul h1 (hnorm_v q) (norm_nonneg _) (norm_nonneg _) }
  let instRingB : NonUnitalNormedRing B :=
    { instNB with
      mul := fun _ _ => 0
      left_distrib := fun _ _ _ => (add_zero 0).symm
      right_distrib := fun _ _ _ => (add_zero 0).symm
      zero_mul := fun _ => rfl
      mul_zero := fun _ => rfl
      mul_assoc := fun _ _ _ => rfl
      norm_mul_le := fun u v => by
        change ‖(0 : B)‖ ≤ ‖u‖ * ‖v‖
        rw [norm_zero]
        exact mul_nonneg (norm_nonneg u) (norm_nonneg v) }
  have : IsScalarTower ℂ A A :=
    ⟨fun c p q =>
      Prod.ext (smul_zero c).symm (Prod.ext (mul_smul c p.1 q.2.2.1) (smul_zero c).symm)⟩
  have : SMulCommClass ℂ A A :=
    ⟨fun c p q =>
      Prod.ext (smul_zero c) (Prod.ext (smul_comm c p.1 q.2.2.1) (smul_zero c))⟩
  have : IsScalarTower ℂ B B := ⟨fun c _ _ => (smul_zero c).symm⟩
  have : SMulCommClass ℂ B B := ⟨fun c _ _ => smul_zero c⟩
  let a : A := (1, 0, 0)
  let e₀ : Y := mkY 1 0 0
  let e₁ : Y := mkY 0 1 0
  let e₂ : Y := mkY 0 0 1
  let v₁ : ↥V := ⟨mkY 1 0 (-1), by change (1 : ℂ) + 0 + (-1) = 0; ring⟩
  let v₂ : ↥V := ⟨mkY 0 1 (-1), by change (0 : ℂ) + 1 + (-1) = 0; ring⟩
  let u₁ : B := ⟨mkY 2 (-1) 3, by change (2 : ℂ) - (-1) = 3; ring⟩
  let u₂ : B := ⟨mkY (-1) 2 (-3), by change (-1 : ℂ) - 2 = -3; ring⟩
  let u₃ : B := ⟨mkY (-1) (-1) 0, by change (-1 : ℂ) - (-1) = 0; ring⟩
  let x : ℕ → A := fun n =>
    match n with
    | 0 => (0, 0, v₁)
    | 1 => (0, 0, v₂)
    | _ + 2 => 0
  let y : ℕ → B := fun n =>
    match n with
    | 0 => u₁
    | 1 => u₂
    | _ + 2 => 0
  let c₀ : ℕ → A := fun n =>
    match n with
    | 0 => (0, e₀, 0)
    | 1 => (0, e₁, 0)
    | 2 => (0, e₂, 0)
    | _ + 3 => 0
  let d₀ : ℕ → B := fun n =>
    match n with
    | 0 => u₁
    | 1 => u₂
    | 2 => u₃
    | _ + 3 => 0
  have hrep_xy : IsRep x y := by
    apply summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ))
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    match n with
    | 0 => exact absurd rfl hn.1
    | 1 => exact absurd rfl hn.2
    | _ + 2 => simp only [x, y, norm_zero, mul_zero]
  have heq := hmain A B a x y hrep_xy
  have hax_eq : ∀ p : A, a * p = ((0 : ℂ), p.2.2.1, (0 : ↥V)) := fun p =>
    Prod.ext rfl (Prod.ext (one_smul ℂ p.2.2.1) rfl)
  have hax0 : a * x 0 = ((0 : ℂ), e₀, (0 : ↥V)) - ((0 : ℂ), e₂, (0 : ↥V)) := by
    rw [hax_eq]
    refine Prod.ext (sub_self (0 : ℂ)).symm (Prod.ext ?_ (sub_self (0 : ↥V)).symm)
    apply PiLp.ext
    rintro ⟨_ | _ | _ | k, hk⟩
    · simp only [Prod.snd_sub, Prod.fst_sub, PiLp.sub_apply]; change (1 : ℂ) = 1 - 0; ring
    · simp only [Prod.snd_sub, Prod.fst_sub, PiLp.sub_apply]; change (0 : ℂ) = 0 - 0; ring
    · simp only [Prod.snd_sub, Prod.fst_sub, PiLp.sub_apply]; change (-1 : ℂ) = 0 - 1; ring
    · omega
  have hax1 : a * x 1 = ((0 : ℂ), e₁, (0 : ↥V)) - ((0 : ℂ), e₂, (0 : ↥V)) := by
    rw [hax_eq]
    refine Prod.ext (sub_self (0 : ℂ)).symm (Prod.ext ?_ (sub_self (0 : ↥V)).symm)
    apply PiLp.ext
    rintro ⟨_ | _ | _ | k, hk⟩
    · simp only [Prod.snd_sub, Prod.fst_sub, PiLp.sub_apply]; change (0 : ℂ) = 0 - 0; ring
    · simp only [Prod.snd_sub, Prod.fst_sub, PiLp.sub_apply]; change (1 : ℂ) = 1 - 0; ring
    · simp only [Prod.snd_sub, Prod.fst_sub, PiLp.sub_apply]; change (-1 : ℂ) = 0 - 1; ring
    · omega
  have hu3 : u₃ = -u₁ - u₂ := by
    apply Subtype.ext
    apply PiLp.ext
    rintro ⟨_ | _ | _ | k, hk⟩
    · change (-1 : ℂ) = -2 - (-1); ring
    · change (-1 : ℂ) = -(-1) - 2; ring
    · change (0 : ℂ) = -3 - (-3); ring
    · omega
  have hrep_0 : IsRep c₀ d₀ := by
    apply summable_of_ne_finset_zero (s := ({0, 1, 2} : Finset ℕ))
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    match n with
    | 0 => exact absurd rfl hn.1
    | 1 => exact absurd rfl hn.2.1
    | 2 => exact absurd rfl hn.2.2
    | _ + 3 => simp only [c₀, d₀, norm_zero, mul_zero]
  have hsame_0 : SameTensor c₀ d₀ (fun n => a * x n) y := by
    intro β
    have hL : ∑' n, β (c₀ n) (d₀ n) =
        β ((0 : ℂ), e₀, (0 : ↥V)) u₁ + β ((0 : ℂ), e₁, (0 : ↥V)) u₂ +
          β ((0 : ℂ), e₂, (0 : ↥V)) u₃ := by
      rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
      · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        change β ((0 : ℂ), e₀, (0 : ↥V)) u₁ +
            (β ((0 : ℂ), e₁, (0 : ↥V)) u₂ + β ((0 : ℂ), e₂, (0 : ↥V)) u₃) = _
        ring
      · intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        match n with
        | 0 => exact absurd rfl hn.1
        | 1 => exact absurd rfl hn.2.1
        | 2 => exact absurd rfl hn.2.2
        | _ + 3 => simp only [c₀, map_zero, zero_apply]
    have hR : ∑' n, β (a * x n) (y n) = β (a * x 0) u₁ + β (a * x 1) u₂ := by
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
      · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      · intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        match n with
        | 0 => exact absurd rfl hn.1
        | 1 => exact absurd rfl hn.2
        | _ + 2 => simp only [x, mul_zero, map_zero, zero_apply]
    rw [hL, hR, hax0, hax1, hu3]
    simp only [map_sub, map_neg, sub_apply]
    ring
  have hsum_0 : ∑' n, ‖c₀ n‖ * ‖d₀ n‖ = (14 : ℝ) := by
    rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have he0 : ‖c₀ 0‖ = 1 := by
        change ‖((0 : ℂ), e₀, (0 : ↥V))‖ = 1
        rw [hnorm0, norm_mkY]; norm_num
      have he1 : ‖c₀ 1‖ = 1 := by
        change ‖((0 : ℂ), e₁, (0 : ↥V))‖ = 1
        rw [hnorm0, norm_mkY]; norm_num
      have he2 : ‖c₀ 2‖ = 1 := by
        change ‖((0 : ℂ), e₂, (0 : ↥V))‖ = 1
        rw [hnorm0, norm_mkY]; norm_num
      have hu1n : ‖d₀ 0‖ = 6 := by
        change ‖u₁.1‖ = 6
        rw [norm_mkY]; simp only [norm_neg]; norm_num
      have hu2n : ‖d₀ 1‖ = 6 := by
        change ‖u₂.1‖ = 6
        rw [norm_mkY]; simp only [norm_neg]; norm_num
      have hu3n : ‖d₀ 2‖ = 2 := by
        change ‖u₃.1‖ = 2
        rw [norm_mkY]; simp only [norm_neg]; norm_num
      rw [he0, he1, he2, hu1n, hu2n, hu3n]
      norm_num
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      match n with
      | 0 => exact absurd rfl hn.1
      | 1 => exact absurd rfl hn.2.1
      | 2 => exact absurd rfl hn.2.2
      | _ + 3 => simp only [c₀, d₀, norm_zero, mul_zero]
  have hproj_le : projNorm (fun n => a * x n) y ≤ 14 := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨c, d, _, _, rfl⟩
      exact tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · exact ⟨c₀, d₀, hrep_0, hsame_0, hsum_0.symm⟩
  let Φ₀ : A →ₗ[ℂ] B →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun p q => (4 : ℂ) * (p.2.2.1 0 * q.1 0 + p.2.2.1 1 * q.1 1))
      (fun p₁ p₂ q => by
        change (4 : ℂ) * ((p₁.2.2.1 + p₂.2.2.1) 0 * q.1 0 + (p₁.2.2.1 + p₂.2.2.1) 1 * q.1 1) = _
        simp only [PiLp.add_apply]; ring)
      (fun c p q => by
        change (4 : ℂ) * ((c • p.2.2.1) 0 * q.1 0 + (c • p.2.2.1) 1 * q.1 1) = _
        simp only [PiLp.smul_apply, smul_eq_mul]; ring)
      (fun p q₁ q₂ => by
        change (4 : ℂ) * (p.2.2.1 0 * (q₁.1 + q₂.1) 0 + p.2.2.1 1 * (q₁.1 + q₂.1) 1) = _
        simp only [PiLp.add_apply]; ring)
      (fun c p q => by
        change (4 : ℂ) * (p.2.2.1 0 * (c • q.1) 0 + p.2.2.1 1 * (c • q.1) 1) = _
        simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  let Φ : A →L[ℂ] B →L[ℂ] ℂ :=
    Φ₀.mkContinuous₂ 1 (fun p q => by
      rw [one_mul]
      calc ‖Φ₀ p q‖ ≤ ‖p.2.2.1‖ * ‖q.1‖ := key_bound p.2.2 q
        _ ≤ ‖p‖ * ‖q‖ := mul_le_mul_of_nonneg_right (hnorm_v p) (norm_nonneg q))
  have hPhi_xy : ∑' n, Φ (x n) (y n) = (16 : ℂ) := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      change (4 : ℂ) * ((1 : ℂ) * 2 + 0 * (-1)) + (4 : ℂ) * ((0 : ℂ) * (-1) + 1 * 2) = 16
      ring
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      match n with
      | 0 => exact absurd rfl hn.1
      | 1 => exact absurd rfl hn.2
      | _ + 2 => simp only [x, map_zero, zero_apply]
  have htwisted_ge : (16 : ℝ) ≤ twisted a x y := by
    apply le_csInf
    · exact ⟨∑' n, ‖a * x n‖ * ‖y n‖, x, y, hrep_xy, fun _ => rfl, rfl⟩
    · rintro r ⟨c, d, hrep, hsame, rfl⟩
      have hsumm_ac : Summable (fun n => ‖a * c n‖ * ‖d n‖) :=
        Summable.of_nonneg_of_le
          (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (fun n => by
            calc ‖a * c n‖ * ‖d n‖ ≤ (‖a‖ * ‖c n‖) * ‖d n‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le a (c n)) (norm_nonneg _)
              _ = ‖a‖ * (‖c n‖ * ‖d n‖) := mul_assoc _ _ _)
          (hrep.mul_left ‖a‖)
      have hPhi_le : ∀ n, ‖Φ (c n) (d n)‖ ≤ ‖a * c n‖ * ‖d n‖ := fun n => by
        rw [hax_eq, hnorm0]
        exact key_bound (c n).2.2 (d n)
      have hsumm_Phi : Summable (fun n => ‖Φ (c n) (d n)‖) :=
        Summable.of_nonneg_of_le (fun n => norm_nonneg _) hPhi_le hsumm_ac
      have hPhi_cd : ∑' n, Φ (c n) (d n) = (16 : ℂ) := (hsame Φ).trans hPhi_xy
      calc (16 : ℝ) = ‖(16 : ℂ)‖ := by norm_num
        _ = ‖∑' n, Φ (c n) (d n)‖ := by rw [hPhi_cd]
        _ ≤ ∑' n, ‖Φ (c n) (d n)‖ := norm_tsum_le_tsum_norm hsumm_Phi
        _ ≤ ∑' n, ‖a * c n‖ * ‖d n‖ := hsumm_Phi.tsum_le_tsum hPhi_le hsumm_ac
  linarith
