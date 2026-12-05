import OMAStatements.S_mo_288103

namespace OMA.S_mo_288103.Disproof

open scoped RealInnerProductSpace

private abbrev E3 : Type := OMA.S_mo_288103.E 3

private noncomputable def mkE3 (x0 x1 x2 x3 : ℝ) : E3 :=
  WithLp.toLp 2 ![x0, x1, x2, x3]

private lemma mkE3_zero (x0 x1 x2 x3 : ℝ) : mkE3 x0 x1 x2 x3 0 = x0 := rfl

private lemma mkE3_one (x0 x1 x2 x3 : ℝ) : mkE3 x0 x1 x2 x3 1 = x1 := rfl

private lemma mkE3_two (x0 x1 x2 x3 : ℝ) : mkE3 x0 x1 x2 x3 2 = x2 := rfl

private lemma mkE3_three (x0 x1 x2 x3 : ℝ) : mkE3 x0 x1 x2 x3 3 = x3 := rfl

private lemma sum_fin4 (f : Fin (3 + 1) → ℝ) :
    (∑ i : Fin (3 + 1), f i) = f 0 + f 1 + f 2 + f 3 := by
  simpa using Fin.sum_univ_four (f := f)

private lemma E3_norm_sq (v : E3) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_fin4]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma E3_inner (u v : E3) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply, sum_fin4]
  simp only [RCLike.inner_apply, conj_trivial]
  change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 + v 3 * u 3 = _
  ring

private noncomputable def rotFun (α β : ℝ) (v : E3) : E3 :=
  mkE3
    (Real.cos α * v 0 - Real.sin α * v 1)
    (Real.sin α * v 0 + Real.cos α * v 1)
    (Real.cos β * v 2 - Real.sin β * v 3)
    (Real.sin β * v 2 + Real.cos β * v 3)

private lemma rotFun_zero_coord (α β : ℝ) (v : E3) :
    rotFun α β v 0 = Real.cos α * v 0 - Real.sin α * v 1 := rfl

private lemma rotFun_one_coord (α β : ℝ) (v : E3) :
    rotFun α β v 1 = Real.sin α * v 0 + Real.cos α * v 1 := rfl

private lemma rotFun_two_coord (α β : ℝ) (v : E3) :
    rotFun α β v 2 = Real.cos β * v 2 - Real.sin β * v 3 := rfl

private lemma rotFun_three_coord (α β : ℝ) (v : E3) :
    rotFun α β v 3 = Real.sin β * v 2 + Real.cos β * v 3 := rfl

private lemma rotFun_add_angle (α₁ β₁ α₂ β₂ : ℝ) (v : E3) :
    rotFun α₁ β₁ (rotFun α₂ β₂ v) = rotFun (α₁ + α₂) (β₁ + β₂) v := by
  ext i
  fin_cases i <;>
    simp [rotFun, mkE3, Real.cos_add, Real.sin_add] <;> ring

private lemma rotFun_zero (v : E3) : rotFun 0 0 v = v := by
  ext i
  fin_cases i <;> simp [rotFun, mkE3]

private lemma rotFun_norm (α β : ℝ) (v : E3) : ‖rotFun α β v‖ = ‖v‖ := by
  have hsq : ‖rotFun α β v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [E3_norm_sq, E3_norm_sq]
    rw [rotFun_zero_coord, rotFun_one_coord, rotFun_two_coord, rotFun_three_coord]
    have hα : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hβ : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hα + (v 2 ^ 2 + v 3 ^ 2) * hβ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def rotIso (α β : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotFun α β
  invFun := rotFun (-α) (-β)
  left_inv v := by rw [rotFun_add_angle, neg_add_cancel, neg_add_cancel, rotFun_zero]
  right_inv v := by rw [rotFun_add_angle, add_neg_cancel, add_neg_cancel, rotFun_zero]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [rotFun, mkE3] <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [rotFun, mkE3] <;> ring
  norm_map' := rotFun_norm α β

private lemma rotIso_apply (α β : ℝ) (v : E3) : rotIso α β v = rotFun α β v := rfl

private lemma rotIso_mul (α₁ β₁ α₂ β₂ : ℝ) :
    rotIso α₁ β₁ * rotIso α₂ β₂ = rotIso (α₁ + α₂) (β₁ + β₂) := by
  ext v i
  exact congrArg (fun x : E3 => x i) (rotFun_add_angle α₁ β₁ α₂ β₂ v)

private lemma rotIso_zero : rotIso 0 0 = 1 := by
  ext v i
  exact congrArg (fun x : E3 => x i) (rotFun_zero v)

private noncomputable def θ : ℝ := 2 * Real.pi / 5

private noncomputable def R : E3 ≃ₗᵢ[ℝ] E3 := rotIso θ (2 * θ)

private lemma R_pow (k : ℕ) : R ^ k = rotIso ((k : ℝ) * θ) ((k : ℝ) * (2 * θ)) := by
  induction k with
  | zero => simp [rotIso_zero]
  | succ k ih =>
    rw [pow_succ, ih, R, rotIso_mul]
    push_cast
    ring_nf

private lemma R_pow_five : R ^ 5 = 1 := by
  rw [R_pow]
  ext v i
  have h1 : (5 : ℝ) * θ = 2 * Real.pi := by simp [θ]; ring
  have h2 : (5 : ℝ) * (2 * θ) = 4 * Real.pi := by simp [θ]; ring
  have h4c : Real.cos (4 * Real.pi) = 1 := by
    rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring, Real.cos_two_mul, Real.cos_two_pi]
    ring
  have h4s : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring, Real.sin_two_mul, Real.sin_two_pi]
    ring
  fin_cases i <;> simp [rotIso_apply, rotFun, mkE3, h1, h2, h4c, h4s]

private noncomputable def Γ : Subgroup (E3 ≃ₗᵢ[ℝ] E3) := Subgroup.zpowers R

private lemma mem_Γ_iff_fin (g : E3 ≃ₗᵢ[ℝ] E3) : g ∈ Γ ↔ ∃ k : Fin 5, g = R ^ (k : ℕ) := by
  constructor
  · rintro ⟨z, rfl⟩
    let q : ℤ := z / 5
    let r : ℕ := (z % 5).toNat
    have hr_lt : r < 5 := by dsimp [r]; omega
    have hz : z = 5 * q + (r : ℤ) := by dsimp [q, r]; omega
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    dsimp only
    rw [hz, zpow_add, zpow_mul, show R ^ (5 : ℤ) = R ^ (5 : ℕ) by norm_cast,
      R_pow_five, one_zpow, one_mul, zpow_natCast]
  · rintro ⟨k, rfl⟩
    exact Γ.pow_mem (Subgroup.mem_zpowers R) (k : ℕ)

private lemma Γ_finite : (Γ : Set (E3 ≃ₗᵢ[ℝ] E3)).Finite := by
  have hsub : (Γ : Set (E3 ≃ₗᵢ[ℝ] E3)) ⊆ Set.range (fun k : Fin 5 => R ^ (k : ℕ)) := by
    intro g hg
    obtain ⟨k, hk⟩ := (mem_Γ_iff_fin g).mp hg
    exact ⟨k, hk.symm⟩
  exact (Set.finite_range _).subset hsub

private lemma cos_θ_lt_one : Real.cos θ < 1 := by
  have hpos : 0 < θ := by simp [θ]; positivity
  have hlt : θ < Real.pi := by simp [θ]; linarith [Real.pi_pos]
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos

private lemma cos_two_θ_lt_one : Real.cos (2 * θ) < 1 := by
  have hpos : 0 < 2 * θ := by simp [θ]; positivity
  have hlt : 2 * θ < Real.pi := by simp [θ]; linarith [Real.pi_pos]
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos

private lemma R_ne_one : R ≠ 1 := by
  intro hR
  have h0 : (R (mkE3 1 0 0 0)) 0 = ((1 : E3 ≃ₗᵢ[ℝ] E3) (mkE3 1 0 0 0)) 0 :=
    congrArg (fun f : E3 ≃ₗᵢ[ℝ] E3 => (f (mkE3 1 0 0 0)) 0) hR
  change (rotFun θ (2 * θ) (mkE3 1 0 0 0)) 0 = mkE3 1 0 0 0 0 at h0
  rw [rotFun_zero_coord, mkE3_zero, mkE3_one] at h0
  linarith [cos_θ_lt_one]

private lemma Γ_ne_bot : Γ ≠ ⊥ := by
  intro hbot
  have hmem : R ∈ Γ := Subgroup.mem_zpowers R
  rw [hbot, Subgroup.mem_bot] at hmem
  exact R_ne_one hmem

private lemma cos_k_θ (k : Fin 5) (hk : k ≠ 0) :
    (Real.cos ((k : ℝ) * θ) = Real.cos θ ∧ Real.cos ((k : ℝ) * (2 * θ)) = Real.cos (2 * θ)) ∨
    (Real.cos ((k : ℝ) * θ) = Real.cos (2 * θ) ∧ Real.cos ((k : ℝ) * (2 * θ)) = Real.cos θ) := by
  rcases k with ⟨k, hklt⟩
  have hk0 : k ≠ 0 := fun h => hk (Fin.ext h)
  interval_cases k
  · exact absurd rfl hk0
  · left
    simp
  · right
    have h1 : ((2 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
    have h2 : ((2 : ℕ) : ℝ) * (2 * θ) = 2 * Real.pi - θ := by simp [θ]; ring
    rw [h1, h2, Real.cos_two_pi_sub]
    exact ⟨rfl, rfl⟩
  · right
    have h1 : ((3 : ℕ) : ℝ) * θ = 2 * Real.pi - 2 * θ := by simp [θ]; ring
    have h2 : ((3 : ℕ) : ℝ) * (2 * θ) = θ + 2 * Real.pi := by simp [θ]; ring
    rw [h1, h2, Real.cos_two_pi_sub, Real.cos_add_two_pi]
    exact ⟨rfl, rfl⟩
  · left
    have h1 : ((4 : ℕ) : ℝ) * θ = 2 * Real.pi - θ := by simp [θ]; ring
    have h2 : ((4 : ℕ) : ℝ) * (2 * θ) = (2 * Real.pi - 2 * θ) + 2 * Real.pi := by simp [θ]; ring
    rw [h1, h2, Real.cos_add_two_pi, Real.cos_two_pi_sub, Real.cos_two_pi_sub]
    exact ⟨rfl, rfl⟩

private lemma rot_fix_pair {α x y : ℝ} (hcos : Real.cos α < 1)
    (hx : Real.cos α * x - Real.sin α * y = x)
    (hy : Real.sin α * x + Real.cos α * y = y) : x = 0 ∧ y = 0 := by
  have hpos : 0 < (Real.cos α - 1) ^ 2 + Real.sin α ^ 2 := by
    have hne : Real.cos α - 1 ≠ 0 := sub_ne_zero.mpr hcos.ne
    positivity
  have h1 : (Real.cos α - 1) * x - Real.sin α * y = 0 := by linarith
  have h2 : Real.sin α * x + (Real.cos α - 1) * y = 0 := by linarith
  have hx0 : ((Real.cos α - 1) ^ 2 + Real.sin α ^ 2) * x = 0 := by
    linear_combination (Real.cos α - 1) * h1 + Real.sin α * h2
  have hy0 : ((Real.cos α - 1) ^ 2 + Real.sin α ^ 2) * y = 0 := by
    linear_combination -Real.sin α * h1 + (Real.cos α - 1) * h2
  exact ⟨(mul_eq_zero.mp hx0).resolve_left hpos.ne', (mul_eq_zero.mp hy0).resolve_left hpos.ne'⟩

private lemma Γ_free :
    ∀ g ∈ Γ, ∀ v ∈ Metric.sphere (0 : E3) 1, g v = v → g = 1 := by
  intro g hg v hv hgv
  obtain ⟨k, rfl⟩ := (mem_Γ_iff_fin g).mp hg
  have hnorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [R_pow] at hgv
    have h0 : rotFun ((k : ℝ) * θ) ((k : ℝ) * (2 * θ)) v 0 = v 0 :=
      congrArg (fun x : E3 => x 0) hgv
    have h1 : rotFun ((k : ℝ) * θ) ((k : ℝ) * (2 * θ)) v 1 = v 1 :=
      congrArg (fun x : E3 => x 1) hgv
    have h2 : rotFun ((k : ℝ) * θ) ((k : ℝ) * (2 * θ)) v 2 = v 2 :=
      congrArg (fun x : E3 => x 2) hgv
    have h3 : rotFun ((k : ℝ) * θ) ((k : ℝ) * (2 * θ)) v 3 = v 3 :=
      congrArg (fun x : E3 => x 3) hgv
    rw [rotFun_zero_coord] at h0
    rw [rotFun_one_coord] at h1
    rw [rotFun_two_coord] at h2
    rw [rotFun_three_coord] at h3
    have hcos : Real.cos ((k : ℝ) * θ) < 1 ∧ Real.cos ((k : ℝ) * (2 * θ)) < 1 := by
      rcases cos_k_θ k hk0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact ⟨cos_θ_lt_one, cos_two_θ_lt_one⟩
      · rw [ha, hb]; exact ⟨cos_two_θ_lt_one, cos_θ_lt_one⟩
    obtain ⟨hv0, hv1⟩ := rot_fix_pair hcos.1 h0 h1
    obtain ⟨hv2, hv3⟩ := rot_fix_pair hcos.2 h2 h3
    have hsq : ‖v‖ ^ 2 = 0 := by
      rw [E3_norm_sq, hv0, hv1, hv2, hv3]
      ring
    rw [hnorm] at hsq
    norm_num at hsq

private lemma cos_θ_sum : Real.cos θ + Real.cos (2 * θ) = -1 / 2 := by
  have hs_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h1 : Real.sin (3 * Real.pi / 5) - Real.sin (Real.pi / 5) =
      2 * Real.cos θ * Real.sin (Real.pi / 5) := by
    conv_lhs => lhs; rw [show 3 * Real.pi / 5 = θ + Real.pi / 5 by simp [θ]; ring]
    conv_lhs => rhs; rw [show Real.pi / 5 = θ - Real.pi / 5 by simp [θ]; ring]
    rw [Real.sin_add, Real.sin_sub]
    ring
  have h2 : Real.sin Real.pi - Real.sin (3 * Real.pi / 5) =
      2 * Real.cos (2 * θ) * Real.sin (Real.pi / 5) := by
    conv_lhs => lhs; rw [show Real.pi = 2 * θ + Real.pi / 5 by simp [θ]; ring]
    conv_lhs => rhs; rw [show 3 * Real.pi / 5 = 2 * θ - Real.pi / 5 by simp [θ]; ring]
    rw [Real.sin_add, Real.sin_sub]
    ring
  have hsum : Real.sin (Real.pi / 5) * (1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ)) = 0 := by
    have hpi : Real.sin Real.pi = 0 := Real.sin_pi
    linear_combination -h1 - h2 + hpi
  have hzero : 1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left hs_pos.ne'
  linarith

private lemma disproof_core : ¬ (type_of% @OMA.S_mo_288103.main) := by
  intro hmain
  let p : E3 := mkE3 1 0 0 0
  let q : E3 := mkE3 (1 / Real.sqrt 2) 0 (1 / Real.sqrt 2) 0
  have hp : p ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖p‖ ^ 2 = 1 ^ 2 := by
      rw [E3_norm_sq]
      simp only [p, mkE3_zero, mkE3_one, mkE3_two, mkE3_three]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hq : q ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖q‖ ^ 2 = 1 ^ 2 := by
      rw [E3_norm_sq]
      simp only [q, mkE3_zero, mkE3_one, mkE3_two, mkE3_three]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have heq := hmain 3 (by decide) Γ Γ_ne_bot Γ_finite Γ_free p hp q hq
  have hrp : r Γ p ≤ θ := by
    have hmem : Real.arccos ⟪p, R p⟫ ∈ {d : ℝ | ∃ g ∈ Γ, g ≠ 1 ∧ d = Real.arccos ⟪p, g p⟫} :=
      ⟨R, Subgroup.mem_zpowers R, R_ne_one, rfl⟩
    have hbdd : BddBelow {d : ℝ | ∃ g ∈ Γ, g ≠ 1 ∧ d = Real.arccos ⟪p, g p⟫} := by
      refine ⟨0, ?_⟩
      rintro d ⟨g, _, _, rfl⟩
      exact Real.arccos_nonneg _
    have hle := csInf_le hbdd hmem
    have hinn : ⟪p, R p⟫ = Real.cos θ := by
      rw [E3_inner]
      change p 0 * rotFun θ (2 * θ) p 0 + p 1 * rotFun θ (2 * θ) p 1 +
        p 2 * rotFun θ (2 * θ) p 2 + p 3 * rotFun θ (2 * θ) p 3 = Real.cos θ
      rw [rotFun_zero_coord, rotFun_one_coord, rotFun_two_coord, rotFun_three_coord]
      simp only [p, mkE3_zero, mkE3_one, mkE3_two, mkE3_three]
      ring
    have hθ0 : 0 ≤ θ := by simp [θ]; positivity
    have hθpi : θ ≤ Real.pi := by simp [θ]; linarith [Real.pi_pos]
    rw [hinn, Real.arccos_cos hθ0 hθpi] at hle
    exact hle
  have hrq : Real.pi / 2 ≤ r Γ q := by
    have hne : {d : ℝ | ∃ g ∈ Γ, g ≠ 1 ∧ d = Real.arccos ⟪q, g q⟫}.Nonempty :=
      ⟨Real.arccos ⟪q, R q⟫, R, Subgroup.mem_zpowers R, R_ne_one, rfl⟩
    refine le_csInf hne ?_
    rintro d ⟨g, hg, hgne, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_Γ_iff_fin g).mp hg
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      exact hgne (by simp)
    have hcos_sum_k : Real.cos ((k : ℝ) * θ) + Real.cos ((k : ℝ) * (2 * θ)) = -1 / 2 := by
      rcases cos_k_θ k hk0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact cos_θ_sum
      · rw [ha, hb, add_comm]; exact cos_θ_sum
    have hinn : ⟪q, (R ^ (k : ℕ)) q⟫ = -1 / 4 := by
      rw [R_pow, E3_inner]
      change q 0 * rotFun ((k : ℝ) * θ) ((k : ℝ) * (2 * θ)) q 0 +
        q 1 * rotFun ((k : ℝ) * θ) ((k : ℝ) * (2 * θ)) q 1 +
        q 2 * rotFun ((k : ℝ) * θ) ((k : ℝ) * (2 * θ)) q 2 +
        q 3 * rotFun ((k : ℝ) * θ) ((k : ℝ) * (2 * θ)) q 3 = -1 / 4
      rw [rotFun_zero_coord, rotFun_one_coord, rotFun_two_coord, rotFun_three_coord]
      simp only [q, mkE3_zero, mkE3_one, mkE3_two, mkE3_three]
      have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by norm_num
      linear_combination (Real.cos ((k : ℝ) * θ) + Real.cos ((k : ℝ) * (2 * θ))) * hsq2 +
        (1 / 2) * hcos_sum_k
    rw [hinn, ← Real.arccos_zero]
    exact Real.arccos_le_arccos (by norm_num)
  have hlt : θ < Real.pi / 2 := by simp [θ]; linarith [Real.pi_pos]
  linarith [heq, hrp, hrq, hlt]

end OMA.S_mo_288103.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288103.main) :=
  OMA.S_mo_288103.Disproof.disproof_core
