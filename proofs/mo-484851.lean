import OMAStatements.S_mo_484851

open scoped SchwartzMap FourierTransform BigOperators
open OMA.S_mo_484851

namespace Mo484851Proof

/-- Scale a Schwartz function `F : 𝓢(ℝ, ℂ)` by a nonzero real factor `c ≠ 0`. -/
noncomputable def scaleSchwartz (F : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : c ≠ 0) : 𝓢(ℝ, ℂ) :=
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun u => c * u
      invFun := fun u => c⁻¹ * u
      map_add' := fun x y => mul_add c x y
      map_smul' := fun r x => by simp only [smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x => by simp [hc]
      right_inv := fun x => by simp [hc]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e F

lemma scaleSchwartz_apply (F : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    scaleSchwartz F hc u = F (c * u) := rfl

lemma summable_schwartz_int (g : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ => g (n : ℝ)) := by
  have hO := (g.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) hO

lemma summable_norm_div (F : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : X ≠ 0) :
    Summable (fun n : ℤ => ‖F ((n : ℝ) / X)‖) := by
  have h := (summable_schwartz_int (scaleSchwartz F (inv_ne_zero hX))).norm
  refine h.congr fun n => ?_
  rw [scaleSchwartz_apply, div_eq_inv_mul]

lemma poisson_scale (F : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    (∑' m : ℤ, F (c * (x + (m : ℝ)))) =
      ∑' k : ℤ, 𝓕 (fun u => F (c * u)) k * fourier k (x : UnitAddCircle) := by
  have h := SchwartzMap.tsum_eq_tsum_fourier (scaleSchwartz F hc) x
  have hfun : (⇑(scaleSchwartz F hc) : ℝ → ℂ) = fun u => F (c * u) :=
    funext (scaleSchwartz_apply F hc)
  rw [hfun] at h
  exact h

lemma dirichlet_norm_bdd {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ZMod q, ‖χ x‖ ≤ M := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  refine ⟨(Finset.univ : Finset (ZMod q)).sup' Finset.univ_nonempty (fun x => ‖χ x‖), ?_, ?_⟩
  · exact le_trans (norm_nonneg (χ 0))
      (Finset.le_sup' (f := fun y : ZMod q => ‖χ y‖) (Finset.mem_univ 0))
  · intro x
    exact Finset.le_sup' (f := fun y : ZMod q => ‖χ y‖) (Finset.mem_univ x)

/-- Bijection `Fin L × ℤ ≃ ℤ` sending `(a, m)` to `a + L * m`. -/
def finProdIntEquiv (L : ℕ) (hL : 0 < L) : Fin L × ℤ ≃ ℤ where
  toFun p := (p.1 : ℤ) + (L : ℤ) * p.2
  invFun n :=
    (⟨(n % (L : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
      have h1 : 0 ≤ n % (L : ℤ) := Int.emod_nonneg n (ne_of_gt hpos)
      have h2 : n % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos n hpos
      omega⟩, n / (L : ℤ))
  left_inv p := by
    rcases p with ⟨⟨a, ha⟩, m⟩
    have hpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have ha' : (0 : ℤ) ≤ (a : ℤ) ∧ (a : ℤ) < (L : ℤ) := ⟨Int.natCast_nonneg a, by exact_mod_cast ha⟩
    ext
    · simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha'.1 ha'.2, Int.toNat_natCast]
    · simp only [Int.add_mul_ediv_left _ _ (ne_of_gt hpos), Int.ediv_eq_zero_of_lt ha'.1 ha'.2, zero_add]
  right_inv n := by
    have hpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have h1 : 0 ≤ n % (L : ℤ) := Int.emod_nonneg n (ne_of_gt hpos)
    simp only [Int.toNat_of_nonneg h1]
    have hdiv := Int.emod_add_mul_ediv n (L : ℤ)
    linarith

lemma tsum_int_split {L : ℕ} (hL : 0 < L) (g : ℤ → ℂ) (hg : Summable g) :
    (∑' n : ℤ, g n) = ∑ a : Fin L, ∑' m : ℤ, g ((a : ℤ) + (L : ℤ) * m) := by
  let e := finProdIntEquiv L hL
  have hprod : Summable (fun p : Fin L × ℤ => g (e p)) := (e.summable_iff).mpr hg
  calc (∑' n : ℤ, g n)
      = ∑' p : Fin L × ℤ, g (e p) := (Equiv.tsum_eq e g).symm
    _ = ∑' a : Fin L, ∑' m : ℤ, g (e (a, m)) :=
        hprod.tsum_prod' (fun a => hprod.comp_injective (Prod.mk_right_injective a))
    _ = ∑ a : Fin L, ∑' m : ℤ, g ((a : ℤ) + (L : ℤ) * m) := tsum_fintype _

lemma main_proof (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (b : ℤ) (χ : DirichletCharacter ℂ q) (F : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    let L := q * r
    let c : ℝ := L / X
    let f : ℝ → ℂ := fun u => F (c * u)
    (∑' n : ℤ, if n % (r : ℤ) = b % (r : ℤ) then χ (n : ZMod q) * F (n / X) else 0) =
      ∑ a : Fin L, if (a : ℤ) % (r : ℤ) = b % (r : ℤ) then
        χ ((a : ℕ) : ZMod q) *
          ∑' k : ℤ, 𝓕 f k * fourier k ((((a : ℕ) : ℝ) / (L : ℝ)) : UnitAddCircle)
      else 0 := by
  intro L c f
  have hL_pos : 0 < L := Nat.mul_pos hq hr
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL_pos
  have hX_ne : X ≠ 0 := ne_of_gt hX
  have hc_ne : c ≠ 0 := div_ne_zero hL_ne hX_ne
  obtain ⟨M, hM0, hχ_le⟩ := dirichlet_norm_bdd hq χ
  have hLHS_sum : Summable (fun n : ℤ =>
      if n % (r : ℤ) = b % (r : ℤ) then χ (n : ZMod q) * F ((n : ℝ) / X) else 0) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => M * ‖F ((n : ℝ) / X)‖)
      ((summable_norm_div F hX_ne).mul_left M) fun n => ?_
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hχ_le _) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg hM0 (norm_nonneg _)
  rw [tsum_int_split hL_pos _ hLHS_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmod : ∀ m : ℤ, ((a : ℤ) + (L : ℤ) * m) % (r : ℤ) = (a : ℤ) % (r : ℤ) := by
    intro m
    have hLqr : (L : ℤ) = (q : ℤ) * (r : ℤ) := by exact_mod_cast rfl
    rw [hLqr, show (q : ℤ) * (r : ℤ) * m = (r : ℤ) * ((q : ℤ) * m) by ring]
    exact Int.add_mul_emod_self_left _ _ _
  have hZMod : ∀ m : ℤ, (((a : ℤ) + (L : ℤ) * m : ℤ) : ZMod q) = ((a : ℕ) : ZMod q) := by
    intro m
    have hLqr : (L : ℤ) = (q : ℤ) * (r : ℤ) := by exact_mod_cast rfl
    rw [hLqr]
    push_cast
    simp
  have harg : ∀ m : ℤ, (((a : ℤ) + (L : ℤ) * m : ℤ) : ℝ) / X =
      c * (((a : ℕ) : ℝ) / (L : ℝ) + (m : ℝ)) := by
    intro m
    simp only [c]
    push_cast
    field_simp [hL_ne, hX_ne]
  by_cases ha : (a : ℤ) % (r : ℤ) = b % (r : ℤ)
  · rw [if_pos ha]
    have hcongr : (fun m : ℤ =>
        if ((a : ℤ) + (L : ℤ) * m) % (r : ℤ) = b % (r : ℤ) then
          χ (((a : ℤ) + (L : ℤ) * m : ℤ) : ZMod q) * F ((((a : ℤ) + (L : ℤ) * m : ℤ) : ℝ) / X)
        else 0) =
        fun m : ℤ => χ ((a : ℕ) : ZMod q) * F (c * (((a : ℕ) : ℝ) / (L : ℝ) + (m : ℝ))) := by
      funext m
      rw [hmod m, if_pos ha, hZMod m, harg m]
    rw [hcongr, tsum_mul_left]
    congr 1
    exact poisson_scale F hc_ne (((a : ℕ) : ℝ) / (L : ℝ))
  · rw [if_neg ha]
    have hzero : (fun m : ℤ =>
        if ((a : ℤ) + (L : ℤ) * m) % (r : ℤ) = b % (r : ℤ) then
          χ (((a : ℤ) + (L : ℤ) * m : ℤ) : ZMod q) * F ((((a : ℤ) + (L : ℤ) * m : ℤ) : ℝ) / X)
        else 0) = fun _ => 0 := by
      funext m
      rw [hmod m, if_neg ha]
    rw [hzero, tsum_zero]

end Mo484851Proof

theorem OMA.solution : type_of% @OMA.S_mo_484851.main :=
  Mo484851Proof.main_proof
