import OMAStatements.S_mo_250944
import Mathlib

namespace OMA.P238b

theorem part1 (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (E : Submodule ℝ X) :
    (∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖) ↔
        ∃ (F : Submodule ℝ X) (hEF : E ≤ F), F ≠ E ∧
          ∃ P : F →ₗ[ℝ] E, (∀ y : E, P (Submodule.inclusion hEF y) = y) ∧
            ∀ z : F, ‖P z‖ ≤ ‖z‖ := by
  constructor
  · rintro ⟨x, hxE, hx⟩
    let Φ : (E × ℝ) →ₗ[ℝ] X := E.subtype.coprod (LinearMap.toSpanSingleton ℝ X x)
    have hΦ : ∀ p : E × ℝ, Φ p = (p.1 : X) + p.2 • x := fun p => rfl
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨y, a⟩ h
      rw [hΦ] at h
      simp only at h
      by_cases ha : a = 0
      · subst ha
        simp only [zero_smul, add_zero] at h
        ext <;> simp [Submodule.coe_eq_zero.mp h]
      · exfalso
        apply hxE
        have : x = (-a⁻¹) • (y : X) := by
          have h2 : a • x = -(y : X) := eq_neg_of_add_eq_zero_right h
          rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ ha, one_smul]
        rw [this]
        exact E.smul_mem _ y.2
    let F := LinearMap.range Φ
    have hEF : E ≤ F := fun y hy => ⟨(⟨y, hy⟩, 0), by simp [hΦ]⟩
    let e := LinearEquiv.ofInjective Φ hinj
    have he : ∀ z : F, (z : X) = ((e.symm z).1 : X) + (e.symm z).2 • x := by
      intro z
      rw [← hΦ]
      have h0 : Φ (e.symm z) = z := by simp [e]
      exact h0.symm
    refine ⟨F, hEF, ?_, (LinearMap.fst ℝ E ℝ).comp e.symm.toLinearMap, ?_, ?_⟩
    · intro hFE
      apply hxE
      rw [← hFE]
      exact ⟨((0 : E), 1), by simp [hΦ]⟩
    · intro y
      have : e.symm (Submodule.inclusion hEF y) = (y, 0) := by
        rw [LinearEquiv.symm_apply_eq]
        ext
        simp [e, hΦ]
      simp [this]
    · intro z
      have := hx _ (e.symm z).1.2 (e.symm z).2
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.fst_apply]
      rw [← Submodule.norm_coe, ← Submodule.norm_coe z, he z]
      exact this
  · rintro ⟨F, hEF, hne, P, hP, hn⟩
    obtain ⟨z, hzF, hzE⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hEF (Ne.symm hne))
    let zF : F := ⟨z, hzF⟩
    refine ⟨z - (P zF : X), ?_, ?_⟩
    · intro h
      apply hzE
      have : z = (z - (P zF : X)) + (P zF : X) := by abel
      rw [this]
      exact E.add_mem h (P zF).2
    · intro y hy a
      let w : F := Submodule.inclusion hEF ⟨y, hy⟩ + a • (zF - Submodule.inclusion hEF (P zF))
      have hw : (w : X) = y + a • (z - (P zF : X)) := by simp [w, zF]
      have hPw : P w = ⟨y, hy⟩ := by
        simp only [w, map_add, map_smul, map_sub, hP, sub_self, smul_zero, add_zero]
      have := hn w
      rw [hPw, ← Submodule.norm_coe w, hw] at this
      simpa using this

theorem part2 (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (E : Submodule ℝ X) [FiniteDimensional ℝ E] (hE : E ≠ ⊤) :
      ∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ := by
  have h1 : Eᗮ ≠ ⊥ := by
    rw [Ne, Submodule.orthogonal_eq_bot_iff]; exact hE
  obtain ⟨x, hx, hx0⟩ := Submodule.ne_bot_iff _ |>.mp h1
  refine ⟨x, fun hxE => hx0 ?_, ?_⟩
  · have := Submodule.inner_right_of_mem_orthogonal hxE hx
    exact inner_self_eq_zero.mp this
  · intro y hy a
    have hi : inner ℝ y (a • x) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hy (Eᗮ.smul_mem a hx)
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (a • x) hi
    nlinarith [norm_nonneg y, norm_nonneg (y + a • x), norm_nonneg (a • x)]

theorem part3 : ¬ ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      ∀ y : Fin 3 → ℝ, (∑ i, y i) = 0 → ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ := by
  rintro ⟨x, hx0, H⟩
  set S := ∑ j, |x j| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  set t := (1 + S)⁻¹ with ht
  have htpos : 0 < t := by positivity
  have hbd : ∀ i, -1 < t * x i ∧ t * x i < 1 := by
    intro i
    have hle : |x i| ≤ S := Finset.single_le_sum (f := fun j => |x j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have : |t * x i| < 1 := by
      rw [abs_mul, abs_of_pos htpos, ht, inv_mul_lt_iff₀ (by positivity)]
      linarith
    exact abs_lt.mp this
  have key : ∀ (y : Fin 3 → ℝ) (a c : ℝ) (q : Fin 3), (∑ i, y i) = 0 → 0 < c → c ≤ |y q| →
      (∀ i, |y i + a * x i| < c) → False := by
    intro y a c q hy hc hq hi
    have h1 := H y hy a
    have h2 : ‖y + a • x‖ < c := by
      rw [pi_norm_lt_iff hc]
      intro i
      simpa [Real.norm_eq_abs] using hi i
    have h3 : |y q| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y q
    linarith
  by_cases hA : ∃ p q, x p < 0 ∧ 0 < x q
  · obtain ⟨p, q, hp, hq⟩ := hA
    have hpq : p ≠ q := by rintro rfl; linarith
    refine key (fun i => (if i = p then 1 else 0) - (if i = q then 1 else 0)) t 1 p ?_ one_pos
      (by simp [hpq]) ?_
    · simp [Finset.sum_sub_distrib]
    · intro i
      have hb := hbd i
      have hp' := mul_neg_of_pos_of_neg htpos hp
      have hq' := mul_pos htpos hq
      rw [abs_lt]
      by_cases hip : i = p
      · subst hip; simp [hpq]; constructor <;> linarith [(hbd i).1]
      · by_cases hiq : i = q
        · subst hiq; simp [hip]; constructor <;> linarith [(hbd i).2]
        · simp [hip, hiq]; exact hb
  · push_neg at hA
    by_cases hB : ∃ q, 0 < x q
    · obtain ⟨q, hq⟩ := hB
      have hnn : ∀ p, 0 ≤ x p := fun p => hA p q |>.mt (not_le.mpr hq) |> fun h => by
        by_contra h'; exact absurd hq (not_lt.mpr (hA p q (not_le.mp h')))
      refine key (fun i => if i = q then 2 else -1) (-t) 2 q ?_ two_pos (by simp) ?_
      · fin_cases q <;> simp [Fin.sum_univ_three] <;> norm_num
      · intro i
        have hb := hbd i
        have hq' := mul_pos htpos hq
        have hi0 : 0 ≤ t * x i := mul_nonneg htpos.le (hnn i)
        rw [abs_lt]
        by_cases hiq : i = q
        · subst hiq; simp; constructor <;> linarith
        · simp [hiq]; constructor <;> linarith
    · push_neg at hB
      obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
        by_contra h; push_neg at h; exact hx0 (funext h)
      have hp' : x p < 0 := lt_of_le_of_ne (hB p) hp
      refine key (fun i => if i = p then 2 else -1) t 2 p ?_ two_pos (by simp) ?_
      · fin_cases p <;> simp [Fin.sum_univ_three] <;> norm_num
      · intro i
        have hb := hbd i
        have hq' := mul_neg_of_pos_of_neg htpos hp'
        have hi0 : t * x i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le (hB i)
        rw [abs_lt]
        by_cases hiq : i = p
        · subst hiq; simp; constructor <;> linarith
        · simp [hiq]; constructor <;> linarith

end OMA.P238b

theorem OMA.solution : type_of% @OMA.S_mo_250944.main :=
  ⟨OMA.P238b.part1, OMA.P238b.part2, OMA.P238b.part3⟩
