import OMAStatements.S_mo_234787
import Mathlib

-- Credit: @Oceanswave

/-!
Two fair dice counterexample showing that `Y` can be `σ(X₁, X₂)`-measurable and independent
of `X₂` (with `X₁ ⟂ X₂`), yet not `σ(X₁)`-measurable (`mo-234787`).

Under the uniform measure `P` on `Fin 6 × Fin 6`, `P A` is `36⁻¹` times the indicator sum
over `Ω`. Independence of `X₁, X₂` and of `Y, X₂` reduces via `ENNReal.mul_inv_cancel` to
elementary finite counting identities using the fact that for each fixed second die `b`,
exactly `3` values of the first die make `a + b` even and `3` make it odd. Since
`ω ↦ (X₁ ω, X₂ ω)` is the identity on a finite measurable space, `Y` is `σ(X₁, X₂)`-measurable;
however, `Y (0, 0) = true ≠ false = Y (0, 1)` while `X₁ (0, 0) = X₁ (0, 1)`, so `Y` cannot
be `σ(X₁)`-measurable.
-/

open OMA.S_mo_234787 MeasureTheory ProbabilityTheory

private lemma P_apply (A : Set Ω) :
    P A = ((∑ ω : Ω, A.indicator (fun _ => (1 : ℕ)) ω : ℕ) : ENNReal) * (36 : ENNReal)⁻¹ := by
  rw [P, PMF.toMeasure_apply_fintype, Nat.cast_sum, Finset.sum_mul]
  have hcard : (Fintype.card Ω : ENNReal) = 36 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    norm_num
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Nat.cast_one, one_mul,
      PMF.uniformOfFintype_apply, hcard]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, Nat.cast_zero, zero_mul]

private lemma ennreal_mul_inv36 {k₁₂ k₁ k₂ : ℕ} (h : 36 * k₁₂ = k₁ * k₂) :
    (k₁₂ : ENNReal) * (36 : ENNReal)⁻¹ =
      ((k₁ : ENNReal) * (36 : ENNReal)⁻¹) * ((k₂ : ENNReal) * (36 : ENNReal)⁻¹) := by
  have hcast : (36 : ENNReal) * (k₁₂ : ENNReal) = (k₁ : ENNReal) * (k₂ : ENNReal) := by
    exact_mod_cast h
  have h36_ne0 : (36 : ENNReal) ≠ 0 := by norm_num
  have h36_top : (36 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
  calc
    (k₁₂ : ENNReal) * (36 : ENNReal)⁻¹
        = (36 : ENNReal) * (36 : ENNReal)⁻¹ * ((k₁₂ : ENNReal) * (36 : ENNReal)⁻¹) := by
          rw [ENNReal.mul_inv_cancel h36_ne0 h36_top, one_mul]
    _ = ((36 : ENNReal) * (k₁₂ : ENNReal)) * ((36 : ENNReal)⁻¹ * (36 : ENNReal)⁻¹) := by ring
    _ = ((k₁ : ENNReal) * (k₂ : ENNReal)) * ((36 : ENNReal)⁻¹ * (36 : ENNReal)⁻¹) := by
          rw [hcast]
    _ = ((k₁ : ENNReal) * (36 : ENNReal)⁻¹) * ((k₂ : ENNReal) * (36 : ENNReal)⁻¹) := by ring

private lemma sum_Y_true (b : Fin 6) :
    ∑ a : Fin 6, (if Y (a, b) = true then (1 : ℕ) else 0) = 3 := by
  rw [Fin.sum_univ_six]
  fin_cases b <;> decide

private lemma sum_Y_false (b : Fin 6) :
    ∑ a : Fin 6, (if Y (a, b) = false then (1 : ℕ) else 0) = 3 := by
  rw [Fin.sum_univ_six]
  fin_cases b <;> decide

private lemma sum_X2_preimage (t : Set (Fin 6)) :
    (∑ ω : Ω, (X₂ ⁻¹' t).indicator (fun _ => (1 : ℕ)) ω) =
      6 * ∑ b : Fin 6, t.indicator (fun _ => (1 : ℕ)) b := by
  rw [Fintype.sum_prod_type_right]
  have hinner :
      ∑ b : Fin 6, ∑ _a : Fin 6, t.indicator (fun _ => (1 : ℕ)) b =
        ∑ b : Fin 6, 6 * t.indicator (fun _ => (1 : ℕ)) b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc
    (∑ b : Fin 6, ∑ a : Fin 6, (X₂ ⁻¹' t).indicator (fun _ => (1 : ℕ)) (a, b))
        = ∑ b : Fin 6, ∑ _a : Fin 6, t.indicator (fun _ => (1 : ℕ)) b := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          by_cases hb : b ∈ t
          · rw [Set.indicator_of_mem (show (a, b) ∈ X₂ ⁻¹' t from hb), Set.indicator_of_mem hb]
          · rw [Set.indicator_of_notMem (show (a, b) ∉ X₂ ⁻¹' t from hb),
              Set.indicator_of_notMem hb]
    _ = ∑ b : Fin 6, 6 * t.indicator (fun _ => (1 : ℕ)) b := hinner
    _ = 6 * ∑ b : Fin 6, t.indicator (fun _ => (1 : ℕ)) b :=
        (Finset.mul_sum Finset.univ (t.indicator fun _ => (1 : ℕ)) 6).symm

theorem OMA.solution : type_of% @OMA.S_mo_234787.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact PMF.toMeasure.isProbabilityMeasure (PMF.uniformOfFintype Ω)
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    rw [P_apply, P_apply, P_apply]
    apply ennreal_mul_inv36
    let cs : ℕ := ∑ a : Fin 6, s.indicator (fun _ => (1 : ℕ)) a
    let ct : ℕ := ∑ b : Fin 6, t.indicator (fun _ => (1 : ℕ)) b
    have h12 : (∑ ω : Ω, (X₁ ⁻¹' s ∩ X₂ ⁻¹' t).indicator (fun _ => (1 : ℕ)) ω) = cs * ct := by
      dsimp only [cs, ct]
      rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a ∈ s
      · by_cases hb : b ∈ t
        · rw [Set.indicator_of_mem (show (a, b) ∈ X₁ ⁻¹' s ∩ X₂ ⁻¹' t from ⟨ha, hb⟩),
            Set.indicator_of_mem ha, Set.indicator_of_mem hb, one_mul]
        · rw [Set.indicator_of_notMem (show (a, b) ∉ X₁ ⁻¹' s ∩ X₂ ⁻¹' t from fun h => hb h.2),
            Set.indicator_of_mem ha, Set.indicator_of_notMem hb, mul_zero]
      · rw [Set.indicator_of_notMem (show (a, b) ∉ X₁ ⁻¹' s ∩ X₂ ⁻¹' t from fun h => ha h.1),
          Set.indicator_of_notMem ha, zero_mul]
    have h1 : (∑ ω : Ω, (X₁ ⁻¹' s).indicator (fun _ => (1 : ℕ)) ω) = cs * 6 := by
      rw [Fintype.sum_prod_type]
      have hinner :
          ∑ a : Fin 6, ∑ _b : Fin 6, s.indicator (fun _ => (1 : ℕ)) a =
            ∑ a : Fin 6, s.indicator (fun _ => (1 : ℕ)) a * 6 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      calc
        (∑ a : Fin 6, ∑ b : Fin 6, (X₁ ⁻¹' s).indicator (fun _ => (1 : ℕ)) (a, b))
            = ∑ a : Fin 6, ∑ _b : Fin 6, s.indicator (fun _ => (1 : ℕ)) a := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases ha : a ∈ s
              · rw [Set.indicator_of_mem (show (a, b) ∈ X₁ ⁻¹' s from ha), Set.indicator_of_mem ha]
              · rw [Set.indicator_of_notMem (show (a, b) ∉ X₁ ⁻¹' s from ha),
                  Set.indicator_of_notMem ha]
        _ = ∑ a : Fin 6, s.indicator (fun _ => (1 : ℕ)) a * 6 := hinner
        _ = cs * 6 := (Finset.sum_mul Finset.univ (s.indicator fun _ => (1 : ℕ)) 6).symm
    have h2 : (∑ ω : Ω, (X₂ ⁻¹' t).indicator (fun _ => (1 : ℕ)) ω) = 6 * ct :=
      sum_X2_preimage t
    rw [h12, h1, h2]
    ring
  · have hid : (fun ω : Ω => (X₁ ω, X₂ ω)) = id := funext fun ⟨_, _⟩ => rfl
    rw [hid, MeasurableSpace.comap_id]
    exact measurable_of_countable Y
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    rw [P_apply, P_apply, P_apply]
    apply ennreal_mul_inv36
    let cs : ℕ := ∑ u : Bool, s.indicator (fun _ => (1 : ℕ)) u
    let ct : ℕ := ∑ b : Fin 6, t.indicator (fun _ => (1 : ℕ)) b
    have hfiber : ∀ b : Fin 6,
        (∑ a : Fin 6, s.indicator (fun _ => (1 : ℕ)) (Y (a, b))) = 3 * cs := by
      intro b
      have hcs : cs = s.indicator (fun _ => (1 : ℕ)) true + s.indicator (fun _ => (1 : ℕ)) false :=
        Fintype.sum_bool _
      rw [hcs]
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem hf]
        have hall :
            ∑ a : Fin 6, s.indicator (fun _ => (1 : ℕ)) (Y (a, b)) = ∑ _a : Fin 6, (1 : ℕ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          cases Y (a, b)
          · rw [Set.indicator_of_mem hf]
          · rw [Set.indicator_of_mem ht]
        calc
          (∑ a : Fin 6, s.indicator (fun _ => (1 : ℕ)) (Y (a, b)))
              = ∑ _a : Fin 6, (1 : ℕ) := hall
          _ = (Finset.univ : Finset (Fin 6)).card • (1 : ℕ) := Finset.sum_const 1
          _ = 3 * (1 + 1) := by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem hf]
        have htrue : ∑ a : Fin 6, s.indicator (fun _ => (1 : ℕ)) (Y (a, b)) =
            ∑ a : Fin 6, (if Y (a, b) = true then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          cases Y (a, b)
          · rw [Set.indicator_of_notMem hf, if_neg Bool.false_ne_true]
          · rw [Set.indicator_of_mem ht, if_pos rfl]
        exact htrue.trans (sum_Y_true b)
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_mem hf]
        have hfalse : ∑ a : Fin 6, s.indicator (fun _ => (1 : ℕ)) (Y (a, b)) =
            ∑ a : Fin 6, (if Y (a, b) = false then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          cases Y (a, b)
          · rw [Set.indicator_of_mem hf, if_pos rfl]
          · rw [Set.indicator_of_notMem ht, if_neg (by decide)]
        exact hfalse.trans (sum_Y_false b)
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hf]
        refine Finset.sum_eq_zero fun a _ => ?_
        cases Y (a, b)
        · rw [Set.indicator_of_notMem hf]
        · rw [Set.indicator_of_notMem ht]
    have h12 :
        (∑ ω : Ω, (Y ⁻¹' s ∩ X₂ ⁻¹' t).indicator (fun _ => (1 : ℕ)) ω) = ct * (3 * cs) := by
      rw [Fintype.sum_prod_type_right]
      have hstep :
          ∑ b : Fin 6, ∑ a : Fin 6, (Y ⁻¹' s ∩ X₂ ⁻¹' t).indicator (fun _ => (1 : ℕ)) (a, b) =
            ∑ b : Fin 6, t.indicator (fun _ => (1 : ℕ)) b * (3 * cs) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ t
        · rw [Set.indicator_of_mem hb, one_mul, ← hfiber b]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : Y (a, b) ∈ s
          · rw [Set.indicator_of_mem (show (a, b) ∈ Y ⁻¹' s ∩ X₂ ⁻¹' t from ⟨ha, hb⟩),
              Set.indicator_of_mem ha]
          · rw [Set.indicator_of_notMem (show (a, b) ∉ Y ⁻¹' s ∩ X₂ ⁻¹' t from fun h => ha h.1),
              Set.indicator_of_notMem ha]
        · rw [Set.indicator_of_notMem hb, zero_mul]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [Set.indicator_of_notMem (show (a, b) ∉ Y ⁻¹' s ∩ X₂ ⁻¹' t from fun h => hb h.2)]
      rw [hstep, ← Finset.sum_mul]
    have h1 : (∑ ω : Ω, (Y ⁻¹' s).indicator (fun _ => (1 : ℕ)) ω) = 6 * (3 * cs) := by
      rw [Fintype.sum_prod_type_right]
      have hstep :
          ∑ b : Fin 6, ∑ a : Fin 6, (Y ⁻¹' s).indicator (fun _ => (1 : ℕ)) (a, b) =
            ∑ _b : Fin 6, (3 * cs) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hfiber b]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : Y (a, b) ∈ s
        · rw [Set.indicator_of_mem (show (a, b) ∈ Y ⁻¹' s from ha), Set.indicator_of_mem ha]
        · rw [Set.indicator_of_notMem (show (a, b) ∉ Y ⁻¹' s from ha), Set.indicator_of_notMem ha]
      rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : (∑ ω : Ω, (X₂ ⁻¹' t).indicator (fun _ => (1 : ℕ)) ω) = 6 * ct :=
      sum_X2_preimage t
    rw [h12, h1, h2]
    ring
  · intro hmeas
    have hset :
        MeasurableSet[MeasurableSpace.comap X₁ inferInstance] (Y ⁻¹' ({true} : Set Bool)) :=
      hmeas (measurableSet_singleton true)
    rcases MeasurableSpace.measurableSet_comap.mp hset with ⟨s, _, hs⟩
    have h00 : (0, 0) ∈ Y ⁻¹' ({true} : Set Bool) := by
      change Y (0, 0) = true
      decide
    have h0s : (0 : Fin 6) ∈ s := by
      change (0, 0) ∈ X₁ ⁻¹' s
      rw [hs]
      exact h00
    have h01_pre : (0, 1) ∈ X₁ ⁻¹' s := h0s
    have h01 : (0, 1) ∈ Y ⁻¹' ({true} : Set Bool) := by
      rw [← hs]
      exact h01_pre
    have h01' : Y (0, 1) = true := h01
    have h01_false : Y (0, 1) = false := by decide
    rw [h01_false] at h01'
    exact Bool.false_ne_true h01'
