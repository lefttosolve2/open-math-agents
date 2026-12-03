import OMAStatements.S_mo_389165

open OMA.S_mo_389165
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_389165.main := by
  intro A B _ _ q φ hq hφ htrace
  constructor
  · rintro ⟨ψ, _, hψ⟩ a x y
    have hxy : q (x * y - y * x) = 0 := by
      rw [map_sub, map_mul, map_mul, mul_comm (q y) (q x), sub_self]
    rw [← hψ, map_mul q a (x * y - y * x), hxy, mul_zero, map_zero]
  · intro hc
    obtain ⟨hqnorm, hlift, hker⟩ := hq
    let I : Submodule ℂ A :=
      { carrier := {a | φ a = 0 ∧ ∀ b, φ (b * a) = 0}
        zero_mem' := by simp
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          exact ⟨by simp [ha, hb], fun c => by simp [mul_add, ha' c, hb' c]⟩
        smul_mem' := by
          rintro c a ⟨ha, ha'⟩
          exact ⟨by simp [ha], fun b => by rw [mul_smul_comm, map_smul, ha' b, smul_zero]⟩ }
    have hisClosed : IsClosed (I : Set A) := by
      have hI : (I : Set A) = {a | φ a = 0} ∩ ⋂ b : A, {a | φ (b * a) = 0} := by
        ext a
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
        rfl
      rw [hI]
      exact (isClosed_eq φ.continuous continuous_const).inter
        (isClosed_iInter fun b => isClosed_eq
          (φ.continuous.comp (continuous_const.mul continuous_id)) continuous_const)
    have hIL (a b : A) (hb : b ∈ I) : a * b ∈ I := by
      obtain ⟨_, hb⟩ := hb
      exact ⟨hb a, fun c => by rw [← mul_assoc]; exact hb _⟩
    have hIR (a b : A) (hb : b ∈ I) : b * a ∈ I := by
      obtain ⟨_, hb⟩ := hb
      refine ⟨(htrace b a).trans (hb a), fun c => ?_⟩
      rw [← mul_assoc, htrace (c * b) a, ← mul_assoc]
      exact hb _
    have hcomm (x y : A) : x * y - y * x ∈ I :=
      ⟨by rw [map_sub, htrace, sub_self], fun a => hc a x y⟩
    have hvan (a : A) (ha : q a = 0) : φ a = 0 :=
      ((hker a).mp ha I hisClosed hIL hIR hcomm).1
    have heq (a b : A) (h : q a = q b) : φ a = φ b := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact hvan _ (by rw [map_sub, h, sub_self])
    choose g hg _ using fun b => hlift b 1 zero_lt_one
    let T : B →ₗ[ℂ] ℂ :=
      { toFun := fun b => φ (g b)
        map_add' := fun b c => by
          change φ (g (b + c)) = φ (g b) + φ (g c)
          rw [← map_add]
          apply heq
          rw [hg, map_add, hg, hg]
        map_smul' := fun c b => by
          change φ (g (c • b)) = c • φ (g b)
          rw [← map_smul]
          apply heq
          rw [hg, map_smul, hg] }
    have hT (a : A) : T (q a) = φ a := heq _ _ (hg (q a))
    have hTnorm (b : B) : ‖T b‖ ≤ 1 * ‖b‖ := by
      rw [one_mul]
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨a, ha, han⟩ := hlift b ε hε
      rw [← ha, hT]
      calc
        ‖φ a‖ ≤ ‖φ‖ * ‖a‖ := φ.le_opNorm a
        _ = ‖a‖ := by rw [hφ.1, one_mul]
        _ ≤ ‖q a‖ + ε := ha.symm ▸ han
    let ψ := T.mkContinuous 1 hTnorm
    have hψ (a : A) : ψ (q a) = φ a := hT a
    refine ⟨ψ, ⟨?_, ?_⟩, hψ⟩
    · refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one hTnorm) ?_
      rw [← hφ.1]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro a
      rw [← hψ a]
      exact (ψ.le_opNorm (q a)).trans (mul_le_mul_of_nonneg_left (hqnorm a) (norm_nonneg _))
    · intro b
      obtain ⟨a, ha, _⟩ := hlift b 1 zero_lt_one
      rw [← ha, ← map_star, ← map_mul, hψ]
      exact hφ.2 a
