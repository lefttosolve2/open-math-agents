import OMAStatements.S_mo_390804

namespace OMA.P_mo_390804

open OMA.S_mo_390804

private lemma decidable_word_problems (m : Nat) :
    Nonempty (DecidableEq (FreeGroup (Fin (2 + m)))) ∧
    Nonempty (DecidableEq (FreeGroup (Fin 2) × FreeGroup (Fin 2))) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

private def diagHom (m : Nat) : FreeGroup (Fin 2) →* FreeGroup (Fin (2 + m)) :=
  FreeGroup.lift fun j => FreeGroup.of ⟨j.val, by omega⟩

private lemma mikhailovaHom_diag {m : Nat} (R : Fin m → FreeGroup (Fin 2))
    (w : FreeGroup (Fin 2)) :
    mikhailovaHom R (diagHom m w) = (w, w) := by
  have h : (mikhailovaHom R).comp (diagHom m) = MonoidHom.prod (MonoidHom.id _) (MonoidHom.id _) := by
    apply FreeGroup.ext_hom
    intro j
    have hj : j.val < 2 := j.isLt
    simp [diagHom, mikhailovaHom, mikhailovaGen, hj]
  exact DFunLike.congr_fun h w

private lemma mikhailova_fiber_iff (m : Nat) (R : Fin m → FreeGroup (Fin 2))
    (u v : FreeGroup (Fin 2)) :
    (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (u, v)) ↔
      u⁻¹ * v ∈ Subgroup.normalClosure (Set.range R) := by
  let N : Subgroup (FreeGroup (Fin 2)) := Subgroup.normalClosure (Set.range R)
  constructor
  · rintro ⟨g, hg⟩
    let q : FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⧸ N := QuotientGroup.mk' N
    have hq : q.comp ((MonoidHom.fst _ _).comp (mikhailovaHom R)) =
        q.comp ((MonoidHom.snd _ _).comp (mikhailovaHom R)) := by
      apply FreeGroup.ext_hom
      intro i
      by_cases hi : i.val < 2
      · simp [mikhailovaHom, mikhailovaGen, hi]
      · simp [mikhailovaHom, mikhailovaGen, hi]
        symm
        change (QuotientGroup.mk (R ⟨i.val - 2, _⟩) : FreeGroup (Fin 2) ⧸ N) = 1
        rw [QuotientGroup.eq_one_iff]
        exact Subgroup.subset_normalClosure ⟨⟨i.val - 2, by omega⟩, rfl⟩
    have hqg := DFunLike.congr_fun hq g
    simp only [MonoidHom.comp_apply, hg] at hqg
    change q u = q v at hqg
    have hmul : q (u⁻¹ * v) = 1 := by
      rw [map_mul, map_inv, hqg, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff (u⁻¹ * v)).mp hmul
  · intro huv
    let S : Subgroup (FreeGroup (Fin 2)) :=
      { carrier := { w | ∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (1, w) }
        mul_mem' := by
          rintro a b ⟨g1, hg1⟩ ⟨g2, hg2⟩
          exact ⟨g1 * g2, by simp [map_mul, hg1, hg2]⟩
        one_mem' := ⟨1, map_one _⟩
        inv_mem' := by
          rintro a ⟨g, hg⟩
          exact ⟨g⁻¹, by simp [map_inv, hg]⟩ }
    have hS_norm : S.Normal := by
      constructor
      rintro w ⟨g, hg⟩ x
      refine ⟨diagHom m x * g * (diagHom m x)⁻¹, ?_⟩
      simp [map_mul, map_inv, mikhailovaHom_diag, hg]
    have hR_sub : Set.range R ⊆ S := by
      rintro _ ⟨i, rfl⟩
      refine ⟨FreeGroup.of ⟨2 + i.val, by omega⟩, ?_⟩
      have hnot : ¬ (2 + i.val < 2) := by omega
      simp [mikhailovaHom, mikhailovaGen, hnot]
    have hN_le : N ≤ S := Subgroup.normalClosure_le_normal hR_sub
    rcases hN_le huv with ⟨g0, hg0⟩
    refine ⟨diagHom m u * g0, ?_⟩
    simp [map_mul, mikhailovaHom_diag, hg0]

private lemma mikhailova_word_problem_equiv (m : Nat) (R : Fin m → FreeGroup (Fin 2)) :
    (∀ w : FreeGroup (Fin 2),
      (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (1, w)) ↔
        w ∈ Subgroup.normalClosure (Set.range R)) ∧
    (∀ u v : FreeGroup (Fin 2),
      (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (u, v)) ↔
        (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (1, u⁻¹ * v))) ∧
    ((∃ dec : FreeGroup (Fin 2) × FreeGroup (Fin 2) → Bool,
        ∀ h, dec h = true ↔ ∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = h) ↔
     (∃ decW : FreeGroup (Fin 2) → Bool,
        ∀ w, decW w = true ↔ w ∈ Subgroup.normalClosure (Set.range R))) := by
  have h1 : ∀ w : FreeGroup (Fin 2),
      (∃ g : FreeGroup (Fin (2 + m)), mikhailovaHom R g = (1, w)) ↔
        w ∈ Subgroup.normalClosure (Set.range R) := by
    intro w
    simpa using mikhailova_fiber_iff m R 1 w
  refine ⟨h1, ?_, ?_⟩
  · intro u v
    rw [mikhailova_fiber_iff m R u v, h1 (u⁻¹ * v)]
  · constructor
    · rintro ⟨dec, hdec⟩
      refine ⟨fun w => dec (1, w), fun w => ?_⟩
      rw [hdec (1, w), h1 w]
    · rintro ⟨decW, hdecW⟩
      refine ⟨fun h => decW (h.1⁻¹ * h.2), fun ⟨u, v⟩ => ?_⟩
      dsimp only
      rw [hdecW (u⁻¹ * v), ← mikhailova_fiber_iff m R u v]

private lemma commRelator_witnesses :
    (∃ g : FreeGroup (Fin 3),
      mikhailovaHom commRelator g =
        (1, FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)) ∧
    (∃ g : FreeGroup (Fin 3),
      mikhailovaHom commRelator g =
        (FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) ∧
    ¬ (∃ g : FreeGroup (Fin 3), mikhailovaHom commRelator g = (1, FreeGroup.of 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨FreeGroup.of 2, ?_⟩
    simp [mikhailovaHom, mikhailovaGen, commRelator]
  · rw [mikhailova_fiber_iff 1 commRelator]
    have hmem : commRelator 0 ∈ Subgroup.normalClosure (Set.range commRelator) :=
      Subgroup.subset_normalClosure ⟨0, rfl⟩
    have hinv : (commRelator 0)⁻¹ ∈ Subgroup.normalClosure (Set.range commRelator) :=
      Subgroup.inv_mem _ hmem
    have hconj := Subgroup.Normal.conj_mem inferInstance _ hinv (FreeGroup.of 0)⁻¹
    have heq : (FreeGroup.of 0)⁻¹ * (commRelator 0)⁻¹ * ((FreeGroup.of 0)⁻¹)⁻¹ =
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) := by
      simp [commRelator, mul_assoc]
    rwa [heq] at hconj
  · rw [mikhailova_fiber_iff 1 commRelator, inv_one, one_mul]
    intro hmem
    let φ : FreeGroup (Fin 2) →* Multiplicative Int :=
      FreeGroup.lift fun j => if j = 0 then Multiplicative.ofAdd (1 : Int) else 1
    have hsub : Set.range commRelator ⊆ φ.ker := by
      rintro _ ⟨i, rfl⟩
      change φ (commRelator i) = 1
      simp [φ, commRelator, mul_comm]
    have hle : Subgroup.normalClosure (Set.range commRelator) ≤ φ.ker :=
      Subgroup.normalClosure_le_normal hsub
    have h0 : φ (FreeGroup.of 0) = 1 := hle hmem
    simp [φ] at h0

end OMA.P_mo_390804

theorem OMA.solution : type_of% @OMA.S_mo_390804.main :=
  ⟨OMA.P_mo_390804.decidable_word_problems,
   OMA.P_mo_390804.mikhailova_fiber_iff,
   OMA.P_mo_390804.mikhailova_word_problem_equiv,
   OMA.P_mo_390804.commRelator_witnesses⟩
