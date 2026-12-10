import OMAStatements.S_mo_60836
import Mathlib
open OMA.S_mo_60836
open scoped commutatorElement

theorem cube60836 {Q : Type*} [Group Q] (A B C : Q) (hCA : C * A = A * C) (hCB : C * B = B * C)
    (hBA : B * A = A * B * C) : (A * B) ^ 3 = A ^ 3 * B ^ 3 * C ^ 3 := by
  have hCA' : ∀ y, C * (A * y) = A * (C * y) := fun y => by rw [← mul_assoc, hCA, mul_assoc]
  have hCB' : ∀ y, C * (B * y) = B * (C * y) := fun y => by rw [← mul_assoc, hCB, mul_assoc]
  have hBA1 : B * A = A * (B * C) := by rw [hBA, mul_assoc]
  have hBA' : ∀ y, B * (A * y) = A * (B * (C * y)) := fun y => by
    rw [← mul_assoc, hBA1, mul_assoc, mul_assoc]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, hCA, hCB, hCA', hCB', hBA1, hBA']

theorem key60836 (c : FreeGroup (Fin 2))
    (hc : c ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 1)
    (hba : b * a = a * b * c ∨ b * a = c * (a * b)) :
    ∃ g₃ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2,
      (a * b) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 * g₃ := by
  refine ⟨(a ^ 3 * b ^ 3 * c ^ 3)⁻¹ * (a * b) ^ 3, ?_, by group⟩
  rw [← QuotientGroup.eq_one_iff]
  have central : ∀ z : FreeGroup (Fin 2),
      (c : FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) * z =
        (z : FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) * c := by
    intro z
    have hm : ⁅c, z⁆ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2 :=
      Subgroup.commutator_mem_commutator hc (Subgroup.mem_top _)
    have h1 := (QuotientGroup.eq_one_iff _).2 hm
    rw [commutatorElement_def] at h1
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    calc _ = (((c : FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) * z *
          (c : FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2)⁻¹ *
          (z : FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2)⁻¹) *
          (z * c)) := by group
      _ = _ := by rw [h1, one_mul]
  have hBA : ((b : FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) * a)
      = a * b * c := by
    rcases hba with h | h
    · have := congrArg (fun x : FreeGroup (Fin 2) =>
        (x : FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2)) h
      simpa only [QuotientGroup.mk_mul] using this
    · have := congrArg (fun x : FreeGroup (Fin 2) =>
        (x : FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2)) h
      simp only [QuotientGroup.mk_mul] at this
      rw [this, ← mul_assoc, central, mul_assoc, central b, ← mul_assoc]
  have := cube60836 _ _ _ (central a) (central b) hBA
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, this, inv_mul_cancel]
theorem OMA.solution : type_of% @OMA.S_mo_60836.main := by
  have top1 : ∀ x y : FreeGroup (Fin 2), ⁅x, y⁆ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 1 :=
    fun x y => Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  constructor
  · apply key60836
    · have : b⁻¹ * a⁻¹ * b * a = ⁅b⁻¹, a⁻¹⁆ := by rw [commutatorElement_def]; group
      rw [this]; exact top1 _ _
    · left; group
  · apply key60836
    · have : b * a * b⁻¹ * a⁻¹ = ⁅b, a⁆ := by rw [commutatorElement_def]
      rw [this]; exact top1 _ _
    · right; group
