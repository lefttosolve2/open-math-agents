import OMAStatements.S_arxiv_2409_00805
import Mathlib

open OMA.S_arxiv_2409_00805

lemma OMA.S2409.mem {r : ℕ} (z : SpinCenter r) :
    (z.val.1, z.val.2 * z.val.1⁻¹) ∈ SpinCenter r := by
  obtain ⟨⟨s, t⟩, hs, ht⟩ := z
  refine ⟨hs, ?_⟩
  change (t * s⁻¹) ^ 2 = s ^ r
  rw [mul_pow, ht, inv_pow, hs, inv_one, mul_one]

lemma OMA.S2409.inv_eq {r : ℕ} (z : SpinCenter r) : z.val.1⁻¹ = z.val.1 := by
  have h : z.val.1 ^ 2 = 1 := z.2.1
  rw [inv_eq_iff_mul_eq_one, ← pow_two, h]

noncomputable def OMA.S2409.theta (r : ℕ) : SpinCenter r ≃* SpinCenter r where
  toFun z := ⟨_, OMA.S2409.mem z⟩
  invFun z := ⟨_, OMA.S2409.mem z⟩
  left_inv z := by
    apply Subtype.ext
    simp only
    rw [mul_assoc, OMA.S2409.inv_eq z, ← pow_two, z.2.1, mul_one]
  right_inv z := by
    apply Subtype.ext
    simp only
    rw [mul_assoc, OMA.S2409.inv_eq z, ← pow_two, z.2.1, mul_one]
  map_mul' x y := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Prod.mk_mul_mk]
    rw [mul_inv]
    simp only [Prod.mk.injEq, true_and]
    exact mul_mul_mul_comm _ _ _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00805.main := by
  intro r _
  refine ⟨OMA.S2409.theta r, fun z => rfl, fun z hz => ?_, ?_⟩
  · apply Subtype.ext
    change (z.val.1, z.val.2 * z.val.1⁻¹) = z.val
    rw [hz, inv_one, mul_one, ← hz]
  · obtain ⟨t, ht⟩ : ∃ t : ℂˣ, t ^ 2 = (-1 : ℂˣ) ^ r := by
      rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨1, ?_⟩
        rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow, one_pow]
      · refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_⟩
        rw [hm]
        ext
        push_cast
        rw [Units.val_mk0, Complex.I_sq, pow_succ, pow_mul]
        norm_num
    refine ⟨⟨((-1 : ℂˣ), t), by simp, ht⟩, rfl, ?_⟩
    intro h
    have := congrArg (fun z : SpinCenter r => z.val.2) h
    change t * (-1 : ℂˣ)⁻¹ = t at this
    have h2 : ((t * (-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) = (t : ℂ) := by rw [this]
    push_cast at h2
    have ht0 : (t : ℂ) ≠ 0 := t.ne_zero
    have : (t : ℂ) * (-1)⁻¹ - t = 0 := by rw [h2, sub_self]
    have : -2 * (t : ℂ) = 0 := by rw [← this]; ring
    simp at this
