import OMAStatements.S_mo_407892
import Mathlib

/-!
Disproof of MathOverflow 407892 as stated: the answer is no.

In `ℓ²(ℕ, ℝ)` take the standard basis `b` and the unit vector `u = v / ‖v‖`, where
`v = (1 / (n + 1))ₙ`. A reflection sends `b 0` to `u`, so `e = Q b` is a second Hilbert basis
with `e 0 = u`. With `α n = 1 / (n + 1)` and `r = 1`, the point `u` lies in `E_{α,e,1}`, since
its only `e`-coordinate is `⟨u, e 0⟩ = 1`.

If `E_{α,e,1} ⊆ E_{β,b,R}` with `∑ β n ^ 2 < ∞`, then `∑ ⟨u, b n⟩ ^ 2 / β n ^ 2 < ∞`. Since
`⟨u, b n⟩ = c / (n + 1)` with `c > 0`, termwise AM-GM, `t ≤ (t ^ 2 / β ^ 2 + β ^ 2) / 2`,
would make the harmonic series summable.
-/

open OMA.S_mo_407892

namespace OMA.P407892

noncomputable section

/-- `ℓ²(ℕ, ℝ)`. -/
abbrev H : Type := lp (fun _ : ℕ => ℝ) 2

/-- The standard Hilbert basis of `ℓ²(ℕ, ℝ)`. -/
def bB : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)

lemma inner_bB (x : H) (n : ℕ) : inner ℝ x (bB n) = x n := by
  rw [real_inner_comm, ← bB.repr_apply_apply]
  rfl

lemma summable_inv_sq : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  refine ((summable_nat_add_iff 1).mpr h).congr (fun n => ?_)
  simp only [Nat.cast_add, Nat.cast_one]

lemma memv : Memℓp (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) 2 := by
  refine (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2 ?_
  refine summable_inv_sq.congr (fun n => ?_)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_pos hpos, div_pow, one_pow]

/-- `v = (1 / (n + 1))ₙ ∈ ℓ²`. -/
def v : H := ⟨fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1), memv⟩

lemma v_apply (n : ℕ) : v n = 1 / ((n : ℝ) + 1) := rfl

lemma v_ne_zero : v ≠ 0 := by
  intro h
  have h0 : v 0 = (0 : H) 0 := by rw [h]
  rw [v_apply] at h0
  simp at h0

/-- The unit vector `u = v / ‖v‖`. -/
def u : H := (‖v‖⁻¹ : ℝ) • v

lemma norm_u : ‖u‖ = 1 := norm_smul_inv_norm v_ne_zero

lemma norm_b0 : ‖bB 0‖ = 1 := bB.orthonormal.1 0

/-- The reflection exchanging `b 0` and `u`. -/
def Q : H ≃ₗᵢ[ℝ] H := (ℝ ∙ (bB 0 - u))ᗮ.reflection

lemma Q_b0 : Q (bB 0) = u := Submodule.reflection_sub (by rw [norm_b0, norm_u])

/-- The rotated Hilbert basis `e n = Q (b n)`. -/
def eB : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (Q.trans bB.repr)

lemma eB_zero : eB 0 = u := by
  rw [← eB.repr_symm_single 0]
  show (Q.trans bB.repr).symm (lp.single 2 0 1) = u
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, bB.repr_symm_single]
  show (ℝ ∙ (bB 0 - u))ᗮ.reflection.symm (bB 0) = u
  rw [Submodule.reflection_symm]
  exact Q_b0

lemma inner_u_bB (n : ℕ) : inner ℝ u (bB n) = ‖v‖⁻¹ * (1 / ((n : ℝ) + 1)) := by
  rw [inner_bB]
  rfl

theorem disproof : ¬ (type_of% @OMA.S_mo_407892.main) := by
  intro h
  have hα : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hαs : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) :=
    summable_inv_sq.congr (fun n => by rw [div_pow, one_pow])
  obtain ⟨β, hβ, hβs, R, -, hsub⟩ :=
    h H eB bB (fun n : ℕ => 1 / ((n : ℝ) + 1)) hα hαs 1 one_pos
  -- `u` lies in the `e`-ellipsoid: its coordinates are `1, 0, 0, …`.
  have key : (fun n : ℕ => (inner ℝ u (eB n)) ^ 2 / (1 / ((n : ℝ) + 1)) ^ 2) =
      fun n => if n = 0 then (1 : ℝ) else 0 := by
    funext n
    have ho := (orthonormal_iff_ite.mp eB.orthonormal) 0 n
    rw [← eB_zero, ho]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [Nat.pos_iff_ne_zero.mp hn, (Nat.pos_iff_ne_zero.mp hn).symm]
  have hu : u ∈ ellipsoid eB (fun n : ℕ => 1 / ((n : ℝ) + 1)) 1 := by
    refine ⟨?_, ?_⟩
    · rw [key]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable
    · rw [key, tsum_ite_eq]
  obtain ⟨hs, -⟩ := hsub hu
  set c : ℝ := ‖v‖⁻¹ with hcdef
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr v_ne_zero)
  -- Termwise AM-GM: `t ≤ (t² / β² + β²) / 2`.
  have hsum : Summable (fun n : ℕ => c * (1 / ((n : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((hs.add hβs).div_const 2)
    have hb := hβ n
    have hb2 : 0 < β n ^ 2 := by positivity
    rw [inner_u_bB n, ← hcdef]
    set t : ℝ := c * (1 / ((n : ℝ) + 1))
    have hid : (t ^ 2 / β n ^ 2 + β n ^ 2) / 2 - t = (t - β n ^ 2) ^ 2 / (2 * β n ^ 2) := by
      field_simp
      ring
    have hnn : 0 ≤ (t - β n ^ 2) ^ 2 / (2 * β n ^ 2) := by positivity
    linarith
  have hharm : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) :=
    (hsum.mul_left c⁻¹).congr (fun n => by field_simp)
  apply Real.not_summable_one_div_natCast
  refine (summable_nat_add_iff 1).mp (hharm.congr (fun n => ?_))
  simp only [Nat.cast_add, Nat.cast_one]

end

end OMA.P407892

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407892.main) := OMA.P407892.disproof
