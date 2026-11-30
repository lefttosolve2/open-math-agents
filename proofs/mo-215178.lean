import OMAStatements.S_mo_215178
import Mathlib

open Filter OMA.S_mo_215178
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro hT
  let q : Simplex → Coequalizer := Quot.mk _
  let z : Simplex := ⟨0, by norm_num⟩
  let u (n : ℕ) : Simplex :=
    ⟨(1 / 2 : ℝ)^n, by
      exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩
  have hstep (n : ℕ) : half (u n) = u (n + 1) := by
    apply Subtype.ext
    change (1 / 2 : ℝ)^n / 2 = (1 / 2 : ℝ)^(n + 1)
    rw [pow_succ]
    ring
  have hu (n : ℕ) : q (u n) = q (u 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (Quot.sound (show RelationOnSimplex (u n) (u (n + 1)) from hstep n)).symm.trans ih
  have hlim : Tendsto u atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hpre : IsClosed (q ⁻¹' {q (u 0)}) :=
    isClosed_singleton.preimage continuous_quot_mk
  have hz : q z = q (u 0) := hpre.mem_of_tendsto hlim (Eventually.of_forall hu)
  let isZero : Simplex → Prop := fun x => x.1 = 0
  let zeroClass : Coequalizer → Prop :=
    Quot.lift isZero (by
      intro x y hxy
      change half x = y at hxy
      subst y
      change (x.1 = 0) = (x.1 / 2 = 0)
      exact propext (by constructor <;> intro h <;> linarith))
  have hz' : zeroClass (q z) := rfl
  rw [hz] at hz'
  change (1 / 2 : ℝ)^0 = 0 at hz'
  norm_num at hz'
