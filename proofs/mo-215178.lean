import OMAStatements.S_mo_215178
open Topology Filter Set OMA.S_mo_215178

theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro h
  let one : Simplex := ⟨1, by norm_num⟩
  let zero : Simplex := ⟨0, by norm_num⟩
  let x : ℕ → Simplex := fun n ↦ ⟨(1/2 : ℝ)^n, ⟨by positivity,
    pow_le_one₀ (by norm_num) (by norm_num)⟩⟩
  let q : Simplex → Coequalizer := Quot.mk _
  have hx (n : ℕ) : q (x n) = q one := by
    induction n with
    | zero => congr 1
    | succ n ih =>
      refine (Quot.sound (r := RelationOnSimplex) ?_).symm.trans ih
      change half (x n) = x (n+1)
      ext
      simp [half, x, pow_succ, div_eq_mul_inv]
  have ht : Tendsto x atTop (𝓝 zero) := by
    apply tendsto_subtype_rng.2
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : IsClosed (q ⁻¹' {q one}) := isClosed_singleton.preimage continuous_quot_mk
  have hlim : q zero = q one := hc.mem_of_tendsto ht (Eventually.of_forall hx)
  let f : Coequalizer → Prop := Quot.lift (fun y : Simplex ↦ y.val = 0) (by
    intro a b hab
    change half a = b at hab
    subst b
    change (a.val = 0) = (a.val / 2 = 0)
    simp)
  have he := congrArg f hlim
  change ((0 : ℝ) = 0) = ((1 : ℝ) = 0) at he
  norm_num at he
