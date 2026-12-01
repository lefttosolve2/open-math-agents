import OMAStatements.S_mo_259250

open Filter
open scoped Topology
open OMA.S_mo_259250

private lemma two_eq_zero_K : (1 : K) + 1 = 0 := by
  ext n
  simp
  split_ifs <;> decide

private lemma add_sq_sub_sq_K (x h : K) : (x + h) ^ 2 - x ^ 2 = h ^ 2 := by
  have h1 : (x + h) ^ 2 - x ^ 2 = ((1 : K) + 1) * x * h + h ^ 2 := by ring
  rw [h1, two_eq_zero_K, zero_mul, zero_mul, zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_259250.main := by
  constructor
  · intro x
    have hev : (fun h : K => ((x + h) ^ 2 - x ^ 2) / h) =ᶠ[𝓝[≠] 0] id := by
      refine eventually_nhdsWithin_of_forall fun h hh => ?_
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
      dsimp only
      rw [add_sq_sub_sq_K, sq, mul_div_cancel_right₀ _ hh]
      rfl
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' hev.symm
  · rintro ⟨U, hU_open, ⟨x₀, hx₀⟩, hconst⟩
    have hU : U ∈ 𝓝 x₀ := hU_open.mem_nhds hx₀
    obtain ⟨γ, hU₁⟩ := Valued.mem_nhds.mp hU
    let D : ℤ := -(WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) - 1)
    have hD : WithZero.exp (-D) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
      rw [← WithZero.lt_log_iff_exp_lt (by simp)]
      simp [D]
    let h : K := HahnSeries.single D (1 : ZMod 2)
    have hh_ne : h ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have hval : Valued.v ((x₀ + h) - x₀) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
      rw [add_sub_cancel_left]
      exact (LaurentSeries.valuation_single_zpow (K := ZMod 2) D).trans_lt hD
    have hxh : x₀ + h ∈ U := by
      apply hU₁
      rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
      exact hval
    have heq := hconst x₀ hx₀ (x₀ + h) hxh
    have hsq0 : h ^ 2 = 0 := by
      have := add_sq_sub_sq_K x₀ h
      rw [← heq, sub_self] at this
      exact this.symm
    exact pow_ne_zero 2 hh_ne hsq0
