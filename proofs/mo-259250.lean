import OMAStatements.S_mo_259250

-- Problem: Basic calculus on topological fields
-- Upstream: formal-conjectures statements/mo-259250.lean:0 (declaration OMA.S_mo_259250.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
In `K = 𝔽₂((X))` we have `2 = 0`, so `(x + h)² - x² = h²` and the difference quotient is `h → 0`:
the derivative of `x ↦ x²` vanishes everywhere. Yet `x ↦ x²` is injective (`(x - y)² = x² - y²`),
so it is constant on an open set only if that set is a single point; and no point of `K` is
isolated, since `{0}` is not open: every neighbourhood of `0` contains some `X^n ≠ 0`, whose
valuation `e^{-n}` is arbitrarily small.
-/

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_259250.main := by
  have h2 : (2 : OMA.S_mo_259250.K) = 0 := by
    have : (2 : OMA.S_mo_259250.K) = algebraMap (ZMod 2) OMA.S_mo_259250.K 2 :=
      (map_ofNat _ 2).symm
    rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hsq : ∀ x y : OMA.S_mo_259250.K, (x - y) ^ 2 = x ^ 2 - y ^ 2 := by
    intro x y
    have : (x - y) ^ 2 = x ^ 2 - y ^ 2 - 2 * (y * (x - y)) := by ring
    rw [this, h2, zero_mul, sub_zero]
  -- `{0}` is not open
  have hnd : ¬ IsOpen ({0} : Set OMA.S_mo_259250.K) := by
    intro ho
    have hn : ({0} : Set OMA.S_mo_259250.K) ∈ 𝓝 0 := ho.mem_nhds rfl
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hn
    set g := MonoidWithZeroHom.ValueGroup₀.embedding γ.1 with hg
    have hg0 : g ≠ 0 := by
      intro h
      have : γ.1 = 0 := by
        apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
        rw [← hg, h, map_zero]
      exact γ.ne_zero this
    obtain ⟨n, hn⟩ : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < g := by
      refine ⟨(WithZero.log g).natAbs + 1, ?_⟩
      conv_rhs => rw [← WithZero.exp_log hg0]
      rw [WithZero.exp_lt_exp]
      omega
    have hmem : ((PowerSeries.X : PowerSeries (ZMod 2)) : OMA.S_mo_259250.K) ^ n ∈
        ({0} : Set OMA.S_mo_259250.K) := by
      apply hγ
      show Valued.v.restrict _ < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding, LaurentSeries.valuation_X_pow]
      exact hn
    have hv := LaurentSeries.valuation_X_pow (K := ZMod 2) n
    rw [Set.mem_singleton_iff.1 hmem, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  refine ⟨fun x => ?_, ?_⟩
  · have heq : ∀ᶠ h in 𝓝[≠] (0 : OMA.S_mo_259250.K), ((x + h) ^ 2 - x ^ 2) / h = h := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have : (x + h) ^ 2 - x ^ 2 = h * h + 2 * (x * h) := by ring
      rw [this, h2, zero_mul, add_zero, mul_div_assoc, div_self hh, mul_one]
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' (heq.mono fun h hh => hh.symm)
  · rintro ⟨U, hU, ⟨x, hx⟩, hconst⟩
    have hsub : U = {x} := by
      ext y
      constructor
      · intro hy
        have := hconst y hy x hx
        have h0 : (y - x) ^ 2 = 0 := by rw [hsq, this, sub_self]
        exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h0)
      · rintro rfl; exact hx
    apply hnd
    have : ({0} : Set OMA.S_mo_259250.K) = (fun y => y + x) ⁻¹' U := by
      ext y; simp [hsub]
    rw [this]
    exact hU.preimage (continuous_add_const x)
