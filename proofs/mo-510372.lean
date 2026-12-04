import OMAStatements.S_mo_510372
open Filter OMA.S_mo_510372
open scoped Topology

private lemma balanced (a : ℤ) : ∀ᶠ n : ℕ in atTop, centered n (a : Cyclic n) = a := by
  filter_upwards [eventually_ge_atTop (2*a.natAbs+1)] with n hn
  have hpow : n < 2^n := Nat.lt_two_pow_self
  have hnum : 2*a.natAbs < 2^n := by omega
  have h : 2*(a.natAbs:ℤ) < (2^n:ℕ) := by exact_mod_cast hnum
  rw [Int.natCast_natAbs] at h
  unfold centered
  simp only [ZMod.val_intCast]
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at h
    rw [Int.emod_eq_of_lt ha (by omega),if_pos h]
  · rw [abs_of_neg (by omega : a < 0)] at h
    rw [Int.emod_eq_add_self_emod,Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

private lemma approx (x : UnitAddCircle) : ∃ u : (n : ℕ) → Cyclic n,
    Tendsto (fun n => ZMod.toAddCircle (u n)) atTop (𝓝 x) := by
  let a := AddCircle.equivIco (1:ℝ) 0 x
  refine ⟨fun n => (⌊(a:ℝ)*(2:ℝ)^n⌋₊:ℕ),?_⟩
  have ha : 0 ≤ (a:ℝ) := a.property.1
  have h := (tendsto_nat_floor_mul_div_atTop ha).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have h' := ((AddCircle.continuous_mk' (1:ℝ)).tendsto (a:ℝ)).comp h
  simpa [Function.comp_def,ZMod.toAddCircle_natCast,a,AddCircle.coe_equivIco] using h'

theorem OMA.solution : type_of% @OMA.S_mo_510372.main := by
  constructor
  · intro a b
    filter_upwards [balanced a,balanced b,balanced (a+b)] with n ha hb hc
    exact ⟨ha,hb,by simpa using hc⟩
  · intro x y
    obtain ⟨u,hu⟩ := approx x
    obtain ⟨v,hv⟩ := approx y
    refine ⟨u,v,hu,hv,by simpa using hu.add hv,?_⟩
    intro a
    simpa [pairing,← zsmul_eq_mul] using hu.const_smul a

