import OMAStatements.S_mo_61411

-- Credit: @Oceanswave
/-! Disproof of `mo-61411`: for `G = ℕ → Circle` and `H = {g | ∀ n, g n ^ 2 = 1}`, any continuous
local section of `G → G ⧸ H` induces a continuous square root on an unrestricted coordinate circle,
contradicting the intermediate value theorem on `[0, 2π]`. -/

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61411.main) := by
  intro h
  let G := ℕ → Circle
  let sqHom : G →* G :=
    { toFun := fun g n => g n ^ 2
      map_one' := funext fun _ => one_pow 2
      map_mul' := fun g₁ g₂ => funext fun n => mul_pow (g₁ n) (g₂ n) 2 }
  have hsq : Continuous sqHom := continuous_pi fun n => (continuous_apply n).pow 2
  have hH : IsClosed (sqHom.ker : Set G) := isClosed_singleton.preimage hsq
  rcases h G sqHom.ker hH with ⟨N, f, hN, hf, hsec⟩
  have hpre : (QuotientGroup.mk : G → G ⧸ sqHom.ker) ⁻¹' N ∈ 𝓝 (1 : G) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hN
  rw [nhds_pi, Filter.mem_pi] at hpre
  rcases hpre with ⟨I, hIfin, t, ht, hIt⟩
  let k : ℕ := hIfin.toFinset.sup id + 1
  have hk : k ∉ I := fun hmem => by
    have hle : k ≤ hIfin.toFinset.sup id := Finset.le_sup (f := id) (hIfin.mem_toFinset.mpr hmem)
    dsimp only [k] at hle; omega
  let ι : ℝ → G := fun x n => if n = k then Circle.exp (x / 2) else 1
  have hι : Continuous ι := continuous_pi fun n => by
    by_cases hn : n = k
    · have hfn : (fun x : ℝ => ι x n) = fun x => Circle.exp (x / 2) := funext fun _ => if_pos hn
      rw [hfn]
      exact Circle.exp.continuous.comp (continuous_id.div_const 2)
    · have hfn : (fun x : ℝ => ι x n) = fun _ => 1 := funext fun _ => if_neg hn
      rw [hfn]
      exact continuous_const
  have hmem : ∀ x : ℝ, (ι x : G ⧸ sqHom.ker) ∈ N := fun x => hIt fun i hi => by
    have hne : i ≠ k := fun h => hk (h ▸ hi)
    have h1 : (1 : Circle) ∈ t i := mem_of_mem_nhds (ht i)
    change (if i = k then Circle.exp (x / 2) else 1) ∈ t i
    rwa [if_neg hne]
  let ψ : ℝ → ℝ := fun x => (((Circle.exp (x / 2))⁻¹ * f (ι x : G ⧸ sqHom.ker) k : Circle) : ℂ).re
  have hψc : Continuous ψ := Complex.continuous_re.comp <| continuous_subtype_val.comp <|
    (Circle.exp.continuous.comp (continuous_id.div_const 2)).inv.mul <|
      (continuous_apply k).comp (hf.comp (QuotientGroup.continuous_mk.comp hι))
  have hψval : ∀ x : ℝ, ψ x = 1 ∨ ψ x = -1 := fun x => by
    have hq : (f (ι x : G ⧸ sqHom.ker) : G ⧸ sqHom.ker) = (ι x : G ⧸ sqHom.ker) := hsec _ (hmem x)
    have hker : (ι x)⁻¹ * f (ι x : G ⧸ sqHom.ker) ∈ sqHom.ker := QuotientGroup.eq.mp hq.symm
    have hk2 : ((Circle.exp (x / 2))⁻¹ * f (ι x : G ⧸ sqHom.ker) k) ^ 2 = 1 := by
      have hval : ((if k = k then Circle.exp (x / 2) else 1)⁻¹ * f (ι x : G ⧸ sqHom.ker) k) ^ 2 = 1 :=
        congrFun hker k
      rwa [if_pos rfl] at hval
    have hc2 : (((Circle.exp (x / 2))⁻¹ * f (ι x : G ⧸ sqHom.ker) k : Circle) : ℂ) ^ 2 = 1 := by
      rw [sq, ← Circle.coe_mul, ← sq, hk2, Circle.coe_one]
    rcases sq_eq_one_iff.mp hc2 with h1 | hm1
    · left; dsimp only [ψ]; rw [h1, Complex.one_re]
    · right; dsimp only [ψ]; rw [hm1, Complex.neg_re, Complex.one_re]
  have hqeq : (ι (2 * Real.pi) : G ⧸ sqHom.ker) = (ι 0 : G ⧸ sqHom.ker) := by
    apply QuotientGroup.eq.mpr
    show sqHom ((ι (2 * Real.pi))⁻¹ * ι 0) = 1
    funext n
    by_cases hn : n = k
    · change ((if n = k then Circle.exp (2 * Real.pi / 2) else 1)⁻¹ *
        (if n = k then Circle.exp (0 / 2) else 1)) ^ 2 = 1
      rw [if_pos hn, if_pos hn, mul_div_cancel_left₀ Real.pi two_ne_zero, zero_div,
        Circle.exp_zero, mul_one, ← Circle.exp_neg, sq, ← Circle.exp_add]
      have harg : -Real.pi + -Real.pi = ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [harg, Circle.exp_int_mul_two_pi]
    · change ((if n = k then Circle.exp (2 * Real.pi / 2) else 1)⁻¹ *
        (if n = k then Circle.exp (0 / 2) else 1)) ^ 2 = 1
      rw [if_neg hn, if_neg hn, inv_one, mul_one, one_pow]
  have hψneg : ψ (2 * Real.pi) = -ψ 0 := by
    change (((Circle.exp (2 * Real.pi / 2))⁻¹ * f (ι (2 * Real.pi) : G ⧸ sqHom.ker) k : Circle) : ℂ).re =
      -(((Circle.exp (0 / 2))⁻¹ * f (ι 0 : G ⧸ sqHom.ker) k : Circle) : ℂ).re
    rw [hqeq, mul_div_cancel_left₀ Real.pi two_ne_zero, zero_div, Circle.exp_zero, inv_one, one_mul,
      Circle.coe_mul, ← Circle.exp_neg, Circle.coe_exp, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_mul, Complex.neg_re]
  have h02pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rcases hψval 0 with h0 | h0
  · have h2 : ψ (2 * Real.pi) = -1 := by rw [hψneg, h0]
    rcases intermediate_value_Icc' h02pi hψc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (ψ (2 * Real.pi)) (ψ 0) by rw [h0, h2]; exact ⟨by norm_num, by norm_num⟩) with
      ⟨t, _, ht0⟩
    rcases hψval t with ht | ht <;> linarith
  · have h2 : ψ (2 * Real.pi) = 1 := by rw [hψneg, h0]; norm_num
    rcases intermediate_value_Icc h02pi hψc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (ψ 0) (ψ (2 * Real.pi)) by rw [h0, h2]; exact ⟨by norm_num, by norm_num⟩) with
      ⟨t, _, ht0⟩
    rcases hψval t with ht | ht <;> linarith
