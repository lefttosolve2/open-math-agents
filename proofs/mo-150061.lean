import OMAStatements.S_mo_150061
import Mathlib

open OMA.S_mo_150061 Set Filter
open scoped Topology

private abbrev G := Multiplicative ℝ
private abbrev X := Icc (0 : ℝ) 1 × AddCircle (1 : ℝ)

private def act : MulAction G X where
  smul g p := (p.1, (↑((p.1 : ℝ) * Multiplicative.toAdd g) : AddCircle (1 : ℝ)) + p.2)
  one_smul p := Prod.ext rfl (by change (↑((p.1 : ℝ) * Multiplicative.toAdd 1) : AddCircle (1 : ℝ)) + p.2 = p.2; simp)
  mul_smul g₁ g₂ p := Prod.ext rfl (by change (↑((p.1 : ℝ) * Multiplicative.toAdd (g₁ * g₂)) : AddCircle (1 : ℝ)) + p.2 = (↑((p.1 : ℝ) * Multiplicative.toAdd g₁) : AddCircle (1 : ℝ)) + ((↑((p.1 : ℝ) * Multiplicative.toAdd g₂) : AddCircle (1 : ℝ)) + p.2); simp [mul_add, add_assoc])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150061.main) := by
  intro hmain
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : MulAction G X := act
  let _ : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.mpr fun g =>
    continuous_fst.prodMk (((AddCircle.continuous_mk' 1).comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).add continuous_snd)⟩
  have hcl : IsClosed (AccumulationOfOrbits G X) := hmain G X
  let pt (n : ℕ) : Icc (0 : ℝ) 1 := ⟨1 / (n + 1 : ℝ), by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  have hmem (n : ℕ) : (pt n, (0 : AddCircle (1 : ℝ))) ∈ AccumulationOfOrbits G X := by
    refine ⟨(pt n, 0), fun k => (pt n, ↑(1 / (k + 2 : ℝ))), ?_, ?_, ?_⟩
    · intro a b hab
      obtain ⟨z, hz⟩ := QuotientAddGroup.eq.mp (congrArg Prod.snd hab :
        (↑(1 / (a + 2 : ℝ)) : AddCircle (1 : ℝ)) = ↑(1 / (b + 2 : ℝ)))
      have hzR : (z : ℝ) = 1 / (b + 2 : ℝ) - 1 / (a + 2 : ℝ) := by simpa [sub_eq_neg_add] using hz
      have hlt : |1 / (b + 2 : ℝ) - 1 / (a + 2 : ℝ)| < 1 := by
        rw [abs_lt]
        have ha1 : (0 : ℝ) < 1 / (a + 2 : ℝ) := by positivity
        have hb1 : (0 : ℝ) < 1 / (b + 2 : ℝ) := by positivity
        have ha2 : 1 / (a + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hb2 : 1 / (b + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
        constructor <;> linarith
      have hz0 : z = 0 := by
        have : |(z : ℝ)| < 1 := hzR ▸ hlt
        exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast this)
      have heq : (1 : ℝ) / (a + 2 : ℝ) = 1 / (b + 2 : ℝ) := by rw [hz0, Int.cast_zero] at hzR; linarith
      have : (a : ℝ) + 2 = (b : ℝ) + 2 := by simpa using congrArg Inv.inv heq
      exact_mod_cast (show (a : ℝ) = b by linarith)
    · intro k
      refine ⟨Multiplicative.ofAdd (1 / ((k + 2 : ℝ) * (pt n : ℝ))), ?_⟩
      change (pt n, (↑((pt n : ℝ) * (1 / ((k + 2 : ℝ) * (pt n : ℝ)))) : AddCircle (1 : ℝ)) + 0) = _
      have hpos : (pt n : ℝ) ≠ 0 := by dsimp [pt]; positivity
      rw [add_zero]; congr 2; field_simp
    · refine tendsto_const_nhds.prodMk_nhds ?_
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def] using (AddCircle.continuous_mk' 1).continuousAt.tendsto.comp h0
  let o : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have ht : Tendsto (fun n => (pt n, (0 : AddCircle (1 : ℝ)))) atTop (𝓝 (o, 0)) :=
    (tendsto_subtype_rng.mpr (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).prodMk_nhds tendsto_const_nhds
  obtain ⟨p, s, hinj, horb, hs⟩ := hcl.mem_of_tendsto ht (Eventually.of_forall hmem)
  have hfst (n : ℕ) : (s n).1 = p.1 := by obtain ⟨g, hg⟩ := horb n; exact (congrArg Prod.fst hg).symm
  have hp : p.1 = o := by
    simpa [Function.comp_def, hfst] using
      (continuous_fst.continuousAt (x := (o, (0 : AddCircle (1 : ℝ))))).tendsto.comp hs
  have hall (n : ℕ) : s n = p := by
    obtain ⟨g, hg⟩ := horb n
    rw [← hg]; change (p.1, (↑((p.1 : ℝ) * Multiplicative.toAdd g) : AddCircle (1 : ℝ)) + p.2) = p
    rw [show (p.1 : ℝ) = 0 from congrArg Subtype.val hp, zero_mul, AddCircle.coe_zero, zero_add]
  exact Nat.zero_ne_one (hinj ((hall 0).trans (hall 1).symm))
