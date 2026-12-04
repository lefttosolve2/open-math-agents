import OMAStatements.S_arxiv_1803_10224
import Mathlib.Tactic.LinearCombination

open Filter Asymptotics
open scoped Topology

namespace OMA.S_arxiv_1803_10224

lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
  rw [← Complex.cpow_mul_nat]
  have h : (1 / 2 : ℂ) * (↑(2 : ℕ) : ℂ) = 1 := by norm_num
  rw [h, Complex.cpow_one]

lemma ratio_eq_iff {x r s : ℂ} (hx : x - 1 ≠ 0) (hrs : r + s ≠ 0) :
    x / (x - 1) = (r - s) / (r + s) ↔ r = s * (1 - 2 * x) := by
  rw [div_eq_div_iff hx hrs]
  constructor <;> intro h <;> linear_combination h

end OMA.S_arxiv_1803_10224

open OMA.S_arxiv_1803_10224 (cpow_half_sq ratio_eq_iff)

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hA hj
  let L : Filter ℂ := 𝓝[≠] (0 : ℂ)
  let u (q : ℂ) := 1 + q * A q
  let δ (q : ℂ) := q / u q
  let v (q : ℂ) := (1 - δ q) ^ (1 / 2 : ℂ)
  let x (q : ℂ) := (1 - v q) / 2
  let s (q : ℂ) := j q ^ (1 / 2 : ℂ)
  let r (q : ℂ) := s q * v q
  have hq : Tendsto (fun q : ℂ => q) L (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hA₀ : Tendsto A L (𝓝 (A 0)) := hA.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto u L (𝓝 1) := by
    simpa [u] using (tendsto_const_nhds (x := (1 : ℂ))).add (hq.mul hA₀)
  have hδ : Tendsto δ L (𝓝 0) := by
    change Tendsto ((fun q : ℂ => q) / u) L (𝓝 (0 : ℂ))
    simpa only [zero_div] using hq.div hu one_ne_zero
  have hv : Tendsto v L (𝓝 1) := by
    have hbase : Tendsto (fun q => 1 - δ q) L (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hδ
    simpa [v] using hbase.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ)))
      Complex.one_mem_slitPlane
  have hsum : Tendsto (fun q => 1 + v q) L (𝓝 (2 : ℂ)) := by
    convert (tendsto_const_nhds (x := (1 : ℂ))).add hv using 1
    norm_num
  have hune : ∀ᶠ q in L, u q ≠ 0 := hu.eventually_ne one_ne_zero
  have hvne : ∀ᶠ q in L, 1 + v q ≠ 0 := hsum.eventually_ne (by norm_num)
  have hvsq (q : ℂ) : v q ^ (2 : ℕ) = 1 - δ q := cpow_half_sq _
  have hqne : ∀ᶠ q in L, q ≠ 0 := self_mem_nhdsWithin
  have hjrel : ∀ᶠ q in L, j q * δ q = d ∧ j q ≠ 0 := by
    filter_upwards [hqne, hune, hj] with q hq' hu' hj'
    have h : j q * δ q = d := by
      change j q * (q / u q) = d
      rw [← mul_div_assoc]
      apply (div_eq_iff hu').2
      rw [hj']
      change d * (q⁻¹ + A q) * q = d * (1 + q * A q)
      rw [mul_assoc, add_mul, inv_mul_cancel₀ hq', mul_comm (A q) q]
    refine ⟨h, fun hz => hd ?_⟩
    simpa [hz] using h.symm
  have hjv {q : ℂ} (h : j q * δ q = d) : j q * v q ^ (2 : ℕ) = j q - d := by
    rw [hvsq, mul_sub, mul_one, h]
  have hvx (q : ℂ) : 1 - 2 * x q = v q := by
    dsimp [x]
    ring
  refine ⟨x, r, s, ?_, ?_, ?_⟩
  · -- Rationalization and the quadratic relation give a convergent remainder coefficient.
    let b (q : ℂ) := (2 * u q * (1 + v q))⁻¹
    let c (q : ℂ) := b q ^ (2 : ℕ) - A q / (4 * u q)
    have hbden : Tendsto (fun q => 2 * u q * (1 + v q)) L (𝓝 (4 : ℂ)) := by
      convert ((tendsto_const_nhds (x := (2 : ℂ))).mul hu).mul hsum using 1
      norm_num
    have hb : Tendsto b L (𝓝 ((4 : ℂ)⁻¹)) := hbden.inv₀ (by norm_num)
    have hAden : Tendsto (fun q => 4 * u q) L (𝓝 (4 : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (4 : ℂ))).mul hu
    have hc : Tendsto c L (𝓝 (((4 : ℂ)⁻¹) ^ (2 : ℕ) - A 0 / 4)) :=
      (hb.pow 2).sub (hA₀.div hAden (by norm_num))
    have hmodel : (fun q => c q * q ^ (2 : ℕ)) =O[L] (fun q => q ^ (2 : ℕ)) := by
      simpa only [one_mul] using (hc.isBigO_one ℂ).mul
        (isBigO_refl (fun q : ℂ => q ^ (2 : ℕ)) L)
    refine hmodel.congr' ?_ EventuallyEq.rfl
    filter_upwards [hune, hvne] with q hu' hv'
    have hfactor : x q = b q * q := by
      change (1 - v q) / 2 = (2 * u q * (1 + v q))⁻¹ * q
      rw [← div_eq_inv_mul]
      apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hu') hv')).2
      calc
        _ = (1 - v q ^ (2 : ℕ)) * u q := by ring
        _ = q := by rw [hvsq]; simp [δ, hu']
    have hquad : 4 * (x q - x q ^ (2 : ℕ)) = δ q := by
      dsimp [x]
      linear_combination -hvsq q
    have hδquarter : δ q / 4 - q / 4 = -(A q / (4 * u q)) * q ^ (2 : ℕ) := by
      have hu' : 1 + q * A q ≠ 0 := hu'
      dsimp [δ, u]
      field_simp [hu']
      ring
    symm
    calc
      x q - q / 4 = x q ^ (2 : ℕ) + (δ q / 4 - q / 4) := by
        linear_combination (1 / 4 : ℂ) * hquad
      _ = c q * q ^ (2 : ℕ) := by rw [hfactor, hδquarter]; dsimp [c]; ring
  · filter_upwards [hjrel, hvne] with q ⟨hδq, hjq⟩ hv'
    have hs : s q ^ (2 : ℕ) = j q := cpow_half_sq _
    have hsne : s q ≠ 0 := by
      intro hz
      exact hjq (by simpa [hz] using hs.symm)
    have hxne : x q - 1 ≠ 0 := by
      intro h
      apply hv'
      linear_combination -2 * h - hvx q
    have hrs : r q + s q ≠ 0 := by
      rw [show r q + s q = s q * (1 + v q) by dsimp [r]; ring]
      exact mul_ne_zero hsne hv'
    refine ⟨?_, hs, hxne, hrs, (ratio_eq_iff hxne hrs).2 ?_⟩
    · change (s q * v q) ^ (2 : ℕ) = j q - d
      rw [mul_pow, hs, hjv hδq]
    · rw [hvx]
  · intro y r' s' hy hyrel
    have hyroot : Tendsto (fun q => 1 - 2 * y q + v q) L (𝓝 (2 : ℂ)) := by
      convert ((tendsto_const_nhds (x := (1 : ℂ))).sub
        ((tendsto_const_nhds (x := (2 : ℂ))).mul hy)).add hv using 1
      norm_num
    filter_upwards [hyrel, hjrel, hyroot.eventually_ne (by norm_num : (2 : ℂ) ≠ 0)] with
      q ⟨hrsq, hssq, hyne, hrsne, hratio⟩ ⟨hδq, hjq⟩ hrootne
    have hr : r' q = s' q * (1 - 2 * y q) := (ratio_eq_iff hyne hrsne).1 hratio
    have hsq : (1 - 2 * y q) ^ (2 : ℕ) = v q ^ (2 : ℕ) := by
      apply mul_left_cancel₀ hjq
      calc
        j q * (1 - 2 * y q) ^ (2 : ℕ) = r' q ^ (2 : ℕ) := by rw [hr, mul_pow, hssq]
        _ = j q - d := hrsq
        _ = j q * v q ^ (2 : ℕ) := (hjv hδq).symm
    have hprod : (1 - 2 * y q - v q) * (1 - 2 * y q + v q) = 0 := by
      linear_combination hsq
    have heq : 1 - 2 * y q = v q :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hrootne)
    change y q = x q
    linear_combination (1 / 2 : ℂ) * (hvx q - heq)
