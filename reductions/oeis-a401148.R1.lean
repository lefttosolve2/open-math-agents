import OMAStatements.S_oeis_a401148

namespace OMA.R_oeis_a401148_R1

open Filter
open scoped BigOperators Topology

/-- Starting value at offset `j` in the admissible open interval for step `d`. -/
private def start (d j : ℕ) : ℕ := d * (d - 2) + j

private noncomputable def quadrupleWeight (p d : ℕ) : ℝ :=
  if p.Prime ∧ (p + d).Prime ∧ (p + 2 * d).Prime ∧ (p + 3 * d).Prime then
    Real.log p * Real.log (p + d : ℕ) * Real.log (p + 2 * d : ℕ) *
      Real.log (p + 3 * d : ℕ)
  else 0

private noncomputable def primeMass (D : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico D (2 * D),
    ∑ j ∈ Finset.Ioo 0 (6 * t), quadrupleWeight (start (6 * t) j) (6 * t)

/-- The residues of `p` for which one of the four terms is zero modulo `q`. -/
private noncomputable def forbidden (q d : ℕ) : Finset (ZMod q) := by
  classical
  exact Finset.univ.image fun i : Fin 4 => -((i.val : ZMod q) * (d : ZMod q))

private theorem forbidden_card {q d : ℕ} (hq : q.Prime) (hd : 6 ∣ d) :
    (forbidden q d).card = if q ∣ d then 1 else 4 := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  by_cases hqd : q ∣ d
  · have hz : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr hqd
    simp [forbidden, hz, hqd, Finset.image_const Finset.univ_nonempty]
  · have hz : (d : ZMod q) ≠ 0 := fun h => hqd ((ZMod.natCast_eq_zero_iff d q).mp h)
    have hlarge : 4 ≤ q := by
      by_contra! hlt
      have hsmall : q = 2 ∨ q = 3 := by have := hq.two_le; omega
      rcases hsmall with rfl | rfl
      · exact hqd ((by decide : 2 ∣ 6).trans hd)
      · exact hqd ((by decide : 3 ∣ 6).trans hd)
    have hinj : Function.Injective (fun i : Fin 4 => -((i.val : ZMod q) * (d : ZMod q))) := by
      intro i j hij
      have hcast := mul_right_cancel₀ hz (neg_injective hij)
      apply Fin.ext
      simpa [ZMod.val_natCast_of_lt (i.isLt.trans_le hlarge),
        ZMod.val_natCast_of_lt (j.isLt.trans_le hlarge)] using congrArg ZMod.val hcast
    simp [forbidden, hqd, Finset.card_image_of_injective _ hinj]

private noncomputable def localFactor (q d : ℕ) : ℝ :=
  (1 - ((forbidden q d).card : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 4

private noncomputable def expectedMass (D : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico D (2 * D),
    ((6 * t - 1 : ℕ) : ℝ) *
      ∏ q ∈ (Finset.Icc 2 D).filter Nat.Prime, localFactor q (6 * t)

/-- A dyadic average of the Hardy–Littlewood prediction for logarithmically weighted
prime quadruples in the open intervals for steps divisible by six. -/
def H1 : Prop :=
  Tendsto (fun D : ℕ => (primeMass D - expectedMass D) / (D : ℝ) ^ 2) atTop (𝓝 0)

/-- The mean truncated singular-series mass has a positive lower bound at the area scale.
For each prime the forbidden residue count is one when it divides the step and four otherwise. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, c ≤ expectedMass D / (D : ℝ) ^ 2

private theorem quadrupleWeight_nonneg (p d : ℕ) : 0 ≤ quadrupleWeight p d := by
  unfold quadrupleWeight
  split_ifs with h
  · have log_nonneg {n : ℕ} (hp : n.Prime) : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (log_nonneg h.1) (log_nonneg h.2.1))
      (log_nonneg h.2.2.1)) (log_nonneg h.2.2.2)
  · exact le_rfl

private theorem extract_quadruple {D : ℕ} (hD : 0 < D) (hmass : 0 < primeMass D) :
    ∃ p : ℕ, p.Prime ∧ (∃ d : ℕ, Even d ∧ p + d < d ^ 2 ∧ d ^ 2 < p + 2 * d ∧
      (p + d).Prime ∧ (p + 2 * d).Prime ∧ (p + 3 * d).Prime) ∧ D < p := by
  unfold primeMass at hmass
  obtain ⟨t, ht, hinner⟩ := (Finset.sum_pos_iff_of_nonneg (fun t _ =>
    Finset.sum_nonneg fun j _ => quadrupleWeight_nonneg (start (6 * t) j) (6 * t))).mp hmass
  obtain ⟨j, hj, hw⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ =>
    quadrupleWeight_nonneg (start (6 * t) j) (6 * t))).mp hinner
  let d := 6 * t
  let p := start d j
  change 0 < quadrupleWeight p d at hw
  have hpr : p.Prime ∧ (p + d).Prime ∧ (p + 2 * d).Prime ∧ (p + 3 * d).Prime := by
    by_contra hbad
    simpa [quadrupleWeight, hbad] using hw
  have hDt : D ≤ t := (Finset.mem_Ico.mp ht).1
  obtain ⟨hjpos, hjlt⟩ := Finset.mem_Ioo.mp hj
  change j < d at hjlt
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hbase : d * (d - 2) + 2 * d = d ^ 2 := by
    calc
      d * (d - 2) + 2 * d = d * (d - 2 + 2) := by ring
      _ = d ^ 2 := by rw [Nat.sub_add_cancel hd, pow_two]
  have hpform : p = d * (d - 2) + j := rfl
  have hdp : d ≤ p := by
    have hmul := Nat.mul_le_mul_left d (show 1 ≤ d - 2 by dsimp [d]; omega)
    simp only [mul_one] at hmul
    omega
  have hDlt : D < d := by dsimp [d]; omega
  have heven : Even d := ⟨3 * t, by dsimp [d]; omega⟩
  exact ⟨p, hpr.1, ⟨d, heven, by omega, by omega, hpr.2⟩, hDlt.trans_le hdp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401148.main := by
  intro herror hlocal
  obtain ⟨c, hc, hlocal⟩ := hlocal
  have herror' := (tendsto_order.mp herror).1 (-c / 2) (by linarith : -c / 2 < 0)
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨D, hD, hE, hL⟩ := ((eventually_ge_atTop (a + 1)).and (herror'.and hlocal)).exists
  have hDpos : 0 < D := by omega
  have hnorm : 0 < (D : ℝ) ^ 2 := by positivity
  have hmass : 0 < primeMass D := by
    have hlow := (lt_div_iff₀ hnorm).mp hE
    have hbound := (le_div_iff₀ hnorm).mp hL
    have hprod : 0 < c * (D : ℝ) ^ 2 := mul_pos hc hnorm
    linarith
  obtain ⟨p, hp, hd, hpD⟩ := extract_quadruple hDpos hmass
  exact ⟨p, ⟨hp, hd⟩, by omega⟩

end OMA.R_oeis_a401148_R1
