import OMAStatements.S_mo_217995

open Filter Set Topology
open scoped BigOperators

private abbrev I := ZMod 6
private abbrev V := I → ℝ

private noncomputable def cost (a : V) : ℝ := ∑ i, a i ^ 2 / a (i + 1)
private noncomputable def mass (a : V) : ℝ := ∑ i, a i ^ 4
/-- Scale-invariant objective whose critical points give periodic recurrence orbits. -/
private noncomputable def ratio (a : V) : ℝ := cost a ^ 4 / mass a

private theorem term_le_cost {a : V} (ha : ∀ i, 0 ≤ a i) (i : I) :
    a i ^ 2 / a (i + 1) ≤ cost a :=
  Finset.single_le_sum (f := fun j => a j ^ 2 / a (j + 1))
    (fun j _ => div_nonneg (sq_nonneg (a j)) (ha (j + 1))) (Finset.mem_univ i)

private theorem term_le_mass (a : V) (i : I) : a i ^ 4 ≤ mass a :=
  Finset.single_le_sum (f := fun j => a j ^ 4)
    (fun j _ => by positivity) (Finset.mem_univ i)

private theorem mass_pos {a : V} (ha : ∀ i, 0 < a i) : 0 < mass a :=
  (pow_pos (ha 0) 4).trans_le (term_le_mass a 0)

private theorem cost_pos {a : V} (ha : ∀ i, 0 < a i) : 0 < cost a :=
  (div_pos (sq_pos_of_pos (ha 0)) (ha (0 + 1))).trans_le
    (term_le_cost (fun i => (ha i).le) 0)

/-- A compact section of the sublevel set. A zero coordinate would force all coordinates to vanish. -/
private def feasible : Set V :=
  {a | (∀ i, 0 ≤ a i) ∧ mass a = 1 ∧ ∀ i, a i ^ 2 ≤ 4 * a (i + 1)}

private theorem feasible_pos {a : V} (ha : a ∈ feasible) (i : I) : 0 < a i := by
  refine lt_of_le_of_ne (ha.1 _) (fun hz => ?_)
  have zeros (n : ℕ) : a (i - n) = 0 := by
    induction n with
    | zero => simpa using hz.symm
    | succ n ih =>
      have h := ha.2.2 (i - (↑(n + 1) : I))
      rw [show i - (↑(n + 1) : I) + 1 = i - (n : I) by push_cast; ring, ih] at h
      nlinarith [sq_nonneg (a (i - (↑(n + 1) : I)))]
  have allZero (j : I) : a j = 0 := by
    simpa using zeros (i - j).val
  have hm := ha.2.1
  simp [mass, allZero] at hm

private theorem feasible_compact : IsCompact feasible := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : I => isCompact_Icc (a := (0 : ℝ)) (b := 1))
  · have hf : feasible = (⋂ i : I, {a : V | 0 ≤ a i}) ∩
        ({a : V | mass a = 1} ∩ (⋂ i : I, {a : V | a i ^ 2 ≤ 4 * a (i + 1)})) := by
      ext a
      simp [feasible]
    rw [hf]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      ((isClosed_eq (by unfold mass; fun_prop) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)))
  · intro a ha
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    intro i
    refine ⟨ha.1 i, le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) zero_le_one ?_⟩
    simpa only [one_pow, ha.2.1] using term_le_mass a i

private theorem normalized_witness {a : V} (ha : ∀ i, 0 < a i) (hr : ratio a < 216) :
    ∃ b ∈ feasible, ratio b = ratio a := by
  let t := Real.sqrt (Real.sqrt (mass a))
  have ht : 0 < t := Real.sqrt_pos.2 (Real.sqrt_pos.2 (mass_pos ha))
  have ht4 : t ^ 4 = mass a := by
    dsimp [t]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (mass_pos ha).le]
  let b : V := fun i => a i / t
  have hb (i : I) : 0 < b i := div_pos (ha i) ht
  have hcost : cost b = cost a / t := by
    unfold cost
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [b]
    field_simp [(ha (i + 1)).ne', ht.ne']
  have hmass : mass b = 1 := by
    unfold mass b
    simp only [div_pow, ← Finset.sum_div]
    rw [ht4]
    exact div_self (mass_pos ha).ne'
  have hratio : ratio b = ratio a := by
    rw [ratio, hmass, div_one, hcost, div_pow, ht4]
    rfl
  have hc : cost b < 4 := by
    apply (pow_lt_pow_iff_left₀ (cost_pos hb).le (by norm_num) (by decide : (4 : ℕ) ≠ 0)).mp
    calc
      cost b ^ 4 = ratio a := by simpa only [ratio, hmass, div_one] using hratio
      _ < (4 : ℝ) ^ 4 := hr.trans (by norm_num)
  refine ⟨b, ⟨fun i => (hb i).le, hmass, fun i => ?_⟩, hratio⟩
  exact (div_le_iff₀ (hb (i + 1))).mp
    ((term_le_cost (fun j => (hb j).le) i).trans hc.le)

/-- A positive test vector with objective strictly below the constant-vector value. -/
private def sample : V := fun i =>
  if i = 0 ∨ i = 1 then 6 else if i = 2 ∨ i = 5 then 5 else 4

private theorem sample_good : (∀ i, 0 < sample i) ∧ ratio sample < 216 := by
  constructor
  · intro i
    unfold sample
    split_ifs <;> norm_num
  · have hF : cost sample = 1849 / 60 := by
      unfold cost
      rw [← (ZMod.finEquiv 6).toEquiv.sum_comp]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change (6 : ℝ) ^ 2 / 6 + (6 ^ 2 / 5 + (5 ^ 2 / 4 + (4 ^ 2 / 4 +
        (4 ^ 2 / 5 + 5 ^ 2 / 6)))) = _
      norm_num
    have hG : mass sample = 4354 := by
      unfold mass
      rw [← (ZMod.finEquiv 6).toEquiv.sum_comp]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change (6 : ℝ) ^ 4 + (6 ^ 4 + (5 ^ 4 + (4 ^ 4 + (4 ^ 4 + 5 ^ 4)))) = _
      norm_num
    norm_num [ratio, hF, hG]

private theorem exists_minimizer :
    ∃ a : V, (∀ i, 0 < a i) ∧ ratio a < 216 ∧
      ∀ b : V, (∀ i, 0 < b i) → ratio a ≤ ratio b := by
  obtain ⟨b, hb, heq⟩ := normalized_witness sample_good.1 sample_good.2
  have hcont : ContinuousOn ratio feasible := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hF : ContinuousAt cost x := by
      unfold cost
      fun_prop (disch := exact (feasible_pos hx _).ne')
    have hG : Continuous mass := by unfold mass; fun_prop
    exact (hF.pow 4).div hG.continuousAt (mass_pos (feasible_pos hx)).ne'
  obtain ⟨a, ha, hmin⟩ := feasible_compact.exists_isMinOn ⟨b, hb⟩ hcont
  have hlt : ratio a < 216 := (hmin hb).trans_lt (heq ▸ sample_good.2)
  refine ⟨a, feasible_pos ha, hlt, fun y hy => ?_⟩
  by_cases hy' : ratio y < 216
  · obtain ⟨z, hz, he⟩ := normalized_witness hy hy'
    exact (hmin hz).trans_eq he
  · exact hlt.le.trans (le_of_not_gt hy')

private theorem stationarity {a : V} (ha : ∀ i, 0 < a i)
    (hmin : ∀ b : V, (∀ i, 0 < b i) → ratio a ≤ ratio b) (i : I) :
    2 * (a i / a (i + 1)) - (a (i - 1) / a i) ^ 2 =
      (cost a / mass a) * a i ^ 3 := by
  classical
  let ε (j : I) : ℝ := if j = i then 1 else 0
  let path (t : ℝ) (j : I) : ℝ := a j + t * ε j
  have hp0 (j : I) : path 0 j = a j := by simp [path]
  have hp (j : I) : HasDerivAt (fun t => path t j) (ε j) 0 := by
    simpa only [path, zero_add, id_eq, one_mul] using
      (hasDerivAt_const 0 (a j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (ε j))
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 < path t j := by
    rw [Filter.eventually_all]
    intro j
    exact (hp j).continuousAt.eventually (lt_mem_nhds (show 0 < path 0 j by rw [hp0]; exact ha j))
  have hlocal : IsLocalMin (fun t => ratio (path t)) 0 := by
    have h0 : path 0 = a := funext hp0
    change ∀ᶠ t in 𝓝 0, ratio (path 0) ≤ ratio (path t)
    filter_upwards [hn] with t ht
    simpa only [h0] using hmin _ ht
  have hF : HasDerivAt (fun t => cost (path t))
      (∑ j, (2 * (a j / a (j + 1)) * ε j -
        (a j / a (j + 1)) ^ 2 * ε (j + 1))) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    have hj : (2 * a j * ε j * a (j + 1) - a j ^ 2 * ε (j + 1)) / a (j + 1) ^ 2 =
        2 * (a j / a (j + 1)) * ε j - (a j / a (j + 1)) ^ 2 * ε (j + 1) := by
      field_simp [(ha (j + 1)).ne']
    simpa only [hp0, Nat.reduceSubDiff, Nat.cast_ofNat, pow_one, hj] using
      ((hp j).fun_pow 2).fun_div (hp (j + 1))
        (by simpa only [hp0] using (ha (j + 1)).ne')
  have hG : HasDerivAt (fun t => mass (path t)) (∑ j, 4 * a j ^ 3 * ε j) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [hp0, Nat.reduceSubDiff, Nat.cast_ofNat] using (hp j).fun_pow 4
  have hsum1 : (∑ j, 2 * (a j / a (j + 1)) * ε j) = 2 * (a i / a (i + 1)) := by
    simp [ε, mul_ite]
  have hsum2 : (∑ j, (a j / a (j + 1)) ^ 2 * ε (j + 1)) =
      (a (i - 1) / a i) ^ 2 := by
    rw [Finset.sum_eq_single (i - 1)]
    · simp [ε]
    · intro j _ hj
      rw [show ε (j + 1) = 0 from if_neg (fun h => hj (eq_sub_of_add_eq h)), mul_zero]
    · simp
  have hsum3 : (∑ j, 4 * a j ^ 3 * ε j) = 4 * a i ^ 3 := by
    simp [ε, mul_ite]
  rw [Finset.sum_sub_distrib, hsum1, hsum2] at hF
  rw [hsum3] at hG
  have hh := (hF.fun_pow 4).fun_div hG (by
    rw [show path 0 = a from funext hp0]
    exact (mass_pos ha).ne')
  have hh0 := hh.deriv.symm.trans hlocal.deriv_eq_zero
  rw [show path 0 = a from funext hp0] at hh0
  norm_num at hh0
  have hmp := (mass_pos ha).ne'
  have hnum := hh0.resolve_right hmp
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hmp).mpr
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
    (pow_ne_zero 3 (cost_pos ha).ne'))
  linear_combination hnum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217995.main) := by
  intro h
  obtain ⟨a, ha, hlt, hmin⟩ := exists_minimizer
  let s : I → ℝ := fun j => a j / a (j + 1)
  let r : ℕ → ℝ := fun i => s i
  have hs (j : I) : 0 < s j := div_pos (ha j) (ha (j + 1))
  have he (j : I) : s (j + 1) - s j ^ 2 / 2 =
      (cost a / mass a) * a (j + 1) ^ 3 / 2 := by
    have hj := stationarity ha hmin (j + 1)
    simp only [add_sub_cancel_right] at hj
    change 2 * s (j + 1) - s j ^ 2 = _ at hj
    linarith
  have hd : r 0 ^ 2 / 2 < r 1 := by
    have hj := he 0
    change r 1 - r 0 ^ 2 / 2 = _ at hj
    have hp : 0 < (cost a / mass a) * a (0 + 1) ^ 3 / 2 := by
      exact div_pos (mul_pos (div_pos (cost_pos ha) (mass_pos ha)) (pow_pos (ha _) _))
        (by norm_num)
    linarith
  have hrec (i : ℕ) : r (i + 2) =
      r (i + 1) ^ 2 / 2 + (r (i + 1) - r i ^ 2 / 2) / r (i + 1) ^ 3 := by
    have hz (j : I) : (s (j + 1)) ^ 3 =
        a (j + 1) ^ 3 / a (j + 1 + 1) ^ 3 := by simp [s, div_pow]
    simp only [r, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show (i : I) + 2 = (i : I) + 1 + 1 by ring,
      ← sub_eq_iff_eq_add', he ((i : I) + 1), he (i : I), hz]
    field_simp [(ha ((i : I) + 1)).ne', (ha ((i : I) + 1 + 1)).ne']
  have hall := h r (hs 0) hd hrec ⟨6, by decide, fun i => by
    simp only [r, Nat.cast_add, ZMod.natCast_self, add_zero]⟩
  have hs1 (i : I) : s i = 1 := by simpa only [r, ZMod.natCast_zmod_val] using hall i.val
  have hae (i : I) : a i = a (i + 1) := by
    simpa only [s, div_eq_one_iff_eq (ha (i + 1)).ne'] using hs1 i
  have hconst (n : ℕ) : a (n : I) = a 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [Nat.cast_succ, ← hae (n : I)] using ih
  have hcon (i : I) : a i = a 0 := by simpa only [ZMod.natCast_zmod_val] using hconst i.val
  have hflat : ratio a = 216 := by
    rw [ratio, cost, mass]
    simp only [hcon, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [(ha 0).ne']
    ring
  linarith
