import OMAStatements.S_mo_456324

open OMA.S_mo_456324

namespace OMA.P_mo_456324

private noncomputable def inward : Fin 3 → P :=
  ![(0, 1), (Real.sqrt 3 / 2, -1 / 2), (-Real.sqrt 3 / 2, -1 / 2)]

private noncomputable def along (a : ℝ) (i : Fin 3) : P :=
  (a * (inward i).1, a * (inward i).2)

-- The coordinate calculation for equilateral points also appears in
-- Erdos668.erdos_668.variants.four_points.
private theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private theorem normal_unit (i : Fin 3) : dot (inward i) (inward i) = 1 := by
  fin_cases i <;> norm_num [inward, dot] <;> nlinarith only [sqrt_three_sq]

private theorem normal_pair (i j : Fin 3) (hne : i ≠ j) :
    dot (inward i) (inward j) = -1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [inward, dot] at * <;>
    nlinarith only [sqrt_three_sq]

private theorem dot_along (a : ℝ) (i j : Fin 3) :
    dot (inward i) (along a j) = a * dot (inward i) (inward j) := by
  unfold dot along
  dsimp
  ring

private theorem equilateral : triangle (along 2) inward (fun _ => 1) := by
  intro i
  refine ⟨normal_unit i, ?_, ?_⟩
  · rw [dot_along, normal_unit]
    norm_num
  · intro j hji
    rw [dot_along, normal_pair i j hji.symm]
    norm_num

-- The permissible centers at radius s form a concentric triangle scaled by 1 - s.
-- The products of its (unnormalized) barycentric coordinates bound the squared norm.
private theorem center_bounds (z : P) (s : ℝ) (side : ∀ i, s ≤ dot (inward i) z + 1) :
    s ≤ 1 ∧ dsq (0, 0) z ≤ 4 * (1 - s)^2 := by
  obtain ⟨x, y⟩ := z
  let a := 1 - s + y
  let b := 1 - s + Real.sqrt 3 / 2 * x - y / 2
  let c := 1 - s - Real.sqrt 3 / 2 * x - y / 2
  have side₀ := side 0
  have side₁ := side 1
  have side₂ := side 2
  norm_num [inward, dot] at side₀ side₁
  change s ≤ (-Real.sqrt 3 / 2) * x + (-1 / 2) * y + 1 at side₂
  have ha : 0 ≤ a := by dsimp [a]; linarith only [side₀]
  have hb : 0 ≤ b := by dsimp [b]; linarith only [side₁]
  have hc : 0 ≤ c := by dsimp [c]; linarith only [side₂]
  refine ⟨by linarith only [side₀, side₁, side₂], ?_⟩
  have identity :
      3 * (4 * (1 - s)^2 - dsq (0, 0) (x, y)) = 4 * (a * b + a * c + b * c) := by
    dsimp [dsq, a, b, c]
    linear_combination x^2 * sqrt_three_sq
  linarith only [identity, mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

private theorem radius_after_incircle (z : P) (s : ℝ)
    (side : ∀ i, s ≤ dot (inward i) z + 1)
    (separated : (1 + s)^2 ≤ dsq (0, 0) z) : s ≤ 1 / 3 := by
  obtain ⟨hs, hz⟩ := center_bounds z s side
  by_contra! h
  have hgap : 0 < (3 * s - 1) * (3 - s) := mul_pos (by linarith) (by linarith)
  nlinarith only [hgap, separated, hz]

private noncomputable def corner (s : ℝ) : Fin 3 → P := along (2 * (1 - s))

private theorem corner_side (s : ℝ) (hs : s ≤ 1) (i j : Fin 3) :
    s ≤ dot (inward j) (corner s i) + 1 := by
  unfold corner
  rw [dot_along]
  by_cases h : j = i
  · subst j
    rw [normal_unit]
    linarith
  · rw [normal_pair j i h]
    linarith

private theorem corner_origin (s : ℝ) (i : Fin 3) :
    dsq (0, 0) (corner s i) = 4 * (1 - s)^2 := by
  have hu := normal_unit i
  unfold dot at hu
  unfold dsq corner along
  dsimp
  linear_combination 4 * (1 - s)^2 * hu

private theorem corner_pair (s : ℝ) (i j : Fin 3) (hne : i ≠ j) :
    dsq (corner s i) (corner s j) = 12 * (1 - s)^2 := by
  have hi := normal_unit i
  have hj := normal_unit j
  have hij := normal_pair i j hne
  unfold dot at hi hj hij
  unfold dsq corner along
  dsimp
  linear_combination 4 * (1 - s)^2 * hi + 4 * (1 - s)^2 * hj - 8 * (1 - s)^2 * hij

private noncomputable def greedyRadius (i : Fin 3) : ℝ := if i = 0 then 1 else 1 / 3

private noncomputable def greedyCenter (i : Fin 3) : P :=
  if i = 0 then (0, 0) else corner (1 / 3) i

private theorem greedy_packing :
    packing inward (fun _ => 1) greedyCenter greedyRadius := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · by_cases hi : i = 0 <;> norm_num [greedyRadius, hi]
  · intro j
    by_cases hi : i = 0
    · simp [greedyRadius, greedyCenter, hi, dot]
    · simpa [greedyRadius, greedyCenter, hi] using (corner_side (1 / 3) (by norm_num) i j)
  · intro j hji
    have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hji)
    by_cases hj : j = 0
    · norm_num [greedyRadius, greedyCenter, hi, hj, corner_origin]
    · norm_num [greedyRadius, greedyCenter, hi, hj, corner_pair _ _ _ (ne_of_lt hji)]

private theorem greedy_maximal (i : Fin 3) (z : P) (s : ℝ)
    (hf : fits inward (fun _ => 1) greedyCenter greedyRadius i z s) :
    s ≤ greedyRadius i := by
  obtain ⟨_, side, separated⟩ := hf
  by_cases hi : i = 0
  · simpa [greedyRadius, hi] using (center_bounds z s side).1
  · have h0i : 0 < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
    have hsep : (1 + s)^2 ≤ dsq (0, 0) z := by
      simpa [greedyRadius, greedyCenter] using separated 0 h0i
    simpa [greedyRadius, hi] using radius_after_incircle z s side hsep

private theorem equal_packing :
    packing inward (fun _ => 1) (corner (3 / 5)) (fun _ => 3 / 5) := by
  intro i
  refine ⟨by norm_num, corner_side (3 / 5) (by norm_num) i, ?_⟩
  intro j hj
  rw [corner_pair _ _ _ (ne_of_lt hj)]
  norm_num

end OMA.P_mo_456324

open OMA.P_mo_456324 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := by
  intro h
  have hperimeter :=
    h _ _ _ equilateral 3 greedyCenter greedyRadius greedy_packing greedy_maximal
      (corner (3 / 5)) (fun _ => 3 / 5) equal_packing
  have htwo : (2 : Fin 3) ≠ 0 := by decide
  norm_num [Fin.sum_univ_three, greedyRadius, htwo] at hperimeter
  linarith only [hperimeter, Real.pi_pos]
