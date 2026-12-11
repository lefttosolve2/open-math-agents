import OMAStatements.S_mo_338116
import Mathlib

-- Problem: mo-338116
-- Upstream: https://mathoverflow.net/questions/338116
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_338116

open OMA.S_mo_338116
open scoped BigOperators

private def prevPair (n : ℕ) : Fin n × Fin n ↪ Fin (n + 1) × Fin (n + 1) where
  toFun p := (p.1.castSucc, p.2.castSucc)
  inj' := by
    intro p q h
    exact Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst h))
      (Fin.castSucc_injective n (congrArg Prod.snd h))

private def lastPair (n : ℕ) : Fin n ↪ Fin (n + 1) × Fin (n + 1) where
  toFun i := (i.castSucc, Fin.last n)
  inj' := by
    intro i j h
    exact Fin.castSucc_injective n (congrArg Prod.fst h)

private def pairs : (n : ℕ) → Finset (Fin n × Fin n)
  | 0 => ∅
  | n + 1 => (pairs n).map (prevPair n) ∪ Finset.univ.map (lastPair n)

private lemma pairs_disjoint (n : ℕ) :
    Disjoint ((pairs n).map (prevPair n)) (Finset.univ.map (lastPair n)) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hq
  have he : Fin.last n = q.2.castSucc := congrArg Prod.snd hi
  exact (ne_of_lt (Fin.castSucc_lt_last q.2)) he.symm

private lemma pair_mem (n : ℕ) (k l : Fin n) (h : k.val < l.val) :
    (k, l) ∈ pairs n := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.lastCases (motive := fun l => k.val < l.val → (k, l) ∈ pairs (n + 1))
      ?_ ?_ l h
    · refine Fin.lastCases (motive := fun k =>
        k.val < (Fin.last n).val → (k, Fin.last n) ∈ pairs (n + 1)) ?_ ?_ k
      · exact fun h => (Nat.lt_irrefl _ h).elim
      · intro i _
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · intro j
      refine Fin.lastCases (motive := fun k =>
        k.val < j.castSucc.val → (k, j.castSucc) ∈ pairs (n + 1)) ?_ ?_ k
      · intro h
        exact (Nat.not_lt_of_ge j.isLt.le h).elim
      · intro i hij
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨(i, j), ih i j hij, rfl⟩)

private lemma pairs_card (n : ℕ) : (pairs n).card = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs, Finset.card_union_of_disjoint (pairs_disjoint n)]
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, ih, Nat.add_sub_cancel]
    have h : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => rfl
      | succ k =>
        rw [Nat.add_sub_cancel]
        ring
    rw [h]
    omega

private lemma prod_pairs_succ (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℚ) :
    (∏ p ∈ pairs (n + 1), f p.1 p.2) =
      (∏ p ∈ pairs n, f p.1.castSucc p.2.castSucc) *
      ∏ i : Fin n, f i.castSucc (Fin.last n) := by
  rw [pairs, Finset.prod_union (pairs_disjoint n), Finset.prod_map, Finset.prod_map]
  rfl

private lemma finProd_eq (n : ℕ) (f : Fin n → ℚ) :
    finProd n f = ∏ i, f i := by
  induction n with
  | zero => simp [finProd]
  | succ n ih => rw [finProd, Fin.prod_univ_castSucc, ih]; rfl

private lemma pairProdSq_eq (n : ℕ) (a : Fin n → ℚ) :
    pairProdSq n a = ∏ p ∈ pairs n, (a p.1 - a p.2) ^ 2 := by
  induction n with
  | zero => simp [pairProdSq, pairs]
  | succ n ih =>
    rw [pairProdSq, finProd_eq, ih, prod_pairs_succ n (fun i j => (a i - a j) ^ 2)]
    simp only [pow_two]
    rfl

private lemma prod_pair_weights (n : ℕ) (b : Fin n → ℚ) :
    (∏ p ∈ pairs n, b p.1 * b p.2) = (∏ i, b i) ^ (n - 1) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [prod_pairs_succ n (fun i j => b i * b j), ih (fun i => b i.castSucc), Finset.prod_mul_distrib, Fin.prod_const,
      Fin.prod_univ_castSucc, Nat.add_sub_cancel, mul_pow]
    rw [← mul_assoc, ← pow_succ]
    cases n with
    | zero => simp
    | succ k => rfl

private lemma ratAbs_eq (x : ℚ) : ratAbs x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [ratAbs, hx, abs_of_nonneg hx]
  · simp [ratAbs, hx, abs_of_neg (lt_of_not_ge hx)]

private lemma maxOneAbs_eq (x : ℚ) : maxOneAbs x = max 1 |x| := by
  unfold maxOneAbs
  rw [ratAbs_eq]
  by_cases hx : 1 ≤ |x|
  · simp [hx]
  · simp [hx, max_eq_left (le_of_not_ge hx)]

private lemma one_le_weight (x : ℚ) : 1 ≤ maxOneAbs x := by
  rw [maxOneAbs_eq]
  exact le_max_left _ _

private lemma abs_le_weight (x : ℚ) : |x| ≤ maxOneAbs x := by
  rw [maxOneAbs_eq]
  exact le_max_right _ _

private lemma diff_sq_le (x y : ℚ) :
    (x - y) ^ 2 ≤ 4 * (maxOneAbs x ^ 2 * maxOneAbs y ^ 2) := by
  have hx := one_le_weight x
  have hy := one_le_weight y
  have hx0 : 0 ≤ maxOneAbs x := by linarith
  have hy0 : 0 ≤ maxOneAbs y := by linarith
  have hx' : maxOneAbs x ≤ maxOneAbs x * maxOneAbs y := by
    simpa using mul_le_mul_of_nonneg_left hy hx0
  have hy' : maxOneAbs y ≤ maxOneAbs x * maxOneAbs y := by
    simpa using mul_le_mul_of_nonneg_right hx hy0
  have h : |x - y| ≤ 2 * (maxOneAbs x * maxOneAbs y) := calc
    |x - y| ≤ |x| + |y| := abs_sub x y
    _ ≤ maxOneAbs x + maxOneAbs y := add_le_add (abs_le_weight x) (abs_le_weight y)
    _ ≤ _ := by linarith
  have h' := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h
  rw [sq_abs] at h'
  calc
    _ ≤ (2 * (maxOneAbs x * maxOneAbs y)) ^ 2 := h'
    _ = _ := by ring

private lemma pair_bound (n : ℕ) (a : Fin n → ℚ) (k l : Fin n) (h : k.val < l.val) :
    pairProdSq n a * (maxOneAbs (a k) ^ 2 * maxOneAbs (a l) ^ 2) ≤
      (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * (a k - a l) ^ 2 *
        finProd n (fun i => maxOneAbs (a i)) ^ (2 * (n - 1)) := by
  let s := pairs n
  let p := (k, l)
  let d : Fin n × Fin n → ℚ := fun q => (a q.1 - a q.2) ^ 2
  let b : Fin n → ℚ := fun i => maxOneAbs (a i) ^ 2
  let w : Fin n × Fin n → ℚ := fun q => b q.1 * b q.2
  have hp : p ∈ s := pair_mem n k l h
  have hd : (∏ q ∈ s.erase p, d q) * d p = ∏ q ∈ s, d q :=
    Finset.prod_erase_mul _ _ hp
  have hw : (∏ q ∈ s.erase p, w q) * w p = ∏ q ∈ s, w q :=
    Finset.prod_erase_mul _ _ hp
  have hb : (∏ q ∈ s, w q) =
      finProd n (fun i => maxOneAbs (a i)) ^ (2 * (n - 1)) := by
    change (∏ q ∈ pairs n, b q.1 * b q.2) = _
    rw [prod_pair_weights, finProd_eq, pow_mul]
    dsimp only [b]
    rw [Finset.prod_pow]
  have hw0 : 0 ≤ w p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc : (s.erase p).card = n * (n - 1) / 2 - 1 := by
    rw [Finset.card_erase_of_mem hp, pairs_card]
  have hprod : (∏ q ∈ s.erase p, d q) ≤
      (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * ∏ q ∈ s.erase p, w q := by
    calc
      _ ≤ ∏ q ∈ s.erase p, (4 : ℚ) * w q :=
        Finset.prod_le_prod (fun q _ => sq_nonneg _) (fun q _ => diff_sq_le _ _)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, hc]
  rw [pairProdSq_eq]
  change (∏ q ∈ s, d q) * w p ≤ _ * d p * _
  rw [← hd, ← hb, ← hw]
  calc
    _ ≤ ((4 : ℚ) ^ (n * (n - 1) / 2 - 1) * ∏ q ∈ s.erase p, w q) * d p * w p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (sq_nonneg _)) hw0
    _ = _ := by ring

private lemma abs_even (a : ℚ) (m : ℕ) : |a| ^ (2 * m) = a ^ (2 * m) := by
  rw [pow_mul, pow_mul, sq_abs]

private lemma cancellation (n : ℕ) (a0 : ℚ) (a : Fin n → ℚ) :
    polyDisc n a0 a * mahlerMeasure n 1 a ^ (2 * (n - 1)) =
      polyDisc n 1 a * mahlerMeasure n a0 a ^ (2 * (n - 1)) := by
  simp only [polyDisc, mahlerMeasure, ratAbs_eq, abs_one, one_mul, one_pow, mul_pow, abs_even]
  ring

private lemma disc_nonneg (n : ℕ) (a0 : ℚ) (a : Fin n → ℚ) :
    0 ≤ polyDisc n a0 a := by
  unfold polyDisc
  rw [← abs_even, pairProdSq_eq]
  exact mul_nonneg (pow_nonneg (abs_nonneg _) _)
    (Finset.prod_nonneg (fun _ _ => sq_nonneg _))

private lemma separation (n : ℕ) (a0 : ℚ) (a : Fin n → ℚ) (k l : Fin n)
    (h : k.val < l.val) :
    polyDisc n a0 a * maxOneAbs (a k) ^ 2 * maxOneAbs (a l) ^ 2 ≤
        (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * (a k - a l) ^ 2 *
          mahlerMeasure n a0 a ^ (2 * (n - 1)) ∧
      polyDisc n a0 a ≤ (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * (a k - a l) ^ 2 *
          mahlerMeasure n a0 a ^ (2 * (n - 1)) := by
  have ha0 : 0 ≤ a0 ^ (2 * (n - 1)) := by
    rw [← abs_even]
    positivity
  have hscale := mul_le_mul_of_nonneg_left (pair_bound n a k l h) ha0
  have hs : polyDisc n a0 a * maxOneAbs (a k) ^ 2 * maxOneAbs (a l) ^ 2 ≤
      (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * (a k - a l) ^ 2 *
        mahlerMeasure n a0 a ^ (2 * (n - 1)) := by
    simp only [polyDisc, mahlerMeasure, ratAbs_eq, mul_pow, abs_even]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hscale
  have hk : 1 ≤ maxOneAbs (a k) ^ 2 := one_le_pow₀ (one_le_weight _)
  have hl : 1 ≤ maxOneAbs (a l) ^ 2 := one_le_pow₀ (one_le_weight _)
  have hd := disc_nonneg n a0 a
  refine ⟨hs, le_trans ?_ hs⟩
  calc
    polyDisc n a0 a ≤ polyDisc n a0 a * maxOneAbs (a k) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hk hd
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hl (mul_nonneg hd (sq_nonneg _))

private lemma sharp (m : ℕ) (hm : 1 ≤ m) :
    let a0 : ℚ := (m : ℚ) * ((m : ℚ) + 1)
    let a : Fin 2 → ℚ := fun i =>
      if i.val = 0 then 1 / (m : ℚ) else 1 / ((m : ℚ) + 1)
    polyDisc 2 a0 a = 1 ∧ mahlerMeasure 2 a0 a = a0 ∧
      ratAbs (a 0 - a 1) = 1 / mahlerMeasure 2 a0 a := by
  have hm' : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  let u : ℚ := m
  have hu : 1 ≤ u := hm'
  have hu0 : 0 < u := by linarith
  have hv : 1 ≤ u + 1 := by linarith
  have hv0 : 0 < u + 1 := by linarith
  have hw0 : 0 < u * (u + 1) := mul_pos hu0 hv0
  have h1 : maxOneAbs (1 / u) = 1 := by
    rw [maxOneAbs_eq, abs_of_nonneg (by positivity)]
    exact max_eq_left ((div_le_iff₀ hu0).2 (by simpa using hu))
  have h2 : maxOneAbs (1 / (u + 1)) = 1 := by
    rw [maxOneAbs_eq, abs_of_nonneg (by positivity)]
    exact max_eq_left ((div_le_iff₀ hv0).2 (by simpa using hv))
  have hdiff : 1 / u - 1 / (u + 1) = 1 / (u * (u + 1)) := by
    field_simp [hu0.ne', hv0.ne']
    ring
  have hmval : mahlerMeasure 2 (u * (u + 1))
      (fun i : Fin 2 => if i.val = 0 then 1 / u else 1 / (u + 1)) = u * (u + 1) := by
    unfold mahlerMeasure
    change ratAbs (u * (u + 1)) * (1 * maxOneAbs (1 / u) *
      maxOneAbs (1 / (u + 1))) = _
    rw [h1, h2, ratAbs_eq, abs_of_pos hw0]
    ring
  dsimp only
  change _ ∧ mahlerMeasure 2 (u * (u + 1)) _ = _ ∧ _
  refine ⟨?_, hmval, ?_⟩
  · change (u * (u + 1)) ^ 2 *
      (1 * 1 * (1 * ((1 / u - 1 / (u + 1)) * (1 / u - 1 / (u + 1))))) = 1
    rw [hdiff]
    field_simp [hu0.ne', hv0.ne']
  · rw [hmval]
    change ratAbs (1 / u - 1 / (u + 1)) = _
    rw [hdiff, ratAbs_eq, abs_of_nonneg (by positivity)]

end OMA.Aux_mo_338116

open OMA.S_mo_338116 OMA.Aux_mo_338116 in
theorem OMA.solution : type_of% @OMA.S_mo_338116.main := by
  refine ⟨cancellation, ?_, ?_, ?_, sharp⟩
  · intro n _ a0 a k l h
    simpa only [pow_two] using separation n a0 a k l h
  · intro a0 a
    have h := (separation 2 a0 a 0 1 (by decide)).2
    norm_num at h
    rw [pow_two (a 0 - a 1)] at h
    refine ⟨h, ?_⟩
    have hd := disc_nonneg 2 a0 a
    have hp := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ 16 by norm_num)
    norm_num
    linarith only [hd, hp]
  · intro a0 a k l hkl
    have h := (separation 3 a0 a k l hkl).2
    norm_num at h
    rw [pow_two (a k - a l)] at h
    refine ⟨h, ?_⟩
    have hp := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ 3 by norm_num)
    have hq : 0 ≤ ((a k - a l) * (a k - a l)) * mahlerMeasure 3 a0 a ^ 4 :=
      mul_nonneg (mul_self_nonneg _) (by positivity)
    norm_num
    linarith only [hp, hq]
