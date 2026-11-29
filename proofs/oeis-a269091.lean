import OMAStatements.S_oeis_a269091

/-!
# Proof of OEIS A269091

We prove Hardin's linear recurrence, Barker's generating function, and Barker's closed form for
A269091 using row-by-row dynamic programming over the 16 possible rows in `Fin 2 → Fin 4`,
classifying each row by whether its two entries sum to 3.
-/

namespace OMA.S_oeis_a269091

section Proof

private abbrev Row := Fin 2 → Fin 4

private def hPair (u : Row) : ℕ :=
  if (u 0 : ℕ) + u 1 = 3 then 1 else 0

private def vPairs (u v : Row) : ℕ :=
  ∑ j : Fin 2, if (u j : ℕ) + v j = 3 then 1 else 0

private def cnt (k m : ℕ) (u : Row) : ℕ :=
  (Finset.univ.filter (fun x : Fin (m + 1) → Row =>
    pairs (m + 1) x = k ∧ x (Fin.last m) = u)).card

private lemma pairs_one (x : Fin 1 → Row) : pairs 1 x = hPair (x 0) := by
  rw [pairs, Fin.sum_univ_one]
  simp [hPair]

private lemma pairs_snoc (m : ℕ) (x : Fin (m + 1) → Row) (u : Row) :
    pairs (m + 2) (Fin.snoc (α := fun _ => Row) x u) =
      pairs (m + 1) x + hPair u + vPairs (x (Fin.last m)) u := by
  simp only [pairs, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hPair, vPairs]
  have h1 : ∀ i : Fin m, (Fin.snoc (α := fun _ => Row) x u) i.castSucc.succ = x i.succ := by
    intro i
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
  have h2 : (Fin.snoc (α := fun _ => Row) x u) (Fin.last m).succ = u := by
    rw [Fin.succ_last, Fin.snoc_last]
  simp_rw [h1, h2]
  omega

private lemma cnt_zero_base (u : Row) : cnt 0 0 u = if hPair u = 0 then 1 else 0 := by
  have heq : Finset.univ.filter (fun x : Fin 1 → Row => pairs 1 x = 0 ∧ x (Fin.last 0) = u) =
      if hPair u = 0 then {fun _ => u} else ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs_one, Fin.last_zero]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · intro ⟨_, hx⟩
        funext i
        rw [Fin.eq_zero i, hx]
      · intro hx
        subst hx
        exact ⟨h, rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hp hx
      rw [hx] at hp
      exact h hp
  simp only [cnt, heq]
  split_ifs <;> simp

private lemma cnt_one_base (u : Row) : cnt 1 0 u = if hPair u = 1 then 1 else 0 := by
  have heq : Finset.univ.filter (fun x : Fin 1 → Row => pairs 1 x = 1 ∧ x (Fin.last 0) = u) =
      if hPair u = 1 then {fun _ => u} else ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs_one, Fin.last_zero]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · intro ⟨_, hx⟩
        funext i
        rw [Fin.eq_zero i, hx]
      · intro hx
        subst hx
        exact ⟨h, rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hp hx
      rw [hx] at hp
      exact h hp
  simp only [cnt, heq]
  split_ifs <;> simp

private lemma cnt_succ (k m : ℕ) (u : Row) :
    cnt k (m + 1) u =
      ∑ v : Row, if hPair u + vPairs v u ≤ k then
        cnt (k - (hPair u + vPairs v u)) m v else 0 := by
  unfold cnt
  have hbij : (Finset.univ.filter (fun y : Fin (m + 2) → Row =>
      pairs (m + 2) y = k ∧ y (Fin.last (m + 1)) = u)).card =
    (Finset.univ.filter (fun x : Fin (m + 1) → Row =>
      pairs (m + 1) x + hPair u + vPairs (x (Fin.last m)) u = k)).card := by
    refine Finset.card_bij (fun y _ => fun i => y i.castSucc) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hsnoc : Fin.snoc (α := fun _ => Row) (fun i => y i.castSucc) u = y := by
        funext i
        refine Fin.lastCases ?_ (fun j => by simp) i
        simp [hy.2]
      have hp := pairs_snoc m (fun i => y i.castSucc) u
      rw [hsnoc, hy.1] at hp
      exact hp.symm
    · intro y1 hy1 y2 hy2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun h j) i
      rw [hy1.2, hy2.2]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨Fin.snoc (α := fun _ => Row) x u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last, pairs_snoc]
        exact ⟨hx, trivial⟩
      · funext i
        simp
  rw [hbij]
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (s := Finset.univ.filter (fun x : Fin (m + 1) → Row =>
      pairs (m + 1) x + hPair u + vPairs (x (Fin.last m)) u = k))
    (t := Finset.univ) (g := fun x : Fin (m + 1) → Row => x (Fin.last m))
  simp only [Finset.mem_univ, Finset.filter_true] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hle
  · refine congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2] at h1
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [h2]
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    intro h2
    rw [h2] at hx
    omega

private lemma card_good_v0 :
    ∀ u : Row, hPair u = 0 →
      (Finset.univ.filter (fun v : Row => hPair v = 0 ∧ vPairs v u = 0)).card = 7 := by
  decide

private lemma card_bad_v0 :
    ∀ u : Row, hPair u = 1 →
      (Finset.univ.filter (fun v : Row => hPair v = 0 ∧ vPairs v u = 0)).card = 6 := by
  decide

private lemma card_good_bad_v0 :
    ∀ u : Row, hPair u = 0 →
      (Finset.univ.filter (fun v : Row => hPair v = 1 ∧ vPairs v u = 0)).card = 2 := by
  decide

private lemma card_good_v1 :
    ∀ u : Row, hPair u = 0 →
      (Finset.univ.filter (fun v : Row => hPair v = 0 ∧ vPairs v u = 1)).card = 4 := by
  decide

private lemma card_good_rows :
    (Finset.univ.filter (fun u : Row => hPair u = 0)).card = 12 := by
  decide

private lemma card_bad_rows :
    (Finset.univ.filter (fun u : Row => hPair u = 1)).card = 4 := by
  decide

private lemma hPair_eq_zero_or_one (u : Row) : hPair u = 0 ∨ hPair u = 1 := by
  unfold hPair
  split_ifs <;> simp

private lemma cnt_zero_eq (m : ℕ) :
    ∀ u : Row, cnt 0 m u = if hPair u = 0 then 7 ^ m else 0 := by
  induction m with
  | zero =>
    intro u
    simpa using cnt_zero_base u
  | succ m ih =>
    intro u
    rw [cnt_succ]
    rcases hPair_eq_zero_or_one u with hu | hu
    · simp only [hu, ↓reduceIte, zero_add, Nat.le_zero, Nat.zero_sub]
      have hsum : (∑ v : Row, if vPairs v u = 0 then cnt 0 m v else 0) =
          ∑ v : Row, if hPair v = 0 ∧ vPairs v u = 0 then 7 ^ m else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ih v]
        split_ifs <;> tauto
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        card_good_v0 u hu, pow_succ']
    · simp only [hu, one_ne_zero, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ => ?_
      have : ¬ (1 + vPairs v u ≤ 0) := by omega
      simp [this]

private lemma cnt_one_bad (m : ℕ) (u : Row) (hu : hPair u = 1) :
    cnt 1 (m + 1) u = 6 * 7 ^ m := by
  rw [cnt_succ]
  have hsum : (∑ v : Row, if hPair u + vPairs v u ≤ 1 then
      cnt (1 - (hPair u + vPairs v u)) m v else 0) =
      ∑ v : Row, if hPair v = 0 ∧ vPairs v u = 0 then 7 ^ m else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hu]
    by_cases hv : vPairs v u = 0
    · simp [hv, cnt_zero_eq]
    · have : ¬ (1 + vPairs v u ≤ 1) := by omega
      simp [this, hv]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    card_bad_v0 u hu]

private def Ogood : ℕ → ℕ
  | 0 => 0
  | 1 => 6
  | m + 2 => 7 * Ogood (m + 1) + 40 * 7 ^ m

private lemma cnt_one_good (m : ℕ) :
    ∀ u : Row, hPair u = 0 → cnt 1 m u = Ogood m := by
  induction m with
  | zero =>
    intro u hu
    rw [cnt_one_base, hu]
    rfl
  | succ m ih =>
    intro u hu
    rw [cnt_succ]
    cases m with
    | zero =>
      have hsum : (∑ v : Row, if hPair u + vPairs v u ≤ 1 then
          cnt (1 - (hPair u + vPairs v u)) 0 v else 0) =
          (∑ v : Row, if hPair v = 1 ∧ vPairs v u = 0 then 1 else 0) +
          (∑ v : Row, if hPair v = 0 ∧ vPairs v u = 1 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hu, zero_add]
        rcases hPair_eq_zero_or_one v with hv | hv
        · by_cases hvp : vPairs v u = 0
          · simp [hvp, cnt_one_base, hv]
          · by_cases hvp1 : vPairs v u = 1
            · simp [hvp1, cnt_zero_base, hv]
            · have : ¬ (vPairs v u ≤ 1) := by omega
              simp [this, hvp, hvp1]
        · by_cases hvp : vPairs v u = 0
          · simp [hvp, cnt_one_base, hv]
          · by_cases hvp1 : vPairs v u = 1
            · simp [hvp1, cnt_zero_base, hv]
            · have : ¬ (vPairs v u ≤ 1) := by omega
              simp [this, hvp, hvp1]
      rw [hsum, Finset.sum_boole, Finset.sum_boole]
      simp only [Nat.cast_id, card_good_bad_v0 u hu, card_good_v1 u hu, Ogood]
    | succ m =>
      have hsum : (∑ v : Row, if hPair u + vPairs v u ≤ 1 then
          cnt (1 - (hPair u + vPairs v u)) (m + 1) v else 0) =
          (∑ v : Row, if hPair v = 0 ∧ vPairs v u = 0 then Ogood (m + 1) else 0) +
          (∑ v : Row, if hPair v = 1 ∧ vPairs v u = 0 then 6 * 7 ^ m else 0) +
          (∑ v : Row, if hPair v = 0 ∧ vPairs v u = 1 then 7 ^ (m + 1) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hu, zero_add]
        rcases hPair_eq_zero_or_one v with hv | hv
        · by_cases hvp : vPairs v u = 0
          · simp [hvp, ih v hv, hv]
          · by_cases hvp1 : vPairs v u = 1
            · simp [hvp1, cnt_zero_eq, hv]
            · have : ¬ (vPairs v u ≤ 1) := by omega
              simp [this, hvp, hvp1]
        · by_cases hvp : vPairs v u = 0
          · simp [hvp, cnt_one_bad m v hv, hv]
          · by_cases hvp1 : vPairs v u = 1
            · simp [hvp1, cnt_zero_eq, hv]
            · have : ¬ (vPairs v u ≤ 1) := by omega
              simp [this, hvp, hvp1]
      rw [hsum, Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        card_good_v0 u hu, card_good_bad_v0 u hu, card_good_v1 u hu, Ogood]
      ring

private lemma seven_mul_Ogood (m : ℕ) : 7 * Ogood (m + 1) = (40 * m + 42) * 7 ^ m := by
  induction m with
  | zero => simp [Ogood]
  | succ m ih =>
    simp only [Ogood]
    calc
      7 * (7 * Ogood (m + 1) + 40 * 7 ^ m)
          = 7 * (7 * Ogood (m + 1)) + 280 * 7 ^ m := by ring
      _ = 7 * ((40 * m + 42) * 7 ^ m) + 280 * 7 ^ m := by rw [ih]
      _ = (40 * (m + 1) + 42) * 7 ^ (m + 1) := by ring

private lemma a_eq_sum_cnt (m : ℕ) : a (m + 1) = ∑ u : Row, cnt 1 m u := by
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold cnt
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (s := Finset.univ.filter (fun x : Fin (m + 1) → Row => pairs (m + 1) x = 1))
    (t := Finset.univ) (g := fun x : Fin (m + 1) → Row => x (Fin.last m))
  simp only [Finset.mem_univ, Finset.filter_true] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine congrArg Finset.card ?_
  ext x
  simp

private lemma a_one : a 1 = 4 := by
  rw [a_eq_sum_cnt 0]
  have h : (∑ u : Row, cnt 1 0 u) = ∑ u : Row, if hPair u = 1 then 1 else 0 :=
    Finset.sum_congr rfl fun u _ => cnt_one_base u
  rw [h, Finset.sum_boole]
  simpa using card_bad_rows

private lemma seven_mul_a (m : ℕ) : 7 * a (m + 2) = 96 * (5 * m + 7) * 7 ^ m := by
  rw [a_eq_sum_cnt (m + 1)]
  have hsum : (∑ u : Row, cnt 1 (m + 1) u) =
      (∑ u : Row, if hPair u = 0 then Ogood (m + 1) else 0) +
      (∑ u : Row, if hPair u = 1 then 6 * 7 ^ m else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases hPair_eq_zero_or_one u with hu | hu
    · simp [hu, cnt_one_good (m + 1) u hu]
    · simp [hu, cnt_one_bad m u hu]
  rw [hsum, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    card_good_rows, card_bad_rows]
  calc
    7 * (12 * Ogood (m + 1) + 4 * (6 * 7 ^ m))
        = 12 * (7 * Ogood (m + 1)) + 168 * 7 ^ m := by ring
    _ = 12 * ((40 * m + 42) * 7 ^ m) + 168 * 7 ^ m := by rw [seven_mul_Ogood]
    _ = 96 * (5 * m + 7) * 7 ^ m := by ring

private lemma a_two : a 2 = 96 := by
  have h := seven_mul_a 0
  simp at h
  omega

private lemma a_three : a 3 = 1152 := by
  have h := seven_mul_a 1
  simp at h
  omega

private lemma a_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 14 * (a (n - 1) : ℤ) - 49 * (a (n - 2) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 : 7 * (a (m + 2) : ℤ) = 96 * (5 * (m : ℤ) + 7) * 7 ^ m := by
    have := seven_mul_a m
    exact_mod_cast this
  have h1 : 7 * (a (m + 3) : ℤ) = 96 * (5 * ((m + 1 : ℕ) : ℤ) + 7) * 7 ^ (m + 1) := by
    have := seven_mul_a (m + 1)
    exact_mod_cast this
  have h2 : 7 * (a (m + 4) : ℤ) = 96 * (5 * ((m + 2 : ℕ) : ℤ) + 7) * 7 ^ (m + 2) := by
    have := seven_mul_a (m + 2)
    exact_mod_cast this
  have hsub1 : 4 + m - 1 = m + 3 := by omega
  have hsub2 : 4 + m - 2 = m + 2 := by omega
  have hadd : 4 + m = m + 4 := by omega
  rw [hsub1, hsub2, hadd]
  have hmul : 7 * ((a (m + 4) : ℤ) - (14 * (a (m + 3) : ℤ) - 49 * (a (m + 2) : ℤ))) = 0 := by
    push_cast at h1 h2
    linarith [show 96 * (5 * ((m : ℤ) + 2) + 7) * 7 ^ (m + 2) -
      (14 * (96 * (5 * ((m : ℤ) + 1) + 7) * 7 ^ (m + 1)) -
        49 * (96 * (5 * (m : ℤ) + 7) * 7 ^ m)) = 0 by ring]
  linarith

private lemma a_closed_form (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = 96 * (7 : ℚ) ^ ((n : ℤ) - 3) * (5 * (n : ℚ) - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h7 : (7 : ℚ) * (a (m + 2) : ℚ) = 96 * (5 * (m : ℚ) + 7) * (7 : ℚ) ^ m := by
    have := seven_mul_a m
    exact_mod_cast this
  have hadd : 2 + m = m + 2 := by omega
  rw [hadd]
  have hz : (7 : ℚ) * (7 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 3) = (7 : ℚ) ^ m := by
    have hexp : (1 : ℤ) + (((m + 2 : ℕ) : ℤ) - 3) = (m : ℤ) := by omega
    calc
      (7 : ℚ) * (7 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 3)
          = (7 : ℚ) ^ (1 : ℤ) * (7 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 3) := by simp
      _ = (7 : ℚ) ^ ((1 : ℤ) + (((m + 2 : ℕ) : ℤ) - 3)) := by
        rw [← zpow_add₀ (by norm_num : (7 : ℚ) ≠ 0)]
      _ = (7 : ℚ) ^ (m : ℤ) := by rw [hexp]
      _ = (7 : ℚ) ^ m := zpow_natCast (7 : ℚ) m
  have hrhs : (7 : ℚ) * (96 * (7 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 3) * (5 * ((m + 2 : ℕ) : ℚ) - 3)) =
      96 * (5 * (m : ℚ) + 7) * (7 : ℚ) ^ m := by
    calc
      (7 : ℚ) * (96 * (7 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 3) * (5 * ((m + 2 : ℕ) : ℚ) - 3))
          = 96 * (5 * ((m + 2 : ℕ) : ℚ) - 3) * ((7 : ℚ) * (7 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 3)) := by
            ring
      _ = 96 * (5 * ((m + 2 : ℕ) : ℚ) - 3) * (7 : ℚ) ^ m := by rw [hz]
      _ = 96 * (5 * (m : ℚ) + 7) * (7 : ℚ) ^ m := by push_cast; ring
  linarith

private lemma coeff_X_pow_two_mul (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * f) =
      if n < 2 then 0 else PowerSeries.coeff (n - 2) f := by
  rw [sq, mul_assoc]
  match n with
  | 0 => simp [PowerSeries.coeff_zero_X_mul]
  | 1 => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  | k + 2 => simp [PowerSeries.coeff_succ_X_mul]

private lemma gf_eq :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  set D : PowerSeries ℚ := (1 - 7 * PowerSeries.X) ^ 2
  set N : PowerSeries ℚ := 4 * PowerSeries.X * (1 + 10 * PowerSeries.X + PowerSeries.X ^ 2)
  have hDc : PowerSeries.constantCoeff D = 1 := by
    simp [D]
  have hDinv : D * D⁻¹ = 1 := by
    exact PowerSeries.mul_inv_cancel D (by rw [hDc]; exact one_ne_zero)
  have hmul : F * D = N := by
    have hDexp : D = 1 - 14 * PowerSeries.X + 49 * PowerSeries.X ^ 2 := by
      simp only [D]
      ring
    have hNexp : N = 4 * PowerSeries.X + 40 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 := by
      simp only [N]
      ring
    rw [hDexp, hNexp]
    ext n
    have hL : PowerSeries.coeff n (F * (1 - 14 * PowerSeries.X + 49 * PowerSeries.X ^ 2)) =
        PowerSeries.coeff n F - 14 * PowerSeries.coeff n (PowerSeries.X * F) +
          49 * PowerSeries.coeff n (PowerSeries.X ^ 2 * F) := by
      have heq : F * (1 - 14 * PowerSeries.X + 49 * PowerSeries.X ^ 2) =
          F - (14 : ℚ) • (PowerSeries.X * F) + (49 : ℚ) • (PowerSeries.X ^ 2 * F) := by
        simp only [Algebra.smul_def, map_ofNat]
        ring
      rw [heq, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hR : PowerSeries.coeff n (4 * PowerSeries.X + 40 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3) =
        4 * PowerSeries.coeff n (PowerSeries.X : PowerSeries ℚ) +
          40 * PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℚ) ^ 2) +
          4 * PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℚ) ^ 3) := by
      have heq : (4 : PowerSeries ℚ) * PowerSeries.X + 40 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 =
          (4 : ℚ) • PowerSeries.X + (40 : ℚ) • PowerSeries.X ^ 2 + (4 : ℚ) • PowerSeries.X ^ 3 := by
        simp only [Algebra.smul_def, map_ofNat]
      rw [heq, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [hL, hR]
    match n with
    | 0 =>
      simp [F, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_zero_X_mul,
        coeff_X_pow_two_mul]
    | 1 =>
      simp [F, a_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_succ_X_mul,
        coeff_X_pow_two_mul]
    | 2 =>
      simp [F, a_one, a_two, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_succ_X_mul, coeff_X_pow_two_mul]
      norm_num
    | 3 =>
      simp [F, a_one, a_two, a_three, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_succ_X_mul, coeff_X_pow_two_mul]
      norm_num
    | m + 4 =>
      have hX : PowerSeries.coeff (m + 4) (PowerSeries.X : PowerSeries ℚ) = 0 := by
        rw [PowerSeries.coeff_X]
        simp
      have hX2 : PowerSeries.coeff (m + 4) ((PowerSeries.X : PowerSeries ℚ) ^ 2) = 0 := by
        rw [PowerSeries.coeff_X_pow]
        simp
      have hX3 : PowerSeries.coeff (m + 4) ((PowerSeries.X : PowerSeries ℚ) ^ 3) = 0 := by
        rw [PowerSeries.coeff_X_pow]
        simp
      have hXF : PowerSeries.coeff (m + 4) (PowerSeries.X * F) = PowerSeries.coeff (m + 3) F :=
        PowerSeries.coeff_succ_X_mul (m + 3) F
      have hX2F : PowerSeries.coeff (m + 4) (PowerSeries.X ^ 2 * F) = PowerSeries.coeff (m + 2) F := by
        rw [coeff_X_pow_two_mul]
        simp
      rw [hX, hX2, hX3, hXF, hX2F]
      simp only [F, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        ↓reduceIte, mul_zero, add_zero]
      have hrec : (a (m + 4) : ℤ) = 14 * (a (m + 3) : ℤ) - 49 * (a (m + 2) : ℤ) := by
        simpa using a_recurrence (m + 4) (by omega)
      have hrecQ : (a (m + 4) : ℚ) = 14 * (a (m + 3) : ℚ) - 49 * (a (m + 2) : ℚ) := by
        exact_mod_cast hrec
      linarith
  calc
    F = F * 1 := (mul_one F).symm
    _ = F * (D * D⁻¹) := by rw [hDinv]
    _ = (F * D) * D⁻¹ := (mul_assoc F D D⁻¹).symm
    _ = N * D⁻¹ := by rw [hmul]
    _ = G := rfl

end Proof

end OMA.S_oeis_a269091

theorem OMA.solution : type_of% @OMA.S_oeis_a269091.main :=
  ⟨OMA.S_oeis_a269091.a_recurrence, OMA.S_oeis_a269091.gf_eq, OMA.S_oeis_a269091.a_closed_form⟩
