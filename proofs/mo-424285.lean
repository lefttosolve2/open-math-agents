import OMAStatements.S_mo_424285

open OMA.S_mo_424285

/-- counting function as an integer sum -/
def cnt {n k : ℕ} (x : Fin n → Fin k) (p : Fin k) : ℤ := ∑ i, if x i = p then (1 : ℤ) else 0

lemma sum_succ_pi {n k : ℕ} (g : (Fin (n + 1) → Fin k) → ℤ) :
    ∑ x, g x = ∑ y : Fin k, ∑ x' : Fin n → Fin k, g (Fin.cons y x') := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin k)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma cnt_cons {n k : ℕ} (y : Fin k) (x' : Fin n → Fin k) (p : Fin k) :
    cnt (Fin.cons y x' : Fin (n + 1) → Fin k) p = cnt x' p + if y = p then 1 else 0 := by
  unfold cnt
  rw [Fin.sum_univ_succ]
  simp [add_comm]

lemma sum_ite_pt {k : ℕ} (p : Fin k) (A B : ℤ) :
    ∑ y : Fin k, (if y = p then A else B) = A + (k - 1) * B := by
  have : ∀ y : Fin k, (if y = p then A else B) = B + if y = p then A - B else 0 := by
    intro y; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma variance_sum {k : ℕ} (p : Fin k) (n : ℕ) :
    ∑ x : Fin n → Fin k, ((k : ℤ) * cnt x p - n) ^ 2 = n * ((k : ℤ) - 1) * k ^ n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [sum_succ_pi]
    have h1 : ∀ (y : Fin k) (x' : Fin n → Fin k),
        ((k : ℤ) * cnt (Fin.cons y x' : Fin (n + 1) → Fin k) p - ((n + 1 : ℕ) : ℤ)) ^ 2 =
        ((k : ℤ) * cnt x' p - n) ^ 2 +
          2 * ((k : ℤ) * cnt x' p - n) * (if y = p then (k : ℤ) - 1 else -1) +
          (if y = p then ((k : ℤ) - 1) ^ 2 else 1) := by
      intro y x'
      rw [cnt_cons]
      split_ifs <;> push_cast <;> ring
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x' : Fin n → Fin k,
        ∑ y : Fin k, (((k : ℤ) * cnt x' p - n) ^ 2 +
          2 * ((k : ℤ) * cnt x' p - n) * (if y = p then (k : ℤ) - 1 else -1) +
          (if y = p then ((k : ℤ) - 1) ^ 2 else 1)) =
        k * ((k : ℤ) * cnt x' p - n) ^ 2 + (k : ℤ) * ((k : ℤ) - 1) := by
      intro x'
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ite_pt, sum_ite_pt]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

lemma cnt_eq {n k : ℕ} (x : Fin n → Fin k) (p : Fin k) : cnt x p = ((fiber x p).card : ℤ) := by
  unfold cnt fiber
  rw [Finset.card_filter]
  push_cast
  rfl

lemma fiber_wild_eq {n k : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin k) (j a : Fin k)
    (hja : j ≠ a) :
    fiber (fun i => if i ∈ W then j else f i) a = Finset.univ.filter (fun i => i ∉ W ∧ f i = a) := by
  ext i
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ W <;> simp [hi, hja]

lemma fiber_wild_self {n k : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin k) (a : Fin k) :
    (fiber (fun i => if i ∈ W then a else f i) a).card =
      W.card + (Finset.univ.filter (fun i => i ∉ W ∧ f i = a)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hi : i ∈ W <;> simp [hi]
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    exact hi'.1 hi


lemma key_ineq (k n w B : ℕ) (hk : 3 ≤ k)
    (h0 : ((k : ℤ) * ((w : ℤ) + B) - n) ^ 2 < 2 * n * ((k : ℤ) - 1))
    (h1 : ((k : ℤ) * B - n) ^ 2 < 2 * n * ((k : ℤ) - 1)) : (w : ℤ) * w < 3 * n := by
  by_contra hcon
  push Not at hcon
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hn : (0 : ℤ) ≤ n := by positivity
  have e1 : ((k : ℤ) * w) ^ 2 ≤ 2 * (((k : ℤ) * ((w : ℤ) + B) - n) ^ 2 + ((k : ℤ) * B - n) ^ 2) := by
    nlinarith [sq_nonneg (((k : ℤ) * ((w : ℤ) + B) - n) + ((k : ℤ) * B - n))]
  have e2 : ((k : ℤ) * w) ^ 2 ≥ 3 * n * (k : ℤ) ^ 2 := by
    have : ((k : ℤ) * w) ^ 2 = (k : ℤ) ^ 2 * ((w : ℤ) * w) := by ring
    rw [this]
    nlinarith [sq_nonneg (k : ℤ)]
  have e3 : (0 : ℤ) ≤ n * (3 * (k : ℤ) ^ 2 - 8 * k + 8) := by
    apply mul_nonneg hn
    nlinarith
  nlinarith

/-- the family of size conditions -/
def Sfam {n : ℕ} (k : ℕ) (p q : Fin k) (L r : ℕ) : Fin k → Set (Finset (Fin n)) :=
  fun j => if j = p then {I | ((k : ℤ) * I.card - n) ^ 2 < 2 * n * ((k : ℤ) - 1)}
    else if j = q then {I | I.card % L = r} else Set.univ

lemma no_line {n k : ℕ} (hk : 3 ≤ k) (p q : Fin k) (hpq : p ≠ q) (r : ℕ) :
    ¬ ContainsLine (prodSet (Sfam k p q (Nat.sqrt (3 * n) + 1) r : Fin k → Set (Finset (Fin n)))) := by
  rintro ⟨W, f, hW, h⟩
  have h0 := h p
  have h1 := h q
  simp only [prodSet, Set.mem_ofPred_eq] at h0 h1
  have a0 := h0 p
  have a1 := h1 p
  have b0 := h0 q
  have b1 := h1 q
  simp only [Sfam, if_true, if_neg hpq.symm, Set.mem_ofPred_eq] at a0 a1 b0 b1
  rw [fiber_wild_self W f p] at a0
  rw [fiber_wild_eq W f q p hpq.symm] at a1
  rw [fiber_wild_eq W f p q hpq] at b0
  rw [fiber_wild_self W f q] at b1
  have hwpos : 0 < W.card := Finset.card_pos.mpr hW
  have hdvd : (Nat.sqrt (3 * n) + 1) ∣ W.card := by
    have : W.card + (Finset.univ.filter (fun i => i ∉ W ∧ f i = q)).card ≡
        0 + (Finset.univ.filter (fun i => i ∉ W ∧ f i = q)).card [MOD (Nat.sqrt (3 * n) + 1)] := by
      unfold Nat.ModEq
      rw [b1, zero_add, b0]
    exact (Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_right_cancel' _ this)
  have hle : Nat.sqrt (3 * n) + 1 ≤ W.card := Nat.le_of_dvd hwpos hdvd
  have hlt : 3 * n < (Nat.sqrt (3 * n) + 1) * (Nat.sqrt (3 * n) + 1) := Nat.lt_succ_sqrt (3 * n)
  have hk2 := key_ineq k n W.card _ hk (by push_cast at a0; exact a0) a1
  have : 3 * n < W.card * W.card := lt_of_lt_of_le hlt (Nat.mul_le_mul hle hle)
  have : (3 : ℤ) * n < (W.card : ℤ) * W.card := by exact_mod_cast this
  omega


lemma good_many {n k : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) (p : Fin k) :
    (k : ℝ) ^ n ≤ 2 * ((Finset.univ.filter (fun x : Fin n → Fin k =>
      ((k : ℤ) * cnt x p - n) ^ 2 < 2 * n * ((k : ℤ) - 1))).card : ℝ) := by
  set G := Finset.univ.filter (fun x : Fin n → Fin k =>
      ((k : ℤ) * cnt x p - n) ^ 2 < 2 * n * ((k : ℤ) - 1)) with hG
  set Bd := Finset.univ.filter (fun x : Fin n → Fin k =>
      ¬ ((k : ℤ) * cnt x p - n) ^ 2 < 2 * n * ((k : ℤ) - 1)) with hBd
  have hsum : G.card + Bd.card = k ^ n := by
    rw [hG, hBd, Finset.card_filter_add_card_filter_not]
    simp
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hbad : (Bd.card : ℤ) * (2 * n * ((k : ℤ) - 1)) ≤ n * ((k : ℤ) - 1) * k ^ n := by
    rw [← variance_sum p n]
    calc (Bd.card : ℤ) * (2 * n * ((k : ℤ) - 1))
        = ∑ _x ∈ Bd, (2 * n * ((k : ℤ) - 1)) := by simp
      _ ≤ ∑ x ∈ Bd, ((k : ℤ) * cnt x p - n) ^ 2 := by
          apply Finset.sum_le_sum
          intro x hx
          rw [hBd, Finset.mem_filter] at hx
          exact not_lt.mp hx.2
      _ ≤ ∑ x, ((k : ℤ) * cnt x p - n) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro x _ _
          positivity
  have hpos : (0 : ℤ) < n * ((k : ℤ) - 1) := by
    apply mul_pos <;> linarith
  have h2 : 2 * (Bd.card : ℤ) ≤ (k : ℤ) ^ n := by
    have : (2 * (Bd.card : ℤ)) * (n * ((k : ℤ) - 1)) ≤ (k : ℤ) ^ n * (n * ((k : ℤ) - 1)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hpos
  have h3 : (k : ℤ) ^ n ≤ 2 * (G.card : ℤ) := by
    have : ((G.card + Bd.card : ℕ) : ℤ) = (k : ℤ) ^ n := by exact_mod_cast hsum
    push_cast at this
    linarith
  exact_mod_cast h3


lemma dense_exists {n k : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) (p q : Fin k) :
    ∃ r : ℕ, (k : ℝ) ^ n / (2 * ((Nat.sqrt (3 * n) + 1 : ℕ) : ℝ)) ≤
      ((prodSet (Sfam k p q (Nat.sqrt (3 * n) + 1) r : Fin k → Set (Finset (Fin n)))).ncard : ℝ) := by
  set L := Nat.sqrt (3 * n) + 1 with hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  set G := Finset.univ.filter (fun x : Fin n → Fin k =>
      ((k : ℤ) * cnt x p - n) ^ 2 < 2 * n * ((k : ℤ) - 1)) with hG
  have hGm := good_many hk hn p
  rw [← hG] at hGm
  have hmap : ∀ x ∈ G, (fun x : Fin n → Fin k => (fiber x q).card % L) x ∈ Finset.range L := by
    intro x _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  obtain ⟨r, hr, hbr⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (M := ℝ) (b := (k : ℝ) ^ n / (2 * (L : ℝ))) hmap (by simp [Finset.nonempty_range_iff])
    (by
      rw [Finset.card_range, nsmul_eq_mul]
      have : (L : ℝ) * ((k : ℝ) ^ n / (2 * (L : ℝ))) = (k : ℝ) ^ n / 2 := by
        field_simp
      rw [this]
      linarith)
  refine ⟨r, le_trans hbr ?_⟩
  have hsub : ((G.filter (fun x => (fiber x q).card % L = r) : Finset (Fin n → Fin k)) :
      Set (Fin n → Fin k)) ⊆ prodSet (Sfam k p q L r : Fin k → Set (Finset (Fin n))) := by
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hG, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    intro j
    by_cases hjp : j = p
    · subst hjp
      simp only [Sfam, if_true, Set.mem_ofPred_eq]
      rw [← cnt_eq]
      exact hx.1
    · by_cases hjq : j = q
      · subst hjq
        simp only [Sfam, if_neg hjp, if_true, Set.mem_ofPred_eq]
        exact hx.2
      · simp [Sfam, hjp, hjq]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at this
  exact_mod_cast this

theorem OMA.solution : type_of% @OMA.S_mo_424285.main := by
  refine ⟨1 / 6, by norm_num, ?_⟩
  intro k n hk hn
  have hk1 : 1 < k := by omega
  have hk0 : 0 < k := by omega
  let p : Fin k := ⟨0, hk0⟩
  let q : Fin k := ⟨1, hk1⟩
  have hpq : p ≠ q := by
    intro h
    have := congrArg Fin.val h
    simp [p, q] at this
  obtain ⟨r, hr⟩ := dense_exists hk hn p q
  refine ⟨Sfam k p q (Nat.sqrt (3 * n) + 1) r, no_line hk p q hpq r, ?_⟩
  refine le_trans ?_ hr
  have hsn : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hsq : Real.sqrt (3 * (n : ℝ)) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (by positivity)
    nlinarith
  have hnat : ((Nat.sqrt (3 * n) : ℕ) : ℝ) ≤ Real.sqrt (3 * (n : ℝ)) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 3 * n)
    simpa using this
  have hLle : (((Nat.sqrt (3 * n) + 1 : ℕ) : ℝ)) ≤ 3 * Real.sqrt n := by
    push_cast
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hs0 : (0 : ℝ) < Real.sqrt n := by linarith
  have hL0 : (0 : ℝ) < (((Nat.sqrt (3 * n) + 1 : ℕ) : ℝ)) := by positivity
  rw [div_le_div_iff₀ hs0 (by positivity)]
  nlinarith
