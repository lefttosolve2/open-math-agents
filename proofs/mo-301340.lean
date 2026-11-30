import OMAStatements.S_mo_301340

namespace OMA.P_mo_301340

open Filter OMA.S_mo_301340
open scoped Topology

private lemma sum_pathWeight_eq_reactionSum (n : ℕ) :
    ∀ (k : ℕ) (s : State),
      ∑ w : Fin k → Fin 6, pathWeight n k s w = reactionSum n k s := by
  intro k
  induction k with
  | zero =>
    intro s
    simp [pathWeight, reactionSum]
  | succ m ih =>
    intro s
    by_cases hact : active s = 0
    · simp only [pathWeight, reactionSum, hact, ↓reduceIte]
      rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (m + 1) → Fin 6)]
      simp
    · let e : (Fin 6 × (Fin m → Fin 6)) ≃ (Fin (m + 1) → Fin 6) :=
        Fin.consEquiv (fun _ => Fin 6)
      rw [← Fintype.sum_equiv e (fun p => pathWeight n (m + 1) s (e p))
            (fun w => pathWeight n (m + 1) s w) (fun _ => rfl)]
      simp only [reactionSum, hact, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (j : Fin 6) (w' : Fin m → Fin 6),
          pathWeight n (m + 1) s (e (j, w')) =
          ((weight s j : ℚ) / (active s : ℚ)) * pathWeight n m (react s j) w' := by
        intro j w'
        change (if active s = 0 then _ else _) = _
        rw [if_neg hact]
        rfl
      simp_rw [hterm]
      have hinner : ∀ j : Fin 6,
          ∑ w' : Fin m → Fin 6,
            ((weight s j : ℚ) / (active s : ℚ)) * pathWeight n m (react s j) w' =
          ((weight s j : ℚ) * reactionSum n m (react s j)) / (active s : ℚ) := by
        intro j
        rw [← Finset.mul_sum, ih (react s j)]
        ring
      simp_rw [hinner, ← Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hw : weight s j = 0
      · simp [hw]
      · simp [hw]

private def objCount (s : State) : ℕ :=
  s.a + s.b + s.c + s.ab + s.bc + s.ca + s.abc

private def atomCount (s : State) : ℕ :=
  s.a + s.b + s.c + 2 * (s.ab + s.bc + s.ca) + 3 * s.abc

private lemma react_objCount_atomCount (s : State) (j : Fin 6) (hw : weight s j ≠ 0) :
    objCount (react s j) + 1 = objCount s ∧ atomCount (react s j) = atomCount s := by
  fin_cases j <;>
    simp only [weight, mul_ne_zero_iff] at hw <;>
    simp only [react, objCount, atomCount] <;>
    omega

private lemma nat_mul_pred_nonneg (k : ℕ) : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [this]; positivity

private lemma active_le_pairs (s : State) : active s ≤ pairs s := by
  have h2 : 2 * active s ≤ objCount s * (objCount s - 1) := by
    have hZ : (2 * active s : ℤ) ≤ (objCount s : ℤ) * ((objCount s : ℤ) - 1) := by
      have ha : (0 : ℤ) ≤ (s.a : ℤ) * ((s.a : ℤ) - 1) := nat_mul_pred_nonneg s.a
      have hb : (0 : ℤ) ≤ (s.b : ℤ) * ((s.b : ℤ) - 1) := nat_mul_pred_nonneg s.b
      have hc : (0 : ℤ) ≤ (s.c : ℤ) * ((s.c : ℤ) - 1) := nat_mul_pred_nonneg s.c
      have hab : (0 : ℤ) ≤ (s.ab : ℤ) * ((s.ab : ℤ) - 1) := nat_mul_pred_nonneg s.ab
      have hbc : (0 : ℤ) ≤ (s.bc : ℤ) * ((s.bc : ℤ) - 1) := nat_mul_pred_nonneg s.bc
      have hca : (0 : ℤ) ≤ (s.ca : ℤ) * ((s.ca : ℤ) - 1) := nat_mul_pred_nonneg s.ca
      have habc : (0 : ℤ) ≤ (s.abc : ℤ) * ((s.abc : ℤ) - 1) := nat_mul_pred_nonneg s.abc
      have hact : (active s : ℤ) =
          (s.a : ℤ) * s.b + s.b * s.c + s.c * s.a + s.ab * s.c + s.bc * s.a + s.ca * s.b := by
        simp [active, Fin.sum_univ_six, weight]
      have hobj : (objCount s : ℤ) = s.a + s.b + s.c + s.ab + s.bc + s.ca + s.abc := by
        simp [objCount]
      rw [hact, hobj]
      nlinarith
    by_cases h0 : objCount s = 0
    · have : s.a = 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.ab = 0 ∧ s.bc = 0 ∧ s.ca = 0 := by
        unfold objCount at h0; omega
      simp [active, Fin.sum_univ_six, weight, this.1, this.2.1, this.2.2.1, this.2.2.2.1,
        this.2.2.2.2.1, this.2.2.2.2.2]
    · have hsub : ((objCount s - 1 : ℕ) : ℤ) = (objCount s : ℤ) - 1 := by omega
      have hZ' : (2 * active s : ℤ) ≤ ((objCount s * (objCount s - 1) : ℕ) : ℤ) := by
        push_cast; rw [hsub]; exact hZ
      exact_mod_cast hZ'
  have hp : pairs s = objCount s * (objCount s - 1) / 2 := by
    unfold pairs objCount
    exact Nat.choose_two_right _
  rw [hp]
  omega

private lemma objCount_ge_of_atomCount {n : ℕ} {s : State} (h : atomCount s = 3 * n) :
    n ≤ objCount s := by
  unfold objCount atomCount at *; omega

private lemma active_eq_zero_of_objCount_eq {n : ℕ} {s : State}
    (ha : atomCount s = 3 * n) (ho : objCount s = n) : active s = 0 := by
  have hz : s.a = 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.ab = 0 ∧ s.bc = 0 ∧ s.ca = 0 := by
    unfold objCount atomCount at *; omega
  simp [active, Fin.sum_univ_six, weight, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1,
    hz.2.2.2.2.1, hz.2.2.2.2.2]

private lemma afterDraws_of_active_zero (n : ℕ) (s : State) (hact : active s = 0) :
    ∀ t : ℕ, afterDraws n t s = (success n s : ℝ) := by
  intro t
  induction t with
  | zero => rfl
  | succ m ih =>
    simp [afterDraws, oneDraw, hact, ih]

private lemma reactionSum_of_active_zero (n : ℕ) (s : State) (hact : active s = 0) :
    ∀ k : ℕ, reactionSum n k s = (success n s : ℚ) := by
  intro k
  cases k with
  | zero => rfl
  | succ m => simp [reactionSum, hact]

private lemma tendsto_geom_recurrence {p L : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (a b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 L))
    (hrec : ∀ t, a (t + 1) = (1 - p) * a t + p * b t) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hb ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hb (ε / 2) (by linarith)
  set q : ℝ := 1 - p
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hbound : ∀ m : ℕ, |a (T + m) - L| ≤ q ^ m * |a T - L| + ε / 2 := by
    intro m
    induction m with
    | zero => simp; linarith
    | succ k ih =>
      have hstep : a (T + (k + 1)) - L = q * (a (T + k) - L) + p * (b (T + k) - L) := by
        have hr := hrec (T + k)
        have hidx : T + (k + 1) = (T + k) + 1 := by omega
        rw [hidx, hr]; dsimp [q]; ring
      have hbk : |b (T + k) - L| < ε / 2 := by
        simpa [Real.dist_eq] using hT (T + k) (by omega)
      calc |a (T + (k + 1)) - L|
          = |q * (a (T + k) - L) + p * (b (T + k) - L)| := by rw [hstep]
        _ ≤ |q * (a (T + k) - L)| + |p * (b (T + k) - L)| := abs_add_le _ _
        _ = q * |a (T + k) - L| + p * |b (T + k) - L| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_pos hp0]
        _ ≤ q * (q ^ k * |a T - L| + ε / 2) + p * (ε / 2) := by
            gcongr
        _ = q ^ (k + 1) * |a T - L| + ε / 2 := by
            rw [pow_succ']; dsimp [q]; ring
  have hpow : Tendsto (fun m : ℕ => q ^ m * |a T - L|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => q ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    simpa using h1.mul_const |a T - L|
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨M, hM⟩ := hpow (ε / 2) (by linarith)
  refine ⟨T + M, fun t ht => ?_⟩
  set m := t - T
  have htm : t = T + m := by omega
  rw [htm, Real.dist_eq]
  have hm : M ≤ m := by omega
  have hqm : q ^ m * |a T - L| < ε / 2 := by
    have := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  have hb' := hbound m
  linarith

private lemma tendsto_afterDraws (n : ℕ) :
    ∀ (d : ℕ) (s : State), atomCount s = 3 * n → objCount s - n = d →
      Tendsto (fun t => afterDraws n t s) atTop (𝓝 (reactionSum n d s : ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro s ha ho
    have hge := objCount_ge_of_atomCount ha
    have heq : objCount s = n := by omega
    have hact : active s = 0 := active_eq_zero_of_objCount_eq ha heq
    simp_rw [afterDraws_of_active_zero n s hact, reactionSum_of_active_zero n s hact]
    simpa using tendsto_const_nhds
  | succ m ih =>
    intro s ha ho
    by_cases hact : active s = 0
    · simp_rw [afterDraws_of_active_zero n s hact, reactionSum_of_active_zero n s hact]
      simpa using tendsto_const_nhds
    · have hact_pos : 0 < active s := Nat.pos_of_ne_zero hact
      have hle : active s ≤ pairs s := active_le_pairs s
      have hpairs_pos : 0 < pairs s := lt_of_lt_of_le hact_pos hle
      set p : ℝ := (active s : ℝ) / (pairs s : ℝ)
      have hp0 : 0 < p := by dsimp [p]; positivity
      have hp1 : p ≤ 1 := by
        dsimp [p]
        rw [div_le_one (Nat.cast_pos.mpr hpairs_pos)]
        exact_mod_cast hle
      let b : ℕ → ℝ := fun t =>
        (∑ j : Fin 6, (weight s j : ℝ) * afterDraws n t (react s j)) / (active s : ℝ)
      have hrec : ∀ t, afterDraws n (t + 1) s = (1 - p) * afterDraws n t s + p * b t := by
        intro t
        simp only [afterDraws, oneDraw, hact, ↓reduceIte, p, b]
        have hsub : ((pairs s - active s : ℕ) : ℝ) = (pairs s : ℝ) - (active s : ℝ) := by
          exact Nat.cast_sub hle
        rw [hsub]
        have hpa : (pairs s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpairs_pos.ne'
        have hac : (active s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hact
        field_simp [hpa, hac]
      have hb_lim : Tendsto b atTop (𝓝 (reactionSum n (m + 1) s : ℝ)) := by
        have hrhs : (reactionSum n (m + 1) s : ℝ) =
            (∑ j : Fin 6, if weight s j = 0 then (0 : ℝ) else
              (weight s j : ℝ) * (reactionSum n m (react s j) : ℝ)) / (active s : ℝ) := by
          simp only [reactionSum, hact, ↓reduceIte]
          push_cast
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> simp
        rw [hrhs]
        apply Tendsto.div_const
        apply tendsto_finset_sum
        intro j _
        by_cases hw : weight s j = 0
        · simp [hw]
        · simp only [hw, ↓reduceIte]
          obtain ⟨hobj_r, hatom_r⟩ := react_objCount_atomCount s j hw
          have hge := objCount_ge_of_atomCount ha
          have ho_r : objCount (react s j) - n = m := by omega
          exact (ih (react s j) (hatom_r.trans ha) ho_r).const_mul _
      exact tendsto_geom_recurrence hp0 hp1 (fun t => afterDraws n t s) b hb_lim hrec

end OMA.P_mo_301340

theorem OMA.solution : type_of% @OMA.S_mo_301340.main := by
  intro n
  have hconv : OMA.S_mo_301340.conversionProbability n =
      OMA.S_mo_301340.reactionSum n (2 * n) (OMA.S_mo_301340.initial n) :=
    OMA.P_mo_301340.sum_pathWeight_eq_reactionSum n (2 * n) (OMA.S_mo_301340.initial n)
  refine ⟨?_, hconv⟩
  rw [hconv]
  apply OMA.P_mo_301340.tendsto_afterDraws n (2 * n) (OMA.S_mo_301340.initial n)
  · simp [OMA.P_mo_301340.atomCount, OMA.S_mo_301340.initial]; omega
  · simp [OMA.P_mo_301340.objCount, OMA.S_mo_301340.initial]; omega
