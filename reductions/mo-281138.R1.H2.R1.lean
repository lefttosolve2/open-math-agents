import OMAReductions.R_mo_281138_R1

/-!
Prune the literal leaves, retaining a tip for each cherry and the length of each
suppressed unary chain. The lower statistic is the signed Catalan max–sum
recurrence. The upper statistic charges the dyadic logarithm of the unary
chain length and one bit for each retained binary addition. Pointwise bounds
and finite Markov's inequality turn the two core estimates into the original
CDF statements. The exponent equation is that of Adhikari, Borga, Budzinski,
Da Silva and Sénizergues, arXiv:2506.19123, Theorem 1.1 at p = 1/2.
-/
namespace OMA.R_mo_281138_R1_H2_R1

open Filter OMA.S_mo_281138
open scoped Topology

/-- First moment of the weighted max–sum statistic. A profile consists of the
suppressed stem length and the upper score below that stem. -/
def H1 : Prop :=
  ∃ (p : Formula → Option (ℕ × ℕ)) (a C : ℝ),
    p .one = none ∧
    (∀ l r, p (.add l r) = match p l, p r with
      | none, none => some (0, 1)
      | some d, none | none, some d => some (d.1 + 1, d.2)
      | some x, some y => some (0,
        max (x.2 + Nat.clog 2 (x.1 + 1)) (y.2 + Nat.clog 2 (y.1 + 1)) + 1)) ∧
    (∀ l r, p (.mul l r) = do
      let x ← p l
      let y ← p r
      return (0, x.2 + Nat.clog 2 (x.1 + 1) + (y.2 + Nat.clog 2 (y.1 + 1)))) ∧
    1 / 2 < a ∧ a < 1 ∧ Real.Gamma (1 / 2 - 1 / (2 * a)) =
      -(4 ^ (1 / (2 * a)) * Real.sqrt Real.pi * Real.Gamma (1 - 1 / (2 * a))) ∧
    0 < C ∧ ∀ᶠ n : ℕ in atTop,
      mean (fiber leaves n) (fun t => (p t).elim 0 fun d => d.2 + Nat.clog 2 (d.1 + 1)) ≤
        C * (n : ℝ) ^ a

/-- Persistent upper tails for the unweighted max–sum statistic on the core. -/
def H2 : Prop :=
  let score := Formula.rec (motive := fun _ => ℕ) 0
    (fun _ _ x y => max 1 (max x y)) (fun _ _ x y => x + y)
  ∀ a : ℝ, 1 / 2 < a → a < 1 → Real.Gamma (1 / 2 - 1 / (2 * a)) =
    -(4 ^ (1 / (2 * a)) * Real.sqrt Real.pi * Real.Gamma (1 - 1 / (2 * a))) →
    ∀ B : ℝ, 0 < B → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, cdf (fiber leaves n) score (B * (n : ℝ) ^ a) ≤ 1 - δ

theorem pow_max_le_sum {i j a b : ℕ} (ha : 2 ^ i ≤ a) (hb : 2 ^ j ≤ b) :
    2 ^ max i j ≤ a + b := by
  rcases le_total i j with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

theorem sum_le_pow_max {i j a b : ℕ} (ha : a ≤ 2 ^ i) (hb : b ≤ 2 ^ j) :
    a + b ≤ 2 ^ (max i j + 1) := by
  have hi : 2 ^ i ≤ 2 ^ max i j := Nat.pow_le_pow_right (by decide) (le_max_left i j)
  have hj : 2 ^ j ≤ 2 ^ max i j := Nat.pow_le_pow_right (by decide) (le_max_right i j)
  rw [pow_succ]
  omega

theorem add_stem_le {a e : ℕ} (ha : 0 < a) (h : a ≤ 2 ^ e) (k : ℕ) :
    a + k ≤ 2 ^ (e + Nat.clog 2 (k + 1)) := by
  calc
    a + k ≤ a + a * k := by
      have hk : 1 * k ≤ a * k := Nat.mul_le_mul_right k ha
      simpa using Nat.add_le_add_left hk a
    _ = a * (k + 1) := by ring
    _ ≤ 2 ^ e * 2 ^ Nat.clog 2 (k + 1) :=
      Nat.mul_le_mul h (Nat.le_pow_clog (by decide) _)
    _ = _ := (pow_add _ _ _).symm

theorem value_positive (t : Formula) : 0 < value t := by
  induction t <;> simp only [value] <;> positivity

theorem lower_bound (score : Formula → ℕ) (hone : score .one = 0)
    (hadd : ∀ l r, score (.add l r) = max 1 (max (score l) (score r)))
    (hmul : ∀ l r, score (.mul l r) = score l + score r) (t : Formula) :
    2 ^ score t ≤ value t := by
  induction t with
  | one => simp [hone, value]
  | add l r il ir =>
    rw [hadd, value]
    rcases le_total 1 (max (score l) (score r)) with h | h
    · rw [max_eq_right h]
      exact pow_max_le_sum il ir
    · rw [max_eq_left h]
      have hl := value_positive l
      have hr := value_positive r
      change 2 ≤ value l + value r
      omega
  | mul l r il ir =>
    rw [hmul, value, pow_add]
    exact Nat.mul_le_mul il ir

theorem profile_bound (p : Formula → Option (ℕ × ℕ)) (hone : p .one = none)
    (hadd : ∀ l r, p (.add l r) = match p l, p r with
      | none, none => some (0, 1)
      | some d, none | none, some d => some (d.1 + 1, d.2)
      | some x, some y => some (0,
        max (x.2 + Nat.clog 2 (x.1 + 1)) (y.2 + Nat.clog 2 (y.1 + 1)) + 1))
    (hmul : ∀ l r, p (.mul l r) = do
      let x ← p l
      let y ← p r
      return (0, x.2 + Nat.clog 2 (x.1 + 1) + (y.2 + Nat.clog 2 (y.1 + 1))))
    (t : Formula) (ht : legal t = true) :
    value t ≤ (p t).elim 1 (fun d => 2 ^ d.2 + d.1) := by
  have hstem (d : ℕ × ℕ) : 2 ^ d.2 + d.1 ≤ 2 ^ (d.2 + Nat.clog 2 (d.1 + 1)) :=
    add_stem_le (by positivity) le_rfl _
  induction t with
  | one => simp [hone, value]
  | add l r il ir =>
    simp only [legal, Bool.and_eq_true] at ht
    specialize il ht.1
    specialize ir ht.2
    rw [hadd, value]
    cases hl : p l <;> cases hr : p r <;>
      simp only [hl, hr, Option.elim, Nat.add_zero] at il ir ⊢
    · change value l + value r ≤ 2
      omega
    · omega
    · omega
    · exact sum_le_pow_max (il.trans (hstem _)) (ir.trans (hstem _))
  | mul l r il ir =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ht
    specialize il ht.1.1.1
    specialize ir ht.1.1.2
    rw [hmul, value]
    cases hl : p l <;> cases hr : p r <;>
      simp only [hl, hr, Option.elim] at il ir ⊢
    · omega
    · omega
    · omega
    · rename_i x y
      change value l * value r ≤
        2 ^ (x.2 + Nat.clog 2 (x.1 + 1) + (y.2 + Nat.clog 2 (y.1 + 1))) + 0
      rw [Nat.add_zero, pow_add]
      exact Nat.mul_le_mul (il.trans (hstem _)) (ir.trans (hstem _))

theorem fiber_legal {t : Formula} {n : ℕ} (ht : t ∈ fiber leaves n) : legal t = true := by
  have hfilter := Finset.mem_filter.mp ht
  have hlegal := hfilter.2
  simp only [Bool.and_eq_true] at hlegal
  exact hlegal.1

theorem comb_nonempty (n : ℕ) (hn : 1 ≤ n) : (fiber leaves n).Nonempty := by
  have h : ∀ k : ℕ, ∃ t ∈ bounded k, legal t = true ∧ leaves t = k + 1 := by
    intro k
    induction k with
    | zero => exact ⟨.one, by simp [bounded], rfl, rfl⟩
    | succ k ih =>
      obtain ⟨t, ht, hl, hs⟩ := ih
      have hone : Formula.one ∈ bounded k := by cases k <;> simp [bounded]
      refine ⟨.add t .one, ?_, by simpa [legal] using hl, by simp [leaves, hs]⟩
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl ⟨(t, .one), Finset.mem_product.mpr ⟨ht, hone⟩, rfl⟩)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht, hl, hs⟩ := h k
  have hb : bounded k ⊆ bounded (k + 1) := by
    clear hn h t ht hl hs
    induction k with
    | zero => simp [bounded]
    | succ k ih =>
      intro f hf
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hf ⊢
      rcases hf with rfl | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl rfl
      · obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
        exact Or.inr (Or.inl ⟨p, Finset.mem_product.mpr ⟨ih hl, ih hr⟩, rfl⟩)
      · obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
        exact Or.inr (Or.inr ⟨p, Finset.mem_product.mpr ⟨ih hl, ih hr⟩, rfl⟩)
  refine ⟨t, ?_⟩
  simp [fiber, hb ht, hl, hs]

theorem cdf_mono_quantity {s : Finset Formula} {f g : Formula → ℕ} {x y : ℝ}
    (h : ∀ t ∈ s, (f t : ℝ) ≤ x → (g t : ℝ) ≤ y) : cdf s f x ≤ cdf s g y := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun t ht ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
      h t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2⟩)

theorem cdf_markov (s : Finset Formula) (hs : s.Nonempty) (score : Formula → ℕ)
    {x : ℝ} (hx : 0 < x) : 1 - mean s score / x ≤ cdf s score x := by
  classical
  let tail := s.filter fun t => ¬ (score t : ℝ) ≤ x
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hsum : (tail.card : ℝ) * x ≤ ∑ t ∈ s, (score t : ℝ) := by
    calc
      (tail.card : ℝ) * x = ∑ _t ∈ tail, x := by simp
      _ ≤ ∑ t ∈ tail, (score t : ℝ) := Finset.sum_le_sum fun t ht =>
        le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ht).2)
      _ ≤ ∑ t ∈ s, (score t : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
  have hprob : (tail.card : ℝ) / s.card ≤ mean s score / x := by
    rw [mean, div_right_comm]
    apply div_le_div_of_nonneg_right _ hcard.le
    exact (le_div_iff₀ hx).2 hsum
  have hsplit : ((s.filter fun t => (score t : ℝ) ≤ x).card : ℝ) + tail.card = s.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) (fun t => (score t : ℝ) ≤ x)
  have hone : cdf s score x + (tail.card : ℝ) / s.card = 1 := by
    change ((s.filter fun t => (score t : ℝ) ≤ x).card : ℝ) / s.card +
      (tail.card : ℝ) / s.card = 1
    rw [← add_div, hsplit, div_self hcard.ne']
  linarith

theorem exp_log_two_nat (k : ℕ) : Real.exp (Real.log 2 * (k : ℝ)) = ((2 ^ k : ℕ) : ℝ) := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_cast

theorem main : H1 → H2 → OMA.R_mo_281138_R1.H2 := by
  rintro ⟨p, a, C, hone, hadd, hmul, ha, ha1, heq, hC, hmean⟩ htail
  let lowerScore := Formula.rec (motive := fun _ => ℕ) 0
    (fun _ _ x y => max 1 (max x y)) (fun _ _ x y => x + y)
  let upperScore (t : Formula) := (p t).elim 0 fun d => d.2 + Nat.clog 2 (d.1 + 1)
  have upper_bound (t : Formula) (h : legal t = true) : value t ≤ 2 ^ upperScore t := by
    have hp := profile_bound p hone hadd hmul t h
    cases ht : p t with
    | none => simpa [upperScore, ht] using hp
    | some d =>
      simp only [upperScore, ht, Option.elim] at hp ⊢
      exact hp.trans (add_stem_le (by positivity) le_rfl _)
  let u : ℕ → ℝ := fun n => (n : ℝ) ^ a
  have ha0 : 0 < a := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨u, (tendsto_rpow_atTop ha0).comp tendsto_natCast_atTop_atTop, ?_, ?_⟩
  · intro ε hε
    let D := 2 * C / ε
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨Real.log 2 * D, mul_pos hlog hD, ?_⟩
    filter_upwards [hmean, eventually_ge_atTop (1 : ℕ)] with n hn hnpos
    have hu : 0 < u n := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
    have hx : 0 < D * u n := mul_pos hD hu
    have hb : mean (fiber leaves n) upperScore / (D * u n) ≤ ε / 2 := by
      apply (div_le_iff₀ hx).2
      calc
        mean (fiber leaves n) upperScore ≤ C * u n := hn
        _ = ε / 2 * (D * u n) := by dsimp [D]; field_simp
    have hm := cdf_markov (fiber leaves n) (comb_nonempty n hnpos) upperScore hx
    have hc : cdf (fiber leaves n) upperScore (D * u n) ≤
        cdf (fiber leaves n) value (Real.exp (Real.log 2 * D * u n)) := by
      apply cdf_mono_quantity
      intro t ht hs
      have hl := fiber_legal ht
      calc
        (value t : ℝ) ≤ ((2 ^ upperScore t : ℕ) : ℝ) := by exact_mod_cast upper_bound t hl
        _ ≤ _ := by
          rw [← exp_log_two_nat, mul_assoc]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hlog.le)
    linarith
  · intro B hB
    have hD : 0 < B / Real.log 2 := div_pos hB hlog
    obtain ⟨δ, hδ, hδn⟩ := htail a ha ha1 heq (B / Real.log 2) hD
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hδn] with n hn
    refine le_trans (cdf_mono_quantity ?_) hn
    intro t ht hs
    have hloNat := lower_bound lowerScore rfl (fun _ _ => rfl) (fun _ _ => rfl) t
    have hlo : ((2 ^ lowerScore t : ℕ) : ℝ) ≤ (value t : ℝ) := by
      exact_mod_cast hloNat
    rw [← exp_log_two_nat] at hlo
    have h := Real.exp_le_exp.mp (hlo.trans hs)
    calc
      (Nat.cast (lowerScore t) : ℝ) ≤ (B * u n) / Real.log 2 := by
        apply (le_div_iff₀ hlog).2
        rwa [mul_comm]
      _ = B / Real.log 2 * (n : ℝ) ^ a := by dsimp [u]; ring

end OMA.R_mo_281138_R1_H2_R1
