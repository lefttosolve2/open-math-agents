import OMAStatements.S_mo_158986

namespace OMA.R_mo_158986_R1

open OMA.S_mo_158986

/-- Two representations of an integer as a proper power of a primitive base coincide. -/
def H1 : Prop :=
  ∀ b c m n : ℕ, 2 ≤ b → 2 ≤ c → b ∉ perfectPowers → c ∉ perfectPowers →
    2 ≤ m → 2 ≤ n → b ^ m = c ^ n → b = c ∧ m = n

/-- Each rational lies outside some finite interval obtained by summing over primitive
bases and bounding all omitted terms by the telescoping sum over all larger bases. -/
def H2 : Prop := by
  classical
  exact
    let term (n : ℕ) : ℝ :=
      if n + 2 ∉ perfectPowers then 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1)) else 0
    ∀ q : ℚ, ∃ N : ℕ, (q : ℝ) < ∑ n ∈ Finset.range N, term n ∨
      (∑ n ∈ Finset.range N, term n) + 1 / ((N : ℝ) + 1) < q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/reductions/OeisA119591.conjecture.R1.H2.R1.lean#L38-L60 (via LTS Wiki)
lemma exists_primitive_base_pow :
    ∀ n : ℕ, 2 ≤ n → ∃ b a : ℕ, 2 ≤ b ∧ 1 ≤ a ∧ n = b ^ a ∧ ∀ c d : ℕ, 2 ≤ d → b ≠ c ^ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hprim : ∀ c d : ℕ, 2 ≤ d → n ≠ c ^ d
    · exact ⟨n, 1, hn, le_rfl, (pow_one n).symm, hprim⟩
    · push Not at hprim
      rcases hprim with ⟨c, d, hd, rfl⟩
      have hc2 : 2 ≤ c := by
        by_contra hlt
        interval_cases c
        · rw [zero_pow (by omega : d ≠ 0)] at hn
          omega
        · rw [one_pow] at hn
          omega
      have hlt : c < c ^ d := by
        calc
          c = c ^ 1 := (pow_one c).symm
          _ < c ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨b, a', hb, ha', rfl, hbprim⟩ := ih c hlt hc2
      exact ⟨b, a' * d, hb, Nat.mul_pos ha' (by omega), (pow_mul b a' d).symm, hbprim⟩

private lemma primitive_power_bijection (hu : H1) :
    Function.Bijective (fun p : {b : ℕ // b + 2 ∉ perfectPowers} × ℕ =>
      (⟨(p.1.val + 2) ^ (p.2 + 2), ⟨p.1.val + 2, p.2 + 2, by omega, by omega, rfl⟩⟩ :
        perfectPowers)) := by
  constructor
  · intro p r h
    have he : (p.1.val + 2) ^ (p.2 + 2) = (r.1.val + 2) ^ (r.2 + 2) :=
      congrArg Subtype.val h
    obtain ⟨hb, ha⟩ := hu _ _ _ _ (by omega) (by omega) p.1.property r.1.property
      (by omega) (by omega) he
    exact Prod.ext (Subtype.ext (by omega)) (by omega)
  · intro p
    obtain ⟨c, d, hc, hd, hcd⟩ := p.property
    have hp : 2 ≤ p.val := hcd.symm ▸
      (show 2 ≤ c ^ d from hc.trans (by
        simpa using (Nat.pow_le_pow_right (by omega : 0 < c) (by omega : 1 ≤ d))))
    obtain ⟨b, a, hb, ha, hba, hprim⟩ := exists_primitive_base_pow p.val hp
    have ha2 : 2 ≤ a := by
      by_contra! h
      have hab : a = 1 := by omega
      rw [hab, pow_one] at hba
      exact hprim c d hd (hba.symm.trans hcd)
    have hb' : b - 2 + 2 = b := by omega
    have hprim' : b - 2 + 2 ∉ perfectPowers := by
      rw [hb']
      rintro ⟨e, f, _, hf, hef⟩
      exact hprim e f hf hef
    refine ⟨(⟨b - 2, hprim'⟩, a - 2), Subtype.ext ?_⟩
    change (b - 2 + 2) ^ (a - 2 + 2) = p.val
    rw [hb', Nat.sub_add_cancel ha2, ← hba]

private lemma geometric_row (n : ℕ) :
    HasSum (fun k : ℕ => (1 : ℝ) / (((n + 2 : ℕ) : ℝ) ^ (k + 2)))
      (1 / (((n : ℝ) + 2) * ((n : ℝ) + 1))) := by
  let x : ℝ := (n : ℝ) + 2
  have hx : 1 < x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ x⁻¹)
    ((inv_lt_one₀ (by linarith : 0 < x)).2 hx)).mul_left (x⁻¹ ^ 2)
  have hterm : (fun k : ℕ => (1 : ℝ) / (((n + 2 : ℕ) : ℝ) ^ (k + 2))) =
      fun k : ℕ => x⁻¹ ^ 2 * x⁻¹ ^ k := by
    funext k
    push_cast
    change 1 / x ^ (k + 2) = x⁻¹ ^ 2 * x⁻¹ ^ k
    calc
      1 / x ^ (k + 2) = x⁻¹ ^ (k + 2) := by rw [one_div, inv_pow]
      _ = x⁻¹ ^ 2 * x⁻¹ ^ k := by rw [pow_add, mul_comm]
  have hsum : 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1)) = x⁻¹ ^ 2 * (1 - x⁻¹)⁻¹ := by
    rw [show (n : ℝ) + 1 = x - 1 by dsimp [x]; ring]
    change 1 / (x * (x - 1)) = x⁻¹ ^ 2 * (1 - x⁻¹)⁻¹
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x - 1 ≠ 0 := by linarith
    have hi : 1 - x⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((inv_lt_one₀ (by linarith : 0 < x)).2 hx))
    field_simp
  rw [hterm, hsum]
  exact h

private lemma telescope_bound (u : ℕ → ℝ) (hu₀ : ∀ n, 0 ≤ u n)
    (hu : ∀ n, u n ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) (N : ℕ) :
    (∑ n ∈ Finset.range N, u n) ≤ (∑' n, u n) ∧
    (∑' n, u n) ≤ (∑ n ∈ Finset.range N, u n) + 1 / ((N : ℝ) + 1) := by
  have finiteBound (M : ℕ) (k : ℕ) :
      (∑ n ∈ Finset.range k, u (n + M)) ≤ 1 / ((M : ℝ) + 1) := by
    let a (n : ℕ) : ℝ := 1 / (((n + M : ℕ) : ℝ) + 1)
    calc
      _ ≤ ∑ n ∈ Finset.range k, (a n - a (n + 1)) := by
        apply Finset.sum_le_sum
        intro n _
        have hshift : ((n + 1 + M : ℕ) : ℝ) + 1 = ((n + M : ℕ) : ℝ) + 2 := by
          push_cast
          ring
        dsimp [a]
        rw [hshift]
        exact hu _
      _ = a 0 - a k := by
        simpa only [neg_sub_neg] using (Finset.sum_range_sub (fun i => -a i) k)
      _ ≤ _ := by
        have h0 : a 0 = 1 / ((M : ℝ) + 1) := by simp [a]
        rw [← h0]
        exact sub_le_self _ (by dsimp [a]; positivity)
  have htail (M : ℕ) : Summable (fun n => u (n + M)) :=
    summable_of_sum_range_le (fun n => hu₀ (n + M)) (finiteBound M)
  have hs : Summable u := by simpa using htail 0
  have he := hs.sum_add_tsum_nat_add N
  constructor
  · have hnonneg : 0 ≤ ∑' n, u (n + N) := tsum_nonneg fun n => hu₀ _
    linarith
  · have ht := Real.tsum_le_of_sum_range_le (fun n => hu₀ (n + N)) (finiteBound N)
    linarith

private lemma series_eq (hu : H1) : S =
    ∑' n : {b : ℕ // b + 2 ∉ perfectPowers}, 1 / (((n.val : ℝ) + 2) * ((n.val : ℝ) + 1)) := by
  let B := {b : ℕ // b + 2 ∉ perfectPowers}
  let f (p : B × ℕ) : ℝ := 1 / (((p.1.val + 2 : ℕ) : ℝ) ^ (p.2 + 2))
  have hr (b : B) := geometric_row b.val
  have hf : Summable f := (summable_prod_of_nonneg fun p => by dsimp [f]; positivity).2
    ⟨fun b => (hr b).summable,
      by
        have hrow : (fun b : B => ∑' k : ℕ, f (b, k)) =
            (fun b : B => (1 : ℝ) / (((b.val : ℝ) + 2) * ((b.val : ℝ) + 1))) :=
          funext fun b => (hr b).tsum_eq
        rw [hrow]
        have hmajor : Summable (fun b : B => 1 / (((b.val + 1 : ℕ) : ℝ) ^ 2)) :=
          (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
            (show Function.Injective (fun b : B => b.val + 1) from fun b c hbc =>
              Subtype.ext (Nat.add_right_cancel hbc))
        refine Summable.of_nonneg_of_le (fun b => by positivity) (fun b => ?_) hmajor
        push_cast
        have h : 0 ≤ (b.val : ℝ) := Nat.cast_nonneg _
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith⟩
  let e := Equiv.ofBijective _ (primitive_power_bijection hu)
  calc
    S = ∑' p, f p := by
      simpa only [S, e, f, Equiv.ofBijective_apply, Nat.cast_pow] using
        (e.tsum_eq (fun p : perfectPowers => (1 : ℝ) / (p.val : ℝ))).symm
    _ = ∑' b : B, ∑' k : ℕ, f (b, k) := hf.tsum_prod' fun b => (hr b).summable
    _ = _ := tsum_congr fun b => (hr b).tsum_eq

theorem main : H1 → H2 → type_of% @OMA.S_mo_158986.main := by
  classical
  intro hu hcert
  let u (n : ℕ) : ℝ :=
    if n + 2 ∉ perfectPowers then 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1)) else 0
  have he : S = ∑' n, u n := by
    rw [series_eq hu]
    refine (tsum_subtype {b : ℕ | b + 2 ∉ perfectPowers}
      (fun b => (1 : ℝ) / (((b : ℝ) + 2) * ((b : ℝ) + 1)))).trans ?_
    apply tsum_congr
    intro n
    by_cases h : n + 2 ∉ perfectPowers <;> simp [u, h, Set.indicator]
  have hu₀ (n : ℕ) : 0 ≤ u n := by dsimp [u]; split <;> positivity
  have hu₁ (n : ℕ) : u n ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
    have h : 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [← h]
    dsimp [u]
    split
    · rfl
    · positivity
  by_contra hn
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hn
  obtain ⟨N, hN⟩ := hcert q
  change (q : ℝ) < ∑ n ∈ Finset.range N, u n ∨
    (∑ n ∈ Finset.range N, u n) + 1 / ((N : ℝ) + 1) < q at hN
  rw [← hq, he] at hN
  have hb := telescope_bound u hu₀ hu₁ N
  exact hN.elim (not_lt_of_ge hb.1) (not_lt_of_ge hb.2)

end OMA.R_mo_158986_R1
