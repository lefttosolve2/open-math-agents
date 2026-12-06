import OMAStatements.S_mo_386491
import Mathlib

/-!
# Proof of mo-386491: Explicit series solution and uniqueness for a difference equation

Constructs `F u = ∑' n, term K a u n`, bounds each term by `(1 / U) * (M / a) ^ n / n !`,
verifies the recurrence `u * F u - 1 = K u * F (u + a)` by shifting the series index, and
proves uniqueness among bounded solutions on `{u | U ≤ u.re}` via contraction for large `re`
followed by backward induction.
-/

namespace OMA.P_mo_386491

open OMA.S_mo_386491

private lemma re_add_nat_mul_pos {a U : ℝ} (ha : 0 < a) (hU : 0 < U)
    {u : ℂ} (hu : U ≤ u.re) (j : ℕ) :
    U + (j : ℝ) * a ≤ (u + (j : ℂ) * (a : ℂ)).re ∧
      (u + (j : ℂ) * (a : ℂ)) ≠ 0 ∧
      U + (j : ℝ) * a ≤ ‖u + (j : ℂ) * (a : ℂ)‖ := by
  have hre : (u + (j : ℂ) * (a : ℂ)).re = u.re + (j : ℝ) * a := by simp
  have hle : U + (j : ℝ) * a ≤ (u + (j : ℂ) * (a : ℂ)).re := by linarith
  have hnorm : U + (j : ℝ) * a ≤ ‖u + (j : ℂ) * (a : ℂ)‖ :=
    hle.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hpos : 0 < U + (j : ℝ) * a := by positivity
  have hne : u + (j : ℂ) * (a : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  exact ⟨hle, hne, hnorm⟩

private lemma norm_term_le {a M U : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hU : 0 < U)
    (K : ℂ → ℂ) (hK : ∀ v : ℂ, U ≤ v.re → ‖K v‖ ≤ M)
    {u : ℂ} (hu : U ≤ u.re) (n : ℕ) :
    ‖term K (a : ℂ) u n‖ ≤ (1 / U) * ((M / a) ^ n / (n.factorial : ℝ)) := by
  dsimp [term]
  rw [norm_div, norm_prod, norm_prod, Finset.prod_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  have h0 := (re_add_nat_mul_pos ha hU hu 0).2.2
  simp only [Nat.cast_zero, zero_mul, add_zero] at h0
  have hnum : (∏ j ∈ Finset.range n, ‖K (u + (j : ℂ) * (a : ℂ))‖) ≤ M ^ n := by
    calc (∏ j ∈ Finset.range n, ‖K (u + (j : ℂ) * (a : ℂ))‖)
        ≤ ∏ _j ∈ Finset.range n, M := by
          refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
          exact hK _ (le_trans (by linarith [show 0 ≤ (j : ℝ) * a by positivity])
            (re_add_nat_mul_pos ha hU hu j).1)
      _ = M ^ n := by simp
  have hden_ge : (n.factorial : ℝ) * a ^ n * U ≤
      (∏ j ∈ Finset.range n, ‖u + ((j : ℂ) + 1) * (a : ℂ)‖) * ‖u‖ := by
    have hprod : (n.factorial : ℝ) * a ^ n ≤ ∏ j ∈ Finset.range n, ‖u + ((j : ℂ) + 1) * (a : ℂ)‖ := by
      have hfac : (n.factorial : ℝ) * a ^ n = ∏ j ∈ Finset.range n, (((j : ℝ) + 1) * a) := by
        clear hnum
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, pow_succ]
          push_cast
          ring
      rw [hfac]
      refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
      have hstep := (re_add_nat_mul_pos ha hU hu (j + 1)).2.2
      have hcast : u + ((j + 1 : ℕ) : ℂ) * (a : ℂ) = u + ((j : ℂ) + 1) * (a : ℂ) := by
        push_cast; ring
      rw [hcast] at hstep
      have hle : ((j : ℝ) + 1) * a ≤ U + ((j + 1 : ℕ) : ℝ) * a := by
        push_cast; linarith
      exact hle.trans hstep
    exact mul_le_mul hprod h0 (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hden_pos : 0 < (n.factorial : ℝ) * a ^ n * U := by positivity
  calc (∏ j ∈ Finset.range n, ‖K (u + (j : ℂ) * (a : ℂ))‖) /
        ((∏ j ∈ Finset.range n, ‖u + ((j : ℂ) + 1) * (a : ℂ)‖) * ‖u‖)
      ≤ M ^ n / ((n.factorial : ℝ) * a ^ n * U) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_ge
    _ = (1 / U) * ((M / a) ^ n / (n.factorial : ℝ)) := by
        rw [div_pow]
        field_simp [ha.ne', hU.ne']

private lemma summable_term {a M U : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hU : 0 < U)
    (K : ℂ → ℂ) (hK : ∀ v : ℂ, U ≤ v.re → ‖K v‖ ≤ M)
    {u : ℂ} (hu : U ≤ u.re) :
    Summable (fun n => term K (a : ℂ) u n) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (M / a)).mul_left (1 / U))
    (norm_term_le ha hM hU K hK hu)

private lemma mul_term_succ {a U : ℝ} (ha : 0 < a) (hU : 0 < U) (K : ℂ → ℂ)
    {u : ℂ} (hu : U ≤ u.re) (n : ℕ) :
    u * term K (a : ℂ) u (n + 1) = K u * term K (a : ℂ) (u + (a : ℂ)) n := by
  have hu0 : u ≠ 0 := by
    have h := (re_add_nat_mul_pos ha hU hu 0).2.1
    simpa using h
  dsimp [term]
  rw [Finset.prod_range_succ' (fun j => K (u + (j : ℂ) * (a : ℂ))) n]
  rw [Finset.prod_range_succ' (fun j => u + (j : ℂ) * (a : ℂ)) (n + 1)]
  have hnum : (∏ j ∈ Finset.range n, K (u + ((j + 1 : ℕ) : ℂ) * (a : ℂ))) =
      ∏ j ∈ Finset.range n, K (u + (a : ℂ) + (j : ℂ) * (a : ℂ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring
  have hden : (∏ j ∈ Finset.range (n + 1), (u + ((j + 1 : ℕ) : ℂ) * (a : ℂ))) =
      ∏ j ∈ Finset.range (n + 1), (u + (a : ℂ) + (j : ℂ) * (a : ℂ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [hnum, hden]
  field_simp [hu0]

theorem proof_main :
    ∀ (a : ℝ) (ha : 0 < a) (K : ℂ → ℂ) (M U : ℝ) (hM : 0 ≤ M) (hU : 0 < U),
      (∀ v : ℂ, U ≤ v.re → ‖K v‖ ≤ M) →
      ∃ F : ℂ → ℂ,
        (∀ u : ℂ, U ≤ u.re → HasSum (fun n => term K (a : ℂ) u n) (F u)) ∧
        (∀ u : ℂ, U ≤ u.re → u * F u - 1 = K u * F (u + (a : ℂ))) ∧
        (∃ C : ℝ, ∀ u : ℂ, U ≤ u.re → ‖F u‖ ≤ C) ∧
        (∀ G : ℂ → ℂ, (∀ u : ℂ, U ≤ u.re → u * G u - 1 = K u * G (u + (a : ℂ))) →
          (∃ C : ℝ, ∀ u : ℂ, U ≤ u.re → ‖G u‖ ≤ C) →
          ∀ u : ℂ, U ≤ u.re → G u = F u) := by
  intro a ha K M U hM hU hK
  let F : ℂ → ℂ := fun u => ∑' n : ℕ, term K (a : ℂ) u n
  let C0 : ℝ := ∑' n : ℕ, (1 / U) * ((M / a) ^ n / (n.factorial : ℝ))
  have hsum_maj : Summable (fun n : ℕ => (1 / U) * ((M / a) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (M / a)).mul_left (1 / U)
  have hF_has : ∀ u : ℂ, U ≤ u.re → HasSum (fun n => term K (a : ℂ) u n) (F u) :=
    fun u hu => (summable_term ha hM hU K hK hu).hasSum
  have hF_eq : ∀ u : ℂ, U ≤ u.re → u * F u - 1 = K u * F (u + (a : ℂ)) := by
    intro u hu
    have hsu := summable_term ha hM hU K hK hu
    have hua : U ≤ (u + (a : ℂ)).re := by simp; linarith
    have hsua := summable_term ha hM hU K hK hua
    have hu0 : u ≠ 0 := by simpa using (re_add_nat_mul_pos ha hU hu 0).2.1
    have hterm0 : u * term K (a : ℂ) u 0 = 1 := by
      simp [term]
      exact mul_inv_cancel₀ hu0
    have htsum : u * F u = 1 + K u * F (u + (a : ℂ)) := by
      calc u * F u = ∑' n : ℕ, u * term K (a : ℂ) u n := (tsum_mul_left).symm
        _ = u * term K (a : ℂ) u 0 + ∑' n : ℕ, u * term K (a : ℂ) u (n + 1) :=
            (hsu.mul_left u).tsum_eq_zero_add
        _ = 1 + ∑' n : ℕ, K u * term K (a : ℂ) (u + (a : ℂ)) n := by
            rw [hterm0]
            congr 1
            exact tsum_congr fun n => mul_term_succ ha hU K hu n
        _ = 1 + K u * F (u + (a : ℂ)) := by rw [tsum_mul_left]
    rw [htsum]
    ring
  have hF_bdd : ∀ u : ℂ, U ≤ u.re → ‖F u‖ ≤ C0 := by
    intro u hu
    have hsu := summable_term ha hM hU K hK hu
    calc ‖F u‖ ≤ ∑' n : ℕ, ‖term K (a : ℂ) u n‖ := norm_tsum_le_tsum_norm hsu.norm
      _ ≤ C0 := hsu.norm.tsum_le_tsum (norm_term_le ha hM hU K hK hu) hsum_maj
  refine ⟨F, hF_has, hF_eq, ⟨C0, hF_bdd⟩, ?_⟩
  intro G hG_eq ⟨CG, hG_bdd⟩
  let D : ℂ → ℂ := fun u => G u - F u
  let B : ℝ := CG + C0
  have hD_bdd : ∀ u : ℂ, U ≤ u.re → ‖D u‖ ≤ B := fun u hu =>
    (norm_sub_le _ _).trans (add_le_add (hG_bdd u hu) (hF_bdd u hu))
  have hD_eq : ∀ u : ℂ, U ≤ u.re → u * D u = K u * D (u + (a : ℂ)) := by
    intro u hu
    have h1 := hG_eq u hu
    have h2 := hF_eq u hu
    calc u * D u = (u * G u - 1) - (u * F u - 1) := by dsimp [D]; ring
      _ = K u * G (u + (a : ℂ)) - K u * F (u + (a : ℂ)) := by rw [h1, h2]
      _ = K u * D (u + (a : ℂ)) := by dsimp [D]; ring
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 * M - U) / a)
  have hN0_ge : 2 * M ≤ U + (N0 : ℝ) * a := by
    have := (div_lt_iff₀ ha).mp hN0
    linarith
  have hD_shrink : ∀ k : ℕ, ∀ v : ℂ, U + (N0 : ℝ) * a ≤ v.re →
      ‖D v‖ ≤ (1 / 2 : ℝ) ^ k * B := by
    intro k
    induction k with
    | zero =>
      intro v hv
      simp only [pow_zero, one_mul]
      exact hD_bdd v (by linarith [show 0 ≤ (N0 : ℝ) * a by positivity])
    | succ k ih =>
      intro v hv
      have hv_U : U ≤ v.re := le_trans (by linarith [show 0 ≤ (N0 : ℝ) * a by positivity]) hv
      have hva : U + (N0 : ℝ) * a ≤ (v + (a : ℂ)).re := by simp; linarith
      have hv_norm : U + (N0 : ℝ) * a ≤ ‖v‖ :=
        hv.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hv_pos : 0 < ‖v‖ := by linarith [show 0 < U + (N0 : ℝ) * a by positivity]
      have hKv : ‖K v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        have h1 := hK v hv_U
        linarith
      have hmul : ‖v‖ * ‖D v‖ ≤ ‖v‖ * ((1 / 2 : ℝ) ^ (k + 1) * B) := by
        calc ‖v‖ * ‖D v‖ = ‖v * D v‖ := (norm_mul _ _).symm
          _ = ‖K v * D (v + (a : ℂ))‖ := by rw [hD_eq v hv_U]
          _ = ‖K v‖ * ‖D (v + (a : ℂ))‖ := norm_mul _ _
          _ ≤ ((1 / 2 : ℝ) * ‖v‖) * ((1 / 2 : ℝ) ^ k * B) :=
              mul_le_mul hKv (ih (v + (a : ℂ)) hva) (norm_nonneg _) (by positivity)
          _ = ‖v‖ * ((1 / 2 : ℝ) ^ (k + 1) * B) := by rw [pow_succ']; ring
      exact le_of_mul_le_mul_left hmul hv_pos
  have hD_zero_large : ∀ v : ℂ, U + (N0 : ℝ) * a ≤ v.re → D v = 0 := by
    intro v hv
    have htend : Filter.Tendsto (fun k : ℕ => -((1 / 2 : ℝ) ^ k * B)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const B).neg
    have hle0 : -‖D v‖ ≥ 0 :=
      le_of_tendsto htend (Filter.Eventually.of_forall fun k => neg_le_neg (hD_shrink k v hv))
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
  have hD_back : ∀ m : ℕ, ∀ u : ℂ, U ≤ u.re → D (u + (m : ℂ) * (a : ℂ)) = 0 → D u = 0 := by
    intro m
    induction m with
    | zero =>
      intro u _ h
      simpa using h
    | succ m ih =>
      intro u hu hm
      have hua : U ≤ (u + (a : ℂ)).re := by simp; linarith
      have hm' : D ((u + (a : ℂ)) + (m : ℂ) * (a : ℂ)) = 0 := by
        have hcast : u + (a : ℂ) + (m : ℂ) * (a : ℂ) = u + ((m + 1 : ℕ) : ℂ) * (a : ℂ) := by
          push_cast; ring
        rwa [hcast]
      have hDa : D (u + (a : ℂ)) = 0 := ih (u + (a : ℂ)) hua hm'
      have heq := hD_eq u hu
      rw [hDa, mul_zero] at heq
      have hu0 : u ≠ 0 := by simpa using (re_add_nat_mul_pos ha hU hu 0).2.1
      exact (mul_eq_zero.mp heq).resolve_left hu0
  intro u hu
  have hlarge : D (u + (N0 : ℂ) * (a : ℂ)) = 0 :=
    hD_zero_large _ (re_add_nat_mul_pos ha hU hu N0).1
  exact sub_eq_zero.mp (hD_back N0 u hu hlarge)

end OMA.P_mo_386491

theorem OMA.solution : type_of% @OMA.S_mo_386491.main := OMA.P_mo_386491.proof_main
