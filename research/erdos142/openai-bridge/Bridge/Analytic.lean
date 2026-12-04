/-
astra_k4 bridge (written for Thiago Campos's Math Research bot, 2026-11-28).
From the openai/math bound `QuantitativeDensityBound k` (OpenAI, "Quasipolynomial Bounds for
Arithmetic Progressions", openai/math lean/OAI/Combinatorics/Progressions/Model.lean, Apache-2.0)
derive formal-conjectures' little-o statement for `Erdos142.r k`.
-/
import Bridge.FCStatement
import OAI.Combinatorics.Progressions.Model

open Asymptotics Filter Real

namespace Astra142

/-- A finite set free of FC-style `k`-APs (k > 1) has no OAI-style AP `a, a+d, …` with `d > 0`.
(Forward direction of `apFree_iff` from our own partial file.) -/
lemma oai_apFree_of_fc {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hA : A.IsAPOfLengthFree k) :
    OAI.Erdos3.APFree A k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  rintro ⟨a, d, hd, hterms⟩
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)

/-- FC's `r k N` is at most OAI's `extremalNumber k N`. -/
lemma r_le_extremalNumber {k : ℕ} (hk : 1 < k) (N : ℕ) :
    Erdos142.r k N ≤ OAI.Erdos3.extremalNumber k N := by
  classical
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, by simp, fun t ht _ => by
      have : t = ∅ := Set.eq_empty_of_subset_empty (by simpa using ht)
      subst this
      exact absurd ‹_› (by
        rintro ⟨a, d, hc, -⟩
        have h0 : (k : ℕ∞) = 0 := by rw [← hc]; simp
        have : k = 0 := by exact_mod_cast h0
        omega), rfl⟩
  · rintro m ⟨S, hS, hfree, rfl⟩
    unfold OAI.Erdos3.extremalNumber
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, oai_apFree_of_fc hk hfree⟩)

/-- `x - c x^(1+η) → -∞`. -/
lemma tendsto_sub_rpow {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Tendsto (fun x : ℝ => x - c * x ^ (1 + η)) atTop atBot := by
  have h1 : Tendsto (fun x : ℝ => x ^ η) atTop atTop := tendsto_rpow_atTop hη
  have hev : ∀ᶠ x : ℝ in atTop, x - c * x ^ (1 + η) ≤ -x := by
    filter_upwards [h1.eventually_ge_atTop (2 / c), eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [rpow_add' hx0 (by linarith), rpow_one]
    have : 2 ≤ c * x ^ η := by
      calc (2 : ℝ) = c * (2 / c) := by field_simp
        _ ≤ c * x ^ η := by gcongr
    nlinarith
  exact tendsto_atBot_mono' atTop hev tendsto_neg_atTop_atBot

/-- `log N · exp(-c (log log N)^(1+η)) → 0`. -/
lemma tendsto_log_mul_exp {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Tendsto (fun N : ℕ => Real.log N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)))
      atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hmain : Tendsto (fun N : ℕ => Real.exp (Real.log (Real.log N) -
      c * (Real.log (Real.log N)) ^ (1 + η))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp ((tendsto_sub_rpow hc hη).comp hL)
  refine hmain.congr' ?_
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [hpos] with N hN
  simp only [sub_eq_add_neg, Real.exp_add, Real.exp_log hN, neg_mul]

/-- The bridge: OpenAI's quantitative bound for a fixed `k > 1` gives FC's little-o. -/
theorem littleO_of_quantitativeDensityBound {k : ℕ} (hk : 1 < k)
    (hB : OAI.Erdos3.QuantitativeDensityBound k) :
    (fun N => (Erdos142.r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  obtain ⟨C, c, η, hC, hc, hη, hbd⟩ := hB
  set g : ℕ → ℝ := fun N => C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))
  have h1 : (fun N => (Erdos142.r k N : ℝ)) =O[atTop] g := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hr : (Erdos142.r k N : ℝ) ≤ OAI.Erdos3.extremalNumber k N := by
      exact_mod_cast r_le_extremalNumber hk N
    have hg : 0 ≤ g N := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hg, one_mul]
    exact hr.trans (hbd N hN)
  have h2 : g =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
    have hlogpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
    rw [isLittleO_iff_tendsto']
    · have := (tendsto_log_mul_exp hc hη).const_mul C
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [hlogpos, eventually_ge_atTop 1] with N hN hN1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      simp only [g]
      field_simp
    · filter_upwards [hlogpos, eventually_ge_atTop 1] with N hN hN1 h0
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      exact absurd h0 (div_ne_zero hNpos.ne' hN.ne')
  exact h1.trans_isLittleO h2

end Astra142
