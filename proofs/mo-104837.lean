import OMAStatements.S_mo_104837
import Mathlib

/-!
Disproof of MathOverflow 104837 as stated: pointwise boundedness plus the double limit property
on a dense set do not make the pointwise closure consist of bounded functions. Grothendieck's
criterion also needs uniform boundedness.

Take `X = ℕ ∪ {∞}` (one-point compactification), `D = ℕ` (dense) and
`A = {f_m}` with `f_m (j) = j` for `j ≤ m`, `f_m (j) = 0` for `j > m`, and `f_m (∞) = 0`.
- *Hypotheses hold.* Each `f_m` is continuous: it vanishes near `∞`. The family is pointwise
  bounded by `j`.
- *Double limit property.* All values are integers, so every convergent double sequence of values
  is eventually equal to its limit. A short case analysis then forces `δ = γ`:
  - if `γ ≠ 0`, the points `x_n` are eventually the fixed integer `γ`;
  - if `γ = 0`, a nonzero `δ` would force both `j ≤ k_m` and `j > k_m` eventually.
- *Conclusion fails.* `f_m → u` pointwise with `u (j) = j`, `u (∞) = 0`. So `u` lies in the
  closure of `A` but is unbounded.
-/

open OMA.S_mo_104837
open Filter Topology

namespace OMA.P104837

/-- The values `f_k (j)`. -/
noncomputable def v (k j : ℕ) : ℝ := if j ≤ k then (j : ℝ) else 0

/-- The functions `f_k` on `ℕ ∪ {∞}`. -/
noncomputable def F (k : ℕ) (p : OnePoint ℕ) : ℝ := p.elim 0 (fun j => v k j)

/-- The unbounded limit. -/
noncomputable def u (p : OnePoint ℕ) : ℝ := p.elim 0 (fun j => (j : ℝ))

lemma F_some (k j : ℕ) : F k (j : OnePoint ℕ) = v k j := rfl

lemma v_int (k j : ℕ) : ∃ z : ℤ, v k j = z := by
  unfold v
  split_ifs
  · exact ⟨j, by simp⟩
  · exact ⟨0, by simp⟩

/-- A convergent integer-valued sequence is eventually equal to its (integer) limit. -/
lemma disc {a : ℕ → ℝ} {l : ℝ} (ha : ∀ n, ∃ z : ℤ, a n = z) (h : Tendsto a atTop (𝓝 l)) :
    (∃ z : ℤ, l = z) ∧ ∀ᶠ n in atTop, a n = l := by
  have hev : ∀ᶠ n in atTop, |a n - l| < 1 / 2 := by
    have := (Metric.tendsto_nhds.mp h) (1 / 2) (by norm_num)
    filter_upwards [this] with n hn
    rwa [Real.dist_eq] at hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨c, hc⟩ := ha N
  have hconst : ∀ n ≥ N, a n = c := by
    intro n hn
    obtain ⟨z, hz⟩ := ha n
    have h1 := hN n hn
    have h2 := hN N le_rfl
    have hlt : |(z : ℝ) - c| < 1 := by
      rw [← hz, ← hc]
      calc |a n - a N| = |(a n - l) - (a N - l)| := by ring_nf
        _ ≤ |a n - l| + |a N - l| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    have hz' : z = c := by
      have : |z - c| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at this
      omega
    rw [hz, hz']
  have hl : l = c := by
    refine tendsto_nhds_unique h ?_
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => (hconst n hn).symm⟩)
  refine ⟨⟨c, hl⟩, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  rw [hconst n hn, hl]

lemma v_ne_zero {k j : ℕ} {a : ℝ} (h : v k j = a) (ha : a ≠ 0) : j ≤ k ∧ (j : ℝ) = a := by
  unfold v at h
  split_ifs at h with hjk
  · exact ⟨hjk, h⟩
  · exact absurd h.symm ha

/-- The double limit property for `A = {f_k}` on `D = ℕ`. -/
lemma double_limit (k j : ℕ → ℕ) (L R : ℕ → ℝ) (δ γ : ℝ)
    (hL : ∀ m, Tendsto (fun n => v (k m) (j n)) atTop (𝓝 (L m))) (hδ : Tendsto L atTop (𝓝 δ))
    (hR : ∀ n, Tendsto (fun m => v (k m) (j n)) atTop (𝓝 (R n))) (hγ : Tendsto R atTop (𝓝 γ)) :
    δ = γ := by
  have hL' : ∀ m, (∃ z : ℤ, L m = z) ∧ ∀ᶠ n in atTop, v (k m) (j n) = L m :=
    fun m => disc (fun n => v_int _ _) (hL m)
  have hR' : ∀ n, (∃ z : ℤ, R n = z) ∧ ∀ᶠ m in atTop, v (k m) (j n) = R n :=
    fun n => disc (fun m => v_int _ _) (hR n)
  have hδ' := (disc (fun m => (hL' m).1) hδ).2
  have hγ' := (disc (fun n => (hR' n).1) hγ).2
  by_cases hγ0 : γ = 0
  · -- `γ = 0`
    subst hγ0
    by_contra hδ0
    obtain ⟨m₀, hm₀⟩ := hδ'.exists
    have h1 : ∀ᶠ n in atTop, (j n : ℝ) = δ := by
      filter_upwards [(hL' m₀).2] with n hn
      exact (v_ne_zero (hn.trans hm₀) hδ0).2
    obtain ⟨n₁, hn₁a, hn₁b⟩ := (h1.and hγ').exists
    have hA : ∀ᶠ m in atTop, ¬ (j n₁ ≤ k m) := by
      filter_upwards [(hR' n₁).2] with m hm
      intro hle
      rw [hn₁b] at hm
      unfold v at hm
      rw [if_pos hle] at hm
      exact hδ0 (hn₁a.symm.trans hm)
    have hB : ∀ᶠ m in atTop, j n₁ ≤ k m := by
      filter_upwards [hδ'] with m hm
      obtain ⟨n, hn1, hn2⟩ := ((hL' m).2.and h1).exists
      obtain ⟨hle, hj⟩ := v_ne_zero (hn1.trans hm) hδ0
      have : j n = j n₁ := by exact_mod_cast hj.trans hn₁a.symm
      rw [← this]
      exact hle
    obtain ⟨m, hm1, hm2⟩ := (hA.and hB).exists
    exact hm1 hm2
  · -- `γ ≠ 0`
    have h1 : ∀ᶠ n in atTop, (j n : ℝ) = γ := by
      filter_upwards [hγ'] with n hn
      obtain ⟨m, hm⟩ := (hR' n).2.exists
      exact (v_ne_zero (hm.trans hn) hγ0).2
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and hγ')
    have hjn : ∀ n ≥ N, j n = j N := fun n hn => by
      exact_mod_cast (hN n hn).1.trans (hN N le_rfl).1.symm
    have hLm : ∀ m, L m = v (k m) (j N) := fun m => by
      obtain ⟨n, hn1, hn2⟩ := ((hL' m).2.and (eventually_ge_atTop N)).exists
      rw [← hn1, hjn n hn2]
    have h2 : ∀ᶠ m in atTop, L m = γ := by
      filter_upwards [(hR' N).2] with m hm
      rw [hLm m, hm, (hN N le_rfl).2]
    obtain ⟨m, hm1, hm2⟩ := (hδ'.and h2).exists
    rw [← hm1, hm2]

end OMA.P104837

open OMA.P104837 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104837.main) := by
  intro h
  have hcont : ∀ k, Continuous (F k) := fun k => by
    rw [OnePoint.continuous_iff_from_nat]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun n hn => ?_⟩)
    show (0 : ℝ) = v k n
    unfold v
    rw [if_neg (by omega)]
  have hbdd : ∀ p : OnePoint ℕ, ∃ C : ℝ, ∀ f ∈ Set.range F, ‖f p‖ ≤ C := by
    intro p
    induction p using OnePoint.rec with
    | infty => exact ⟨0, by rintro _ ⟨k, rfl⟩; simp [F]⟩
    | coe j =>
      refine ⟨j, ?_⟩
      rintro _ ⟨k, rfl⟩
      rw [F_some, Real.norm_eq_abs]
      unfold v
      split_ifs <;> simp
  have hdl : ∀ (f : ℕ → OnePoint ℕ → ℝ) (x : ℕ → OnePoint ℕ), (∀ m, f m ∈ Set.range F) →
      (∀ n, x n ∈ Set.range ((↑) : ℕ → OnePoint ℕ)) →
      ∀ (L R : ℕ → ℝ) (δ γ : ℝ),
        (∀ m, Tendsto (fun n => f m (x n)) atTop (𝓝 (L m))) → Tendsto L atTop (𝓝 δ) →
        (∀ n, Tendsto (fun m => f m (x n)) atTop (𝓝 (R n))) → Tendsto R atTop (𝓝 γ) →
        δ = γ := by
    intro f x hf hx L R δ γ hL hδ hR hγ
    choose k hk using hf
    choose j hj using hx
    have hval : ∀ m n, f m (x n) = v (k m) (j n) := fun m n => by
      rw [← hk m, ← hj n, F_some]
    simp_rw [hval] at hL hR
    exact double_limit k j L R δ γ hL hδ hR hγ
  have hu : u ∈ closure (Set.range F) := by
    refine mem_closure_of_tendsto (f := F) (b := atTop) ?_
      (Eventually.of_forall fun m => ⟨m, rfl⟩)
    rw [tendsto_pi_nhds]
    intro p
    induction p using OnePoint.rec with
    | infty => simp [F, u]
    | coe j =>
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨j, fun m hm => ?_⟩)
      show (j : ℝ) = v m j
      unfold v
      rw [if_pos hm]
  obtain ⟨C, hC⟩ := h ℝ (OnePoint ℕ) (Set.range ((↑) : ℕ → OnePoint ℕ)) (Set.range F)
    OnePoint.denseRange_coe ⟨F 0, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact hcont k) hbdd hdl u hu
  have := hC ((⌈C⌉₊ + 1 : ℕ) : OnePoint ℕ)
  simp only [u, OnePoint.elim_some, Real.norm_eq_abs] at this
  have h1 : C < ((⌈C⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil C]
  rw [abs_of_nonneg (by positivity)] at this
  linarith
