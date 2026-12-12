import OMAStatements.S_mo_358204
import Mathlib

namespace OMA.P358204

open OMA.S_mo_358204 Filter Topology

variable (N : ℕ) (τ : ℝ) (f : ℕ → ℝ)

noncomputable def L (i : ℕ) : ℝ := f 0 + (i : ℝ) * ((f N - f 0) / N)

noncomputable def e (k i : ℕ) : ℝ := iterate N τ f k i - L N f i

noncomputable def c (k i : ℕ) : ℝ :=
  τ / (1 + ((iterate N τ f k (i+1) - iterate N τ f k (i-1)) / 2) ^ 2)

theorem c_ok (k i : ℕ) (hτ : 0 < τ) (hτ2 : τ ≤ 1/2) :
    0 < c N τ f k i ∧ c N τ f k i ≤ 1/2 :=
  ⟨by unfold c; positivity,
    by unfold c; exact (div_le_self hτ.le (le_add_of_nonneg_right (sq_nonneg _))).trans hτ2⟩

variable {N τ f}

theorem ends (k : ℕ) : iterate N τ f k 0 = f 0 ∧ iterate N τ f k N = f N := by
  cases k <;> simp [iterate]

theorem bd (hN : 0 < N) (k i : ℕ) (hi : i ≤ N) (h : ¬(0 < i ∧ i < N)) : e N τ f k i = 0 := by
  unfold e L
  obtain h0 | h0 : i = 0 ∨ i = N := by omega
  · rw [h0, (ends k).1]; simp
  · rw [h0, (ends k).2]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    ring

theorem e_succ (k i : ℕ) (hi0 : 0 < i) (hiN : i < N) :
    e N τ f (k+1) i = (1 - 2 * c N τ f k i) * e N τ f k i + c N τ f k i * e N τ f k (i-1) +
      c N τ f k i * e N τ f k (i+1) := by
  unfold e L
  rw [show iterate N τ f (k+1) i = iterate N τ f k i + c N τ f k i *
      (iterate N τ f k (i-1) - 2 * iterate N τ f k i + iterate N τ f k (i+1)) from
    if_pos ⟨hi0, hiN⟩, Nat.cast_sub hi0]
  push_cast
  ring

theorem step_abs {cc a b d : ℝ} (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1/2) :
    |(1 - 2 * cc) * a + cc * b + cc * d| ≤ (1 - 2 * cc) * |a| + cc * |b| + cc * |d| :=
  (abs_add_three _ _ _).trans_eq (by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * cc), abs_of_nonneg hc0])

theorem maxp (hN : 0 < N) (hτ : 0 < τ) (hτ2 : τ ≤ 1/2) (K : ℕ) (M : ℝ)
    (hK : ∀ i ≤ N, |e N τ f K i| ≤ M) : ∀ j, ∀ i ≤ N, |e N τ f (K+j) i| ≤ M := by
  intro j
  induction j with
  | zero => exact hK
  | succ j ih =>
    intro i hi
    by_cases h : 0 < i ∧ i < N
    · rw [← add_assoc, e_succ _ i h.1 h.2]
      obtain ⟨hc0, hc1⟩ := c_ok N τ f (K+j) i hτ hτ2
      refine (step_abs hc0.le hc1).trans ?_
      have b1 := mul_le_mul_of_nonneg_left (ih i hi) (by linarith : (0:ℝ) ≤ 1 - 2 * c N τ f (K+j) i)
      have b2 := mul_le_mul_of_nonneg_left (ih (i-1) (by omega)) hc0.le
      have b3 := mul_le_mul_of_nonneg_left (ih (i+1) (by omega)) hc0.le
      nlinarith
    · rw [bd hN _ i hi h, abs_zero]
      exact (abs_nonneg _).trans (hK 0 (Nat.zero_le _))

end OMA.P358204

open OMA.S_mo_358204 OMA.P358204 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_358204.main := by
  intro N hN τ hτ hτ2 f u
  refine ⟨fun k => ends k, fun i hi => ?_⟩
  have bnd (g : ℕ → ℝ) : ∃ M, ∀ i ≤ N, |g i| ≤ M :=
    ⟨∑ i ∈ Finset.range (N+1), |g i|, fun i hi =>
      Finset.single_le_sum (f := fun i => |g i|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))⟩
  obtain ⟨M0, hM0b⟩ := bnd (e N τ f 0)
  obtain ⟨ML, hML⟩ := bnd (L N f)
  have hglob : ∀ k, ∀ i ≤ N, |e N τ f k i| ≤ M0 := fun k => by
    simpa using maxp hN hτ hτ2 0 M0 hM0b k
  set B : ℝ := M0 + ML with hB
  have hu : ∀ k, ∀ i ≤ N, |iterate N τ f k i| ≤ B := fun k i hi => by
    have : iterate N τ f k i = e N τ f k i + L N f i := by unfold e; ring
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add (hglob k i hi) (hML i hi))
  set δ : ℝ := τ / (1 + B ^ 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := (div_le_self hτ.le (by nlinarith [sq_nonneg B])).trans hτ2
  have hcδ : ∀ k i, 0 < i → i < N → δ ≤ c N τ f k i := by
    intro k i h0 hiN
    obtain ⟨a1, a2⟩ := abs_le.1 (hu k (i+1) (by omega))
    obtain ⟨a3, a4⟩ := abs_le.1 (hu k (i-1) (by omega))
    have := sq_le_sq' (a := (iterate N τ f k (i+1) - iterate N τ f k (i-1)) / 2) (b := B)
      (by linarith) (by linarith)
    exact div_le_div_of_nonneg_left hτ.le (by positivity) (by linarith)
  have hcon : ∀ K M, (∀ i ≤ N, |e N τ f K i| ≤ M) →
      ∀ j, ∀ i ≤ N, i ≤ j → |e N τ f (K+j) i| ≤ M * (1 - δ ^ j) := by
    intro K M hK
    have hM : 0 ≤ M := (abs_nonneg _).trans (hK 0 (Nat.zero_le _))
    have hmax := maxp hN hτ hτ2 K M hK
    intro j
    induction j with
    | zero => intro i hi hi0; simp [bd hN K i hi (by omega)]
    | succ j ih =>
      intro i hi hij
      have hz : 0 ≤ M * (1 - δ ^ (j+1)) :=
        mul_nonneg hM (by linarith [pow_le_one₀ hδpos.le (by linarith : δ ≤ 1) (n := j+1)])
      by_cases h : 0 < i ∧ i < N
      · rw [← add_assoc, e_succ _ i h.1 h.2]
        obtain ⟨hc0, hc1⟩ := c_ok N τ f (K+j) i hτ hτ2
        refine (step_abs hc0.le hc1).trans ?_
        have a1 := hmax j i hi
        have a2 := ih (i-1) (by omega) (by omega)
        have a3 := hmax j (i+1) (by omega)
        have hcd := hcδ (K+j) i h.1 h.2
        set cc := c N τ f (K+j) i
        have b1 := mul_le_mul_of_nonneg_left a1 (by linarith : (0:ℝ) ≤ 1 - 2 * cc)
        have b2 := mul_le_mul_of_nonneg_left a2 hc0.le
        have b3 := mul_le_mul_of_nonneg_left a3 hc0.le
        have key := mul_le_mul_of_nonneg_right hcd (mul_nonneg hM (pow_nonneg hδpos.le j))
        rw [pow_succ]
        nlinarith
      · rw [bd hN _ i hi h, abs_zero]; exact hz
  set ρ : ℝ := 1 - δ ^ N with hρ
  have hρ0 : 0 ≤ ρ := by linarith [pow_le_one₀ hδpos.le (by linarith : δ ≤ 1) (n := N)]
  have hρ1 : ρ < 1 := by linarith [pow_pos hδpos N]
  have hgeo : ∀ m, ∀ i ≤ N, |e N τ f (m * N) i| ≤ M0 * ρ ^ m := by
    intro m
    induction m with
    | zero => intro i hi; simpa using hM0b i hi
    | succ m ih =>
      intro i hi
      rw [add_one_mul, pow_succ, ← mul_assoc]
      exact hcon (m * N) _ ih N i hi hi
  have hall : ∀ k, |e N τ f k i| ≤ M0 * ρ ^ (k / N) := fun k => by
    have := maxp hN hτ hτ2 (k / N * N) _ (hgeo (k / N)) (k % N) i hi
    rwa [Nat.div_add_mod'] at this
  have hdiv : Tendsto (fun k : ℕ => k / N) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b * N, fun a ha => (Nat.le_div_iff_mul_le hN).2 ha⟩
  have hpow : Tendsto (fun k : ℕ => M0 * ρ ^ (k / N)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hdiv).const_mul M0
  have he : Tendsto (fun k => e N τ f k i) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => hall k) hpow
  simpa [e, L] using he.add_const (L N f i)
