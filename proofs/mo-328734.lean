import OMAStatements.S_mo_328734
import Mathlib

namespace OMA.Aux_mo_328734
open OMA.S_mo_328734 Filter Topology

noncomputable def b (u : ℝ) : ℝ := expNegInvGlue (u - 1/4) * expNegInvGlue (3/4 - u)
def V : ℝ × ℝ → ℝ × ℝ := fun _ => (1, 0)
noncomputable def S (F : ℕ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ := b (Int.fract p.2) * F ⌊p.2⌋₊ p.1

lemma b_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
  unfold b
  exact (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma b_zero_of_le {u : ℝ} (h : u ≤ 1/4) : b u = 0 := by
  unfold b
  rw [expNegInvGlue.zero_of_nonpos (by linarith : u - 1/4 ≤ 0), zero_mul]

lemma b_zero_of_ge {u : ℝ} (h : 3/4 ≤ u) : b u = 0 := by
  unfold b
  rw [expNegInvGlue.zero_of_nonpos (by linarith : 3/4 - u ≤ 0), mul_zero]

lemma b_half_pos : 0 < b (1/2) := by
  unfold b
  exact mul_pos (expNegInvGlue.pos_of_pos (by norm_num)) (expNegInvGlue.pos_of_pos (by norm_num))

lemma evA (F : ℕ → ℝ → ℝ) (p₀ : ℝ × ℝ) (h : (⌊p₀.2⌋ : ℝ) < p₀.2) :
    S F =ᶠ[𝓝 p₀] fun p => b (p.2 - ⌊p₀.2⌋) * F ⌊p₀.2⌋₊ p.1 := by
  have hU : IsOpen {p : ℝ × ℝ | (⌊p₀.2⌋ : ℝ) < p.2 ∧ p.2 < ⌊p₀.2⌋ + 1} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  filter_upwards [hU.mem_nhds ⟨h, Int.lt_floor_add_one _⟩] with p hp
  have hf : ⌊p.2⌋ = ⌊p₀.2⌋ := Int.floor_eq_iff.mpr ⟨hp.1.le, hp.2⟩
  have hn : ⌊p.2⌋₊ = ⌊p₀.2⌋₊ := by
    rw [← Int.floor_toNat, ← Int.floor_toNat, hf]
  simp only [S, hn, Int.fract, hf]

lemma evB (F : ℕ → ℝ → ℝ) (p₀ : ℝ × ℝ) (h : (⌊p₀.2⌋ : ℝ) = p₀.2) :
    S F =ᶠ[𝓝 p₀] fun _ => 0 := by
  have hU : IsOpen {p : ℝ × ℝ | p₀.2 - 1/4 < p.2 ∧ p.2 < p₀.2 + 1/4} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  filter_upwards [hU.mem_nhds ⟨by linarith, by linarith⟩] with p hp
  simp only [S]
  have : b (Int.fract p.2) = 0 := by
    by_cases hc : p₀.2 ≤ p.2
    · have hf : ⌊p.2⌋ = ⌊p₀.2⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [Int.lt_floor_add_one p₀.2]⟩
      apply b_zero_of_le
      rw [Int.fract, hf]; linarith [hp.2]
    · have hf : ⌊p.2⌋ = ⌊p₀.2⌋ - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      apply b_zero_of_ge
      rw [Int.fract, hf]; push_cast; linarith [hp.1]
  rw [this, zero_mul]

lemma S_contDiff (F : ℕ → ℝ → ℝ) (hF : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F n)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S F) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  rcases (Int.floor_le p₀.2).lt_or_eq with h | h
  · have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => b (p.2 - ⌊p₀.2⌋) * F ⌊p₀.2⌋₊ p.1) :=
      ((b_contDiff.comp (contDiff_snd.sub contDiff_const))).mul ((hF _).comp contDiff_fst)
    exact hg.contDiffAt.congr_of_eventuallyEq (evA F p₀ h)
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (evB F p₀ h)

lemma S_lie (F : ℕ → ℝ → ℝ) (hF : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F n)) :
    lieD V (S F) = S (fun n => deriv (F n)) := by
  funext p₀
  show fderiv ℝ (S F) p₀ (1, 0) = _
  rcases (Int.floor_le p₀.2).lt_or_eq with h | h
  · rw [(evA F p₀ h).fderiv_eq]
    have hd : HasFDerivAt (fun p : ℝ × ℝ => b (p.2 - ⌊p₀.2⌋) * F ⌊p₀.2⌋₊ p.1)
        ((b (p₀.2 - ⌊p₀.2⌋)) • ((deriv (F ⌊p₀.2⌋₊) p₀.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ))
          + (F ⌊p₀.2⌋₊ p₀.1) • ((deriv b (p₀.2 - ⌊p₀.2⌋)) • (ContinuousLinearMap.snd ℝ ℝ ℝ))) p₀ := by
      have h1 : HasDerivAt b (deriv b (p₀.2 - ⌊p₀.2⌋)) (p₀.2 - ⌊p₀.2⌋) :=
        ((b_contDiff.differentiable (by simp)) _).hasDerivAt
      have h2 : HasDerivAt (F ⌊p₀.2⌋₊) (deriv (F ⌊p₀.2⌋₊) p₀.1) p₀.1 :=
        (((hF _).differentiable (by simp)) _).hasDerivAt
      have h1' := (h1.comp_hasFDerivAt p₀ ((hasFDerivAt_snd (𝕜 := ℝ) (p := p₀)).sub_const (⌊p₀.2⌋ : ℝ)))
      have h2' := (h2.comp_hasFDerivAt p₀ (hasFDerivAt_fst (𝕜 := ℝ) (p := p₀)))
      exact h1'.mul h2'
    rw [hd.fderiv]
    have hfr : Int.fract p₀.2 = p₀.2 - ⌊p₀.2⌋ := rfl
    simp only [S, hfr, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    simp
  · rw [(evB F p₀ h).fderiv_eq]
    have h0 : fderiv ℝ (fun _ : ℝ × ℝ => (0:ℝ)) p₀ = 0 := by simp
    rw [h0, ContinuousLinearMap.zero_apply]
    simp only [S]
    rw [← h, Int.fract_intCast, show b 0 = 0 from b_zero_of_le (by norm_num), zero_mul]

lemma S_iter (k : ℕ) : ∀ (F : ℕ → ℝ → ℝ), (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F n)) →
    (lieD V)^[k] (S F) = S (fun n => deriv^[k] (F n)) := by
  induction k with
  | zero => intro F _; rfl
  | succ k ih =>
    intro F hF
    rw [Function.iterate_succ_apply, S_lie F hF]
    rw [ih (fun n => deriv (F n)) (fun n => (contDiff_infty_iff_deriv.mp (hF n)).2)]
    simp only [Function.iterate_succ_apply]

end OMA.Aux_mo_328734

open OMA.Aux_mo_328734 OMA.S_mo_328734 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328734.main) := by
  intro h
  have hF : ∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => x ^ n) :=
    fun n => contDiff_id.pow n
  have hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V := contDiff_const
  have hs := S_contDiff (fun n x => x ^ n) hF
  have key : ∀ (j : ℕ) (p : ℝ × ℝ), ((lieD V)^[j] (S fun n x => x ^ n)) p =
      b (Int.fract p.2) * ((∏ i ∈ Finset.range j, ((⌊p.2⌋₊ : ℝ) - i)) * p.1 ^ (⌊p.2⌋₊ - j)) := by
    intro j p
    rw [S_iter j _ hF]
    simp only [S]
    rw [iter_deriv_pow]
  obtain ⟨k, hk⟩ := h (ℝ × ℝ) V (S fun n x => x ^ n) hV hs (by
    intro p
    refine ⟨⌊p.2⌋₊ + 1, ?_⟩
    rw [key]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self _)) (sub_self _)]
    simp)
  have h1 := hk (1, (k:ℝ) + 1/2)
  rw [key] at h1
  have hfl : ⌊((k:ℝ) + 1/2)⌋₊ = k := by
    rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
  have hfr : Int.fract ((k:ℝ) + 1/2) = 1/2 := by
    rw [Int.fract_eq_iff]
    refine ⟨by norm_num, by norm_num, k, by simp⟩
  simp only [hfl, hfr, one_pow, mul_one] at h1
  have : 0 < b (1/2) * ∏ i ∈ Finset.range k, ((k:ℝ) - i) :=
    mul_pos b_half_pos (Finset.prod_pos fun i hi => by
      have := Finset.mem_range.mp hi
      have : (i:ℝ) < k := by exact_mod_cast this
      linarith)
  linarith
