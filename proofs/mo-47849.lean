import OMAStatements.S_mo_47849
open OMA.S_mo_47849
namespace OMAAux_S_mo_47849
noncomputable def fq : ℝ × ℝ → ℝ := fun q => -((q.1 - 1)^2 - (q.1 - 1) * (q.2 - 1) + (q.2 - 1)^2)

def cyc : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((0, 0), (1, 0))
  | 1 => ((1, 0), (1, 1))
  | 2 => ((1, 1), (2, 1))
  | 3 => ((2, 1), (2, 2))
  | 4 => ((2, 2), (1, 2))
  | 5 => ((1, 2), (1, 1))
  | 6 => ((1, 1), (0, 1))
  | _ => ((0, 1), (0, 0))

lemma cyc_step (r : ℕ) (hr : r < 8) : IsStep 4 fq (cyc r) (cyc ((r + 1) % 8)) := by
  interval_cases r <;> simp [IsStep, cyc, dirs, inBox, fq, toR, cwRank] <;> norm_num

lemma Qpos (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) : 0 < u^2 - u*v + v^2 := by
  rcases h with h | h
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (u - v), sq_nonneg v]
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (u - v), sq_nonneg u]
theorem main_aux : ¬ (∀ (n : ℕ) (f : ℝ × ℝ → ℝ) (m : ℝ × ℝ),
    (0 < m.1 ∧ m.1 < n ∧ 0 < m.2 ∧ m.2 < n) →
    (∀ q, q ≠ m → f q < f m) →
    Differentiable ℝ f →
    (∀ q, q ≠ m → fderiv ℝ f q ≠ 0) →
    (∀ c : ℝ, StrictConvex ℝ {q : ℝ × ℝ | c ≤ f q}) →
    ∀ w : ℕ → (ℤ × ℤ) × (ℤ × ℤ),
      (w 0).2 - (w 0).1 ∈ dirs →
      (∀ k, IsStep n f (w k) (w (k + 1))) →
      ∀ k₀ p : ℕ, 0 < p → w (k₀ + p) = w k₀ →
        ∃ i j : ℤ,
          {x | ∃ k, k₀ ≤ k ∧ x = (w k).2} = {(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} ∧
          (((j : ℝ) ≤ m.2 ∧ m.2 ≤ j + 1) ∨ ((i : ℝ) ≤ m.1 ∧ m.1 ≤ i + 1))) := by
  intro h
  have hmax : ∀ q : ℝ × ℝ, q ≠ (1, 1) → fq q < fq (1, 1) := by
    intro q hq
    have h1 : q.1 - 1 ≠ 0 ∨ q.2 - 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hq
      ext <;> simp <;> linarith [hc.1, hc.2]
    have := Qpos _ _ h1
    simp only [fq]
    nlinarith
  have hdiff : Differentiable ℝ fq := by
    unfold fq
    fun_prop
  have hgrad : ∀ q : ℝ × ℝ, q ≠ (1, 1) → fderiv ℝ fq q ≠ 0 := by
    intro q hq h0
    have ha : HasFDerivAt (fun q : ℝ × ℝ => q.1 - 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (hasFDerivAt_fst).sub_const 1
    have hb : HasFDerivAt (fun q : ℝ × ℝ => q.2 - 1) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (hasFDerivAt_snd).sub_const 1
    have hF := ((((ha.pow 2).sub (ha.mul hb)).add (hb.pow 2)).neg)
    have h1 : fderiv ℝ fq q = _ := hF.fderiv
    have e1 := congrArg (fun L => L (1, 0)) (h1.symm.trans h0)
    have e2 := congrArg (fun L => L (0, 1)) (h1.symm.trans h0)
    simp at e1 e2
    apply hq
    ext <;> simp <;> linarith
  have hcont : Continuous fq := by unfold fq; fun_prop
  have hconv : ∀ c : ℝ, StrictConvex ℝ {q : ℝ × ℝ | c ≤ fq q} := by
    intro c x hx y hy hxy a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hQ : 0 < (x.1 - y.1)^2 - (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2)^2 := by
      apply Qpos
      by_contra hc
      push Not at hc
      apply hxy
      ext <;> linarith [hc.1, hc.2]
    have hid : fq (a • x + (1 - a) • y) = a * fq x + (1 - a) * fq y +
        a * (1 - a) * ((x.1 - y.1)^2 - (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2)^2) := by
      simp only [fq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hx' : c ≤ fq x := hx
    have hy' : c ≤ fq y := hy
    have hpos : 0 < a * (1 - a) * ((x.1 - y.1)^2 - (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2)^2) :=
      mul_pos (mul_pos ha hb) hQ
    have hmem : a • x + (1 - a) • y ∈ {q : ℝ × ℝ | c < fq q} := by
      show c < fq (a • x + (1 - a) • y)
      rw [hid]
      nlinarith [mul_nonneg ha.le (sub_nonneg.2 hx'), mul_nonneg hb.le (sub_nonneg.2 hy')]
    exact interior_maximal (fun q (hq : c < fq q) => hq.le) (isOpen_lt continuous_const hcont) hmem
  have hstep : ∀ k, IsStep 4 fq ((fun k => cyc (k % 8)) k) ((fun k => cyc (k % 8)) (k + 1)) := by
    intro k
    have h1 := cyc_step (k % 8) (Nat.mod_lt _ (by norm_num))
    have e : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
    simp only [e]
    exact h1
  have key := h 4 fq (1, 1) (by norm_num) hmax hdiff hgrad hconv (fun k => cyc (k % 8))
    (by simp [cyc, dirs]) hstep 0 8 (by norm_num) (by simp [cyc])
  obtain ⟨i, j, hset, -⟩ := key
  have h1 : ((0:ℤ), (0:ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = ((fun k => cyc (k % 8)) k).2} :=
    ⟨7, by norm_num, by simp [cyc]⟩
  have h2 : ((2:ℤ), (2:ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = ((fun k => cyc (k % 8)) k).2} :=
    ⟨3, by norm_num, by simp [cyc]⟩
  rw [hset] at h1 h2
  simp at h1 h2
  omega
end OMAAux_S_mo_47849

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by exact @OMAAux_S_mo_47849.main_aux
