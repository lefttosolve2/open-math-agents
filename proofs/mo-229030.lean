import OMAStatements.S_mo_229030
import Mathlib

theorem OMA.mo229030_hd (h : ℝ → ℝ) (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (k : ℕ) (y : ℝ) :
    HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h y) y := by
  have hlt : ((k : ℕ∞) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
  have hdiff : Differentiable ℝ (iteratedDeriv k h) := hh.differentiable_iteratedDeriv k hlt
  rw [iteratedDeriv_succ]
  exact (hdiff y).hasDerivAt

theorem OMA.mo229030_h0 (h : ℝ → ℝ) (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (y : ℝ) :
    HasDerivAt h (iteratedDeriv 1 h y) y := by
  have := OMA.mo229030_hd h hh 0 y
  rwa [iteratedDeriv_zero] at this

theorem OMA.mo229030_d1 (f g : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    iteratedDeriv 1 (g ∘ f) = fun x => iteratedDeriv 1 g (f x) * iteratedDeriv 1 f x := by
  rw [iteratedDeriv_one]
  funext x
  exact ((OMA.mo229030_h0 g hg (f x)).comp x (OMA.mo229030_h0 f hf x)).deriv

theorem OMA.mo229030_d2 (f g : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    iteratedDeriv 2 (g ∘ f) = fun x => iteratedDeriv 2 g (f x) * iteratedDeriv 1 f x * iteratedDeriv 1 f x +
      iteratedDeriv 1 g (f x) * iteratedDeriv 2 f x := by
  rw [iteratedDeriv_succ, OMA.mo229030_d1 f g hf hg]
  funext x
  have h1 := ((OMA.mo229030_hd g hg 1 (f x)).comp x (OMA.mo229030_h0 f hf x)).mul (OMA.mo229030_hd f hf 1 x)
  exact h1.deriv

theorem OMA.mo229030_d3 (f g : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (x : ℝ) :
    iteratedDeriv 3 (g ∘ f) x = iteratedDeriv 3 g (f x) * iteratedDeriv 1 f x ^ 3 +
      3 * (iteratedDeriv 2 g (f x) * iteratedDeriv 1 f x * iteratedDeriv 2 f x) +
      iteratedDeriv 1 g (f x) * iteratedDeriv 3 f x := by
  rw [iteratedDeriv_succ, OMA.mo229030_d2 f g hf hg]
  have hA := ((OMA.mo229030_hd g hg 2 (f x)).comp x (OMA.mo229030_h0 f hf x)).mul
    (OMA.mo229030_hd f hf 1 x) |>.mul (OMA.mo229030_hd f hf 1 x)
  have hB := ((OMA.mo229030_hd g hg 1 (f x)).comp x (OMA.mo229030_h0 f hf x)).mul (OMA.mo229030_hd f hf 2 x)
  have h := hA.add hB
  have e := h.deriv
  simp only [Function.comp_apply, Pi.mul_apply, show (2 : ℕ) + 1 = 3 from rfl,
    show (1 : ℕ) + 1 = 2 from rfl] at e
  refine e.trans ?_
  ring

theorem OMA.mo229030_c11 : OMA.S_mo_229030.comps 1 1 = {![1]} := by decide
theorem OMA.mo229030_c21 : OMA.S_mo_229030.comps 2 1 = {![2]} := by decide
theorem OMA.mo229030_c22 : OMA.S_mo_229030.comps 2 2 = {![1, 1]} := by decide
theorem OMA.mo229030_c31 : OMA.S_mo_229030.comps 3 1 = {![3]} := by decide
theorem OMA.mo229030_c32 : OMA.S_mo_229030.comps 3 2 = {![1, 2], ![2, 1]} := by decide
theorem OMA.mo229030_c33 : OMA.S_mo_229030.comps 3 3 = {![1, 1, 1]} := by decide

theorem OMA.solution : type_of% @OMA.S_mo_229030.main := by
  intro n hn f g hf hg x
  have hn' : n = 1 ∨ n = 2 ∨ n = 3 := by
    rw [Finset.mem_Icc] at hn
    omega
  rcases hn' with rfl | rfl | rfl
  · rw [show Finset.Icc 1 1 = {1} from by decide, Finset.sum_singleton, OMA.mo229030_c11,
      Finset.sum_singleton, OMA.mo229030_d1 f g hf hg]
    simp [Nat.factorial]
  · rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide), OMA.mo229030_c21,
      OMA.mo229030_c22, Finset.sum_singleton, Finset.sum_singleton, OMA.mo229030_d2 f g hf hg]
    simp [Nat.factorial, Fin.prod_univ_two]
    ring
  · rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), OMA.mo229030_c31, OMA.mo229030_c32, OMA.mo229030_c33,
      Finset.sum_singleton, Finset.sum_pair (by decide), Finset.sum_singleton, OMA.mo229030_d3 f g hf hg]
    simp [Nat.factorial, Fin.prod_univ_two, Fin.prod_univ_three]
    ring
