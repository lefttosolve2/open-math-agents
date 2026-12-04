import OMAStatements.S_mo_458180
import Mathlib

namespace OMA.X_mo_458180

open OMA.S_mo_458180 Filter Topology Set
open scoped ZeroAtInfty ComplexConjugate

abbrev Null := C₀(ℕ, ℂ)
abbrev Convergent := Unitization ℂ Null

lemma cocompact_nat : cocompact ℕ = atTop := by rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]

lemma tends_zero (a : Null) : Tendsto a atTop (𝓝 0) := by
  rw [← cocompact_nat]
  exact zero_at_infty a

def nullMap (f : ℕ → ℂ) (hf : Tendsto f atTop (𝓝 0)) : Null where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by rwa [cocompact_nat]

lemma adjoint_value_real {a : Null} (ha : IsSelfAdjoint a) (n : ℕ) :
    (↑(a n).re : ℂ) = a n := by
  have h : conj (a n) = a n := congrArg (fun b : Null => b n) ha
  have he := congrArg Complex.im h
  simp only [Complex.conj_im] at he
  exact Complex.ext (by simp) (by simp; linarith)

lemma null_order (a b : Null) (h : LE' a b) (n : ℕ) : (a n).re ≤ (b n).re := by
  obtain ⟨z, hz⟩ := h
  have he : (b n - a n) = conj (z n) * z n := congrArg (fun a : Null => a n) hz
  rw [Complex.conj_mul'] at he
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  linarith [sq_nonneg ‖z n‖]

lemma null_order_of_points (a b : Null) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : ∀ n, (a n).re ≤ (b n).re) : LE' a b := by
  let reDiff (n : ℕ) := (b n).re - (a n).re
  have ht : Tendsto reDiff atTop (𝓝 0) := by
    have h₁ := Complex.continuous_re.continuousAt.tendsto.comp (tends_zero b)
    have h₂ := Complex.continuous_re.continuousAt.tendsto.comp (tends_zero a)
    simpa [Function.comp_def, reDiff] using h₁.sub h₂
  let g (n : ℕ) : ℂ := (Real.sqrt (reDiff n) : ℝ)
  have hg : Tendsto g atTop (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (↑(Real.sqrt x) : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_sqrt
    simpa [Function.comp_def, g] using hc.continuousAt.tendsto.comp ht
  refine ⟨nullMap g hg, ?_⟩
  ext n
  have hn : 0 ≤ reDiff n := sub_nonneg.mpr (h n)
  change b n - a n = conj (↑(Real.sqrt (reDiff n)) : ℂ) * ↑(Real.sqrt (reDiff n))
  rw [← adjoint_value_real ha n, ← adjoint_value_real hb n, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← pow_two, Real.sq_sqrt hn]

lemma null_propStar : PropStar Null := by
  classical
  intro I _ _ _ f b hf hb _ hbounds
  let g (n : ℕ) : ℝ := sSup (range fun i => (f i n).re)
  have hne (n : ℕ) : (range fun i => (f i n).re).Nonempty := range_nonempty _
  have hbdd (n : ℕ) : BddAbove (range fun i => (f i n).re) :=
    ⟨(b n).re, fun y hy => by
      obtain ⟨i, hi⟩ := hy
      rw [← hi]
      exact null_order _ _ (hbounds i) n⟩
  have hlow (i : I) (n : ℕ) : (f i n).re ≤ g n :=
    le_csSup (hbdd n) (mem_range_self i)
  have hhigh (n : ℕ) : g n ≤ (b n).re :=
    csSup_le (hne n) (fun y hy => by
      obtain ⟨i, hi⟩ := hy
      rw [← hi]
      exact null_order _ _ (hbounds i) n)
  let i₀ : I := Classical.choice inferInstance
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => (f i₀ n).re) atTop (𝓝 0) :=
      Complex.continuous_re.continuousAt.tendsto.comp (tends_zero (f i₀))
    have h₂ : Tendsto (fun n => (b n).re) atTop (𝓝 0) :=
      Complex.continuous_re.continuousAt.tendsto.comp (tends_zero b)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (hlow i₀) hhigh
  let s : Null := nullMap (fun n => (g n : ℂ)) (by
    change Tendsto (Complex.ofReal ∘ g) atTop (𝓝 (0 : ℂ))
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)
  have hself : IsSelfAdjoint s := by
    ext n
    exact Complex.conj_ofReal _
  refine ⟨s, hself, fun i => null_order_of_points _ _ (hf i) hself (hlow i), ?_⟩
  intro t ht hupper
  apply null_order_of_points _ _ hself ht
  intro n
  apply csSup_le (hne n)
  intro y hy
  obtain ⟨i, hi⟩ := hy
  rw [← hi]
  exact null_order _ _ (hupper i) n

noncomputable def evaluate (a : Convergent) (n : ℕ) : ℂ := a.fst + a.snd n

@[simp]
lemma evaluate_inr (a : Null) (n : ℕ) : evaluate (a : Convergent) n = a n := by simp [evaluate]

@[simp]
lemma evaluate_one (n : ℕ) : evaluate (1 : Convergent) n = 1 := by simp [evaluate]

@[simp]
lemma evaluate_sub (a b : Convergent) (n : ℕ) :
    evaluate (a - b) n = evaluate a n - evaluate b n := by
  simp [evaluate, sub_eq_add_neg]
  ring

@[simp]
lemma evaluate_mul (a b : Convergent) (n : ℕ) :
    evaluate (a * b) n = evaluate a n * evaluate b n := by
  simp [evaluate, smul_eq_mul]
  ring

@[simp]
lemma evaluate_star (a : Convergent) (n : ℕ) :
    evaluate (star a) n = conj (evaluate a n) := by simp [evaluate]

lemma evaluate_tendsto (a : Convergent) : Tendsto (evaluate a) atTop (𝓝 a.fst) := by
  change Tendsto (fun n => a.fst + a.snd n) atTop (𝓝 a.fst)
  simpa only [add_zero] using (tendsto_const_nhds (x := a.fst)).add (tends_zero a.snd)

lemma evaluate_injective : Function.Injective evaluate := by
  intro a b h
  have hf : a.fst = b.fst :=
    tendsto_nhds_unique (evaluate_tendsto a) (h ▸ evaluate_tendsto b)
  apply Unitization.ext hf
  ext n
  have hn := congrFun h n
  unfold evaluate at hn
  rw [hf] at hn
  exact add_left_cancel hn

lemma unit_order (a b : Convergent) (h : LE' a b) (n : ℕ) :
    (evaluate a n).re ≤ (evaluate b n).re := by
  obtain ⟨z, hz⟩ := h
  have he := congrArg (fun a : Convergent => evaluate a n) hz
  simp only [evaluate_sub, evaluate_mul, evaluate_star, Complex.conj_mul'] at he
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  linarith [sq_nonneg ‖evaluate z n‖]

lemma unit_order_of_indicators (a b : Convergent)
    (h : ∀ n, evaluate b n - evaluate a n = 0 ∨ evaluate b n - evaluate a n = 1) : LE' a b := by
  refine ⟨b - a, evaluate_injective ?_⟩
  funext n
  simp only [evaluate_sub, evaluate_mul, evaluate_star]
  rcases h n with h | h <;> simp [h]

lemma projection_adjoint (a : Convergent) (h : ∀ n, evaluate a n = 0 ∨ evaluate a n = 1) :
    IsSelfAdjoint a := by
  apply evaluate_injective
  funext n
  rw [evaluate_star]
  rcases h n with h | h <;> simp [h]

lemma projection_bound (a : Convergent) (h : ∀ n, evaluate a n = 0 ∨ evaluate a n = 1) : ‖a‖ ≤ 1 := by
  have hstar := projection_adjoint a h
  have hprod : star a * a = a := by
    apply evaluate_injective
    funext n
    simp only [evaluate_mul, evaluate_star]
    rcases h n with h | h <;> simp [h]
  have hnorm := CStarRing.norm_star_mul_self (x := a)
  rw [hprod] at hnorm
  by_contra! hlt
  nlinarith [mul_lt_mul_of_pos_right hlt (by linarith : 0 < ‖a‖)]

def finite_even (k : ℕ) : Null :=
  nullMap (fun n => if n % 2 = 0 ∧ n < 2 * k then 1 else 0) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    simp [not_lt.mpr hn])

def one_at (j : ℕ) : Null :=
  nullMap (fun n => if n = j then 1 else 0) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    have hne : n ≠ j := by omega
    simp [hne])

def net (k : ℕ) : Convergent := (finite_even k : Null)

noncomputable def upper (j : ℕ) : Convergent := 1 - (one_at j : Null)

@[simp]
lemma evaluate_net (k n : ℕ) : evaluate (net k) n = if n % 2 = 0 ∧ n < 2 * k then 1 else 0 := by
  rw [net, evaluate_inr]
  rfl

@[simp]
lemma evaluate_upper (j n : ℕ) : evaluate (upper j) n = if n = j then 0 else 1 := by
  unfold upper
  rw [evaluate_sub, evaluate_one, evaluate_inr]
  change 1 - (if n = j then 1 else 0) = _
  split_ifs <;> simp

lemma net_le {k l : ℕ} (hkl : k ≤ l) : LE' (net k) (net l) := by
  apply unit_order_of_indicators
  intro n
  simp only [evaluate_net]
  by_cases hk : n % 2 = 0 ∧ n < 2 * k
  · have hl : n % 2 = 0 ∧ n < 2 * l := ⟨hk.1, hk.2.trans_le (Nat.mul_le_mul_left 2 hkl)⟩
    simp [hk, hl]
  · by_cases hl : n % 2 = 0 ∧ n < 2 * l
    · simp only [if_neg hk, if_pos hl]
      norm_num
    · simp only [if_neg hk, if_neg hl]
      norm_num

lemma net_le_one (k : ℕ) : LE' (net k) (1 : Convergent) := by
  apply unit_order_of_indicators
  intro n
  simp only [evaluate_one, evaluate_net]
  split_ifs <;> norm_num

lemma net_le_upper {j : ℕ} (hj : j % 2 = 1) (k : ℕ) : LE' (net k) (upper j) := by
  apply unit_order_of_indicators
  intro n
  simp only [evaluate_upper, evaluate_net]
  split_ifs with h₁ h₂ <;> norm_num at *
  omega

lemma not_monotoneComplete : ¬ MonotoneComplete Convergent := by
  intro h
  have hn (k n : ℕ) : evaluate (net k) n = 0 ∨ evaluate (net k) n = 1 := by
    simp only [evaluate_net]; split_ifs <;> simp
  obtain ⟨s, hs, hsup, hmin⟩ :=
    h ℕ net (fun k => projection_adjoint _ (hn k)) (fun _ _ hkl => net_le hkl)
      ⟨1, fun k => projection_bound _ (hn k)⟩
  have hsle : LE' s 1 := hmin 1 (by simp [IsSelfAdjoint]) net_le_one
  have heven (n : ℕ) : (evaluate s (2 * n)).re = 1 := by
    have hu := unit_order s 1 hsle (2 * n)
    have hl := unit_order (net (n + 1)) s (hsup (n + 1)) (2 * n)
    have htest : (2 * n) % 2 = 0 ∧ 2 * n < 2 * (n + 1) := by omega
    simp only [evaluate_one, Complex.one_re] at hu
    simp only [evaluate_net, if_pos htest, Complex.one_re] at hl
    exact le_antisymm hu hl
  have hodd (n : ℕ) : (evaluate s (2 * n + 1)).re = 0 := by
    have hu' := hmin (upper (2 * n + 1)) (projection_adjoint _ (fun j => by
      simp only [evaluate_upper]; split_ifs <;> simp)) (net_le_upper (by omega))
    have hu := unit_order s (upper (2 * n + 1)) hu' (2 * n + 1)
    have hl := unit_order (net 0) s (hsup 0) (2 * n + 1)
    simp only [evaluate_upper, if_pos rfl, Complex.zero_re] at hu
    simp only [evaluate_net, mul_zero, Nat.not_lt_zero, and_false, if_false, Complex.zero_re] at hl
    exact le_antisymm hu hl
  have hlim : Tendsto (fun n => (evaluate s n).re) atTop (𝓝 s.fst.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (evaluate_tendsto s)
  have he : StrictMono (fun n : ℕ => 2 * n) := fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
  have ho : StrictMono (fun n : ℕ => 2 * n + 1) := fun _ _ h => Nat.add_lt_add_right (he h) 1
  have he' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 s.fst.re) :=
    (hlim.comp he.tendsto_atTop).congr heven
  have ho' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 s.fst.re) :=
    (hlim.comp ho.tendsto_atTop).congr hodd
  have h1 := tendsto_nhds_unique he' tendsto_const_nhds
  have h0 := tendsto_nhds_unique ho' tendsto_const_nhds
  linarith

end OMA.X_mo_458180

open OMA.X_mo_458180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458180.main) := by
  intro h
  exact not_monotoneComplete (h Null null_propStar)
