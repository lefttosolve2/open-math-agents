import OMAReductions.R_Erdos976_erdos_976_parts_i_R1

/-! Step proof for `Erdos976.erdos_976.parts.i.R1.H1`.

`H1` replaces the `=O[atTop]`/`Real.rpow`/`ℝ`/`Erdos976.F`/`Nat.maxPrimeFac`/product statement by the pure `ℕ`/`ℤ` "one prime factor of one value `f(m)`, `1 ≤ m ≤ n`, is
superlinear" hypothesis.  We recover the `=O` statement with the *same* constants:

* `p ∣ f(m)` and `f(m)` nonzero (an irreducible polynomial of degree `≥ 2` has no integer
  root) give `p ≤ Nat.maxPrimeFac (∏_{1≤j≤n} f(j)).natAbs = Erdos976.F f n`;
* `n^(k+1) ≤ (C p)^k` and `k ≥ 1` give, after taking the `k`-th root in `ℝ`,
  `n^(1+1/k) ≤ C p ≤ C · F f n`, which is Big-O with constant `C` and `c = 1/k`.

Kernel-checked, no sorry; only the three standard dependencies. -/

open Filter Asymptotics Polynomial

namespace OMA.R_Erdos976_erdos_976_parts_i_R1

/-- An irreducible polynomial `f : ℤ[X]` of degree at least two has no integer root. -/
theorem eval_ne_zero {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (k : ℤ) :
    f.eval k ≠ 0 := by
  intro h
  have hdvd : X - C k ∣ f := dvd_iff_isRoot.mpr h
  obtain ⟨g, hg⟩ := hdvd
  rcases hf.isUnit_or_isUnit hg with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at this; exact one_ne_zero this
  · have h0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf.ne_zero hg
    have := natDegree_eq_zero_of_isUnit hu
    have h2 := congrArg natDegree hg
    rw [natDegree_mul (X_sub_C_ne_zero k) h0, natDegree_X_sub_C, this] at h2
    omega

/-- A prime dividing `f(m)` for some `1 ≤ m ≤ n` is at most `Erdos976.F f n`. -/
theorem prime_le_F {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {n m p : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n) (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ f.eval (m : ℤ)) : p ≤ Erdos976.F f n := by
  have hmem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm1, hm2⟩
  have hdvdZ : (p : ℤ) ∣ ∏ a ∈ Finset.Icc 1 n, f.eval (a : ℤ) :=
    hdvd.trans (Finset.dvd_prod_of_mem (f := fun a : ℕ => f.eval (a : ℤ))
      (a := m) (s := Finset.Icc 1 n) hmem)
  have hprod0 : (∏ a ∈ Finset.Icc 1 n, f.eval (a : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun a _ => eval_ne_zero hf hd (a : ℤ))
  have hnat : (∏ a ∈ Finset.Icc 1 n, f.eval (a : ℤ)).natAbs ≠ 0 := by
    simpa [Int.natAbs_eq_zero] using hprod0
  have hdvd' : p ∣ (∏ a ∈ Finset.Icc 1 n, f.eval (a : ℤ)).natAbs :=
    (Int.natCast_dvd (m := p) (n := ∏ a ∈ Finset.Icc 1 n, f.eval (a : ℤ))).mp hdvdZ
  exact Nat.le_maxPrimeFac hnat hp hdvd'

/-- Root extraction: `n ^ (k+1) ≤ (C p) ^ k` with `k ≥ 1` implies
`n ^ (1 + 1/k) ≤ C p` over the reals. -/
theorem rpow_step {n k C p : ℕ} (hk : 1 ≤ k) (hn : n ^ (k + 1) ≤ (C * p) ^ k) :
    (n : ℝ) ^ (1 + (k : ℝ)⁻¹) ≤ (C : ℝ) * (p : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hx0 : (0 : ℝ) ≤ ((C * p : ℕ) : ℝ) := by positivity
  have hcast : (n : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤ ((C * p : ℕ) : ℝ) ^ ((k : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hn
  have hroot : ((n : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ ((k : ℝ)⁻¹) ≤
      (((C * p : ℕ) : ℝ) ^ ((k : ℕ) : ℝ)) ^ ((k : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hcast (by positivity)
  rw [← Real.rpow_mul hn0, ← Real.rpow_mul hx0] at hroot
  have h1 : ((k + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹ = 1 + (k : ℝ)⁻¹ := by
    push_cast
    rw [add_mul, one_mul, mul_inv_cancel₀ hkR.ne']
  have h2 : ((k : ℕ) : ℝ) * (k : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hkR.ne'
  rw [h1, h2, Real.rpow_one] at hroot
  calc (n : ℝ) ^ (1 + (k : ℝ)⁻¹) ≤ ((C * p : ℕ) : ℝ) := hroot
    _ = (C : ℝ) * (p : ℝ) := by push_cast; ring

/-- `H1`: the single-value prime-factor hypothesis yields the Big-O claim. -/
theorem H1_proof : H1 := by
  intro h f hf hd
  obtain ⟨k, C, N₀, hk, hC, hN⟩ := h f hf hd
  refine ⟨(k : ℝ)⁻¹, by positivity, ?_⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  obtain ⟨m, hm1, hm2, p, hp, hdvd, hineq⟩ := hN n hn
  have hpF : p ≤ Erdos976.F f n := prime_le_F hf hd hm1 hm2 hp hdvd
  have hbig : (n : ℝ) ^ (1 + (k : ℝ)⁻¹) ≤ (C : ℝ) * (p : ℝ) := rpow_step hk hineq
  have hpF' : (p : ℝ) ≤ (Erdos976.F f n : ℝ) := by exact_mod_cast hpF
  have hCF : (C : ℝ) * (p : ℝ) ≤ (C : ℝ) * (Erdos976.F f n : ℝ) :=
    mul_le_mul_of_nonneg_left hpF' (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Erdos976.F f n : ℝ))]
  exact hbig.trans hCF

end OMA.R_Erdos976_erdos_976_parts_i_R1

theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_i_R1.H1 :=
  OMA.R_Erdos976_erdos_976_parts_i_R1.H1_proof

