import OMAReductions.R_wpc_entropy_influence_conjecture_R12

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R12.H1`
(Universal Within-Orbit FEI Theorem with Explicit Constant `C₁ = 70`)

We prove `OMA.R_wpc_entropy_influence_conjecture_R12.H1` unconditionally and completely
self-containedly: for every `n, k : ℕ`, every block assignment `blk : Fin n → Fin k`, and every
`blk`-symmetric Boolean function `f : (Fin n → Bool) → Bool`,
```
∑ d : Fin k → Fin (n + 1), P_orb(d) · log₂(N_d) ≤ 70 · totalInfluence f,
```
with ZERO dependence on the number of blocks `k` or the block sizes `m_b`.

## Proof outline
1. **Part 1 (Cube Fourier Analysis & Discrete Derivatives)**: Uniform averages `avg`, Walsh
   characters `chi`, Fourier coefficients `fhat`, Parseval, Cauchy–Schwarz, discrete derivatives
   `discDeriv`, and the Boolean influence integration-by-parts bound
   `∑_j ⟨sgn ∘ f, x_j A_j⟩ ≤ T_tot · totalInfluence f`.
2. **Part 2 (Nonlinear Clipped-Hodge `L²`-Contraction)**: For any block `B`, any curl-free
   block potential `a_j` (`D_j a_i = D_i a_j`, `a_i` independent of `x_i`), and any `1`-Lipschitz
   `η` with `|η(u)| ≤ |u|` (in particular `phiClip T u = u - clip T u`), exact off-diagonal
   integration by parts yields `‖∑_{j ∈ B} x_j η(a_j)‖₂ ≤ ‖∑_{j ∈ B} x_j a_j‖₂`.
3. **Part 3 (Bonami `(4, 2)` Hypercontractivity)**: Elementary polynomial induction on the
   `m`-dimensional cube (`avg ((T_{1/√3} g)⁴) ≤ (avg g²)²`), yielding
   `√(avg g⁴) ≤ 3^D · avg g²` for every polynomial `g` of degree `≤ D`.
4. **Part 4 (Hoeffding Tail Bound on the `m`-Cube)**: Elementary exponential moment bound
   (`cosh(1/2) ≤ exp(1/8)`) showing `Pr[|w - m/2| > m/4] ≤ 2 exp(-m / 8)`.
5. **Part 5 (Block Splitting, Binomial Ratio Repair, & Block Symmetry)**: Splitting `Fin n` into
   block `B` (`m` coordinates) and its complement `Bᶜ` (`n - m` coordinates). On middle weights
   `m/4 ≤ w ≤ 3m/4`, exact Pascal identities (`C(m, u) ≤ 4 C(m - 1, u)` and
   `C(m, u + 1) ≤ 4 C(m - 1, u)`) reduce the union exceedance probability across all `j ∈ B` to
   `4 · Pr[|a_{j₀}| > T]`. On tail weights, block-restricted Bonami `(4, 2)` conditioned on `Bᶜ`
   plus Hoeffding yields doubly-exponential decay in the dyadic aspect-ratio shell `r ≥ 7`.
6. **Part 6 (Dyadic Aspect-Ratio Shell Bounds)**: Decomposing `ln N_d = ∑_b ln C(m_b, d_b)` into
   dyadic shells `2^r d ≤ m_b < 2^{r+1} d` (`1 ≤ d < m_b`) gives
   `‖g_{b, r}‖₁ ≤ (M_r / T_r) · W_{b, r}`, using pure no-cancellation (`(|a| - T)_+ ≤ a² / (4 T)`)
   for `r ≤ 6` and middle + tail repair for `r ≥ 7`.
7. **Part 7 (Explicit Universal Constant `4 · ∑ M_r ≤ 70 · ln 2`)**: Exact telescoping geometric
   sum gives `∑_{r ≥ 0} M_r ≤ 11.52 < (35 / 2) · ln 2`.
8. **Part 8 (Closure)**: Setting `T_r = 2 M_r` yields
   `W_nat ≤ (1 / 2) W_nat + (2 ∑ M_r) · I(f)`, hence `W_nat / ln 2 ≤ 70 · I(f)`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR12H1

open OMA.S_wpc_entropy_influence_conjecture OMA.R_wpc_entropy_influence_conjecture_R12

/-! ### Part 1: Cube Fourier Analysis, `avg`, Cauchy–Schwarz, and Discrete Derivatives -/

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private lemma abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

private noncomputable def avg {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ x : Fin m → Bool, g x) / (2 : ℝ) ^ m

private noncomputable def chi {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fhat {m : ℕ} (g : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  avg (fun x => g x * chi S x)

private noncomputable def noise {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ)
    (x : Fin m → Bool) : ℝ :=
  ∑ S : Finset (Fin m), ρ ^ S.card * fhat g S * chi S x

private noncomputable def discDeriv {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  (g (Function.update x j false) - g (Function.update x j true)) / 2

private lemma avg_add {m : ℕ} (g₁ g₂ : (Fin m → Bool) → ℝ) :
    avg (fun x => g₁ x + g₂ x) = avg g₁ + avg g₂ := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

private lemma avg_sub {m : ℕ} (g₁ g₂ : (Fin m → Bool) → ℝ) :
    avg (fun x => g₁ x - g₂ x) = avg g₁ - avg g₂ := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

private lemma avg_const_mul {m : ℕ} (c : ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma avg_sum {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin m → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

private lemma avg_nonneg {m : ℕ} {g : (Fin m → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  div_nonneg (Finset.sum_nonneg fun x _ => hg x) (by positivity)

private lemma avg_mono {m : ℕ} {g₁ g₂ : (Fin m → Bool) → ℝ} (h : ∀ x, g₁ x ≤ g₂ x) :
    avg g₁ ≤ avg g₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma abs_avg_le {m : ℕ} (g : (Fin m → Bool) → ℝ) : |avg g| ≤ avg (fun x => |g x|) := by
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma avg_const {m : ℕ} (c : ℝ) : avg (m := m) (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ c (by positivity)

private lemma avg_mul_sq_le {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun x => u x * v x) ^ 2 ≤ avg (fun x => u x ^ 2) * avg (fun x => v x ^ 2) := by
  unfold avg
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v) (by positivity)

private lemma avg_mul_le_sqrt {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun x => u x * v x) ≤
      Real.sqrt (avg (fun x => u x ^ 2)) * Real.sqrt (avg (fun x => v x ^ 2)) := by
  have hcs := avg_mul_sq_le u v
  have h1 : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ avg (fun x => v x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  rw [← Real.sqrt_mul h1]
  calc avg (fun x => u x * v x)
      ≤ |avg (fun x => u x * v x)| := le_abs_self _
    _ = Real.sqrt (avg (fun x => u x * v x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (avg (fun x => u x ^ 2) * avg (fun x => v x ^ 2)) := Real.sqrt_le_sqrt hcs

private lemma chi_sq {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) :
    chi S x * chi S x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => sgn_sq (x i)

private lemma chi_mul_eq_symmDiff {m : ℕ} (S T : Finset (Fin m)) (x : Fin m → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have hd1 : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (T \ S) (T ∩ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have h1 : ∏ i ∈ S, sgn (x i) = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
    rw [← Finset.prod_union hd1, Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, sgn (x i) = (∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
    rw [Finset.inter_comm, ← Finset.prod_union hd2, Finset.sdiff_union_inter]
  have hsq : (∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => sgn_sq (x i)
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [h1, h2, Finset.symmDiff_def S T, Finset.prod_union hdisj]
  calc (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) *
        ((∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)))
      = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) *
        ((∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i))) := by ring
    _ = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) := by rw [hsq, mul_one]

private lemma avg_chi {m : ℕ} (S : Finset (Fin m)) :
    avg (chi S) = if S = ∅ then 1 else 0 := by
  unfold avg chi
  have h1 : ∀ x : Fin m → Bool, ∏ i ∈ S, sgn (x i) =
      ∏ i : Fin m, (if i ∈ S then sgn (x i) else 1) := fun x => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then sgn b else 1)]
  have h2 : ∀ i : Fin m, ∑ b : Bool, (if i ∈ S then sgn b else 1) =
      if i ∈ S then 0 else 2 := fun i => by
    split_ifs <;> simp [sgn]
  simp_rw [h2]
  split_ifs with hS
  · subst hS
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact div_self (by positivity)
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hzero : (if i ∈ S then (0 : ℝ) else 2) = 0 := if_pos hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_div]

private lemma avg_chi_mul {m : ℕ} (S T : Finset (Fin m)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_eq_symmDiff]
  rw [avg_chi]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    constructor
    · intro h; ext i
      have hi := Finset.ext_iff.mp h i
      simp only [Finset.mem_symmDiff, Finset.notMem_empty, iff_false] at hi
      tauto
    · rintro rfl; simp
  by_cases hST : S = T
  · rw [if_pos (hiff.mpr hST), if_pos hST]
  · rw [if_neg (fun h => hST (hiff.mp h)), if_neg hST]

private lemma fhat_linear_comb {m : ℕ} (c : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    fhat (fun x => ∑ T : Finset (Fin m), c T * chi T x) S = c S := by
  unfold fhat
  have h1 : (fun x => (∑ T : Finset (Fin m), c T * chi T x) * chi S x) =
      fun x => ∑ T : Finset (Fin m), c T * (chi T x * chi S x) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [h1, avg_sum]
  simp_rw [avg_const_mul, avg_chi_mul]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; simp [hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma avg_linear_comb_mul {m : ℕ} (c : Finset (Fin m) → ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => (∑ T : Finset (Fin m), c T * chi T x) * g x) =
      ∑ T : Finset (Fin m), c T * fhat g T := by
  have h1 : (fun x => (∑ T : Finset (Fin m), c T * chi T x) * g x) =
      fun x => ∑ T : Finset (Fin m), c T * (g x * chi T x) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [h1, avg_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [avg_const_mul]
  rfl

private lemma avg_linear_comb_sq {m : ℕ} (c : Finset (Fin m) → ℝ) :
    avg (fun x => (∑ T : Finset (Fin m), c T * chi T x) ^ 2) =
      ∑ T : Finset (Fin m), c T ^ 2 := by
  have hsq : (fun x => (∑ T : Finset (Fin m), c T * chi T x) ^ 2) =
      fun x => (∑ T : Finset (Fin m), c T * chi T x) *
        (∑ S : Finset (Fin m), c S * chi S x) := by
    funext x; ring
  rw [hsq, avg_linear_comb_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fhat_linear_comb, sq]

private lemma fourier_eq_fhat_sgn {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = fhat (fun x => sgn (f x)) S := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier fhat avg chi
  rw [one_div_mul_eq_div]

private lemma fourier_expansion {m : ℕ} (g : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    ∑ S : Finset (Fin m), fhat g S * chi S x = g x := by
  have hS : ∀ y : Fin m → Bool,
      ∑ S : Finset (Fin m), chi S y * chi S x = if y = x then (2 : ℝ) ^ m else 0 := by
    intro y
    unfold chi
    simp_rw [← Finset.prod_mul_distrib]
    have hsub : ∑ S : Finset (Fin m), ∏ i ∈ S, sgn (y i) * sgn (x i) =
        ∏ i : Fin m, (sgn (y i) * sgn (x i) + 1) := by
      simpa [Finset.prod_const_one, mul_one] using
        (Fintype.prod_add (fun i : Fin m => sgn (y i) * sgn (x i)) (fun _ => (1 : ℝ))).symm
    rw [hsub]
    split_ifs with hyx
    · subst hyx
      have hterm : ∀ i : Fin m, sgn (y i) * sgn (y i) + 1 = 2 := fun i => by
        rw [sgn_sq]; norm_num
      simp [hterm]
    · have hne : ∃ i : Fin m, y i ≠ x i := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hzero : sgn (y i) * sgn (x i) + 1 = 0 := by
        cases hy : y i <;> cases hx : x i <;> simp_all [sgn]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h1 : ∑ S : Finset (Fin m), fhat g S * chi S x =
      (∑ S : Finset (Fin m), ∑ y : Fin m → Bool, g y * (chi S y * chi S x)) / (2 : ℝ) ^ m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold fhat avg
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, Finset.sum_comm]
  have h2 : ∀ y : Fin m → Bool,
      ∑ S : Finset (Fin m), g y * (chi S y * chi S x) =
      if y = x then g y * (2 : ℝ) ^ m else 0 := by
    intro y
    rw [← Finset.mul_sum, hS y]
    split_ifs <;> ring
  simp_rw [h2]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ x)]
  exact mul_div_cancel_right₀ (g x) (by positivity)

private lemma parseval_real {m : ℕ} (g : (Fin m → Bool) → ℝ) :
    ∑ S : Finset (Fin m), fhat g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h := avg_linear_comb_sq (fhat g)
  simp_rw [fourier_expansion] at h
  exact h.symm

private lemma avg_update_avg {n : ℕ} (j : Fin n) (h : (Fin n → Bool) → ℝ) :
    avg h = avg (fun x => (h (Function.update x j false) + h (Function.update x j true)) / 2) := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x j (!(x j))
      invFun := fun x => Function.update x j (!(x j))
      left_inv := fun x => by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update, hi]
      right_inv := fun x => by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update, hi] }
  have hpair : ∀ x : Fin n → Bool,
      h (Function.update x j false) + h (Function.update x j true) = h x + h (e x) := by
    intro x
    cases hx : x j
    · have h1 : Function.update x j false = x := by
        funext i; by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update, hi]
      have h2 : Function.update x j true = e x := by simp [e, hx]
      rw [h1, h2]
    · have h1 : Function.update x j true = x := by
        funext i; by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update, hi]
      have h2 : Function.update x j false = e x := by simp [e, hx]
      rw [h1, h2, add_comm]
  simp_rw [hpair]
  have he : avg (fun x => h (e x)) = avg h := by
    unfold avg
    rw [Equiv.sum_comp e h]
  have hdiv : (fun x => (h x + h (e x)) / 2) = fun x => (1 / 2 : ℝ) * (h x + h (e x)) := by
    funext x; ring
  rw [hdiv, avg_const_mul, avg_add, he]
  ring

private lemma discDeriv_indep {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (b : Bool) :
    discDeriv j g (Function.update x j b) = discDeriv j g x := by
  unfold discDeriv
  simp

private lemma discDeriv_comm_indep {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {g : (Fin n → Bool) → ℝ} (hg : ∀ x b, g (Function.update x j b) = g x)
    (x : Fin n → Bool) (b : Bool) :
    discDeriv i g (Function.update x j b) = discDeriv i g x := by
  unfold discDeriv
  rw [Function.update_comm hij.symm, Function.update_comm hij.symm, hg, hg]

private lemma chi_erase_indep {n : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (x : Fin n → Bool) (b : Bool) :
    chi (S.erase j) (Function.update x j b) = chi (S.erase j) x := by
  unfold chi
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma discDeriv_chi {n : ℕ} (j : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    discDeriv j (chi S) x = if j ∈ S then chi (S.erase j) x else 0 := by
  unfold discDeriv
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    unfold chi
    rw [← Finset.mul_prod_erase S _ hj, ← Finset.mul_prod_erase S _ hj]
    have hf : ∏ i ∈ S.erase j, sgn (Function.update x j false i) = ∏ i ∈ S.erase j, sgn (x i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have ht : ∏ i ∈ S.erase j, sgn (Function.update x j true i) = ∏ i ∈ S.erase j, sgn (x i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, Function.update_self, hf, ht]
    simp only [sgn, Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [if_neg hj]
    have hf : chi S (Function.update x j false) = chi S x := by
      unfold chi
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hne]
    have ht : chi S (Function.update x j true) = chi S x := by
      unfold chi
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hne]
    rw [hf, ht]
    ring

private lemma discDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (j : Fin n)
    (g : ι → (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    discDeriv j (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, discDeriv j (g i) x := by
  unfold discDeriv
  rw [← Finset.sum_sub_distrib, Finset.sum_div]

private lemma discDeriv_const_mul {n : ℕ} (j : Fin n) (c : ℝ)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    discDeriv j (fun y => c * g y) x = c * discDeriv j g x := by
  unfold discDeriv
  ring

private lemma avg_sgn_mul_indep {n : ℕ} (j : Fin n)
    (F g : (Fin n → Bool) → ℝ) (hg : ∀ x b, g (Function.update x j b) = g x) :
    avg (fun x => F x * (sgn (x j) * g x)) = avg (fun x => discDeriv j F x * g x) := by
  rw [avg_update_avg j]
  refine congrArg avg (funext fun x => ?_)
  simp only [Function.update_self, hg, sgn, Bool.false_eq_true, ↓reduceIte, discDeriv]
  ring

private lemma fhat_discDeriv_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n)
    (T : Finset (Fin n)) :
    fhat (discDeriv j (fun x => sgn (f x))) T =
      if j ∈ T then 0 else fourier f (insert j T) := by
  unfold fhat
  by_cases hj : j ∈ T
  · rw [if_pos hj, avg_update_avg j]
    have hzero : ∀ x : Fin n → Bool,
        (discDeriv j (fun y => sgn (f y)) (Function.update x j false) *
          chi T (Function.update x j false) +
         discDeriv j (fun y => sgn (f y)) (Function.update x j true) *
          chi T (Function.update x j true)) / 2 = 0 := by
      intro x
      rw [discDeriv_indep, discDeriv_indep]
      unfold chi
      rw [← Finset.mul_prod_erase T _ hj, ← Finset.mul_prod_erase T _ hj]
      have hf : ∏ i ∈ T.erase j, sgn (Function.update x j false i) = ∏ i ∈ T.erase j, sgn (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have ht : ∏ i ∈ T.erase j, sgn (Function.update x j true i) = ∏ i ∈ T.erase j, sgn (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [Function.update_self, Function.update_self, hf, ht]
      simp only [sgn, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hzero]
    exact avg_const 0
  · rw [if_neg hj, fourier_eq_fhat_sgn]
    unfold fhat
    have hchi_indep : ∀ x b, chi T (Function.update x j b) = chi T x := by
      intro x b
      unfold chi
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hne]
    have hchi_ins : ∀ x, chi (insert j T) x = sgn (x j) * chi T x := fun x => by
      unfold chi
      rw [Finset.prod_insert hj]
    simp_rw [hchi_ins]
    exact (avg_sgn_mul_indep j (fun x => sgn (f x)) (chi T) hchi_indep).symm

private lemma avg_abs_discDeriv_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    avg (fun x => |discDeriv j (fun y => sgn (f y)) x|) =
      ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
  have habs_sq : ∀ x : Fin n → Bool,
      |discDeriv j (fun y => sgn (f y)) x| = discDeriv j (fun y => sgn (f y)) x ^ 2 := by
    intro x
    unfold discDeriv
    cases h0 : f (Function.update x j false)
    · cases h1 : f (Function.update x j true)
      · simp [h0, h1, sgn]
      · simp [h0, h1, sgn]
    · cases h1 : f (Function.update x j true)
      · simp [h0, h1, sgn]; norm_num
      · simp [h0, h1, sgn]
  simp_rw [habs_sq]
  rw [← parseval_real]
  simp_rw [fhat_discDeriv_bool]
  have h1 : ∑ T : Finset (Fin n), (if j ∈ T then (0 : ℝ) else fourier f (insert j T)) ^ 2 =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => j ∉ T), fourier f (insert j T) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> norm_num
  have h2 : ∑ S : Finset (Fin n), (if j ∈ S then fourier f S ^ 2 else 0) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), fourier f S ^ 2 := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_bij (fun T _ => insert j T) ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j T⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have hj₁ := (Finset.mem_filter.mp hT₁).2
    have hj₂ := (Finset.mem_filter.mp hT₂).2
    ext i
    have hi := Finset.ext_iff.mp heq i
    by_cases hij : i = j
    · subst hij; simp [hj₁, hj₂]
    · simpa [Finset.mem_insert, hij] using hi
  · intro S hS
    have hjS := (Finset.mem_filter.mp hS).2
    refine ⟨S.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S⟩,
      Finset.insert_erase hjS⟩
  · intro T _; rfl

private lemma sum_avg_sgn_mul_indep_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    (A : Fin n → (Fin n → Bool) → ℝ) (T : ℝ)
    (hindep : ∀ j x b, A j (Function.update x j b) = A j x)
    (hbound : ∀ j x, |A j x| ≤ T) :
    ∑ j : Fin n, avg (fun x => sgn (f x) * (sgn (x j) * A j x)) ≤ T * totalInfluence f := by
  have hterm : ∀ j : Fin n,
      avg (fun x => sgn (f x) * (sgn (x j) * A j x)) ≤
        T * ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
    intro j
    rw [avg_sgn_mul_indep j (fun x => sgn (f x)) (A j) (hindep j), ← avg_abs_discDeriv_bool f j,
      ← avg_const_mul]
    refine avg_mono fun x => ?_
    calc discDeriv j (fun y => sgn (f y)) x * A j x
        ≤ |discDeriv j (fun y => sgn (f y)) x * A j x| := le_abs_self _
      _ = |discDeriv j (fun y => sgn (f y)) x| * |A j x| := abs_mul _ _
      _ ≤ |discDeriv j (fun y => sgn (f y)) x| * T :=
          mul_le_mul_of_nonneg_left (hbound j x) (abs_nonneg _)
      _ = T * |discDeriv j (fun y => sgn (f y)) x| := mul_comm _ _
  calc ∑ j : Fin n, avg (fun x => sgn (f x) * (sgn (x j) * A j x))
      ≤ ∑ j : Fin n, T * ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = T * ∑ j : Fin n, ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
        rw [← Finset.mul_sum]
    _ = T * totalInfluence f := by
        congr 1
        rw [Finset.sum_comm]
        unfold totalInfluence
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-! ### Part 2: Nonlinear Clipped-Hodge `L²`-Contraction -/

private noncomputable def clip (T u : ℝ) : ℝ := max (-T) (min T u)

private noncomputable def phiClip (T u : ℝ) : ℝ := u - clip T u

private lemma abs_clip_le {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : |clip T u| ≤ T := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_left (-T) (min T u)
  · exact max_le (by linarith) (min_le_left T u)

private lemma abs_phiClip_le_abs {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : |phiClip T u| ≤ |u| := by
  unfold phiClip clip
  rcases le_total u (-T) with h1 | h1
  · have hmin : min T u = u := min_eq_right (by linarith)
    have hmax : max (-T) u = -T := max_eq_left h1
    rw [hmin, hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total u T with h2 | h2
    · have hmin : min T u = u := min_eq_right h2
      have hmax : max (-T) u = u := max_eq_right h1
      rw [hmin, hmax, sub_self, abs_zero]
      exact abs_nonneg u
    · have hmin : min T u = T := min_eq_left h2
      have hmax : max (-T) T = T := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

private lemma phiClip_lipschitz {T : ℝ} (_hT : 0 ≤ T) (u v : ℝ) :
    |phiClip T u - phiClip T v| ≤ |u - v| := by
  have hmono : ∀ a b : ℝ, a ≤ b → 0 ≤ phiClip T b - phiClip T a ∧ phiClip T b - phiClip T a ≤ b - a := by
    intro a b hab
    have hclip_le : clip T a ≤ clip T b := max_le_max_left (-T) (min_le_min_left T hab)
    have hclip_diff : clip T b - clip T a ≤ b - a := by
      unfold clip
      have h1 : min T b ≤ min T a + (b - a) := by
        rcases le_total T a with hTa | hTa
        · rw [min_eq_left hTa, min_eq_left (le_trans hTa hab)]; linarith
        · rw [min_eq_right hTa]; exact le_trans (min_le_right T b) (by linarith)
      have h2 : max (-T) (min T b) ≤ max (-T) (min T a) + (b - a) :=
        max_le (by linarith [le_max_left (-T) (min T a)])
          (by linarith [le_max_right (-T) (min T a)])
      linarith
    unfold phiClip
    constructor <;> linarith
  rcases le_total u v with huv | hvu
  · obtain ⟨h0, h1⟩ := hmono u v huv
    rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    exact h1
  · obtain ⟨h0, h1⟩ := hmono v u hvu
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    exact h1

private lemma abs_phiClip_le_sq_div {T : ℝ} (hT : 0 < T) (u : ℝ) :
    |phiClip T u| ≤ u ^ 2 / (4 * T) := by
  unfold phiClip clip
  rcases le_total u (-T) with h1 | h1
  · have hmin : min T u = u := min_eq_right (by linarith)
    have hmax : max (-T) u = -T := max_eq_left h1
    rw [hmin, hmax, abs_of_nonpos (by linarith), le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (u + 2 * T)]
  · rcases le_total u T with h2 | h2
    · have hmin : min T u = u := min_eq_right h2
      have hmax : max (-T) u = u := max_eq_right h1
      rw [hmin, hmax, sub_self, abs_zero]
      positivity
    · have hmin : min T u = T := min_eq_left h2
      have hmax : max (-T) T = T := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_nonneg (by linarith), le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (u - 2 * T)]

private lemma lt_abs_of_phiClip_ne_zero {T : ℝ} (_hT : 0 ≤ T) {u : ℝ} (h : phiClip T u ≠ 0) :
    T < |u| := by
  by_contra hle
  push Not at hle
  have h1 : -T ≤ u := (abs_le.mp hle).1
  have h2 : u ≤ T := (abs_le.mp hle).2
  apply h
  unfold phiClip clip
  rw [min_eq_right h2, max_eq_right h1, sub_self]

private lemma avg_sgn_mul_sgn_mul_indep {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (b₁ b₂ : (Fin n → Bool) → ℝ)
    (hb₁ : ∀ x c, b₁ (Function.update x i c) = b₁ x)
    (hb₂ : ∀ x c, b₂ (Function.update x j c) = b₂ x) :
    avg (fun x => sgn (x i) * sgn (x j) * b₁ x * b₂ x) =
      avg (fun x => discDeriv j b₁ x * discDeriv i b₂ x) := by
  rw [avg_update_avg i]
  have hstep1 :
      (fun x => ((sgn (Function.update x i false i) * sgn (Function.update x i false j) *
            b₁ (Function.update x i false) * b₂ (Function.update x i false) +
          sgn (Function.update x i true i) * sgn (Function.update x i true j) *
            b₁ (Function.update x i true) * b₂ (Function.update x i true)) / 2)) =
      fun x => sgn (x j) * b₁ x * discDeriv i b₂ x := by
    funext x
    simp only [Function.update_self, Function.update_of_ne hij.symm, hb₁, sgn,
      Bool.false_eq_true, ↓reduceIte, discDeriv]
    ring
  rw [hstep1, avg_update_avg j]
  refine congrArg avg (funext fun x => ?_)
  have hdb₂ : ∀ c, discDeriv i b₂ (Function.update x j c) = discDeriv i b₂ x :=
    discDeriv_comm_indep hij hb₂ x
  rw [Function.update_self, Function.update_self, hdb₂, hdb₂]
  simp only [sgn, Bool.false_eq_true, ↓reduceIte, discDeriv]
  ring

private lemma nonlinear_hodge_l2_contraction {n : ℕ} (B : Finset (Fin n))
    (a : Fin n → (Fin n → Bool) → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hindep : ∀ i ∈ B, ∀ x c, a i (Function.update x i c) = a i x)
    (hcurl : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ x, discDeriv j (a i) x = discDeriv i (a j) x) :
    avg (fun x => (∑ i ∈ B, sgn (x i) * phiClip T (a i x)) ^ 2) ≤
      avg (fun x => (∑ i ∈ B, sgn (x i) * a i x) ^ 2) := by
  have hexp : ∀ b : Fin n → (Fin n → Bool) → ℝ,
      avg (fun x => (∑ i ∈ B, sgn (x i) * b i x) ^ 2) =
        ∑ i ∈ B, ∑ j ∈ B, avg (fun x => sgn (x i) * sgn (x j) * b i x * b j x) := by
    intro b
    have h1 : (fun x => (∑ i ∈ B, sgn (x i) * b i x) ^ 2) =
        fun x => ∑ i ∈ B, ∑ j ∈ B, sgn (x i) * sgn (x j) * b i x * b j x := by
      funext x
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, avg_sum]
    exact Finset.sum_congr rfl fun i _ => avg_sum B _
  rw [hexp (fun i x => phiClip T (a i x)), hexp a]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  by_cases hij : i = j
  · subst hij
    refine avg_mono fun x => ?_
    have hsq : sgn (x i) * sgn (x i) = 1 := sgn_sq (x i)
    have h1 : sgn (x i) * sgn (x i) * phiClip T (a i x) * phiClip T (a i x) =
        phiClip T (a i x) ^ 2 := by rw [hsq]; ring
    have h2 : sgn (x i) * sgn (x i) * a i x * a i x = a i x ^ 2 := by rw [hsq]; ring
    rw [h1, h2]
    exact sq_le_sq.mpr (abs_phiClip_le_abs hT (a i x))
  · have hb_indep : ∀ l ∈ B, ∀ x c, phiClip T (a l (Function.update x l c)) = phiClip T (a l x) := by
      intro l hl x c; rw [hindep l hl x c]
    rw [avg_sgn_mul_sgn_mul_indep hij _ _ (hb_indep i hi) (hb_indep j hj),
      avg_sgn_mul_sgn_mul_indep hij _ _ (hindep i hi) (hindep j hj)]
    refine avg_mono fun x => ?_
    have hlip1 : |discDeriv j (fun y => phiClip T (a i y)) x| ≤ |discDeriv j (a i) x| := by
      unfold discDeriv
      rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (phiClip_lipschitz hT _ _) (by norm_num)
    have hlip2 : |discDeriv i (fun y => phiClip T (a j y)) x| ≤ |discDeriv i (a j) x| := by
      unfold discDeriv
      rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (phiClip_lipschitz hT _ _) (by norm_num)
    have hsym := hcurl i hi j hj hij x
    calc discDeriv j (fun y => phiClip T (a i y)) x *
          discDeriv i (fun y => phiClip T (a j y)) x
        ≤ |discDeriv j (fun y => phiClip T (a i y)) x *
            discDeriv i (fun y => phiClip T (a j y)) x| := le_abs_self _
      _ = |discDeriv j (fun y => phiClip T (a i y)) x| *
          |discDeriv i (fun y => phiClip T (a j y)) x| := abs_mul _ _
      _ ≤ |discDeriv j (a i) x| * |discDeriv i (a j) x| :=
          mul_le_mul hlip1 hlip2 (abs_nonneg _) (abs_nonneg _)
      _ = discDeriv j (a i) x * discDeriv i (a j) x := by
          rw [hsym, ← abs_mul, abs_mul_self]

/-! ### Part 3: Bonami `(4, 2)` Hypercontractivity -/

private lemma sum_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, F x =
      ∑ y : Fin m → Bool, (F (Fin.insertNth 0 false y) + F (Fin.insertNth 0 true y)) := by
  let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth 0 p.1 p.2
      invFun := fun x => (x 0, Fin.removeNth 0 x)
      left_inv := fun ⟨b, y⟩ => by
        ext
        · simp
        · simp
      right_inv := fun x => Fin.insertNth_self_removeNth 0 x }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑ b : Bool, F (Fin.insertNth 0 b y)) = _
  simp [add_comm]

private lemma avg_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    avg F = (avg (fun y => F (Fin.insertNth 0 false y)) +
      avg (fun y => F (Fin.insertNth 0 true y))) / 2 := by
  unfold avg
  rw [sum_insertNth0, Finset.sum_add_distrib, pow_succ, div_mul_eq_div_div, add_div]

private lemma not_mem_map_succAbove0 {m : ℕ} (T : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ T.map (Fin.succAboveEmb 0) := by
  intro h
  rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
  exact Fin.succAbove_ne 0 i hi

private lemma chi_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (T.map (Fin.succAboveEmb 0)) (Fin.insertNth 0 b y) = chi T y := by
  unfold chi
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Fin.succAboveEmb_apply]

private lemma chi_insert_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (insert 0 (T.map (Fin.succAboveEmb 0))) (Fin.insertNth 0 b y) = sgn b * chi T y := by
  unfold chi
  rw [Finset.prod_insert (not_mem_map_succAbove0 T), Fin.insertNth_apply_same]
  exact congrArg (sgn b * ·) (chi_map0 T b y)

private lemma sum_finset_split0 {m : ℕ} (F : Finset (Fin (m + 1)) → ℝ) :
    ∑ S : Finset (Fin (m + 1)), F S =
      ∑ T : Finset (Fin m), F (T.map (Fin.succAboveEmb 0)) +
      ∑ T : Finset (Fin m), F (insert 0 (T.map (Fin.succAboveEmb 0))) := by
  have hsz : ∀ k : Fin m, (0 : Fin (m + 1)).succAbove k = k.succ := fun k =>
    congrFun Fin.succAbove_zero k
  let e : (Bool × Finset (Fin m)) ≃ Finset (Fin (m + 1)) :=
    { toFun := fun p =>
        if p.1 then insert 0 (p.2.map (Fin.succAboveEmb 0)) else p.2.map (Fin.succAboveEmb 0)
      invFun := fun S =>
        (decide ((0 : Fin (m + 1)) ∈ S),
          S.preimage (Fin.succAboveEmb 0) (Fin.succAboveEmb 0).injective.injOn)
      left_inv := fun ⟨b, T⟩ => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, decide_eq_false_iff_not,
            not_mem_map_succAbove0, not_false_eq_true, true_and]
          ext i; simp
        · simp only [↓reduceIte, Prod.mk.injEq, decide_eq_true_eq, Finset.mem_insert_self,
            true_and]
          ext i
          simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
          constructor
          · rintro (h0 | ⟨j, hj, hji⟩)
            · exact absurd h0 (Fin.succAbove_ne 0 i)
            · exact (Fin.succAbove_right_injective hji) ▸ hj
          · intro hi; exact Or.inr ⟨i, hi, rfl⟩
      right_inv := fun S => by
        by_cases h0 : (0 : Fin (m + 1)) ∈ S
        · simp only [decide_eq_true h0, ↓reduceIte]
          ext x
          refine Fin.cases (by simp [h0]) (fun i => ?_) x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Fin.succAboveEmb_apply]
          constructor
          · rintro (h | ⟨j, hj, hji⟩)
            · exact absurd h (Fin.succ_ne_zero i)
            · rw [hsz j] at hji
              exact (Fin.succ_injective _ hji) ▸ (by simpa [hsz j] using hj)
          · intro hx
            exact Or.inr ⟨i, by simpa [hsz i] using hx, hsz i⟩
        · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
          ext x
          refine Fin.cases (by simp [h0]) (fun i => ?_) x
          simp only [Finset.mem_map, Finset.mem_preimage, Fin.succAboveEmb_apply]
          constructor
          · rintro ⟨j, hj, hji⟩
            rw [hsz j] at hji
            exact (Fin.succ_injective _ hji) ▸ (by simpa [hsz j] using hj)
          · intro hx
            exact ⟨i, by simpa [hsz i] using hx, hsz i⟩ }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
  simp [e, add_comm]

private lemma fhat_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (T.map (Fin.succAboveEmb 0)) =
      fhat (fun y => (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_map0]
  rw [← avg_add]
  unfold avg
  rw [div_right_comm, Finset.sum_div]
  refine congrArg (· / (2 : ℝ) ^ m) (Finset.sum_congr rfl fun y _ => by ring)

private lemma fhat_insert_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) =
      fhat (fun y => (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_insert_map0]
  have hf : sgn false = 1 := rfl
  have ht : sgn true = -1 := rfl
  simp_rw [hf, ht]
  rw [← avg_add]
  unfold avg
  rw [div_right_comm, Finset.sum_div]
  refine congrArg (· / (2 : ℝ) ^ m) (Finset.sum_congr rfl fun y _ => by ring)

private lemma noise_insertNth0 {m : ℕ} (ρ : ℝ) (g : (Fin (m + 1) → Bool) → ℝ)
    (b : Bool) (y : Fin m → Bool) :
    noise ρ g (Fin.insertNth 0 b y) =
      noise ρ (fun z => (g (Fin.insertNth 0 false z) + g (Fin.insertNth 0 true z)) / 2) y +
      ρ * sgn b *
        noise ρ (fun z => (g (Fin.insertNth 0 false z) - g (Fin.insertNth 0 true z)) / 2) y := by
  unfold noise
  rw [sum_finset_split0]
  congr 1
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_map, fhat_map0, chi_map0]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_insert_of_notMem (not_mem_map_succAbove0 T), Finset.card_map, pow_succ,
      fhat_insert_map0, chi_insert_map0]
    ring

private lemma avg_add_sq_le {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun x => (u x + v x) ^ 2) ≤
      (Real.sqrt (avg (fun x => u x ^ 2)) + Real.sqrt (avg (fun x => v x ^ 2))) ^ 2 := by
  have hu : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ avg (fun x => v x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hcs := avg_mul_le_sqrt u v
  have hexp : avg (fun x => (u x + v x) ^ 2) =
      avg (fun x => u x ^ 2) + 2 * avg (fun x => u x * v x) + avg (fun x => v x ^ 2) := by
    have hpt : (fun x => (u x + v x) ^ 2) = fun x => u x ^ 2 + 2 * (u x * v x) + v x ^ 2 := by
      funext x; ring
    rw [hpt, avg_add, avg_add, avg_const_mul]
  have hrhs : (Real.sqrt (avg (fun x => u x ^ 2)) + Real.sqrt (avg (fun x => v x ^ 2))) ^ 2 =
      avg (fun x => u x ^ 2) +
        2 * (Real.sqrt (avg (fun x => u x ^ 2)) * Real.sqrt (avg (fun x => v x ^ 2))) +
      avg (fun x => v x ^ 2) := by
    calc _ = Real.sqrt (avg (fun x => u x ^ 2)) ^ 2 +
            2 * (Real.sqrt (avg (fun x => u x ^ 2)) * Real.sqrt (avg (fun x => v x ^ 2))) +
            Real.sqrt (avg (fun x => v x ^ 2)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rw [hexp, hrhs]
  linarith

private lemma bonami_4_2 : ∀ (m : ℕ) (ρ : ℝ) (_ : ρ ^ 2 = 1 / 3) (g : (Fin m → Bool) → ℝ),
    avg (fun x => noise ρ g x ^ 4) ≤ avg (fun x => g x ^ 2) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro ρ _ g
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext T
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty T
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    have hval : noise ρ g Fin.elim0 = g Fin.elim0 := by
      unfold noise fhat avg chi
      rw [huniv, Finset.sum_singleton, hfun, Finset.sum_singleton]
      simp
    unfold avg
    rw [hfun, Finset.sum_singleton, Finset.sum_singleton, hval]
    simp only [pow_zero, div_one]
    ring_nf
    exact le_rfl
  | succ m ih =>
    intro ρ hρ g
    let u : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2
    let v : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2
    let A : (Fin m → Bool) → ℝ := noise ρ u
    let B : (Fin m → Bool) → ℝ := noise ρ v
    have hL : avg (fun x => noise ρ g x ^ 4) =
        avg (fun y => ((A y + ρ * B y) ^ 4 + (A y - ρ * B y) ^ 4) / 2) := by
      rw [avg_insertNth0]
      have h0 : ∀ y, noise ρ g (Fin.insertNth 0 false y) = A y + ρ * B y := by
        intro y; rw [noise_insertNth0]; change A y + ρ * 1 * B y = A y + ρ * B y; ring
      have h1 : ∀ y, noise ρ g (Fin.insertNth 0 true y) = A y - ρ * B y := by
        intro y; rw [noise_insertNth0]; change A y + ρ * (-1) * B y = A y - ρ * B y; ring
      simp_rw [h0, h1]
      rw [← avg_add]
      unfold avg
      rw [div_right_comm, Finset.sum_div]
    have hpt : ∀ y, ((A y + ρ * B y) ^ 4 + (A y - ρ * B y) ^ 4) / 2 ≤
        (A y ^ 2 + B y ^ 2) ^ 2 := by
      intro y
      have hρ4 : ρ ^ 4 = 1 / 9 := by nlinarith [hρ]
      have hexp : ((A y + ρ * B y) ^ 4 + (A y - ρ * B y) ^ 4) / 2 =
          A y ^ 4 + 6 * ρ ^ 2 * A y ^ 2 * B y ^ 2 + ρ ^ 4 * B y ^ 4 := by ring
      rw [hexp, hρ, hρ4]
      nlinarith [sq_nonneg (B y ^ 2)]
    have hstep1 : avg (fun x => noise ρ g x ^ 4) ≤ avg (fun y => (A y ^ 2 + B y ^ 2) ^ 2) := by
      rw [hL]; exact avg_mono hpt
    have hmink := avg_add_sq_le (fun y => A y ^ 2) (fun y => B y ^ 2)
    have hA4 : (fun y => (A y ^ 2) ^ 2) = fun y => A y ^ 4 := by funext y; ring
    have hB4 : (fun y => (B y ^ 2) ^ 2) = fun y => B y ^ 4 := by funext y; ring
    rw [hA4, hB4] at hmink
    have ihA : Real.sqrt (avg (fun y => A y ^ 4)) ≤ avg (fun y => u y ^ 2) := by
      calc Real.sqrt (avg (fun y => A y ^ 4))
          ≤ Real.sqrt (avg (fun y => u y ^ 2) ^ 2) := Real.sqrt_le_sqrt (ih ρ hρ u)
        _ = avg (fun y => u y ^ 2) := Real.sqrt_sq (avg_nonneg fun _ => sq_nonneg _)
    have ihB : Real.sqrt (avg (fun y => B y ^ 4)) ≤ avg (fun y => v y ^ 2) := by
      calc Real.sqrt (avg (fun y => B y ^ 4))
          ≤ Real.sqrt (avg (fun y => v y ^ 2) ^ 2) := Real.sqrt_le_sqrt (ih ρ hρ v)
        _ = avg (fun y => v y ^ 2) := Real.sqrt_sq (avg_nonneg fun _ => sq_nonneg _)
    have hsum2 : avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2) = avg (fun x => g x ^ 2) := by
      rw [avg_insertNth0, ← avg_add, ← avg_add]
      unfold avg
      rw [div_right_comm]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => by dsimp only [u, v]; ring
    have hbase_nn : 0 ≤ Real.sqrt (avg (fun y => A y ^ 4)) + Real.sqrt (avg (fun y => B y ^ 4)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc avg (fun x => noise ρ g x ^ 4)
        ≤ (Real.sqrt (avg (fun y => A y ^ 4)) + Real.sqrt (avg (fun y => B y ^ 4))) ^ 2 :=
          le_trans hstep1 hmink
      _ ≤ (avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hbase_nn (by linarith) 2
      _ = avg (fun x => g x ^ 2) ^ 2 := by rw [hsum2]

private lemma bonami_4_2_deg_le {m D : ℕ} (g : (Fin m → Bool) → ℝ)
    (hdeg : ∀ S : Finset (Fin m), D < S.card → fhat g S = 0) :
    Real.sqrt (avg (fun x => g x ^ 4)) ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) := by
  let ρ : ℝ := 1 / Real.sqrt 3
  have hρsq : ρ ^ 2 = 1 / 3 := by
    dsimp only [ρ]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let h : (Fin m → Bool) → ℝ := fun x =>
    ∑ S : Finset (Fin m), (Real.sqrt 3 ^ S.card * fhat g S) * chi S x
  have hnoise : noise ρ h = g := by
    funext x
    unfold noise
    have hterm : ∀ S : Finset (Fin m),
        ρ ^ S.card * fhat h S * chi S x = fhat g S * chi S x := by
      intro S
      rw [fhat_linear_comb]
      have hcancel : ρ ^ S.card * Real.sqrt 3 ^ S.card = 1 := by
        rw [← mul_pow]
        have h1 : ρ * Real.sqrt 3 = 1 := by
          dsimp only [ρ]
          exact one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
        rw [h1, one_pow]
      calc ρ ^ S.card * (Real.sqrt 3 ^ S.card * fhat g S) * chi S x
          = (ρ ^ S.card * Real.sqrt 3 ^ S.card) * fhat g S * chi S x := by ring
        _ = fhat g S * chi S x := by rw [hcancel, one_mul]
    simp_rw [hterm]
    exact fourier_expansion g x
  have h4 : avg (fun x => g x ^ 4) ≤ avg (fun x => h x ^ 2) ^ 2 := by
    rw [← hnoise]
    exact bonami_4_2 m ρ hρsq h
  have hh2 : avg (fun x => h x ^ 2) ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) := by
    rw [avg_linear_comb_sq, ← parseval_real, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hsq : (Real.sqrt 3 ^ S.card * fhat g S) ^ 2 = (3 : ℝ) ^ S.card * fhat g S ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    by_cases hle : S.card ≤ D
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) (sq_nonneg _)
    · push Not at hle
      rw [hdeg S hle, zero_pow (by norm_num), mul_zero, mul_zero]
  have hrhs_nn : 0 ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) :=
    mul_nonneg (by positivity) (avg_nonneg fun _ => sq_nonneg _)
  calc Real.sqrt (avg (fun x => g x ^ 4))
      ≤ Real.sqrt (avg (fun x => h x ^ 2) ^ 2) := Real.sqrt_le_sqrt h4
    _ = avg (fun x => h x ^ 2) := Real.sqrt_sq (avg_nonneg fun _ => sq_nonneg _)
    _ ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) := hh2

/-! ### Part 4: Hoeffding Tail Bound on the `m`-Cube -/

private def wt {m : ℕ} (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => y i = true)).card

private def isMid (m w : ℕ) : Prop := m ≤ 4 * w ∧ 4 * w ≤ 3 * m

private def isTail (m w : ℕ) : Prop := 4 * w < m ∨ 3 * m < 4 * w

private instance (m w : ℕ) : Decidable (isMid m w) := by
  unfold isMid; infer_instance

private instance (m w : ℕ) : Decidable (isTail m w) := by
  unfold isTail; infer_instance

private lemma not_isMid_iff_isTail (m w : ℕ) : ¬ isMid m w ↔ isTail m w := by
  unfold isMid isTail
  omega

private lemma sum_sgn_eq_sub_two_wt {m : ℕ} (y : Fin m → Bool) :
    ∑ i : Fin m, sgn (y i) = (m : ℝ) - 2 * (wt y : ℝ) := by
  have h1 : ∀ i : Fin m, sgn (y i) = 1 - 2 * (if y i = true then (1 : ℝ) else 0) := fun i => by
    cases y i
    · simp [sgn]
    · simp [sgn]; norm_num
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [wt]

private lemma cosh_half_le_exp_eighth :
    (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 ≤ Real.exp (1 / 8 : ℝ) := by
  have he_lt : Real.exp 1 < 2.7225 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2.6896 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhalf_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hhalf_lt : Real.exp (1 / 2 : ℝ) < 1.65 := by
    nlinarith [hhalf_sq, he_lt, hhalf_pos]
  have hhalf_gt : (1.64 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    nlinarith [hhalf_sq, he_gt, hhalf_pos]
  have hneg_lt : Real.exp (-(1 / 2 : ℝ)) < 0.61 := by
    rw [Real.exp_neg, inv_lt_comm₀ hhalf_pos (by norm_num)]
    linarith
  have hsum_lt : (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 < 1.13 := by linarith
  have he8_pow : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h113_pow : (1.13 : ℝ) ^ 8 < Real.exp (1 / 8 : ℝ) ^ 8 := by
    rw [he8_pow]; norm_num at *; linarith
  have h113_lt : (1.13 : ℝ) < Real.exp (1 / 8 : ℝ) := by
    by_contra hle
    push Not at hle
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 8
    linarith
  linarith

private lemma avg_exp_sum_sgn {m : ℕ} (t : ℝ) :
    avg (fun y : Fin m → Bool => Real.exp (t * ∑ i : Fin m, sgn (y i))) =
      ((Real.exp t + Real.exp (-t)) / 2) ^ m := by
  unfold avg
  have hprod : ∀ y : Fin m → Bool,
      Real.exp (t * ∑ i : Fin m, sgn (y i)) = ∏ i : Fin m, Real.exp (t * sgn (y i)) := fun y => by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => Real.exp (t * sgn b))]
  have hinner : ∑ b : Bool, Real.exp (t * sgn b) = Real.exp t + Real.exp (-t) := by
    simp [sgn, add_comm]
  simp_rw [hinner]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]

private lemma hoeffding_tail_prob_le (m : ℕ) :
    avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(m : ℝ) / 8) := by
  have hpt : ∀ y : Fin m → Bool,
      Real.exp ((m : ℝ) / 4) * (if isTail m (wt y) then (1 : ℝ) else 0) ≤
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, sgn (y i)) +
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, sgn (y i)) := by
    intro y
    split_ifs with ht
    · rw [mul_one, sum_sgn_eq_sub_two_wt]
      rcases ht with hlow | hhigh
      · have hlow_r : (4 : ℝ) * (wt y : ℝ) < (m : ℝ) := by exact_mod_cast hlow
        have h1 : Real.exp ((m : ℝ) / 4) ≤ Real.exp ((1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos (-(1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ)))]
      · have hhigh_r : (3 : ℝ) * (m : ℝ) < (4 : ℝ) * (wt y : ℝ) := by exact_mod_cast hhigh
        have h1 : Real.exp ((m : ℝ) / 4) ≤
            Real.exp (-(1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos ((1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ)))]
    · rw [mul_zero]
      positivity
  have havg := avg_mono hpt
  rw [avg_const_mul, avg_add, avg_exp_sum_sgn (1 / 2 : ℝ), avg_exp_sum_sgn (-(1 / 2 : ℝ))] at havg
  have hsym : (Real.exp (-(1 / 2 : ℝ)) + Real.exp (-(-(1 / 2 : ℝ)))) / 2 =
      (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 := by
    rw [neg_neg, add_comm]
  rw [hsym] at havg
  have hpow : ((Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2) ^ m ≤
      Real.exp ((m : ℝ) / 8) := by
    calc ((Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2) ^ m
        ≤ Real.exp (1 / 8 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) cosh_half_le_exp_eighth m
      _ = Real.exp ((m : ℝ) * (1 / 8 : ℝ)) := (Real.exp_nat_mul (1 / 8 : ℝ) m).symm
      _ = Real.exp ((m : ℝ) / 8) := by ring_nf
  have hle : Real.exp ((m : ℝ) / 4) *
      avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0) ≤
      2 * Real.exp ((m : ℝ) / 8) := by linarith
  have hpos : 0 < Real.exp ((m : ℝ) / 4) := Real.exp_pos _
  rw [← le_div_iff₀' hpos] at hle
  calc avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)
      ≤ 2 * Real.exp ((m : ℝ) / 8) / Real.exp ((m : ℝ) / 4) := hle
    _ = 2 * (Real.exp ((m : ℝ) / 8) / Real.exp ((m : ℝ) / 4)) := by ring
    _ = 2 * Real.exp (-(m : ℝ) / 8) := by
        rw [← Real.exp_sub]; congr 2; ring

/-! ### Part 5: Binomial Counting, Middle-Weight Repair, and Block Decomposition -/

private lemma card_wt_eq (m w : ℕ) :
    (Finset.univ.filter (fun y : Fin m → Bool => wt y = w)).card = Nat.choose m w := by
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun y => Finset.univ.filter (fun i : Fin m => y i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun y => by funext i; cases hy : y i <;> simp [hy]
      right_inv := fun S => by ext i; simp }
  have h1 : (Finset.univ.filter (fun y : Fin m → Bool => wt y = w)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard w).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
      change (e (e.symm S)).card = w
      rw [e.apply_symm_apply]
      exact hS.2
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_wt_except_eq {m : ℕ} (p₀ : Fin m) (u : ℕ) :
    (Finset.univ.filter (fun y : Fin m → Bool =>
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = u)).card =
      2 * Nat.choose (m - 1) u := by
  let e : (Fin m → Bool) ≃ (Bool × Finset {q : Fin m // q ≠ p₀}) :=
    { toFun := fun y => (y p₀, Finset.univ.filter (fun q : {q : Fin m // q ≠ p₀} => y q.1 = true))
      invFun := fun ⟨b, S⟩ q =>
        if hq : q = p₀ then b else decide (⟨q, hq⟩ ∈ S)
      left_inv := fun y => by
        funext q
        by_cases hq : q = p₀
        · subst hq; simp
        · simp only [hq, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          cases y q <;> rfl
      right_inv := fun ⟨b, S⟩ => by
        ext
        · simp
        · rename_i q
          simp [q.2] }
  have hcard_eq : ∀ y : Fin m → Bool,
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = (e y).2.card := by
    intro y
    refine Finset.card_bij (fun q hq => ⟨q, Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1⟩)
      ?_ ?_ ?_
    · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    · intro q₁ _ q₂ _ h; exact congrArg Subtype.val h
    · intro q hq
      exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp hq).2⟩, Subtype.ext rfl⟩
  have hbij : (Finset.univ.filter (fun y : Fin m → Bool =>
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = u)).card =
      ((Finset.univ : Finset Bool) ×ˢ
        ((Finset.univ : Finset {q : Fin m // q ≠ p₀}).powersetCard u)).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨Finset.mem_univ _, Finset.subset_univ _,
        (hcard_eq y).symm.trans (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powersetCard] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      rw [hcard_eq, e.apply_symm_apply]
      exact hp.2.2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powersetCard,
    Finset.card_univ]
  have hc : Fintype.card {q : Fin m // q ≠ p₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hc]

private lemma add_one_mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [Nat.choose]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      nlinarith

private lemma choose_mul_sub_eq (m u : ℕ) (hu : u < m) :
    (m - u) * Nat.choose m u = m * Nat.choose (m - 1) u := by
  cases m with
  | zero => omega
  | succ m' =>
    have hu' : u ≤ m' := Nat.lt_succ_iff.mp hu
    have h1 := add_one_mul_choose_succ m' (m' - u)
    have h3 : Nat.choose m' (m' - u) = Nat.choose m' u := Nat.choose_symm hu'
    have h4 : m' - u + 1 = m' + 1 - u := by omega
    have h5 : Nat.choose (m' + 1) (m' - u + 1) = Nat.choose (m' + 1) u := by
      rw [h4]; exact Nat.choose_symm (by omega)
    rw [h3, h5, h4] at h1
    simpa using h1

private lemma choose_mid_le_four_left {m u : ℕ} (hu : u < m) (hmid : isMid m u) :
    Nat.choose m u ≤ 4 * Nat.choose (m - 1) u := by
  have hmul := choose_mul_sub_eq m u hu
  have h1 : m ≤ 4 * (m - u) := by unfold isMid at hmid; omega
  have h2 : (m - u) * Nat.choose m u ≤ (m - u) * (4 * Nat.choose (m - 1) u) := by
    calc (m - u) * Nat.choose m u
        = m * Nat.choose (m - 1) u := hmul
      _ ≤ (4 * (m - u)) * Nat.choose (m - 1) u := Nat.mul_le_mul_right _ h1
      _ = (m - u) * (4 * Nat.choose (m - 1) u) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

private lemma choose_mid_le_four_right {m u : ℕ} (hu : u < m) (hmid : isMid m (u + 1)) :
    Nat.choose m (u + 1) ≤ 4 * Nat.choose (m - 1) u := by
  cases m with
  | zero => omega
  | succ m' =>
    have hmul : (u + 1) * Nat.choose (m' + 1) (u + 1) = (m' + 1) * Nat.choose m' u :=
      add_one_mul_choose_succ m' u
    have h1 : m' + 1 ≤ 4 * (u + 1) := by unfold isMid at hmid; omega
    have h2 : (u + 1) * Nat.choose (m' + 1) (u + 1) ≤ (u + 1) * (4 * Nat.choose m' u) := by
      calc (u + 1) * Nat.choose (m' + 1) (u + 1)
          = (m' + 1) * Nat.choose m' u := hmul
        _ ≤ (4 * (u + 1)) * Nat.choose m' u := Nat.mul_le_mul_right _ h1
        _ = (u + 1) * (4 * Nat.choose m' u) := by ring
    simpa using Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos u)

private lemma exists_perm_of_wt_except {m : ℕ} (p p₀ : Fin m) (y y' : Fin m → Bool)
    (heq : ((Finset.univ.erase p).filter (fun q => y q = true)).card =
      ((Finset.univ.erase p₀).filter (fun q => y' q = true)).card) :
    ∃ τ : Equiv.Perm (Fin m), τ p = p₀ ∧ ∀ q : Fin m, q ≠ p → y' (τ q) = y q := by
  let T₁ := (Finset.univ.erase p).filter (fun q => y q = true)
  let T₂ := (Finset.univ.erase p₀).filter (fun q => y' q = true)
  let F₁ := (Finset.univ.erase p).filter (fun q => y q = false)
  let F₂ := (Finset.univ.erase p₀).filter (fun q => y' q = false)
  have hF : F₁.card = F₂.card := by
    have h1 : T₁.card + F₁.card = (Finset.univ.erase p).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q
        cases h : y q <;> simp [T₁, F₁, h]
      · rw [Finset.disjoint_left]; intro q h1 h2; simp [T₁, F₁] at h1 h2; rw [h1.2] at h2; cases h2.2
    have h2 : T₂.card + F₂.card = (Finset.univ.erase p₀).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q
        cases h : y' q <;> simp [T₂, F₂, h]
      · rw [Finset.disjoint_left]; intro q h1 h2; simp [T₂, F₂] at h1 h2; rw [h1.2] at h2; cases h2.2
    have he1 : (Finset.univ.erase p).card = (Finset.univ.erase p₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_erase_of_mem (Finset.mem_univ p₀)]
    have hT : T₁.card = T₂.card := heq
    omega
  let cls₁ : Fin m → Fin 3 := fun q => if q = p then 0 else if y q = true then 1 else 2
  let cls₂ : Fin m → Fin 3 := fun q => if q = p₀ then 0 else if y' q = true then 1 else 2
  have hcard : ∀ c : Fin 3,
      Fintype.card {q : Fin m // cls₁ q = c} = Fintype.card {q : Fin m // cls₂ q = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    fin_cases c
    · change (Finset.univ.filter (fun q : Fin m => cls₁ q = 0)).card =
          (Finset.univ.filter (fun q : Fin m => cls₂ q = 0)).card
      have h1 : Finset.univ.filter (fun q : Fin m => cls₁ q = 0) = {p} := by
        ext q; by_cases h : q = p <;> simp [cls₁, h]
        split_ifs <;> decide
      have h2 : Finset.univ.filter (fun q : Fin m => cls₂ q = 0) = {p₀} := by
        ext q; by_cases h : q = p₀ <;> simp [cls₂, h]
        split_ifs <;> decide
      rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
    · change (Finset.univ.filter (fun q : Fin m => cls₁ q = 1)).card =
          (Finset.univ.filter (fun q : Fin m => cls₂ q = 1)).card
      have h1 : Finset.univ.filter (fun q : Fin m => cls₁ q = 1) = T₁ := by
        ext q; by_cases h : q = p
        · simp [cls₁, T₁, h]
        · cases hy : y q <;> simp [cls₁, T₁, h, hy]
      have h2 : Finset.univ.filter (fun q : Fin m => cls₂ q = 1) = T₂ := by
        ext q; by_cases h : q = p₀
        · simp [cls₂, T₂, h]
        · cases hy : y' q <;> simp [cls₂, T₂, h, hy]
      rw [h1, h2, heq]
    · change (Finset.univ.filter (fun q : Fin m => cls₁ q = 2)).card =
          (Finset.univ.filter (fun q : Fin m => cls₂ q = 2)).card
      have h1 : Finset.univ.filter (fun q : Fin m => cls₁ q = 2) = F₁ := by
        ext q; by_cases h : q = p
        · simp [cls₁, F₁, h]
        · cases hy : y q <;> simp [cls₁, F₁, h, hy]
      have h2 : Finset.univ.filter (fun q : Fin m => cls₂ q = 2) = F₂ := by
        ext q; by_cases h : q = p₀
        · simp [cls₂, F₂, h]
        · cases hy : y' q <;> simp [cls₂, F₂, h, hy]
      rw [h1, h2, hF]
  let e := Equiv.sigmaCongrRight fun c : Fin 3 => Fintype.equivOfCardEq (hcard c)
  let τ : Equiv.Perm (Fin m) :=
    ((Equiv.sigmaFiberEquiv cls₁).symm.trans e).trans (Equiv.sigmaFiberEquiv cls₂)
  have hcls : ∀ q : Fin m, cls₂ (τ q) = cls₁ q := by
    intro q
    have hmem : cls₂ (τ q) = (e ((Equiv.sigmaFiberEquiv cls₁).symm q)).1 :=
      (e ((Equiv.sigmaFiberEquiv cls₁).symm q)).2.2
    have hfst : (e ((Equiv.sigmaFiberEquiv cls₁).symm q)).1 = cls₁ q := by
      simp [e, Equiv.sigmaFiberEquiv]
    exact hmem.trans hfst
  refine ⟨τ, ?_, ?_⟩
  · have hp := hcls p
    simp only [cls₁, ↓reduceIte] at hp
    by_contra hne
    simp only [cls₂, hne, ↓reduceIte] at hp
    split_ifs at hp <;> exact absurd hp (by decide)
  · intro q hq
    have hq' := hcls q
    have hτne : τ q ≠ p₀ := by
      intro h0
      rw [h0] at hq'
      simp only [cls₂, ↓reduceIte, cls₁, hq] at hq'
      split_ifs at hq' <;> exact absurd hq' (by decide)
    simp only [cls₁, cls₂, hq, hτne, ↓reduceIte] at hq'
    cases hy : y q <;> cases hy' : y' (τ q) <;> simp_all

private lemma exists_vec_wt_except {m : ℕ} (p₀ : Fin m) {u : ℕ} (hu : u < m) :
    ∃ y : Fin m → Bool, ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = u := by
  have hle : u ≤ (Finset.univ.erase p₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨fun q => decide (q ∈ S), ?_⟩
  have hfilt : (Finset.univ.erase p₀).filter (fun q => decide (q ∈ S) = true) = S := by
    ext q
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
  rw [hfilt, hScard]

private lemma middle_union_prob_le_four_cube {m : ℕ} (hm : 0 < m)
    (v : Fin m → (Fin m → Bool) → ℝ) (T : ℝ)
    (hsym : ∀ (p q : Fin m) (y y' : Fin m → Bool),
      ((Finset.univ.erase p).filter (fun r => y r = true)).card =
      ((Finset.univ.erase q).filter (fun r => y' r = true)).card →
      v p y = v q y') :
    let p₀ : Fin m := ⟨0, hm⟩
    avg (fun y : Fin m → Bool =>
        if isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y| then (1 : ℝ) else 0) ≤
      4 * avg (fun y : Fin m → Bool => if T < |v p₀ y| then (1 : ℝ) else 0) := by
  intro p₀
  have hA : ∀ u : ℕ, ∃ val : ℝ, u < m →
      ∀ (p : Fin m) (y : Fin m → Bool),
        ((Finset.univ.erase p).filter (fun q => y q = true)).card = u → v p y = val := by
    intro u
    by_cases hu : u < m
    · obtain ⟨y₀, hy₀⟩ := exists_vec_wt_except p₀ hu
      exact ⟨v p₀ y₀, fun _ p y hy => hsym p p₀ y y₀ (hy.trans hy₀.symm)⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose A hA using hA
  have hval_false : ∀ (y : Fin m → Bool) (p : Fin m), y p = false →
      wt y < m ∧ v p y = A (wt y) := by
    intro y p hp
    have hnot : p ∉ Finset.univ.filter (fun q : Fin m => y q = true) := by simp [hp]
    have hlt : wt y < m := by
      have hss : Finset.univ.filter (fun q : Fin m => y q = true) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => hnot (heq.symm ▸ Finset.mem_univ p)⟩
      simpa [wt] using Finset.card_lt_card hss
    have heq : (Finset.univ.erase p).filter (fun q => y q = true) =
        Finset.univ.filter (fun q => y q = true) := by
      ext q
      by_cases hqp : q = p
      · subst hqp; simp [hp]
      · simp [hqp]
    exact ⟨hlt, hA (wt y) hlt p y (by rw [heq]; rfl)⟩
  have hval_true : ∀ (y : Fin m → Bool) (p : Fin m), y p = true →
      0 < wt y ∧ wt y - 1 < m ∧ v p y = A (wt y - 1) := by
    intro y p hp
    have hmem : p ∈ Finset.univ.filter (fun q : Fin m => y q = true) := by simp [hp]
    have hpos : 0 < wt y := Finset.card_pos.mpr ⟨p, hmem⟩
    have hle : wt y ≤ m := by
      calc wt y ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    have hlt : wt y - 1 < m := by omega
    have heq : ((Finset.univ.erase p).filter (fun q => y q = true)).card = wt y - 1 := by
      have hfilt : (Finset.univ.erase p).filter (fun q => y q = true) =
          (Finset.univ.filter (fun q => y q = true)).erase p := by
        ext q; simp [and_comm]
      rw [hfilt, Finset.card_erase_of_mem hmem]
      rfl
    exact ⟨hpos, hlt, hA (wt y - 1) hlt p y heq⟩
  unfold avg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hpt : ∀ y : Fin m → Bool,
      (if isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y| then (1 : ℝ) else 0) ≤
      (if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) +
      (if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) := by
    intro y
    by_cases h1 : isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y|
    · rw [if_pos h1]
      by_cases h2 : isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)|
      · rw [if_pos h2]
        have h3 : (0 : ℝ) ≤ if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · rw [if_neg h2, zero_add]
        by_cases h3 : isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)|
        · rw [if_pos h3]
        · exfalso
          rcases h1 with ⟨hmid, p, hp⟩
          cases hyp : y p
          · obtain ⟨hlt, hvp⟩ := hval_false y p hyp
            rw [hvp] at hp
            exact h2 ⟨hmid, hlt, hp⟩
          · obtain ⟨hpos, _, hvp⟩ := hval_true y p hyp
            rw [hvp] at hp
            exact h3 ⟨hmid, hpos, hp⟩
    · rw [if_neg h1]
      have h2 : (0 : ℝ) ≤ if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then 1 else 0 := by
        split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then 1 else 0 := by
        split_ifs <;> norm_num
      linarith
  have hsum_le :
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y| then (1 : ℝ) else 0) ≤
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) +
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => hpt y
  have hwt_mem : ∀ y : Fin m → Bool, wt y ∈ Finset.range (m + 1) := by
    intro y
    rw [Finset.mem_range]
    have hle : wt y ≤ m := by
      calc wt y ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    omega
  have hsum1 :
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range m,
        if isMid m u ∧ T < |A u| then (Nat.choose m u : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := wt)
      (fun y _ => hwt_mem y)]
    rw [Finset.sum_range_succ]
    have hlast :
        (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = m),
          if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hwm := (Finset.mem_filter.mp hy).2
      simp [hwm]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u < m := Finset.mem_range.mp hu
    have hcongr :
        (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u),
          if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u),
          if isMid m u ∧ T < |A u| then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => by
        rw [(Finset.mem_filter.mp hy).2]; simp [hum]
    rw [hcongr, Finset.sum_const, card_wt_eq, nsmul_eq_mul]
    split_ifs <;> ring
  have hsum2 :
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range m,
        if isMid m (u + 1) ∧ T < |A u| then (Nat.choose m (u + 1) : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := wt)
      (fun y _ => hwt_mem y)]
    rw [Finset.sum_range_succ']
    have hzero :
        (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = 0),
          if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hw0 := (Finset.mem_filter.mp hy).2
      simp [hw0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcongr :
        (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u + 1),
          if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u + 1),
          if isMid m (u + 1) ∧ T < |A u| then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => by
        rw [(Finset.mem_filter.mp hy).2]; simp
    rw [hcongr, Finset.sum_const, card_wt_eq, nsmul_eq_mul]
    split_ifs <;> ring
  have hrhs_eq :
      4 * (∑ y : Fin m → Bool, if T < |v p₀ y| then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range m,
        if T < |A u| then (8 : ℝ) * (Nat.choose (m - 1) u : ℝ) else 0 := by
    let wtEx : (Fin m → Bool) → ℕ := fun y =>
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card
    have hmem : ∀ y : Fin m → Bool, wtEx y ∈ Finset.range m := by
      intro y
      rw [Finset.mem_range]
      have hle : wtEx y ≤ (Finset.univ.erase p₀).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin] at hle
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range m) (g := wtEx) (fun y _ => hmem y),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u < m := Finset.mem_range.mp hu
    have hcongr :
        (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wtEx y = u),
          if T < |v p₀ y| then (1 : ℝ) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Bool => wtEx y = u),
          if T < |A u| then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => by
        rw [hA u hum p₀ y (Finset.mem_filter.mp hy).2]
    rw [hcongr, Finset.sum_const, card_wt_except_eq p₀ u, nsmul_eq_mul]
    push_cast
    split_ifs <;> ring
  rw [hsum1, hsum2, ← Finset.sum_add_distrib] at hsum_le
  rw [hrhs_eq]
  refine le_trans hsum_le (Finset.sum_le_sum fun u hu => ?_)
  have hum : u < m := Finset.mem_range.mp hu
  by_cases hAu : T < |A u|
  · rw [if_pos hAu]
    have h1 : (if isMid m u ∧ T < |A u| then (Nat.choose m u : ℝ) else 0) ≤
        4 * (Nat.choose (m - 1) u : ℝ) := by
      split_ifs with h
      · exact_mod_cast choose_mid_le_four_left hum h.1
      · positivity
    have h2 : (if isMid m (u + 1) ∧ T < |A u| then (Nat.choose m (u + 1) : ℝ) else 0) ≤
        4 * (Nat.choose (m - 1) u : ℝ) := by
      split_ifs with h
      · exact_mod_cast choose_mid_le_four_right hum h.1
      · positivity
    linarith
  · simp [hAu]

/-! ### Part 6: Dyadic Aspect-Ratio Shells and Block-Shell `L¹` Bounds -/

private def degB {n k : ℕ} (blk : Fin n → Fin k) (b : Fin k) (S : Finset (Fin n)) : ℕ :=
  (S.filter (fun i => blk i = b)).card

private def blockSet {n k : ℕ} (blk : Fin n → Fin k) (b : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => blk i = b)

private def inShell (m r d : ℕ) : Prop :=
  1 ≤ d ∧ d < m ∧ 2 ^ r * d ≤ m ∧ m < 2 ^ (r + 1) * d

private instance (m r d : ℕ) : Decidable (inShell m r d) := by
  unfold inShell; infer_instance

private noncomputable def shellCr (r : ℕ) : ℝ :=
  if r = 0 then 2 * Real.log 2 else 1 + ((r : ℝ) + 1) * Real.log 2

private noncomputable def shellMr (r : ℕ) : ℝ :=
  if r ≤ 6 then shellCr r / 4
  else (201 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r

private lemma shellCr_pos (r : ℕ) : 0 < shellCr r := by
  unfold shellCr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  split_ifs <;> positivity

private lemma shellMr_pos (r : ℕ) : 0 < shellMr r := by
  unfold shellMr
  have hcr := shellCr_pos r
  split_ifs <;> positivity

private lemma choose_le_exp_mul_div_pow (m d : ℕ) (hd : 1 ≤ d) :
    (Nat.choose m d : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
  have hdesc_eq : (m.descFactorial d : ℝ) = (d.factorial : ℝ) * (Nat.choose m d : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m d
  have hdesc_le : (m.descFactorial d : ℝ) ≤ (m : ℝ) ^ d := by
    exact_mod_cast Nat.descFactorial_le_pow m d
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hch_le : (Nat.choose m d : ℝ) ≤ (m : ℝ) ^ d / (d.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    linarith
  have hexp_ge : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1)
    have hterm : (d : ℝ) ^ d / (d.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (d + 1), (d : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (d : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    exact le_trans hterm hsum
  have hrew : (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d =
      Real.exp (d : ℝ) * ((m : ℝ) ^ d / (d : ℝ) ^ d) := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, mul_div_assoc]
  rw [hrew]
  calc (Nat.choose m d : ℝ)
      ≤ (m : ℝ) ^ d / (d.factorial : ℝ) := hch_le
    _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) * ((m : ℝ) ^ d / (d : ℝ) ^ d) := by
        have hdp : (d : ℝ) ^ d ≠ 0 := by positivity
        field_simp [hdp, ne_of_gt hfac_pos]
    _ ≤ Real.exp (d : ℝ) * ((m : ℝ) ^ d / (d : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_right hexp_ge (by positivity)

private lemma log_choose_le_shellCr_mul {m r d : ℕ} (hs : inShell m r d) :
    Real.log (Nat.choose m d : ℝ) ≤ shellCr r * (d : ℝ) := by
  obtain ⟨hd1, hdm, hlo, hhi⟩ := hs
  have hch_pos : (0 : ℝ) < (Nat.choose m d : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt hdm)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  by_cases hr0 : r = 0
  · subst hr0
    unfold shellCr
    rw [if_pos rfl]
    have hle_two : (Nat.choose m d : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : Nat.choose m d ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose m i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rw [Nat.sum_range_choose] at hnat
      exact_mod_cast hnat
    have hlog : Real.log (Nat.choose m d : ℝ) ≤ (m : ℝ) * Real.log 2 := by
      calc Real.log (Nat.choose m d : ℝ)
          ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hch_pos hle_two
        _ = (m : ℝ) * Real.log 2 := Real.log_pow 2 m
    have hm_lt : (m : ℝ) ≤ 2 * (d : ℝ) := by
      have : m ≤ 2 * d := by omega
      exact_mod_cast this
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  · unfold shellCr
    rw [if_neg hr0]
    have hm_div : (m : ℝ) / (d : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      rw [div_le_iff₀ hd_pos]
      exact_mod_cast le_of_lt hhi
    have hpow_le : (Nat.choose m d : ℝ) ≤ (Real.exp 1 * (2 : ℝ) ^ (r + 1)) ^ d := by
      calc (Nat.choose m d : ℝ)
          ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := choose_le_exp_mul_div_pow m d hd1
        _ = (Real.exp 1 * ((m : ℝ) / (d : ℝ))) ^ d := by ring_nf
        _ ≤ (Real.exp 1 * (2 : ℝ) ^ (r + 1)) ^ d :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm_div (by positivity)) d
    calc Real.log (Nat.choose m d : ℝ)
        ≤ Real.log ((Real.exp 1 * (2 : ℝ) ^ (r + 1)) ^ d) := Real.log_le_log hch_pos hpow_le
      _ = (d : ℝ) * Real.log (Real.exp 1 * (2 : ℝ) ^ (r + 1)) := Real.log_pow _ d
      _ = (d : ℝ) * (Real.log (Real.exp 1) + Real.log ((2 : ℝ) ^ (r + 1))) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity)]
      _ = (1 + ((r : ℝ) + 1) * Real.log 2) * (d : ℝ) := by
          rw [Real.log_exp, Real.log_pow]; push_cast; ring

private lemma tail_decay_factor_le {m r : ℕ} (hr : 7 ≤ r) (hm : 2 ^ r ≤ m) :
    (3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16)) ≤
      (1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ r := by
  have hlog3 : Real.log 3 ≤ 6 / 5 := by
    have he6 : (3 : ℝ) ^ 5 < Real.exp 6 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at hpow
      norm_num at hpow ⊢
      linarith
    have hlog := Real.log_lt_log (by positivity) he6
    rw [Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    linarith
  have h2r_ge : (128 : ℝ) ≤ (2 : ℝ) ^ r := by
    have hnat : 2 ^ 7 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have : (128 : ℕ) ≤ 2 ^ r := by simpa using hnat
    exact_mod_cast this
  have h3_le : (3 : ℝ) ^ (m / 2 ^ r) ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) := by
    have hdiv : ((m / 2 ^ r : ℕ) : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ r := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self m (2 ^ r)
    calc (3 : ℝ) ^ (m / 2 ^ r)
        = Real.exp (Real.log ((3 : ℝ) ^ (m / 2 ^ r))) := (Real.exp_log (by positivity)).symm
      _ = Real.exp (((m / 2 ^ r : ℕ) : ℝ) * Real.log 3) := by rw [Real.log_pow]
      _ ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg (by norm_num)))
  have hexp_comb :
      Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) * Real.exp (-(m : ℝ) / 16) ≤
        Real.exp (-((2 : ℝ) ^ r / 20)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcoef : (Real.log 3) / (2 : ℝ) ^ r ≤ (6 / 5 : ℝ) / 128 := by
      calc Real.log 3 / (2 : ℝ) ^ r
          ≤ (6 / 5 : ℝ) / (2 : ℝ) ^ r := div_le_div_of_nonneg_right hlog3 (by positivity)
        _ ≤ (6 / 5 : ℝ) / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2r_ge
    have hm_r : (2 : ℝ) ^ r ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hstep : ((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3 = (m : ℝ) * (Real.log 3 / (2 : ℝ) ^ r) := by
      ring
    rw [hstep]
    nlinarith
  have hlin : ∀ k : ℕ, 7 ≤ k → (64 / 10 : ℝ) + ((k - 7 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k / 20 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h1 : (2 : ℝ) ^ (7 + (j + 1)) / 20 = 2 * ((2 : ℝ) ^ (7 + j) / 20) := by
        rw [← add_assoc, pow_succ]; ring
      have h2 : (7 + (j + 1) - 7 : ℕ) = (7 + j - 7 : ℕ) + 1 := by omega
      rw [h1, h2]
      push_cast
      linarith [ih (by omega)]
  have hbase : Real.sqrt 2 * Real.exp (-(64 / 10 : ℝ)) ≤
      (1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ 7 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he6 : (387 : ℝ) < Real.exp 6 := by
      have hpow : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at hpow
      norm_num at hpow ⊢
      linarith
    have he04 : (14 / 10 : ℝ) ≤ Real.exp (4 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (4 / 10 : ℝ)]
    have he64 : (400 : ℝ) ≤ Real.exp (64 / 10 : ℝ) := by
      have hsplit : Real.exp (64 / 10 : ℝ) = Real.exp 6 * Real.exp (4 / 10 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]
      nlinarith
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpow7 : Real.sqrt 2 * Real.sqrt 2 ^ 7 = 16 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc Real.sqrt 2 * Real.sqrt 2 ^ 7
          = (Real.sqrt 2 ^ 2) ^ 4 := by ring
        _ = 2 ^ 4 := by rw [h2]
        _ = 16 := by norm_num
    rw [Real.exp_neg, div_pow, one_pow]
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    calc Real.sqrt 2
        = (1 / 25 : ℝ) * (1 / Real.sqrt 2 ^ 7) * (25 * (Real.sqrt 2 * Real.sqrt 2 ^ 7)) := by
          field_simp [ne_of_gt hsq2_pos]
      _ = (1 / 25 : ℝ) * (1 / Real.sqrt 2 ^ 7) * 400 := by rw [hpow7]; ring
      _ ≤ (1 / 25 : ℝ) * (1 / Real.sqrt 2 ^ 7) * Real.exp (64 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left he64 (by positivity)
  have hstep_exp : Real.exp (-((r - 7 : ℕ) : ℝ)) ≤ (1 / Real.sqrt 2) ^ (r - 7) := by
    have he_ge : Real.sqrt 2 ≤ Real.exp 1 := by
      have hsq2_le : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith [Real.exp_one_gt_d9]
    have hinv : Real.exp (-1 : ℝ) ≤ 1 / Real.sqrt 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) he_ge
    calc Real.exp (-((r - 7 : ℕ) : ℝ))
        = Real.exp (-1 : ℝ) ^ (r - 7) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / Real.sqrt 2) ^ (r - 7) := pow_le_pow_left₀ (by positivity) hinv (r - 7)
  have hsplit_r : (1 / Real.sqrt 2) ^ r = (1 / Real.sqrt 2) ^ 7 * (1 / Real.sqrt 2) ^ (r - 7) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  calc (3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))
      ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_right h3_le (by positivity)
    _ = Real.sqrt 2 * (Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) * Real.exp (-(m : ℝ) / 16)) := by
        ring
    _ ≤ Real.sqrt 2 * Real.exp (-((2 : ℝ) ^ r / 20)) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    _ ≤ Real.sqrt 2 * Real.exp (-((64 / 10 : ℝ) + ((r - 7 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hlin r hr))) (by positivity)
    _ = (Real.sqrt 2 * Real.exp (-(64 / 10 : ℝ))) * Real.exp (-((r - 7 : ℕ) : ℝ)) := by
        rw [neg_add, Real.exp_add]; ring
    _ ≤ ((1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ 7) * (1 / Real.sqrt 2) ^ (r - 7) :=
        mul_le_mul hbase hstep_exp (by positivity) (by positivity)
    _ = (1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ r := by rw [hsplit_r]; ring

private lemma block_shell_l1_bound {n k : ℕ} (blk : Fin n → Fin k) (f : (Fin n → Bool) → Bool)
    (hsym : ∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x)
    (b : Fin k) (r : ℕ) (T : ℝ) (hT : 0 < T) :
    let B := blockSet blk b
    let m := B.card
    let shellSets := Finset.univ.filter (fun S : Finset (Fin n) => inShell m r (degB blk b S))
    let coeff : Finset (Fin n) → ℝ := fun S =>
      if S ∈ shellSets then fourier f S * Real.log (Nat.choose m (degB blk b S) : ℝ) else 0
    let a : Fin n → (Fin n → Bool) → ℝ := fun j x =>
      ∑ S ∈ shellSets.filter (fun S => j ∈ S),
        (coeff S / (degB blk b S : ℝ)) * chi (S.erase j) x
    let g : (Fin n → Bool) → ℝ := fun x =>
      ∑ j ∈ B, sgn (x j) * phiClip T (a j x)
    let W : ℝ := ∑ S ∈ shellSets, fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)
    avg (fun x => |g x|) ≤ (shellMr r / T) * W := by
  intro B m shellSets coeff a g W
  have hW_nn : 0 ≤ W := by
    refine Finset.sum_nonneg fun S hS => ?_
    have hs := (Finset.mem_filter.mp hS).2
    have hch : (1 : ℝ) ≤ (Nat.choose m (degB blk b S) : ℝ) := by
      exact_mod_cast Nat.choose_pos (le_of_lt hs.2.1)
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hch)
  have hsum_a_sq : ∑ j ∈ B, avg (fun x => a j x ^ 2) ≤ shellCr r * W := by
    have ha_l2 : ∀ j ∈ B, avg (fun x => a j x ^ 2) =
        ∑ S ∈ shellSets.filter (fun S => j ∈ S),
          (coeff S / (degB blk b S : ℝ)) ^ 2 := by
      intro j _
      let c_j : Finset (Fin n) → ℝ := fun U =>
        if j ∉ U ∧ insert j U ∈ shellSets then
          coeff (insert j U) / (degB blk b (insert j U) : ℝ)
        else 0
      have ha_eq : ∀ x, a j x = ∑ U : Finset (Fin n), c_j U * chi U x := by
        intro x
        dsimp only [a, c_j]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun U _ => insert j U) ?_ ?_ ?_ ?_
        · intro U hU
          have h := (Finset.mem_filter.mp hU).2
          exact Finset.mem_filter.mpr ⟨h.2, Finset.mem_insert_self j U⟩
        · intro U₁ hU₁ U₂ hU₂ heq
          have h1 := (Finset.mem_filter.mp hU₁).2.1
          have h2 := (Finset.mem_filter.mp hU₂).2.1
          ext i
          have hi := Finset.ext_iff.mp heq i
          by_cases hij : i = j
          · subst hij; simp [h1, h2]
          · simpa [Finset.mem_insert, hij] using hi
        · intro S hS
          have h := Finset.mem_filter.mp hS
          refine ⟨S.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.notMem_erase j S, by rw [Finset.insert_erase h.2]; exact h.1⟩,
            Finset.insert_erase h.2⟩
        · intro U hU
          have h := (Finset.mem_filter.mp hU).2
          rw [Finset.erase_insert h.1]
      simp_rw [ha_eq]
      rw [avg_linear_comb_sq]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun U : Finset (Fin n) =>
        j ∉ U ∧ insert j U ∈ shellSets)))]
      · refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
        · intro S hS
          have h := Finset.mem_filter.mp hS
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S,
            by rw [Finset.insert_erase h.2]; exact h.1⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have hj₁ := (Finset.mem_filter.mp hS₁).2
          have hj₂ := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
        · intro U hU
          have h := (Finset.mem_filter.mp hU).2
          exact ⟨insert j U, Finset.mem_filter.mpr ⟨h.2, Finset.mem_insert_self j U⟩,
            Finset.erase_insert h.1⟩
        · intro S hS
          have h := Finset.mem_filter.mp hS
          have hcond : j ∉ S.erase j ∧ insert j (S.erase j) ∈ shellSets :=
            ⟨Finset.notMem_erase j S, by rw [Finset.insert_erase h.2]; exact h.1⟩
          dsimp only [c_j]
          rw [if_pos hcond, Finset.insert_erase h.2]
      · intro U _ hnot
        have : ¬ (j ∉ U ∧ insert j U ∈ shellSets) := fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        dsimp only [c_j]
        rw [if_neg this, zero_pow (by norm_num)]
    calc ∑ j ∈ B, avg (fun x => a j x ^ 2)
        = ∑ j ∈ B, ∑ S ∈ shellSets, if j ∈ S then (coeff S / (degB blk b S : ℝ)) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [ha_l2 j hj, Finset.sum_filter]
      _ = ∑ S ∈ shellSets, ∑ j ∈ B, if j ∈ S then (coeff S / (degB blk b S : ℝ)) ^ 2 else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ shellSets, (degB blk b S : ℝ) * (coeff S / (degB blk b S : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (B.filter (fun j => j ∈ S)).card = degB blk b S := by
            unfold degB; congr 1; ext i; simp [B, blockSet, and_comm]
          rw [hcard]
      _ ≤ ∑ S ∈ shellSets, shellCr r *
            (fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hs := (Finset.mem_filter.mp hS).2
          have hd_pos : (0 : ℝ) < (degB blk b S : ℝ) := by exact_mod_cast hs.1
          have hlog_le := log_choose_le_shellCr_mul hs
          have hlog_nn : 0 ≤ Real.log (Nat.choose m (degB blk b S) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.choose_pos (le_of_lt hs.2.1))
          have hrew : (degB blk b S : ℝ) * (coeff S / (degB blk b S : ℝ)) ^ 2 =
              fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ) *
                (Real.log (Nat.choose m (degB blk b S) : ℝ) / (degB blk b S : ℝ)) := by
            dsimp only [coeff]
            rw [if_pos hS]
            field_simp [ne_of_gt hd_pos]
          rw [hrew]
          have hdiv_le : Real.log (Nat.choose m (degB blk b S) : ℝ) / (degB blk b S : ℝ) ≤
              shellCr r := (div_le_iff₀ hd_pos).mpr hlog_le
          calc fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ) *
                (Real.log (Nat.choose m (degB blk b S) : ℝ) / (degB blk b S : ℝ))
              ≤ fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ) * shellCr r :=
                mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (sq_nonneg _) hlog_nn)
            _ = shellCr r * (fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)) := by
                ring
      _ = shellCr r * W := by rw [← Finset.mul_sum]
  have hnocanc : avg (fun x => |g x|) ≤ (shellCr r / (4 * T)) * W := by
    have hpt : ∀ x : Fin n → Bool, |g x| ≤ ∑ j ∈ B, a j x ^ 2 / (4 * T) := fun x =>
      calc |g x|
          ≤ ∑ j ∈ B, |sgn (x j) * phiClip T (a j x)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ B, |phiClip T (a j x)| :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_sgn, one_mul]
        _ ≤ ∑ j ∈ B, a j x ^ 2 / (4 * T) :=
            Finset.sum_le_sum fun j _ => abs_phiClip_le_sq_div hT (a j x)
    calc avg (fun x => |g x|)
        ≤ avg (fun x => ∑ j ∈ B, (1 / (4 * T)) * a j x ^ 2) := by
          refine avg_mono fun x => ?_
          simpa only [one_div_mul_eq_div] using hpt x
      _ = (1 / (4 * T)) * ∑ j ∈ B, avg (fun x => a j x ^ 2) := by
          rw [avg_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => avg_const_mul _ _
      _ ≤ (1 / (4 * T)) * (shellCr r * W) :=
          mul_le_mul_of_nonneg_left hsum_a_sq (by positivity)
      _ = (shellCr r / (4 * T)) * W := by ring
  by_cases hr6 : r ≤ 6
  · unfold shellMr
    rw [if_pos hr6]
    calc avg (fun x => |g x|)
        ≤ (shellCr r / (4 * T)) * W := hnocanc
      _ = (shellCr r / 4 / T) * W := by ring
  · push Not at hr6
    have hr7 : 7 ≤ r := hr6
    unfold shellMr
    rw [if_neg (by omega : ¬ r ≤ 6)]
    by_cases hm2r : 2 ^ r ≤ m
    · have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hm2r
      have hB_ne : B.Nonempty := Finset.card_pos.mp hm_pos
      let Bc := Finset.univ \ B
      let m' := Bc.card
      let eB : Fin m ≃ {i : Fin n // i ∈ B} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let eBc : Fin m' ≃ {i : Fin n // i ∈ Bc} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let eSplit : Fin m ⊕ Fin m' ≃ Fin n :=
        { toFun := Sum.elim (fun p => (eB p : Fin n)) (fun q => (eBc q : Fin n))
          invFun := fun i =>
            if hi : i ∈ B then Sum.inl (eB.symm ⟨i, hi⟩)
            else Sum.inr (eBc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
          left_inv := fun s => by
            cases s with
            | inl p => simp [(eB p).2]
            | inr q =>
              have hnot : (eBc q : Fin n) ∉ B := (Finset.mem_sdiff.mp (eBc q).2).2
              simp [hnot]
          right_inv := fun i => by
            by_cases hi : i ∈ B
            · simp [hi]
            · simp [hi] }
      let eCube : ((Fin m → Bool) × (Fin m' → Bool)) ≃ (Fin n → Bool) :=
        { toFun := fun p i => Sum.elim p.1 p.2 (eSplit.symm i)
          invFun := fun x =>
            (fun p => x (eSplit (Sum.inl p)), fun q => x (eSplit (Sum.inr q)))
          left_inv := fun ⟨y, z⟩ => by ext p <;> simp
          right_inv := fun x => by
            funext i
            dsimp only
            cases hs : eSplit.symm i with
            | inl p =>
              dsimp only [Sum.elim]
              rw [← hs, eSplit.apply_symm_apply]
            | inr q =>
              dsimp only [Sum.elim]
              rw [← hs, eSplit.apply_symm_apply] }
      have hmm' : m + m' = n := by
        have hdisj : Disjoint B Bc := Finset.disjoint_sdiff
        have hun : B ∪ Bc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
        have h := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin] at h
        exact h.symm
      have havg_split : ∀ F : (Fin n → Bool) → ℝ,
          avg F = avg (fun z : Fin m' → Bool => avg (fun y : Fin m → Bool => F (eCube (y, z)))) := by
        intro F
        unfold avg
        rw [← Equiv.sum_comp eCube F, Fintype.sum_prod_type_right]
        rw [← Finset.sum_div, div_div, ← pow_add, hmm']
      let wtB : (Fin n → Bool) → ℕ := fun x => (B.filter (fun i => x i = true)).card
      have hwtB_cube : ∀ y z, wtB (eCube (y, z)) = wt y := by
        intro y z
        dsimp only [wtB, wt]
        symm
        refine Finset.card_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_
        · intro p hp
          have hmem := (eB p).2
          have heq : eCube (y, z) (eB p : Fin n) = y p := by
            change Sum.elim y z (eSplit.symm (eSplit (Sum.inl p))) = y p
            simp
          exact Finset.mem_filter.mpr ⟨hmem, heq.trans (Finset.mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
        · intro i hi
          obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
          refine ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          have heq : eCube (y, z) i = y (eB.symm ⟨i, hiB⟩) := by
            change Sum.elim y z (eSplit.symm i) = y (eB.symm ⟨i, hiB⟩)
            simp [eSplit, hiB]
          exact heq.symm.trans hit
      have ha_indep : ∀ j ∈ B, ∀ x c, a j (Function.update x j c) = a j x := by
        intro j _ x c
        dsimp only [a]
        exact Finset.sum_congr rfl fun S _ => by rw [chi_erase_indep]
      have ha_curl : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ x, discDeriv j (a i) x = discDeriv i (a j) x := by
        intro i _ j _ hij x
        dsimp only [a]
        rw [discDeriv_sum, discDeriv_sum]
        have h1 : ∀ S ∈ shellSets.filter (fun S => i ∈ S),
            discDeriv j (fun y => (coeff S / (degB blk b S : ℝ)) * chi (S.erase i) y) x =
            if j ∈ S then (coeff S / (degB blk b S : ℝ)) * chi ((S.erase i).erase j) x else 0 := by
          intro S _
          rw [discDeriv_const_mul, discDeriv_chi]
          have hmem : j ∈ S.erase i ↔ j ∈ S := Finset.mem_erase.trans (and_iff_right hij.symm)
          by_cases hj : j ∈ S
          · rw [if_pos (hmem.mpr hj), if_pos hj]
          · rw [if_neg (fun h => hj (hmem.mp h)), if_neg hj, mul_zero]
        have h2 : ∀ S ∈ shellSets.filter (fun S => j ∈ S),
            discDeriv i (fun y => (coeff S / (degB blk b S : ℝ)) * chi (S.erase j) y) x =
            if i ∈ S then (coeff S / (degB blk b S : ℝ)) * chi ((S.erase j).erase i) x else 0 := by
          intro S _
          rw [discDeriv_const_mul, discDeriv_chi]
          have hmem : i ∈ S.erase j ↔ i ∈ S := Finset.mem_erase.trans (and_iff_right hij)
          by_cases hi : i ∈ S
          · rw [if_pos (hmem.mpr hi), if_pos hi]
          · rw [if_neg (fun h => hi (hmem.mp h)), if_neg hi, mul_zero]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
          ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter]
        refine Finset.sum_congr ?_ fun S _ => ?_
        · ext S; dsimp only [shellSets]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        · rw [Finset.erase_right_comm]
      let ψ : (Fin n → Bool) → ℝ := fun x => ∑ S : Finset (Fin n), coeff S * chi S x
      have hψ_eq : ∀ x, ∑ j ∈ B, sgn (x j) * a j x = ψ x := by
        intro x
        dsimp only [a, ψ]
        simp_rw [Finset.mul_sum]
        have h1 : ∀ j ∈ B,
            ∑ S ∈ shellSets.filter (fun S => j ∈ S),
              sgn (x j) * ((coeff S / (degB blk b S : ℝ)) * chi (S.erase j) x) =
            ∑ S ∈ shellSets, if j ∈ S then (coeff S / (degB blk b S : ℝ)) * chi S x else 0 := by
          intro j _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hjS := (Finset.mem_filter.mp hS).2
          have hchi : sgn (x j) * chi (S.erase j) x = chi S x := by
            unfold chi; exact Finset.mul_prod_erase S (fun i => sgn (x i)) hjS
          calc sgn (x j) * ((coeff S / (degB blk b S : ℝ)) * chi (S.erase j) x)
              = (coeff S / (degB blk b S : ℝ)) * (sgn (x j) * chi (S.erase j) x) := by ring
            _ = (coeff S / (degB blk b S : ℝ)) * chi S x := by rw [hchi]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have h2 : ∑ S ∈ shellSets,
              ∑ j ∈ B, (if j ∈ S then (coeff S / (degB blk b S : ℝ)) * chi S x else 0) =
            ∑ S ∈ shellSets, coeff S * chi S x := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (B.filter (fun j => j ∈ S)).card = degB blk b S := by
            congr 1; ext i; simp [B, blockSet, and_comm]
          have hd_pos : (0 : ℝ) < (degB blk b S : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hS).2.1
          rw [hcard]
          field_simp [ne_of_gt hd_pos]
        rw [h2]
        exact Finset.sum_subset (Finset.subset_univ shellSets) fun S _ hnot => by
          dsimp only [coeff]; rw [if_neg hnot, zero_mul]
      have hg_l2 : avg (fun x => g x ^ 2) ≤ shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W := by
        have hcontr := nonlinear_hodge_l2_contraction B a T (le_of_lt hT) ha_indep ha_curl
        simp_rw [hψ_eq] at hcontr
        have hψ_l2 : avg (fun x => ψ x ^ 2) ≤ shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W := by
          dsimp only [ψ]
          rw [avg_linear_comb_sq]
          rw [← Finset.sum_subset (Finset.subset_univ shellSets)]
          · rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun S hS => ?_
            have hs := (Finset.mem_filter.mp hS).2
            have hlog_le := log_choose_le_shellCr_mul hs
            have hlog_nn : 0 ≤ Real.log (Nat.choose m (degB blk b S) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast Nat.choose_pos (le_of_lt hs.2.1))
            have hd_le : (degB blk b S : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ r := by
              rw [le_div_iff₀ (by positivity)]
              have : degB blk b S * 2 ^ r ≤ m := by linarith [hs.2.2.1]
              exact_mod_cast this
            have hcr_nn : 0 ≤ shellCr r := le_of_lt (shellCr_pos r)
            have hlog_cap : Real.log (Nat.choose m (degB blk b S) : ℝ) ≤
                shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) :=
              le_trans hlog_le (mul_le_mul_of_nonneg_left hd_le hcr_nn)
            dsimp only [coeff]
            rw [if_pos hS]
            have hsq_eq : (fourier f S * Real.log (Nat.choose m (degB blk b S) : ℝ)) ^ 2 =
                (fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)) *
                  Real.log (Nat.choose m (degB blk b S) : ℝ) := by ring
            rw [hsq_eq]
            calc (fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)) *
                  Real.log (Nat.choose m (degB blk b S) : ℝ)
                ≤ (fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)) *
                    (shellCr r * ((m : ℝ) / (2 : ℝ) ^ r)) :=
                  mul_le_mul_of_nonneg_left hlog_cap (mul_nonneg (sq_nonneg _) hlog_nn)
              _ = shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) *
                    (fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)) := by ring
          · intro S _ hnot; dsimp only [coeff]; rw [if_neg hnot, zero_pow (by norm_num)]
        exact le_trans hcontr hψ_l2
      have ha_perm_eq : ∀ (σ : Equiv.Perm (Fin n)) (j j' : Fin n) (x x' : Fin n → Bool),
          (∀ i, blk (σ i) = blk i) → σ j = j' → (∀ i, i ≠ j → x' (σ i) = x i) →
          a j x = a j' x' := by
        intro σ j j' x x' hblk hσj hxx'
        dsimp only [a]
        have hdeg_map : ∀ S : Finset (Fin n), degB blk b (S.map σ.toEmbedding) = degB blk b S := by
          intro S
          dsimp only [degB]
          symm
          refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
          · intro i hi
            obtain ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i, hiS, rfl⟩, (hblk i).trans hib⟩
          · intro i₁ _ i₂ _ h; exact σ.injective h
          · intro i hi
            obtain ⟨hiM, hib⟩ := Finset.mem_filter.mp hi
            rcases Finset.mem_map.mp hiM with ⟨i₀, hi₀S, rfl⟩
            exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀S, (hblk i₀).symm.trans hib⟩, rfl⟩
        refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
        · intro S hS
          obtain ⟨hsh, hjS⟩ := Finset.mem_filter.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hdeg_map]; exact (Finset.mem_filter.mp hsh).2
          · exact Finset.mem_map.mpr ⟨j, hjS, hσj⟩
        · intro S₁ _ S₂ _ heq
          ext i
          have hi := Finset.ext_iff.mp heq (σ i)
          simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hi
          constructor
          · intro h; rcases hi.mp ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
          · intro h; rcases hi.mpr ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
        · intro S' hS'
          obtain ⟨hsh', hj'S'⟩ := Finset.mem_filter.mp hS'
          let S := S'.map σ.symm.toEmbedding
          have hSmap : S.map σ.toEmbedding = S' := by
            ext i; simp [S]
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
            hSmap⟩
          · rw [← hdeg_map S, hSmap]; exact (Finset.mem_filter.mp hsh').2
          · refine Finset.mem_map.mpr ⟨j', hj'S', ?_⟩
            simp [← hσj]
        · intro S hS
          obtain ⟨hsh, _⟩ := Finset.mem_filter.mp hS
          have hshM : S.map σ.toEmbedding ∈ shellSets := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hdeg_map]; exact (Finset.mem_filter.mp hsh).2
          have hf_eq : fourier f (S.map σ.toEmbedding) = fourier f S :=
            fourier_eq_of_block_perm hsym hblk fun i => by simp
          have hchi_eq : chi (S.erase j) x = chi ((S.map σ.toEmbedding).erase j') x' := by
            unfold chi
            refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
            · intro i hi
              obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
              refine Finset.mem_erase.mpr ⟨fun h => hne (σ.injective (h.trans hσj.symm)),
                Finset.mem_map.mpr ⟨i, hiS, rfl⟩⟩
            · intro i₁ _ i₂ _ h; exact σ.injective h
            · intro i' hi'
              obtain ⟨hne', hi'M⟩ := Finset.mem_erase.mp hi'
              rcases Finset.mem_map.mp hi'M with ⟨i, hiS, rfl⟩
              exact ⟨i, Finset.mem_erase.mpr ⟨fun h => hne' (h ▸ hσj), hiS⟩, rfl⟩
            · intro i hi
              rw [hxx' i (Finset.ne_of_mem_erase hi)]
          dsimp only [coeff]
          rw [if_pos hsh, if_pos hshM, hdeg_map, hf_eq, hchi_eq]
      let p₀ : Fin m := ⟨0, hm_pos⟩
      let j₀ : Fin n := (eB p₀ : Fin n)
      have hj₀B : j₀ ∈ B := (eB p₀).2
      have hsym_avg : ∀ j ∈ B, avg (fun x => a j x ^ 2) = avg (fun x => a j₀ x ^ 2) ∧
          avg (fun x => a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) =
          avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
        intro j hj
        let σ := Equiv.swap j j₀
        have hblkσ : ∀ i, blk (σ i) = blk i := by
          intro i
          have hjb : blk j = b := (Finset.mem_filter.mp hj).2
          have hj₀b : blk j₀ = b := (Finset.mem_filter.mp hj₀B).2
          by_cases h1 : i = j
          · subst h1; simp [σ, hjb, hj₀b]
          · by_cases h2 : i = j₀
            · subst h2; simp [σ, hjb, hj₀b]
            · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hwtσ : ∀ x, wtB (x ∘ σ) = wtB x := by
          intro x
          dsimp only [wtB]
          refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
          · intro i hi
            obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hblkσ i).trans (Finset.mem_filter.mp hiB).2⟩, hit⟩
          · intro i₁ _ i₂ _ h; exact σ.injective h
          · intro i hi
            obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
            refine ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hblkσ i).trans (Finset.mem_filter.mp hiB).2⟩, ?_⟩, by simp [σ]⟩
            simpa [σ] using hit
        let eSwap : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun x => x ∘ σ
            invFun := fun x => x ∘ σ
            left_inv := fun x => by funext i; simp [σ]
            right_inv := fun x => by funext i; simp [σ] }
        have ha_eq : ∀ x, a j (x ∘ σ) = a j₀ x := fun x =>
          ha_perm_eq σ j j₀ (x ∘ σ) x hblkσ (Equiv.swap_apply_left j j₀) fun i _ => rfl
        constructor
        · unfold avg
          rw [← Equiv.sum_comp eSwap]
          congr 1
          exact Finset.sum_congr rfl fun x _ => by
            change a j (x ∘ σ) ^ 2 = a j₀ x ^ 2
            rw [ha_eq x]
        · unfold avg
          rw [← Equiv.sum_comp eSwap]
          congr 1
          exact Finset.sum_congr rfl fun x _ => by
            change a j (x ∘ σ) ^ 2 * (if isTail m (wtB (x ∘ σ)) then (1 : ℝ) else 0) =
              a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)
            rw [ha_eq x, hwtσ x]
      have hm_a0_sq : (m : ℝ) * avg (fun x => a j₀ x ^ 2) ≤ shellCr r * W := by
        have hsum_eq : ∑ j ∈ B, avg (fun x => a j x ^ 2) = (m : ℝ) * avg (fun x => a j₀ x ^ 2) := by
          calc ∑ j ∈ B, avg (fun x => a j x ^ 2)
              = ∑ _j ∈ B, avg (fun x => a j₀ x ^ 2) :=
                Finset.sum_congr rfl fun j hj => (hsym_avg j hj).1
            _ = (m : ℝ) * avg (fun x => a j₀ x ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        linarith
      have hmid_prob :
          avg (fun x => if isMid m (wtB x) ∧ ∃ j ∈ B, T < |a j x| then (1 : ℝ) else 0) ≤
            4 * avg (fun x => if T < |a j₀ x| then (1 : ℝ) else 0) := by
        rw [havg_split, havg_split, ← avg_const_mul]
        refine avg_mono fun z => ?_
        have hrew : (fun y : Fin m → Bool =>
            if isMid m (wtB (eCube (y, z))) ∧ ∃ j ∈ B, T < |a j (eCube (y, z))| then (1 : ℝ) else 0) =
            fun y : Fin m → Bool =>
              if isMid m (wt y) ∧ ∃ p : Fin m, T < |a (eB p : Fin n) (eCube (y, z))| then (1 : ℝ) else 0 := by
          funext y
          rw [hwtB_cube y z]
          have hex : (∃ j ∈ B, T < |a j (eCube (y, z))|) ↔
              ∃ p : Fin m, T < |a (eB p : Fin n) (eCube (y, z))| := by
            constructor
            · rintro ⟨j, hjB, hj⟩; exact ⟨eB.symm ⟨j, hjB⟩, by simpa using hj⟩
            · rintro ⟨p, hp⟩; exact ⟨(eB p : Fin n), (eB p).2, hp⟩
          simp [hex]
        rw [hrew]
        refine middle_union_prob_le_four_cube hm_pos (fun p y => a (eB p : Fin n) (eCube (y, z))) T ?_
        intro p q y y' hwt_eq
        obtain ⟨τ, hτpq, hτy⟩ := exists_perm_of_wt_except p q y y' hwt_eq
        let σ : Equiv.Perm (Fin n) :=
          (eSplit.symm.trans (Equiv.sumCongr τ (Equiv.refl (Fin m')))).trans eSplit
        have hblkσ : ∀ i, blk (σ i) = blk i := by
          intro i
          by_cases hi : i ∈ B
          · have h1 : σ i = (eB (τ (eB.symm ⟨i, hi⟩)) : Fin n) := by simp [σ, eSplit, hi]
            rw [h1]
            exact ((Finset.mem_filter.mp (eB _).2).2).trans ((Finset.mem_filter.mp hi).2).symm
          · have h1 : σ i = i := by simp [σ, eSplit, hi]
            rw [h1]
        have hσj : σ (eB p : Fin n) = (eB q : Fin n) := by
          have hp : (eB p : Fin n) ∈ B := (eB p).2
          simp [σ, eSplit, hp, hτpq]
        have hxx' : ∀ i, i ≠ (eB p : Fin n) → eCube (y', z) (σ i) = eCube (y, z) i := by
          intro i hi
          by_cases hiB : i ∈ B
          · let p' := eB.symm ⟨i, hiB⟩
            have hp'ne : p' ≠ p := fun h => hi (by
              have := congrArg (fun u => (eB u : Fin n)) h; simpa [p'] using this)
            have h1 : eSplit.symm (σ i) = Sum.inl (τ p') := by simp [σ, eSplit, hiB, p']
            have h2 : eSplit.symm i = Sum.inl p' := by simp [eSplit, hiB, p']
            change Sum.elim y' z (eSplit.symm (σ i)) = Sum.elim y z (eSplit.symm i)
            rw [h1, h2]
            exact hτy p' hp'ne
          · have h1 : σ i = i := by simp [σ, eSplit, hiB]
            have h2 : eSplit.symm i = Sum.inr (eBc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩⟩) := by
              simp [eSplit, hiB]
            change Sum.elim y' z (eSplit.symm (σ i)) = Sum.elim y z (eSplit.symm i)
            rw [h1, h2]
            rfl
        exact ha_perm_eq σ (eB p : Fin n) (eB q : Fin n) (eCube (y, z)) (eCube (y', z))
          hblkσ hσj hxx'
      have hmid_bound :
          avg (fun x => |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0)) ≤
            (2 * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W := by
        let E : (Fin n → Bool) → ℝ := fun x =>
          if isMid m (wtB x) ∧ ∃ j ∈ B, T < |a j x| then (1 : ℝ) else 0
        have hpt : ∀ x, |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0) = |g x| * E x := by
          intro x
          by_cases hm_x : isMid m (wtB x)
          · by_cases hex : ∃ j ∈ B, T < |a j x|
            · simp [E, hm_x, hex]
            · push Not at hex
              have hg0 : g x = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hphi0 : phiClip T (a j x) = 0 := by
                  by_contra hne
                  exact not_lt.mpr (hex j hj) (lt_abs_of_phiClip_ne_zero (le_of_lt hT) hne)
                rw [hphi0, mul_zero]
              simp [E, hm_x, hg0]
          · simp [E, hm_x]
        simp_rw [hpt]
        have hcs := avg_mul_le_sqrt (fun x => |g x|) E
        have hE_sq : (fun x => E x ^ 2) = E := by
          funext x; dsimp only [E]; split_ifs <;> norm_num
        have hg_abs_sq : (fun x => |g x| ^ 2) = fun x => g x ^ 2 := by
          funext x; exact sq_abs (g x)
        rw [hg_abs_sq, hE_sq] at hcs
        have hmarkov : avg (fun x => if T < |a j₀ x| then (1 : ℝ) else 0) ≤
            avg (fun x => a j₀ x ^ 2) / T ^ 2 := by
          have h1 : avg (fun x => (1 / T ^ 2) * a j₀ x ^ 2) = avg (fun x => a j₀ x ^ 2) / T ^ 2 := by
            rw [avg_const_mul, one_div_mul_eq_div]
          rw [← h1]
          refine avg_mono fun x => ?_
          split_ifs with hlt
          · rw [one_div_mul_eq_div, one_le_div (by positivity)]
            exact sq_le_sq.mpr (by rw [abs_of_pos hT]; exact le_of_lt hlt)
          · positivity
        have hE_le : avg E ≤ 4 * shellCr r * W / ((m : ℝ) * T ^ 2) := by
          have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
          have ha0_le : avg (fun x => a j₀ x ^ 2) ≤ shellCr r * W / (m : ℝ) :=
            (le_div_iff₀' hm_r_pos).mpr hm_a0_sq
          calc avg E
              ≤ 4 * avg (fun x => if T < |a j₀ x| then (1 : ℝ) else 0) := hmid_prob
            _ ≤ 4 * (avg (fun x => a j₀ x ^ 2) / T ^ 2) :=
                mul_le_mul_of_nonneg_left hmarkov (by norm_num)
            _ ≤ 4 * ((shellCr r * W / (m : ℝ)) / T ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha0_le (by positivity))
                  (by norm_num)
            _ = 4 * shellCr r * W / ((m : ℝ) * T ^ 2) := by ring
        have hcr_nn : 0 ≤ shellCr r := le_of_lt (shellCr_pos r)
        have hprod_eq :
            (shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W) * (4 * shellCr r * W / ((m : ℝ) * T ^ 2)) =
            (2 * shellCr r * (1 / Real.sqrt 2) ^ r / T * W) ^ 2 := by
          have hm_r_ne : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm_pos
          have hsq2_pow : ((1 / Real.sqrt 2) ^ r) ^ 2 = 1 / (2 : ℝ) ^ r := by
            rw [← pow_mul, mul_comm r 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num),
              one_div_pow]
          calc (shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W) *
                (4 * shellCr r * W / ((m : ℝ) * T ^ 2))
              = 4 * shellCr r ^ 2 * W ^ 2 * (1 / (2 : ℝ) ^ r) / T ^ 2 := by
                field_simp [hm_r_ne, ne_of_gt hT]
            _ = 4 * shellCr r ^ 2 * W ^ 2 * ((1 / Real.sqrt 2) ^ r) ^ 2 / T ^ 2 := by
                rw [hsq2_pow]
            _ = (2 * shellCr r * (1 / Real.sqrt 2) ^ r / T * W) ^ 2 := by ring
        calc avg (fun x => |g x| * E x)
            ≤ Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg E) := hcs
          _ ≤ Real.sqrt (shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W) *
              Real.sqrt (4 * shellCr r * W / ((m : ℝ) * T ^ 2)) :=
              mul_le_mul (Real.sqrt_le_sqrt hg_l2) (Real.sqrt_le_sqrt hE_le)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt ((shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W) *
                (4 * shellCr r * W / ((m : ℝ) * T ^ 2))) :=
              (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt ((2 * shellCr r * (1 / Real.sqrt 2) ^ r / T * W) ^ 2) := by
              rw [hprod_eq]
          _ = (2 * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W :=
              Real.sqrt_sq (by positivity)
      have htail_bound :
          avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)) ≤
            ((1 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W := by
        have hstep1 :
            avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)) ≤
            ((m : ℝ) / (4 * T)) *
              avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
          have hpt : ∀ x,
              |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0) ≤
              ∑ j ∈ B, (1 / (4 * T)) * (a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
            intro x
            have hind_nn : (0 : ℝ) ≤ if isTail m (wtB x) then 1 else 0 := by split_ifs <;> norm_num
            have hg_le : |g x| ≤ ∑ j ∈ B, a j x ^ 2 / (4 * T) :=
              calc |g x|
                  ≤ ∑ j ∈ B, |sgn (x j) * phiClip T (a j x)| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j ∈ B, |phiClip T (a j x)| :=
                    Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_sgn, one_mul]
                _ ≤ ∑ j ∈ B, a j x ^ 2 / (4 * T) :=
                    Finset.sum_le_sum fun j _ => abs_phiClip_le_sq_div hT (a j x)
            calc |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)
                ≤ (∑ j ∈ B, a j x ^ 2 / (4 * T)) * (if isTail m (wtB x) then (1 : ℝ) else 0) :=
                  mul_le_mul_of_nonneg_right hg_le hind_nn
              _ = ∑ j ∈ B, (1 / (4 * T)) *
                    (a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun j _ => by ring
          calc avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0))
              ≤ avg (fun x => ∑ j ∈ B, (1 / (4 * T)) *
                  (a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0))) := avg_mono hpt
            _ = (1 / (4 * T)) * ∑ j ∈ B,
                  avg (fun x => a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
                rw [avg_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => avg_const_mul _ _
            _ = (1 / (4 * T)) * ∑ _j ∈ B,
                  avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
                congr 1; exact Finset.sum_congr rfl fun j hj => (hsym_avg j hj).2
            _ = ((m : ℝ) / (4 * T)) *
                  avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hslice_deg : ∀ (z : Fin m' → Bool) (U : Finset (Fin m)),
            m / 2 ^ r < U.card → fhat (fun y : Fin m → Bool => a j₀ (eCube (y, z))) U = 0 := by
          intro z U hU
          have hchi_split : ∀ (S : Finset (Fin n)) (y : Fin m → Bool),
              chi S (eCube (y, z)) =
                chi (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S)) y *
                chi (Finset.univ.filter (fun q : Fin m' => (eBc q : Fin n) ∈ S)) z := by
            intro S y
            have hdisj : Disjoint (S ∩ B) (S ∩ Bc) :=
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff
            have hun : (S ∩ B) ∪ (S ∩ Bc) = S := by
              ext i
              by_cases hi : i ∈ B <;> simp [Bc, hi]
            unfold chi
            conv_lhs => rw [← hun]
            rw [Finset.prod_union hdisj]
            congr 1
            · symm
              refine Finset.prod_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_ ?_
              · intro p hp
                exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eB p).2⟩
              · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
              · intro i hi
                obtain ⟨hiS, hiB⟩ := Finset.mem_inter.mp hi
                exact ⟨eB.symm ⟨i, hiB⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
              · intro p _
                change sgn (y p) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inl p))))
                simp
            · symm
              refine Finset.prod_bij (fun q _ => (eBc q : Fin n)) ?_ ?_ ?_ ?_
              · intro q hq
                exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hq).2, (eBc q).2⟩
              · intro q₁ _ q₂ _ h; exact eBc.injective (Subtype.ext h)
              · intro i hi
                obtain ⟨hiS, hiBc⟩ := Finset.mem_inter.mp hi
                exact ⟨eBc.symm ⟨i, hiBc⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
              · intro q _
                change sgn (z q) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inr q))))
                simp
          unfold fhat
          have hexp : (fun y : Fin m → Bool => a j₀ (eCube (y, z)) * chi U y) =
              fun y : Fin m → Bool =>
                ∑ S ∈ shellSets.filter (fun S => j₀ ∈ S),
                  ((coeff S / (degB blk b S : ℝ)) *
                    chi (Finset.univ.filter (fun q : Fin m' => (eBc q : Fin n) ∈ S.erase j₀)) z) *
                  (chi (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀)) y *
                    chi U y) := by
            funext y
            dsimp only [a]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [hchi_split (S.erase j₀) y]
            ring
          rw [hexp, avg_sum]
          refine Finset.sum_eq_zero fun S hS => ?_
          rw [avg_const_mul, avg_chi_mul]
          have hsh := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
          have hcard_le : (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀)).card ≤
              degB blk b S := by
            have h1 : (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀)).card ≤
                (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S)).card :=
              Finset.card_le_card fun p hp =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).2⟩
            have h2 : (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S)).card = degB blk b S := by
              dsimp only [degB]
              refine Finset.card_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_
              · intro p hp
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,
                  (Finset.mem_filter.mp (eB p).2).2⟩
              · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
              · intro i hi
                obtain ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
                have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib⟩
                exact ⟨eB.symm ⟨i, hiB⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
            omega
          have hd_le_div : degB blk b S ≤ m / 2 ^ r :=
            Nat.le_div_iff_mul_le (by positivity) |>.mpr (by linarith [hsh.2.2.1])
          have hne : Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀) ≠ U := by
            intro heq; rw [heq] at hcard_le; omega
          rw [if_neg hne, mul_zero]
        have hstep2 :
            avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) ≤
            ((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) *
              avg (fun x => a j₀ x ^ 2) := by
          rw [havg_split, havg_split (fun x => a j₀ x ^ 2), ← avg_const_mul]
          refine avg_mono fun z => ?_
          have hrew : (fun y : Fin m → Bool =>
              a j₀ (eCube (y, z)) ^ 2 * (if isTail m (wtB (eCube (y, z))) then (1 : ℝ) else 0)) =
              fun y : Fin m → Bool =>
                a j₀ (eCube (y, z)) ^ 2 * (if isTail m (wt y) then (1 : ℝ) else 0) := by
            funext y; rw [hwtB_cube y z]
          rw [hrew]
          have hcs := avg_mul_le_sqrt (fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 2)
            (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)
          have hpow4 : (fun y : Fin m → Bool => (a j₀ (eCube (y, z)) ^ 2) ^ 2) =
              fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 4 := by funext y; ring
          have hind_sq : (fun y : Fin m → Bool => (if isTail m (wt y) then (1 : ℝ) else 0) ^ 2) =
              fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0 := by
            funext y; split_ifs <;> norm_num
          rw [hpow4, hind_sq] at hcs
          have hbon := bonami_4_2_deg_le (fun y : Fin m → Bool => a j₀ (eCube (y, z))) (hslice_deg z)
          have hhoef : Real.sqrt (avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)) ≤
              Real.sqrt 2 * Real.exp (-(m : ℝ) / 16) := by
            have h1 := Real.sqrt_le_sqrt (hoeffding_tail_prob_le m)
            have hexp_sq : Real.exp (-(m : ℝ) / 8) = Real.exp (-(m : ℝ) / 16) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [hexp_sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at h1
            exact h1
          calc avg (fun y : Fin m → Bool =>
                a j₀ (eCube (y, z)) ^ 2 * (if isTail m (wt y) then (1 : ℝ) else 0))
              ≤ Real.sqrt (avg (fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 4)) *
                Real.sqrt (avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)) := hcs
            _ ≤ ((3 : ℝ) ^ (m / 2 ^ r) * avg (fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 2)) *
                (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16)) :=
                mul_le_mul hbon hhoef (Real.sqrt_nonneg _)
                  (mul_nonneg (by positivity) (avg_nonneg fun _ => sq_nonneg _))
            _ = ((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) *
                avg (fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 2) := by ring
        have hdec := tail_decay_factor_le hr7 hm2r
        calc avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0))
            ≤ ((m : ℝ) / (4 * T)) *
                (((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) *
                  avg (fun x => a j₀ x ^ 2)) :=
              le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
          _ = ((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) / (4 * T) *
                ((m : ℝ) * avg (fun x => a j₀ x ^ 2)) := by ring
          _ ≤ ((1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ r) / (4 * T) * (shellCr r * W) :=
              mul_le_mul (div_le_div_of_nonneg_right hdec (by positivity)) hm_a0_sq
                (mul_nonneg (Nat.cast_nonneg m) (avg_nonneg fun _ => sq_nonneg _)) (by positivity)
          _ = ((1 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W := by ring
      have hsplit_g : avg (fun x => |g x|) =
          avg (fun x => |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0)) +
          avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
        rw [← avg_add]
        refine congrArg avg (funext fun x => ?_)
        by_cases hm_x : isMid m (wtB x)
        · have ht_x : ¬ isTail m (wtB x) := fun h => (not_isMid_iff_isTail m (wtB x)).mpr h hm_x
          simp [hm_x, ht_x]
        · have ht_x : isTail m (wtB x) := (not_isMid_iff_isTail m (wtB x)).mp hm_x
          simp [hm_x, ht_x]
      rw [hsplit_g]
      calc avg (fun x => |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0)) +
            avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0))
          ≤ (2 * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W +
            ((1 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W :=
            add_le_add hmid_bound htail_bound
        _ = (201 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r / T * W := by ring
    · have hempty : shellSets = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        have hs := (Finset.mem_filter.mp hS).2
        have h1 : 2 ^ r * 1 ≤ 2 ^ r * degB blk b S := Nat.mul_le_mul_left _ hs.1
        have h2 : 2 ^ r ≤ m := le_trans (by simpa using h1) hs.2.2.1
        exact hm2r h2
      have hg0 : ∀ x, g x = 0 := by
        intro x
        refine Finset.sum_eq_zero fun j _ => ?_
        have ha0 : a j x = 0 := by dsimp only [a]; rw [hempty]; simp
        have hp0 : phiClip T 0 = 0 := by
          unfold phiClip clip
          rw [min_eq_right (le_of_lt hT), max_eq_right (by linarith), sub_self]
        rw [ha0, hp0, mul_zero]
      have hW0 : W = 0 := by dsimp only [W]; rw [hempty]; simp
      simp_rw [hg0, abs_zero]
      rw [avg_const 0, hW0, mul_zero]

/-! ### Part 7: Explicit Universal Constant `4 * ∑ M_r ≤ 70 * ln 2` -/

private lemma geom_arith_sum_le (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (K : ℕ) :
    ∑ j ∈ Finset.range K, (a + b * (j : ℝ)) * q ^ j ≤
      a / (1 - q) + b * q / (1 - q) ^ 2 := by
  have h1q : 1 - q ≠ 0 := by linarith
  have hexact : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, (a + b * (j : ℝ)) * q ^ j =
        (a / (1 - q) + b * q / (1 - q) ^ 2) -
        ((a + b * (m : ℝ)) / (1 - q) + b * q / (1 - q) ^ 2) * q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      field_simp [h1q]
      ring
  rw [hexact K]
  have hrem : 0 ≤ ((a + b * (K : ℝ)) / (1 - q) + b * q / (1 - q) ^ 2) * q ^ K := by
    have h1q_pos : 0 < 1 - q := by linarith
    positivity
  linarith

private lemma sum_shellMr_le (n : ℕ) :
    4 * ∑ r ∈ Finset.range (n + 1), shellMr r ≤ 70 * Real.log 2 := by
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_gt : (1.414 : ℝ) < Real.sqrt 2 := by nlinarith
  have hsq2_lt : Real.sqrt 2 < 1.415 := by nlinarith
  have hsplit_le : ∑ r ∈ Finset.range (n + 1), shellMr r ≤
      (∑ r ∈ Finset.range 7, shellMr r) +
      (∑ j ∈ Finset.range (n + 1), shellMr (7 + j)) := by
    have hsub : Finset.range (n + 1) ⊆ Finset.range 7 ∪ (Finset.range (n + 1)).image (7 + ·) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_image]
      by_cases h7 : r < 7
      · exact Or.inl h7
      · exact Or.inr ⟨r - 7, Finset.mem_range.mpr (by omega), by omega⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => le_of_lt (shellMr_pos r))
    have h2 : ∑ r ∈ Finset.range 7 ∪ (Finset.range (n + 1)).image (7 + ·), shellMr r ≤
        (∑ r ∈ Finset.range 7, shellMr r) +
        (∑ r ∈ (Finset.range (n + 1)).image (7 + ·), shellMr r) := by
      have hu := Finset.sum_union_inter (s₁ := Finset.range 7)
        (s₂ := (Finset.range (n + 1)).image (7 + ·)) (f := shellMr)
      have hi : 0 ≤ ∑ r ∈ Finset.range 7 ∩ (Finset.range (n + 1)).image (7 + ·), shellMr r :=
        Finset.sum_nonneg fun r _ => le_of_lt (shellMr_pos r)
      linarith
    have h3 : ∑ r ∈ (Finset.range (n + 1)).image (7 + ·), shellMr r =
        ∑ j ∈ Finset.range (n + 1), shellMr (7 + j) :=
      Finset.sum_image (fun a _ b _ h => by omega)
    linarith
  have hhead : ∑ r ∈ Finset.range 7, shellMr r = (6 + 29 * Real.log 2) / 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, shellMr, shellCr]
    norm_num
    ring
  have htail : ∑ j ∈ Finset.range (n + 1), shellMr (7 + j) ≤
      (201 / 100 : ℝ) * (1 / (8 * Real.sqrt 2)) *
        ((1 + 8 * Real.log 2) * (2 + Real.sqrt 2) + Real.log 2 * (4 + 3 * Real.sqrt 2)) := by
    set q := 1 / Real.sqrt 2
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      dsimp only [q]; rw [div_lt_one hsq2_pos]; linarith
    have hterm : ∀ j : ℕ, shellMr (7 + j) =
        ((201 / 100 : ℝ) * (1 / (8 * Real.sqrt 2))) *
          (((1 + 8 * Real.log 2) + Real.log 2 * (j : ℝ)) * q ^ j) := by
      intro j
      unfold shellMr shellCr
      rw [if_neg (by omega : ¬ 7 + j ≤ 6), if_neg (by omega : 7 + j ≠ 0)]
      have hq7 : q ^ 7 = 1 / (8 * Real.sqrt 2) := by
        dsimp only [q]
        rw [div_pow, one_pow]
        have h7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
          calc Real.sqrt 2 ^ 7 = (Real.sqrt 2 ^ 2) ^ 3 * Real.sqrt 2 := by ring
            _ = 2 ^ 3 * Real.sqrt 2 := by rw [hsq2_sq]
            _ = 8 * Real.sqrt 2 := by norm_num
        rw [h7]
      have hpow : (1 / Real.sqrt 2) ^ (7 + j) = (1 / (8 * Real.sqrt 2)) * q ^ j := by
        rw [pow_add, ← hq7]
      rw [hpow]
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hga := geom_arith_sum_le (1 + 8 * Real.log 2) (Real.log 2) q
      (by linarith) (by linarith) hq0 hq1 (n + 1)
    have h1mq : 1 / (1 - q) = 2 + Real.sqrt 2 := by
      dsimp only [q]
      have hne : Real.sqrt 2 - 1 ≠ 0 := by linarith
      have h1q : 1 - 1 / Real.sqrt 2 ≠ 0 := by linarith
      field_simp [ne_of_gt hsq2_pos, h1q]
      nlinarith [hsq2_sq]
    have hqmq : q / (1 - q) ^ 2 = 4 + 3 * Real.sqrt 2 := by
      have h1q : 1 - q ≠ 0 := by linarith
      rw [div_eq_iff (pow_ne_zero 2 h1q)]
      have hq_sq : q ^ 2 = 1 / 2 := by
        dsimp only [q]; rw [div_pow, one_pow, hsq2_sq]
      have hsq2_eq : Real.sqrt 2 = 2 * q := by
        dsimp only [q]
        field_simp [ne_of_gt hsq2_pos]
        linarith [hsq2_sq]
      rw [hsq2_eq]
      nlinarith [hq_sq]
    have hsimp : (1 + 8 * Real.log 2) / (1 - q) + Real.log 2 * q / (1 - q) ^ 2 =
        (1 + 8 * Real.log 2) * (2 + Real.sqrt 2) + Real.log 2 * (4 + 3 * Real.sqrt 2) := by
      calc (1 + 8 * Real.log 2) / (1 - q) + Real.log 2 * q / (1 - q) ^ 2
          = (1 + 8 * Real.log 2) * (1 / (1 - q)) + Real.log 2 * (q / (1 - q) ^ 2) := by ring
        _ = (1 + 8 * Real.log 2) * (2 + Real.sqrt 2) + Real.log 2 * (4 + 3 * Real.sqrt 2) := by
            rw [h1mq, hqmq]
    rw [hsimp] at hga
    exact mul_le_mul_of_nonneg_left hga (by positivity)
  have htail_num :
      (201 / 100 : ℝ) * (1 / (8 * Real.sqrt 2)) *
        ((1 + 8 * Real.log 2) * (2 + Real.sqrt 2) + Real.log 2 * (4 + 3 * Real.sqrt 2)) ≤ 5 := by
    have hnum : (1 + 8 * Real.log 2) * (2 + Real.sqrt 2) +
        Real.log 2 * (4 + 3 * Real.sqrt 2) ≤ 28.1 := by
      nlinarith
    have hden : (11.312 : ℝ) ≤ 8 * Real.sqrt 2 := by linarith
    have hfac : (201 / 100 : ℝ) * (1 / (8 * Real.sqrt 2)) ≤ (201 / 100 : ℝ) / 11.312 := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    have hnum_nn : 0 ≤ (1 + 8 * Real.log 2) * (2 + Real.sqrt 2) +
        Real.log 2 * (4 + 3 * Real.sqrt 2) := by nlinarith
    calc (201 / 100 : ℝ) * (1 / (8 * Real.sqrt 2)) *
          ((1 + 8 * Real.log 2) * (2 + Real.sqrt 2) + Real.log 2 * (4 + 3 * Real.sqrt 2))
        ≤ ((201 / 100 : ℝ) / 11.312) * 28.1 :=
          mul_le_mul hfac hnum hnum_nn (by norm_num)
      _ ≤ 5 := by norm_num
  linarith

/-! ### Part 8: Orbit Cardinality Product Formula and Final Closure -/

private lemma orbSets_card_eq_prod_choose {n k : ℕ} (blk : Fin n → Fin k)
    (d : Fin k → Fin (n + 1)) :
    (Finset.univ.filter (fun S : Finset (Fin n) =>
        ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ))).card =
      ∏ b : Fin k, Nat.choose (blockSet blk b).card (d b : ℕ) := by
  let O := Finset.univ.filter (fun S : Finset (Fin n) =>
    ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ))
  let F : Fin k → Type := fun b => {T : Finset (Fin n) // T ∈ (blockSet blk b).powersetCard (d b : ℕ)}
  let e : {S : Finset (Fin n) // S ∈ O} ≃ (∀ b : Fin k, F b) :=
    { toFun := fun ⟨S, hS⟩ b =>
        ⟨S.filter (fun i => blk i = b), by
          rw [Finset.mem_powersetCard]
          refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
            (Finset.mem_filter.mp hS).2 b⟩⟩
      invFun := fun g =>
        ⟨Finset.univ.biUnion (fun b : Fin k => (g b).1), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => ?_⟩
          have hfilt : (Finset.univ.biUnion (fun b' : Fin k => (g b').1)).filter
              (fun i => blk i = b) = (g b).1 := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨b', hb'⟩, hib⟩
              have hsub := (Finset.mem_powersetCard.mp (g b').2).1 hb'
              have hb'eq : blk i = b' := (Finset.mem_filter.mp hsub).2
              have : b' = b := hb'eq.symm.trans hib
              rwa [← this]
            · intro hi
              have hsub := (Finset.mem_powersetCard.mp (g b).2).1 hi
              exact ⟨⟨b, hi⟩, (Finset.mem_filter.mp hsub).2⟩
          rw [hfilt]
          exact (Finset.mem_powersetCard.mp (g b).2).2⟩
      left_inv := fun ⟨S, _⟩ => by
        apply Subtype.ext
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨blk i, hi, rfl⟩⟩
      right_inv := fun g => by
        funext b
        apply Subtype.ext
        ext i
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨b', hb'⟩, hib⟩
          have hsub := (Finset.mem_powersetCard.mp (g b').2).1 hb'
          have hb'eq : blk i = b' := (Finset.mem_filter.mp hsub).2
          have : b' = b := hb'eq.symm.trans hib
          rwa [← this]
        · intro hi
          have hsub := (Finset.mem_powersetCard.mp (g b).2).1 hi
          exact ⟨⟨b, hi⟩, (Finset.mem_filter.mp hsub).2⟩ }
  have h1 : O.card = Fintype.card {S : Finset (Fin n) // S ∈ O} := (Fintype.card_coe O).symm
  rw [h1, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun b _ => ?_
  dsimp only [F]
  rw [Fintype.card_coe, Finset.card_powersetCard]

private lemma exists_unique_shell {n m d : ℕ} (hm : m ≤ n) (hd1 : 1 ≤ d) (hdm : d < m) :
    ∃ r ∈ Finset.range (n + 1), inShell m r d ∧
      ∀ r' ∈ Finset.range (n + 1), inShell m r' d → r' = r := by
  let r := Nat.log 2 (m / d)
  have hq_pos : 0 < m / d := Nat.div_pos (le_of_lt hdm) (by omega)
  have h2r_le_q : 2 ^ r ≤ m / d := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
  have hq_lt : m / d < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m / d)
  have hlo : 2 ^ r * d ≤ m := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp h2r_le_q
    exact this
  have hhi : m < 2 ^ (r + 1) * d := by
    have h1 := Nat.div_add_mod m d
    have h2 : m % d < d := Nat.mod_lt m (by omega)
    have h3 : m / d + 1 ≤ 2 ^ (r + 1) := hq_lt
    have h4 : (m / d + 1) * d ≤ 2 ^ (r + 1) * d := Nat.mul_le_mul_right d h3
    nlinarith
  have hr_lt : r < n + 1 := by
    have hpow_gt : r < 2 ^ r := Nat.lt_two_pow_self
    have h2r_le_m : 2 ^ r ≤ m := le_trans (by nlinarith : 2 ^ r ≤ 2 ^ r * d) hlo
    omega
  refine ⟨r, Finset.mem_range.mpr hr_lt, ⟨hd1, hdm, hlo, hhi⟩, ?_⟩
  intro r' _ hr'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : r' + 1 ≤ r := hlt
    have hp : 2 ^ (r' + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hle
    have hmul : 2 ^ (r' + 1) * d ≤ 2 ^ r * d := Nat.mul_le_mul_right d hp
    linarith [hr'.2.2.2]
  · have hle : r + 1 ≤ r' := hgt
    have hp : 2 ^ (r + 1) ≤ 2 ^ r' := Nat.pow_le_pow_right (by norm_num) hle
    have hmul : 2 ^ (r + 1) * d ≤ 2 ^ r' * d := Nat.mul_le_mul_right d hp
    linarith [hr'.2.2.1]

theorem r12_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R12.H1 := by
  refine ⟨70, fun n k blk f hsym => ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let prof : Finset (Fin n) → (Fin k → Fin (n + 1)) := fun S b =>
    ⟨degB blk b S, by
      have hle : degB blk b S ≤ n := by
        calc degB blk b S
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega⟩
  let W_nat : ℝ := ∑ b : Fin k, ∑ S : Finset (Fin n),
    fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)
  have hlhs_eq :
      (∑ d : Fin k → Fin (n + 1),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)),
          fourier f S ^ 2) *
        Real.logb 2 ((Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ))).card : ℝ)) =
      W_nat / Real.log 2 := by
    have h1 :
        (∑ d : Fin k → Fin (n + 1),
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
              ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)),
            fourier f S ^ 2) *
          Real.logb 2 ((Finset.univ.filter (fun S : Finset (Fin n) =>
              ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ))).card : ℝ)) =
        (∑ d : Fin k → Fin (n + 1),
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => prof S = d),
            fourier f S ^ 2 *
              (∑ b : Fin k, Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ))) /
        Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hfilt :
          Finset.univ.filter (fun S : Finset (Fin n) => prof S = d) =
          Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ b : Fin k, (S.filter (fun i => blk i = b)).card = (d b : ℕ)) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h b; exact congrArg Fin.val (congrFun h b)
        · intro h; funext b; exact Fin.ext (h b)
      rw [hfilt, Real.logb, ← mul_div_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [orbSets_card_eq_prod_choose]
      have hprofS := (Finset.mem_filter.mp hS).2
      have hprod_ne : ∀ b : Fin k, (Nat.choose (blockSet blk b).card (d b : ℕ) : ℝ) ≠ 0 := by
        intro b
        have hle : (d b : ℕ) ≤ (blockSet blk b).card := by
          rw [← hprofS b]
          exact Finset.card_le_card fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hle)
      rw [Nat.cast_prod, Real.log_prod (fun b _ => hprod_ne b)]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [degB]
      rw [hprofS b]
    rw [h1]
    congr 1
    rw [Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := prof) (fun _ _ => Finset.mem_univ _)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlhs_eq, div_le_iff₀ hlog2_pos]
  let shellSets : Fin k → ℕ → Finset (Finset (Fin n)) := fun b r =>
    Finset.univ.filter (fun S : Finset (Fin n) => inShell (blockSet blk b).card r (degB blk b S))
  let W : Fin k → ℕ → ℝ := fun b r =>
    ∑ S ∈ shellSets b r,
      fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)
  have hW_sum : W_nat = ∑ b : Fin k, ∑ r ∈ Finset.range (n + 1), W b r := by
    dsimp only [W_nat, W]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hdisj : ∀ r₁ ∈ Finset.range (n + 1), ∀ r₂ ∈ Finset.range (n + 1), r₁ ≠ r₂ →
        Disjoint (shellSets b r₁) (shellSets b r₂) := by
      intro r₁ hr₁ r₂ hr₂ hne
      rw [Finset.disjoint_left]
      intro S h1 h2
      have hs1 := (Finset.mem_filter.mp h1).2
      have hs2 := (Finset.mem_filter.mp h2).2
      have hm_le : (blockSet blk b).card ≤ n := by
        calc (blockSet blk b).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      obtain ⟨r₀, _, _, huniq⟩ := exists_unique_shell hm_le hs1.1 hs1.2.1
      have e1 := huniq r₁ hr₁ hs1
      have e2 := huniq r₂ hr₂ hs2
      exact hne (e1.trans e2.symm)
    rw [← Finset.sum_biUnion hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
    have hdeg_le : degB blk b S ≤ (blockSet blk b).card :=
      Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    by_cases h0 : degB blk b S = 0
    · rw [h0, Nat.choose_zero_right, Nat.cast_one, Real.log_one, mul_zero]
    · by_cases hm : degB blk b S = (blockSet blk b).card
      · rw [hm, Nat.choose_self, Nat.cast_one, Real.log_one, mul_zero]
      · exfalso
        have hm_le : (blockSet blk b).card ≤ n := by
          calc (blockSet blk b).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        obtain ⟨r, hr_mem, hr_sh, _⟩ :=
          exists_unique_shell (d := degB blk b S) hm_le (by omega) (by omega)
        exact hnot (Finset.mem_biUnion.mpr ⟨r, hr_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_sh⟩⟩)
  let T : ℕ → ℝ := fun r => 2 * shellMr r
  have hT_pos : ∀ r, 0 < T r := fun r => mul_pos (by norm_num) (shellMr_pos r)
  let coeff : Fin k → ℕ → Finset (Fin n) → ℝ := fun b r S =>
    if S ∈ shellSets b r then
      fourier f S * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)
    else 0
  let a : Fin k → ℕ → Fin n → (Fin n → Bool) → ℝ := fun b r j x =>
    ∑ S ∈ (shellSets b r).filter (fun S => j ∈ S),
      (coeff b r S / (degB blk b S : ℝ)) * chi (S.erase j) x
  let g : Fin k → ℕ → (Fin n → Bool) → ℝ := fun b r x =>
    ∑ j ∈ blockSet blk b, sgn (x j) * phiClip (T r) (a b r j x)
  have hW_decomp : ∀ b r,
      W b r = avg (fun x => sgn (f x) * g b r x) +
        ∑ j ∈ blockSet blk b, avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x))) := by
    intro b r
    let ψ : (Fin n → Bool) → ℝ := fun x => ∑ S : Finset (Fin n), coeff b r S * chi S x
    have hW_ip : W b r = avg (fun x => sgn (f x) * ψ x) := by
      have hcomm : (fun x => sgn (f x) * ψ x) = fun x => ψ x * sgn (f x) := by funext x; ring
      rw [hcomm, avg_linear_comb_mul]
      dsimp only [W]
      rw [← Finset.sum_subset (Finset.subset_univ (shellSets b r))]
      · refine Finset.sum_congr rfl fun S hS => ?_
        dsimp only [coeff]
        rw [if_pos hS, ← fourier_eq_fhat_sgn]
        ring
      · intro S _ hnot; dsimp only [coeff]; rw [if_neg hnot, zero_mul]
    have hψ_split : ∀ x, ψ x = g b r x + ∑ j ∈ blockSet blk b, sgn (x j) * clip (T r) (a b r j x) := by
      intro x
      have hsum_a : ∑ j ∈ blockSet blk b, sgn (x j) * a b r j x = ψ x := by
        dsimp only [a, ψ]
        simp_rw [Finset.mul_sum]
        have h1 : ∀ j ∈ blockSet blk b,
            ∑ S ∈ (shellSets b r).filter (fun S => j ∈ S),
              sgn (x j) * ((coeff b r S / (degB blk b S : ℝ)) * chi (S.erase j) x) =
            ∑ S ∈ shellSets b r,
              if j ∈ S then (coeff b r S / (degB blk b S : ℝ)) * chi S x else 0 := by
          intro j _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hjS := (Finset.mem_filter.mp hS).2
          have hchi : sgn (x j) * chi (S.erase j) x = chi S x := by
            unfold chi; exact Finset.mul_prod_erase S (fun i => sgn (x i)) hjS
          calc sgn (x j) * ((coeff b r S / (degB blk b S : ℝ)) * chi (S.erase j) x)
              = (coeff b r S / (degB blk b S : ℝ)) * (sgn (x j) * chi (S.erase j) x) := by ring
            _ = (coeff b r S / (degB blk b S : ℝ)) * chi S x := by rw [hchi]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have h2 : ∑ S ∈ shellSets b r,
              ∑ j ∈ blockSet blk b,
                (if j ∈ S then (coeff b r S / (degB blk b S : ℝ)) * chi S x else 0) =
            ∑ S ∈ shellSets b r, coeff b r S * chi S x := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((blockSet blk b).filter (fun j => j ∈ S)).card = degB blk b S := by
            congr 1; ext i; simp [blockSet, and_comm]
          have hd_pos : (0 : ℝ) < (degB blk b S : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hS).2.1
          rw [hcard]
          field_simp [ne_of_gt hd_pos]
        rw [h2]
        exact Finset.sum_subset (Finset.subset_univ (shellSets b r)) fun S _ hnot => by
          dsimp only [coeff]; rw [if_neg hnot, zero_mul]
      rw [← hsum_a]
      dsimp only [g]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold phiClip
      ring
    rw [hW_ip]
    have hmul : (fun x => sgn (f x) * ψ x) =
        fun x => sgn (f x) * g b r x +
          ∑ j ∈ blockSet blk b, sgn (f x) * (sgn (x j) * clip (T r) (a b r j x)) := by
      funext x
      rw [hψ_split x, mul_add]
      congr 1
      exact Finset.mul_sum _ _ _
    rw [hmul, avg_add, avg_sum]
  have hG_bound : ∑ b : Fin k, ∑ r ∈ Finset.range (n + 1), avg (fun x => sgn (f x) * g b r x) ≤
      (1 / 2 : ℝ) * W_nat := by
    rw [hW_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hip_le : avg (fun x => sgn (f x) * g b r x) ≤ avg (fun x => |g b r x|) := by
      refine avg_mono fun x => ?_
      calc sgn (f x) * g b r x
          ≤ |sgn (f x) * g b r x| := le_abs_self _
        _ = |sgn (f x)| * |g b r x| := abs_mul _ _
        _ = |g b r x| := by rw [abs_sgn, one_mul]
    have hsh := block_shell_l1_bound blk f hsym b r (T r) (hT_pos r)
    have hratio : shellMr r / T r = 1 / 2 := by
      dsimp only [T]
      have hm_ne : shellMr r ≠ 0 := ne_of_gt (shellMr_pos r)
      field_simp [hm_ne]
    rw [hratio] at hsh
    exact le_trans hip_le hsh
  have hH_bound :
      ∑ b : Fin k, ∑ r ∈ Finset.range (n + 1), ∑ j ∈ blockSet blk b,
        avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x))) ≤
      (2 * ∑ r ∈ Finset.range (n + 1), shellMr r) * totalInfluence f := by
    let A : Fin n → (Fin n → Bool) → ℝ := fun j x =>
      ∑ r ∈ Finset.range (n + 1), clip (T r) (a (blk j) r j x)
    have hrew :
        ∑ b : Fin k, ∑ r ∈ Finset.range (n + 1), ∑ j ∈ blockSet blk b,
          avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x))) =
        ∑ j : Fin n, avg (fun x => sgn (f x) * (sgn (x j) * A j x)) := by
      have hswap : ∀ b : Fin k,
          ∑ r ∈ Finset.range (n + 1), ∑ j ∈ blockSet blk b,
            avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x))) =
          ∑ j ∈ blockSet blk b, avg (fun x => sgn (f x) * (sgn (x j) * A j x)) := by
        intro b
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjb : blk j = b := (Finset.mem_filter.mp hj).2
        rw [← avg_sum]
        refine congrArg avg (funext fun x => ?_)
        dsimp only [A]
        rw [hjb, Finset.mul_sum, Finset.mul_sum]
      simp_rw [hswap]
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := blk)
        (fun _ _ => Finset.mem_univ _) (fun j => avg (fun x => sgn (f x) * (sgn (x j) * A j x)))
    rw [hrew]
    have hindep : ∀ j x c, A j (Function.update x j c) = A j x := by
      intro j x c
      dsimp only [A]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      dsimp only [a]
      exact Finset.sum_congr rfl fun S _ => by rw [chi_erase_indep]
    have hbound : ∀ j x, |A j x| ≤ 2 * ∑ r ∈ Finset.range (n + 1), shellMr r := by
      intro j x
      dsimp only [A]
      calc |∑ r ∈ Finset.range (n + 1), clip (T r) (a (blk j) r j x)|
          ≤ ∑ r ∈ Finset.range (n + 1), |clip (T r) (a (blk j) r j x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range (n + 1), T r :=
            Finset.sum_le_sum fun r _ => abs_clip_le (le_of_lt (hT_pos r)) _
        _ = 2 * ∑ r ∈ Finset.range (n + 1), shellMr r := by
            dsimp only [T]; rw [← Finset.mul_sum]
    exact sum_avg_sgn_mul_indep_le f A _ hindep hbound
  have hW_total : W_nat ≤
      (1 / 2 : ℝ) * W_nat + (2 * ∑ r ∈ Finset.range (n + 1), shellMr r) * totalInfluence f := by
    have hsum_eq : W_nat =
        (∑ b : Fin k, ∑ r ∈ Finset.range (n + 1), avg (fun x => sgn (f x) * g b r x)) +
        (∑ b : Fin k, ∑ r ∈ Finset.range (n + 1), ∑ j ∈ blockSet blk b,
          avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x)))) := by
      rw [hW_sum]
      simp_rw [hW_decomp, Finset.sum_add_distrib]
    linarith
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hC := sum_shellMr_le n
  have hW_le : W_nat ≤ (4 * ∑ r ∈ Finset.range (n + 1), shellMr r) * totalInfluence f := by
    linarith
  calc W_nat
      ≤ (4 * ∑ r ∈ Finset.range (n + 1), shellMr r) * totalInfluence f := hW_le
    _ ≤ (70 * Real.log 2) * totalInfluence f := mul_le_mul_of_nonneg_right hC hI_nn
    _ = 70 * totalInfluence f * Real.log 2 := by ring

end OMA.FEIR12H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R12.H1 :=
  OMA.FEIR12H1.r12_h1_proof
