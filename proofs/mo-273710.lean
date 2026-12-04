import OMAStatements.S_mo_273710
import Mathlib

open scoped ENNReal

/-
Refutation. S is the operator (S f)(n) = f(2n) + f(2n+1) + f(n/2) (natural division) on complex
sequences: the adjacency operator of the binary tree on the positive integers (children 2n, 2n+1)
with one extra vertex 0 attached to the root 1 and carrying a loop of weight 2. Its matrix is
real and symmetric and it is bounded on every l^p (closed graph theorem). With s(n) the number of
binary digits of n and psi(j) = (24 - 10i)(3i/4)^j - (24 + 7i)(-2i/3)^j, the sequence psi(s(n))
lies in l^8 and is an eigenvector with eigenvalue i/6, so the spectrum on l^8 is not real.
-/

namespace OMA.MO273710

noncomputable abbrev L := lp (fun _ : ℕ => ℂ) ∞

def A (f : ℕ → ℂ) : ℕ → ℂ := fun n => f (2 * n) + f (2 * n + 1) + f (n / 2)

lemma d2 (k : ℕ) : 2 * k / 2 = k := by omega
lemma d3 (k : ℕ) : (2 * k + 1) / 2 = k := by omega

lemma mem_comp {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ} (hf : Memℓp f p) (e : ℕ → ℕ)
    (he : Function.Injective e) : Memℓp (fun n => f (e n)) p := by
  obtain (rfl | rfl | hp') := p.trichotomy
  · simp at hp
  · rw [memℓp_infty_iff] at hf ⊢
    obtain ⟨C, hC⟩ := hf
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC ⟨e n, rfl⟩
  · rw [memℓp_gen_iff hp'] at hf ⊢
    exact hf.comp_injective he

lemma mem_half {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ} (hf : Memℓp f p) :
    Memℓp (fun n => f (n / 2)) p := by
  obtain (rfl | rfl | hp') := p.trichotomy
  · simp at hp
  · rw [memℓp_infty_iff] at hf ⊢
    obtain ⟨C, hC⟩ := hf
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC ⟨n / 2, rfl⟩
  · rw [memℓp_gen_iff hp'] at hf ⊢
    have h := hf.hasSum
    exact (HasSum.even_add_odd (f := fun n => ‖f (n / 2)‖ ^ p.toReal)
      (by simpa only [d2] using h) (by simpa only [d3] using h)).summable

lemma inj2 : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by
  simp only at h; omega
lemma inj21 : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by
  simp only at h; omega

lemma memA {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ} (hf : Memℓp f p) : Memℓp (A f) p := by
  have := ((mem_comp hp hf _ inj2).add (mem_comp hp hf _ inj21)).add (mem_half hp hf)
  exact this

lemma sm {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1) {u v : ℕ → ℂ}
    (hu : Memℓp u p) (hv : Memℓp v q) : Summable (fun n => u n * v n) := by
  rcases eq_or_lt_of_le hp with h1 | h1
  · subst h1
    have hq : q = ∞ := by
      rw [inv_one] at hpq
      have : q⁻¹ = 0 := by
        have h := hpq
        nth_rewrite 2 [← add_zero (1 : ℝ≥0∞)] at h
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h
      exact ENNReal.inv_eq_zero.1 this
    subst hq
    obtain ⟨C, hC⟩ := memℓp_infty_iff.1 hv
    have hs := hu.summable (by simp)
    simp only [ENNReal.toReal_one, Real.rpow_one] at hs
    refine Summable.of_norm_bounded (g := fun n => ‖u n‖ * C) (hs.mul_right C) ?_
    intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) (norm_nonneg _)
  · have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hpq
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at h1
    have h := congrArg ENNReal.toReal hpq
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hq0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
    have hp1 : 1 < p.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 h1
      simpa using this
    have hc : p.toReal.HolderConjugate q.toReal := Real.holderConjugate_iff.2 ⟨hp1, h⟩
    have := lp.summable_mul hc (⟨u, hu⟩ : lp (fun _ : ℕ => ℂ) p) (⟨v, hv⟩ : lp (fun _ : ℕ => ℂ) q)
    refine Summable.of_norm ?_
    simpa only [norm_mul] using this

lemma symA {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1) {f g : ℕ → ℂ}
    (hf : Memℓp f p) (hg : Memℓp g q) :
    ∑' n, A f n * g n = ∑' n, f n * A g n := by
  have hq : 1 ≤ q := by
    have : q⁻¹ ≤ 1 := by rw [← hpq]; exact le_add_self
    exact ENNReal.inv_le_one.1 this
  have ha := (sm hp hpt hpq (mem_comp hp hf _ inj2) hg).hasSum
  have hb := (sm hp hpt hpq (mem_comp hp hf _ inj21) hg).hasSum
  have hc := (sm hp hpt hpq hf (mem_comp hq hg _ inj2)).hasSum
  have hd := (sm hp hpt hpq hf (mem_comp hq hg _ inj21)).hasSum
  have h1 : HasSum (fun n => f (n / 2) * g n) _ :=
    HasSum.even_add_odd (f := fun n => f (n / 2) * g n)
      (by simpa only [d2] using hc) (by simpa only [d3] using hd)
  have h2 : HasSum (fun n => f n * g (n / 2)) _ :=
    HasSum.even_add_odd (f := fun n => f n * g (n / 2))
      (by simpa only [d2] using ha) (by simpa only [d3] using hb)
  have hL := (ha.add hb).add h1
  have hR := (hc.add hd).add h2
  have eL : (fun n => A f n * g n)
      = fun n => f (2 * n) * g n + f (2 * n + 1) * g n + f (n / 2) * g n := by
    funext n
    simp only [A]
    ring
  have eR : (fun n => f n * A g n)
      = fun n => f n * g (2 * n) + f n * g (2 * n + 1) + f n * g (n / 2) := by
    funext n
    simp only [A]
    ring
  rw [eL, eR, hL.tsum_eq, hR.tsum_eq]
  ring

noncomputable def Slin : L →ₗ[ℂ] L where
  toFun f := ⟨A f, memA le_top (lp.memℓp f)⟩
  map_add' f g := by
    apply lp.ext
    funext n
    show A (⇑(f + g)) n = A f n + A g n
    simp only [A, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' c f := by
    apply lp.ext
    funext n
    show A (⇑(c • f)) n = c * A f n
    simp only [A, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

noncomputable def Scont : L →L[ℂ] L := Slin.mkContinuous 3 (by
  intro f
  apply lp.norm_le_of_forall_le (by positivity)
  intro n
  show ‖A f n‖ ≤ 3 * ‖f‖
  have h := fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero f i
  have h3 : ‖A f n‖ ≤ ‖f (2 * n)‖ + ‖f (2 * n + 1)‖ + ‖f (n / 2)‖ := norm_add₃_le
  linarith [h (2 * n), h (2 * n + 1), h (n / 2)])

noncomputable def Tlin (p : ℝ≥0∞) (hp : 1 ≤ p) :
    lp (fun _ : ℕ => ℂ) p →ₗ[ℂ] lp (fun _ : ℕ => ℂ) p where
  toFun f := ⟨A f, memA hp (lp.memℓp f)⟩
  map_add' f g := by
    apply lp.ext
    funext n
    show A (⇑(f + g)) n = A f n + A g n
    simp only [A, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' c f := by
    apply lp.ext
    funext n
    show A (⇑(c • f)) n = c * A f n
    simp only [A, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

lemma Tlin_cont (p : ℝ≥0∞) [Fact (1 ≤ p)] : Continuous (Tlin p Fact.out) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hu hy
  apply lp.ext
  funext n
  have ev : ∀ i, Continuous (fun x : lp (fun _ : ℕ => ℂ) p => x i) :=
    fun i => (lp.lipschitzWith_one_eval p i).continuous
  have t1 : Filter.Tendsto (fun k => (Tlin p Fact.out (u k)) n) Filter.atTop (nhds (y n)) :=
    ((ev n).tendsto y).comp hy
  have t2 : Filter.Tendsto (fun k => (Tlin p Fact.out (u k)) n) Filter.atTop (nhds (A x n)) := by
    have a := ((ev (2 * n)).tendsto x).comp hu
    have b := ((ev (2 * n + 1)).tendsto x).comp hu
    have c := ((ev (n / 2)).tendsto x).comp hu
    exact (a.add b).add c
  exact tendsto_nhds_unique t1 t2

noncomputable def Tc (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  ⟨Tlin p Fact.out, Tlin_cont p⟩

def s (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log 2 n + 1

lemma s_half (n : ℕ) (hn : 1 ≤ n) : s n = s (n / 2) + 1 := by
  unfold s
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    simp
  · have h1 : n / 2 ≠ 0 := by omega
    have h0 : n ≠ 0 := by omega
    rw [if_neg h0, if_neg h1, Nat.log_of_one_lt_of_le (by norm_num) h]

noncomputable def ψ (j : ℕ) : ℂ :=
  (24 - 10 * Complex.I) * (3 * Complex.I / 4) ^ j - (24 + 7 * Complex.I) * (-2 * Complex.I / 3) ^ j

lemma ψ_rec (j : ℕ) : 2 * ψ (j + 2) + ψ j = Complex.I / 6 * ψ (j + 1) := by
  unfold ψ
  simp only [pow_succ]
  linear_combination ((24 - 10 * Complex.I) * (3 * Complex.I / 4) ^ j
    - (24 + 7 * Complex.I) * (-2 * Complex.I / 3) ^ j) * Complex.I_sq

lemma ψ_bd (j : ℕ) : ‖ψ j‖ ≤ 65 * (3 / 4) ^ j := by
  unfold ψ
  have h1 : ‖(3 * Complex.I / 4) ^ j‖ = (3 / 4) ^ j := by
    rw [norm_pow]
    congr 1
    simp
  have h2 : ‖(-2 * Complex.I / 3) ^ j‖ ≤ (3 / 4) ^ j := by
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ j
    have : ‖(-2 * Complex.I / 3 : ℂ)‖ = 2 / 3 := by simp
    rw [this]
    norm_num
  have h3 : ‖(24 - 10 * Complex.I : ℂ)‖ ≤ 34 := by
    have := norm_sub_le (24 : ℂ) (10 * Complex.I)
    have e : ‖(24 : ℂ)‖ + ‖10 * Complex.I‖ = 34 := by simp; norm_num
    linarith
  have h4 : ‖(24 + 7 * Complex.I : ℂ)‖ ≤ 31 := by
    have := norm_add_le (24 : ℂ) (7 * Complex.I)
    have e : ‖(24 : ℂ)‖ + ‖7 * Complex.I‖ = 31 := by simp; norm_num
    linarith
  have hpos : (0 : ℝ) ≤ (3 / 4) ^ j := by positivity
  have a : ‖(24 - 10 * Complex.I) * (3 * Complex.I / 4) ^ j‖ ≤ 34 * (3 / 4) ^ j := by
    rw [norm_mul, h1]
    exact mul_le_mul_of_nonneg_right h3 hpos
  have b : ‖(24 + 7 * Complex.I) * (-2 * Complex.I / 3) ^ j‖ ≤ 31 * (3 / 4) ^ j := by
    rw [norm_mul]
    exact mul_le_mul h4 h2 (norm_nonneg _) (by norm_num)
  linarith [norm_sub_le ((24 - 10 * Complex.I) * (3 * Complex.I / 4) ^ j)
    ((24 + 7 * Complex.I) * (-2 * Complex.I / 3) ^ j)]

noncomputable def v : ℕ → ℂ := fun n => ψ (s n)

lemma s_lt (n : ℕ) : n + 1 ≤ 2 ^ s n := by
  unfold s
  split_ifs with h
  · subst h; simp
  · exact Nat.lt_pow_succ_log_self (by norm_num) n

lemma v_bd (n : ℕ) : ‖v n‖ ^ 8 ≤ 65 ^ 8 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have h1 := ψ_bd (s n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (s n) := by exact_mod_cast s_lt n
  have h3 : ‖v n‖ ^ 8 ≤ (65 * (3 / 4) ^ (s n)) ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h1 8
  have h4 : ((3 / 4 : ℝ) ^ (s n)) ^ 8 ≤ (1 / 4) ^ (s n) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have h5 : (1 / 4 : ℝ) ^ (s n) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    calc ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 ^ (s n)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 4 ^ (s n) := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
  calc ‖v n‖ ^ 8 ≤ (65 * (3 / 4) ^ (s n)) ^ 8 := h3
    _ = 65 ^ 8 * ((3 / 4) ^ (s n)) ^ 8 := by ring
    _ ≤ 65 ^ 8 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)

lemma v_mem : Memℓp v 8 := by
  refine memℓp_gen ?_
  have e : (8 : ℝ≥0∞).toReal = ((8 : ℕ) : ℝ) := by simp
  rw [e]
  simp only [Real.rpow_natCast]
  have hs : Summable (fun n : ℕ => (65 : ℝ) ^ 8 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  exact Summable.of_nonneg_of_le (fun n => by positivity) v_bd hs

lemma A_v (n : ℕ) : A v n = Complex.I / 6 * v n := by
  simp only [A, v]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have s0 : s 0 = 0 := by simp [s]
    have s1 : s 1 = 1 := by simp [s]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_div, s0, s1]
    unfold ψ
    simp only [pow_zero, pow_one]
    ring
  · have e1 : s (2 * n) = s n + 1 := by
      have := s_half (2 * n) (by omega)
      rwa [d2] at this
    have e2 : s (2 * n + 1) = s n + 1 := by
      have := s_half (2 * n + 1) (by omega)
      rwa [d3] at this
    have e3 : s n = s (n / 2) + 1 := s_half n hn
    rw [e1, e2, e3]
    have := ψ_rec (s (n / 2))
    linear_combination this

end OMA.MO273710

open OMA.MO273710 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273710.main) := by
  intro h
  have : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩
  let w : lp (fun _ : ℕ => ℂ) 8 := ⟨v, v_mem⟩
  have hw : Tc 8 w = (Complex.I / 6) • w := by
    apply lp.ext
    funext n
    rw [lp.coeFn_smul]
    exact A_v n
  have hv0 : v 0 = -17 * Complex.I := by
    simp [v, s, ψ]
    ring
  have hs : Complex.I / 6 ∈ spectrum ℂ (Tc 8) := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have h1 : (algebraMap ℂ (lp (fun _ : ℕ => ℂ) 8 →L[ℂ] lp (fun _ : ℕ => ℂ) 8)
        (Complex.I / 6) - Tc 8) w = 0 := by
      simp [hw]
    have h2' : (↑u⁻¹ * ↑u : lp (fun _ : ℕ => ℂ) 8 →L[ℂ] lp (fun _ : ℕ => ℂ) 8) w = w := by simp
    have h2 : (↑u⁻¹ : lp (fun _ : ℕ => ℂ) 8 →L[ℂ] lp (fun _ : ℕ => ℂ) 8)
        ((↑u : lp (fun _ : ℕ => ℂ) 8 →L[ℂ] lp (fun _ : ℕ => ℂ) 8) w) = w := h2'
    rw [hu, h1, map_zero] at h2
    have h3 : v 0 = 0 := by
      have := congrArg (fun x : lp (fun _ : ℕ => ℂ) 8 => x 0) h2
      simpa using this.symm
    rw [hv0] at h3
    simp at h3
  have key := h Scont
    (fun p hp f hf => memA hp hf)
    (fun p _ => ⟨Tc p, fun f g hfg n => by
      show A f n = A g n
      simp only [A, hfg]⟩)
    (fun p q hp hpt hpq f g hf hg => symA hp hpt hpq hf hg)
    (fun f g hfg n => by
      show A g n = starRingEnd ℂ (A f n)
      simp only [A, map_add, hfg])
    8 (by norm_num) (Tc 8)
    (fun f g hfg n => by
      show A f n = A g n
      simp only [A, hfg])
    (Complex.I / 6) hs
  simp at key
