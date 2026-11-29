import OMAStatements.S_oeis_a102722
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Proof of A102722 asymptotic: `a(n) ~ (1 - γ) n`

We prove `OMA.S_oeis_a102722.main` using the Dirichlet hyperbola method and the
Euler-Mascheroni limit `H_n - log n → γ`.

Let `S(n) = ∑_{k=1}^n {n/k}` and `D(n) = ∑_{k=1}^n ⌊n/k⌋`, so `a(n) = ⌊S(n)⌋` and
`S(n) = n H_n - D(n)`. By the Dirichlet hyperbola identity with `m = ⌊√n⌋`,
`D(n) + m^2 = 2 ∑_{k=1}^m ⌊n/k⌋`. Bounding `n/k - 1 ≤ ⌊n/k⌋ ≤ n/k` gives
`n (H_n - 2 H_m) + m^2 ≤ S(n) ≤ n (H_n - 2 H_m) + m^2 + 2 m`.
Dividing by `n` and using `H_n - log n → γ`, `H_m - log m → γ`, and `m^2 / n → 1`,
we obtain `a(n) / n → 1 - γ`, and since `γ < 2/3 < 1`, `a(n) ~ (1 - γ) n`.
-/

namespace OMA.P_oeis_a102722

open Filter Topology

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    simp

private lemma floor_nat_div (n k : ℕ) (hk : 1 ≤ k) :
    ⌊(n : ℝ) / (k : ℝ)⌋ = ((n / k : ℕ) : ℤ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Int.floor_eq_iff, Int.cast_natCast, le_div_iff₀ hk_pos, div_lt_iff₀ hk_pos]
  constructor
  · exact_mod_cast Nat.div_mul_le_self n k
  · have hlt : n < (n / k + 1) * k := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add (by omega)
    exact_mod_cast hlt

private lemma sum_fract_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ)) =
      (n : ℝ) * (harmonic n : ℝ) - ((∑ k ∈ Finset.Icc 1 n, n / k : ℕ) : ℝ) := by
  rw [harmonic_eq_sum_Icc, Finset.mul_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Int.fract, floor_nat_div n k hk1, Int.cast_natCast, div_eq_mul_inv]

private lemma card_mul_le (n k : ℕ) :
    ((Finset.Icc 1 k ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ n)).card =
      ∑ a ∈ Finset.Icc 1 k, n / a := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  rw [← Finset.card_filter]
  have hfilt : (Finset.Icc 1 n).filter (fun b => a * b ≤ n) = Finset.Icc 1 (n / a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hb1, _⟩, hab⟩
      exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])⟩
    · rintro ⟨hb1, hbd⟩
      have hab : a * b ≤ n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega)).mp hbd
      exact ⟨⟨hb1, le_trans (Nat.le_mul_of_pos_left b (by omega)) hab⟩, hab⟩
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]

private lemma dirichlet_hyperbola (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, n / k) + (Nat.sqrt n) ^ 2 =
      2 * ∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k := by
  set m := Nat.sqrt n
  have hmn : m ≤ n := Nat.sqrt_le_self n
  set P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ n)
  set A := (Finset.Icc 1 m ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ n)
  set B := (Finset.Icc 1 n ×ˢ Finset.Icc 1 m).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ n)
  have hP : P.card = ∑ k ∈ Finset.Icc 1 n, n / k := card_mul_le n n
  have hA : A.card = ∑ k ∈ Finset.Icc 1 m, n / k := card_mul_le n m
  have hB : B.card = A.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [B, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [mul_comm]; exact hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro ⟨a, b⟩ hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [B, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [mul_comm]; exact hp.2⟩
  have hAB_union : A ∪ B = P := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, A, B, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro (⟨⟨⟨ha1, ham⟩, hb⟩, hab⟩ | ⟨⟨ha, ⟨hb1, hbm⟩⟩, hab⟩)
      · exact ⟨⟨⟨ha1, le_trans ham hmn⟩, hb⟩, hab⟩
      · exact ⟨⟨ha, ⟨hb1, le_trans hbm hmn⟩⟩, hab⟩
    · rintro ⟨⟨⟨ha1, han⟩, ⟨hb1, hbn⟩⟩, hab⟩
      by_cases ham : a ≤ m
      · exact Or.inl ⟨⟨⟨ha1, ham⟩, ⟨hb1, hbn⟩⟩, hab⟩
      · refine Or.inr ⟨⟨⟨ha1, han⟩, ⟨hb1, ?_⟩⟩, hab⟩
        by_contra hbm
        have h1 : m + 1 ≤ a := by omega
        have h2 : m + 1 ≤ b := by omega
        have hmul : (m + 1) * (m + 1) ≤ n := le_trans (Nat.mul_le_mul h1 h2) hab
        have hlt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
        omega
  have hAB_inter : A ∩ B = Finset.Icc 1 m ×ˢ Finset.Icc 1 m := by
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, _⟩, ⟨⟨_, hb⟩, _⟩⟩
      exact ⟨ha, hb⟩
    · rintro ⟨⟨ha1, ham⟩, ⟨hb1, hbm⟩⟩
      have hab : a * b ≤ n := le_trans (Nat.mul_le_mul ham hbm) (Nat.sqrt_le n)
      exact ⟨⟨⟨⟨ha1, ham⟩, ⟨hb1, le_trans hbm hmn⟩⟩, hab⟩,
        ⟨⟨⟨ha1, le_trans ham hmn⟩, ⟨hb1, hbm⟩⟩, hab⟩⟩
  have hcard := Finset.card_union_add_card_inter A B
  rw [hAB_union, hAB_inter, hP, hB, hA, Finset.card_product, Nat.card_Icc] at hcard
  have hm_sq : (m + 1 - 1) * (m + 1 - 1) = m ^ 2 := by
    rw [Nat.add_sub_cancel, sq]
  rw [hm_sq] at hcard
  omega

private lemma sum_div_bounds (n : ℕ) :
    (n : ℝ) * (harmonic (Nat.sqrt n) : ℝ) - (Nat.sqrt n : ℝ) ≤
      ((∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k : ℕ) : ℝ) ∧
    ((∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k : ℕ) : ℝ) ≤
      (n : ℝ) * (harmonic (Nat.sqrt n) : ℝ) := by
  set m := Nat.sqrt n
  rw [harmonic_eq_sum_Icc, Finset.mul_sum, Nat.cast_sum]
  constructor
  · have hm_card : (m : ℝ) = ∑ _k ∈ Finset.Icc 1 m, (1 : ℝ) := by
      simp [Nat.card_Icc]
    rw [hm_card, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfl := floor_nat_div n k hk1
    have hlt := Int.sub_one_lt_floor ((n : ℝ) / (k : ℝ))
    rw [hfl, Int.cast_natCast, div_eq_mul_inv] at hlt
    exact hlt.le
  · refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfl := floor_nat_div n k hk1
    have hle := Int.floor_le ((n : ℝ) / (k : ℝ))
    rw [hfl, Int.cast_natCast, div_eq_mul_inv] at hle
    exact hle

private lemma tendsto_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * b, fun n hn => ?_⟩
  exact Nat.le_sqrt.mpr hn

private lemma tendsto_sqrt_div_self :
    Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => ((Nat.sqrt n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_sqrt_atTop)
  refine squeeze_zero' ?_ ?_ hinv
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hm1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
    have hm_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos, inv_mul_eq_div, le_div_iff₀ hm_pos]
    exact_mod_cast Nat.sqrt_le n

private lemma tendsto_sqrt_sq_div_self :
    Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ =>
      1 - 2 * ((Nat.sqrt n : ℝ) / (n : ℝ)) - ((n : ℝ))⁻¹) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_sqrt_div_self)
    have h2 := h1.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
      have h := Nat.lt_succ_sqrt n
      rw [← sq] at h
      exact_mod_cast h
    rw [sub_sub, le_div_iff₀ hn_pos]
    have hmul : (1 - (2 * ((Nat.sqrt n : ℝ) / (n : ℝ)) + ((n : ℝ))⁻¹)) * (n : ℝ) =
        (n : ℝ) - 2 * (Nat.sqrt n : ℝ) - 1 := by
      field_simp
      ring
    rw [hmul]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hn_pos]
    have hle : Nat.sqrt n ^ 2 ≤ n := by
      rw [sq]
      exact Nat.sqrt_le n
    exact_mod_cast hle

private lemma tendsto_harmonic_sub_two_harmonic_sqrt :
    Tendsto (fun n : ℕ => (harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  have h1 : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => (harmonic (Nat.sqrt n) : ℝ) - Real.log (Nat.sqrt n : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp tendsto_sqrt_atTop
  have h3 : Tendsto (fun n : ℕ => Real.log ((Nat.sqrt n : ℝ) ^ 2 / (n : ℝ)))
      atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sqrt_sq_div_self
    simpa [Real.log_one, Function.comp_def] using h
  have hcomb : Tendsto (fun n : ℕ =>
      ((harmonic n : ℝ) - Real.log (n : ℝ)) -
      2 * ((harmonic (Nat.sqrt n) : ℝ) - Real.log (Nat.sqrt n : ℝ)) -
      Real.log ((Nat.sqrt n : ℝ) ^ 2 / (n : ℝ)))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h := (h1.sub (h2.const_mul 2)).sub h3
    convert h using 2
    ring
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
  have hm_ne : (Nat.sqrt n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.log_div (pow_ne_zero 2 hm_ne) hn_ne, Real.log_pow]
  push_cast
  ring

private lemma tendsto_a_div_n :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a102722.a n : ℝ) / (n : ℝ))
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ =>
      ((harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ)) +
      (Nat.sqrt n : ℝ) ^ 2 / (n : ℝ) - ((n : ℝ))⁻¹)
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) := by
    have h := (tendsto_harmonic_sub_two_harmonic_sqrt.add tendsto_sqrt_sq_div_self).sub hinv
    convert h using 2
    ring
  have hhigh : Tendsto (fun n : ℕ =>
      ((harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ)) +
      (Nat.sqrt n : ℝ) ^ 2 / (n : ℝ) + 2 * ((Nat.sqrt n : ℝ) / (n : ℝ)))
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) := by
    have h := (tendsto_harmonic_sub_two_harmonic_sqrt.add tendsto_sqrt_sq_div_self).add
      (tendsto_sqrt_div_self.const_mul 2)
    convert h using 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS := sum_fract_eq n
    have hD : ((∑ k ∈ Finset.Icc 1 n, n / k : ℕ) : ℝ) + (Nat.sqrt n : ℝ) ^ 2 =
        2 * ((∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k : ℕ) : ℝ) := by
      exact_mod_cast dirichlet_hyperbola n
    have hDb := (sum_div_bounds n).2
    have hfl : ∑ k ∈ Finset.Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ)) - 1 ≤
        (OMA.S_oeis_a102722.a n : ℝ) := by
      exact (Int.sub_one_lt_floor _).le
    rw [le_div_iff₀ hn_pos]
    have hlhs : (((harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ)) +
        (Nat.sqrt n : ℝ) ^ 2 / (n : ℝ) - ((n : ℝ))⁻¹) * (n : ℝ) =
        (n : ℝ) * ((harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ)) +
        (Nat.sqrt n : ℝ) ^ 2 - 1 := by
      field_simp
    rw [hlhs]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS := sum_fract_eq n
    have hD : ((∑ k ∈ Finset.Icc 1 n, n / k : ℕ) : ℝ) + (Nat.sqrt n : ℝ) ^ 2 =
        2 * ((∑ k ∈ Finset.Icc 1 (Nat.sqrt n), n / k : ℕ) : ℝ) := by
      exact_mod_cast dirichlet_hyperbola n
    have hDb := (sum_div_bounds n).1
    have hfl : (OMA.S_oeis_a102722.a n : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ)) :=
      Int.floor_le _
    rw [div_le_iff₀ hn_pos]
    have hrhs : (((harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ)) +
        (Nat.sqrt n : ℝ) ^ 2 / (n : ℝ) + 2 * ((Nat.sqrt n : ℝ) / (n : ℝ))) * (n : ℝ) =
        (n : ℝ) * ((harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ)) +
        (Nat.sqrt n : ℝ) ^ 2 + 2 * (Nat.sqrt n : ℝ) := by
      field_simp
    rw [hrhs]
    linarith

end OMA.P_oeis_a102722

theorem OMA.solution : type_of% @OMA.S_oeis_a102722.main := by
  have hc_pos : 0 < 1 - Real.eulerMascheroniConstant := by
    have h := Real.eulerMascheroniConstant_lt_two_thirds
    linarith
  have hc_ne : 1 - Real.eulerMascheroniConstant ≠ 0 := hc_pos.ne'
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h := OMA.P_oeis_a102722.tendsto_a_div_n.div_const (1 - Real.eulerMascheroniConstant)
  rw [div_self hc_ne] at h
  refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply, div_div, mul_comm (n : ℝ)]
