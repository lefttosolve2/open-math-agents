import OMAReductions.R_RiemannZetaValues_irrational_odd_R2_H2_R1

namespace OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1

open Finset Filter
open scoped Topology

private def T (f : ℕ → ℚ) (k : ℕ) : ℚ := f k - f (k + 1)

private def S (f : ℕ → ℚ) (k : ℕ) : ℚ := f (k + 1)

private def CompMono (f : ℕ → ℚ) : Prop := ∀ j k : ℕ, 0 ≤ (T^[j] f) k

private lemma T_add (f g : ℕ → ℚ) :
    T (fun k => f k + g k) = fun k => T f k + T g k := by
  funext k
  dsimp only [T]
  ring

private lemma T_iter_add (j : ℕ) : ∀ (f g : ℕ → ℚ),
    T^[j] (fun k => f k + g k) = fun k => (T^[j] f) k + (T^[j] g) k := by
  induction j with
  | zero => intro f g; rfl
  | succ j ih =>
    intro f g
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      T_add, ih]

private lemma T_shift (f : ℕ → ℚ) : T (S f) = S (T f) := rfl

private lemma T_iter_shift (j : ℕ) : ∀ (f : ℕ → ℚ), T^[j] (S f) = S (T^[j] f) := by
  induction j with
  | zero => intro f; rfl
  | succ j ih =>
    intro f
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_shift, ih]

private lemma T_mul (f g : ℕ → ℚ) :
    T (fun k => f k * g k) = fun k => T f k * g k + S f k * T g k := by
  funext k
  dsimp only [T, S]
  ring

private lemma compMono_T {f : ℕ → ℚ} (hf : CompMono f) : CompMono (T f) := by
  intro j k
  rw [← Function.iterate_succ_apply]
  exact hf (j + 1) k

private lemma compMono_S {f : ℕ → ℚ} (hf : CompMono f) : CompMono (S f) := by
  intro j k
  rw [T_iter_shift]
  exact hf j (k + 1)

private lemma compMono_mul {f g : ℕ → ℚ} (hf : CompMono f) (hg : CompMono g) :
    CompMono (fun k => f k * g k) := by
  intro j
  induction j generalizing f g with
  | zero =>
    intro k
    exact mul_nonneg (hf 0 k) (hg 0 k)
  | succ j ih =>
    intro k
    rw [Function.iterate_succ_apply, T_mul, T_iter_add]
    exact add_nonneg (ih (compMono_T hf) hg k) (ih (compMono_S hf) (compMono_T hg) k)

private lemma T_iter_inv_one (j : ℕ) : ∀ k : ℕ,
    (T^[j] (fun m : ℕ => 1 / ((m : ℚ) + 1))) k =
      (Nat.factorial j : ℚ) / ∏ i ∈ Finset.range (j + 1), ((k + i + 1 : ℕ) : ℚ) := by
  induction j with
  | zero =>
    intro k
    simp [Nat.factorial]
  | succ j ih =>
    intro k
    rw [Function.iterate_succ_apply']
    dsimp only [T]
    rw [ih k, ih (k + 1)]
    let P : ℚ := ∏ i ∈ Finset.range j, ((k + i + 2 : ℕ) : ℚ)
    have hPpos : 0 < P := by
      dsimp only [P]
      exact Finset.prod_pos fun i _ => by positivity
    have hA : ∏ i ∈ Finset.range (j + 1), ((k + i + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) * P := by
      rw [Finset.prod_range_succ']
      dsimp only [P]
      have hcongr : (∏ i ∈ Finset.range j, ((k + (i + 1) + 1 : ℕ) : ℚ)) =
          ∏ i ∈ Finset.range j, ((k + i + 2 : ℕ) : ℚ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
      rw [hcongr, Nat.add_zero, mul_comm]
    have hB : ∏ i ∈ Finset.range (j + 1), ((k + 1 + i + 1 : ℕ) : ℚ) =
        P * ((k + j + 2 : ℕ) : ℚ) := by
      rw [Finset.prod_range_succ]
      dsimp only [P]
      have hcongr : (∏ i ∈ Finset.range j, ((k + 1 + i + 1 : ℕ) : ℚ)) =
          ∏ i ∈ Finset.range j, ((k + i + 2 : ℕ) : ℚ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        omega
      rw [hcongr]
      congr 1
      congr 1
      omega
    have hC : ∏ i ∈ Finset.range (j + 1 + 1), ((k + i + 1 : ℕ) : ℚ) =
        ((k + 1 : ℕ) : ℚ) * P * ((k + j + 2 : ℕ) : ℚ) := by
      rw [Finset.prod_range_succ, hA]
      congr 1
    rw [hA, hB, hC, Nat.factorial_succ]
    push_cast
    have hPne : P ≠ 0 := hPpos.ne'
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hkj : (k : ℚ) + (j : ℚ) + 2 ≠ 0 := by positivity
    rw [div_sub_div _ _ (mul_ne_zero hk1 hPne) (mul_ne_zero hPne hkj),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hk1 hPne) (mul_ne_zero hPne hkj))
        (mul_ne_zero (mul_ne_zero hk1 hPne) hkj)]
    ring

private lemma compMono_inv_one : CompMono (fun m : ℕ => 1 / ((m : ℚ) + 1)) := by
  intro j k
  rw [T_iter_inv_one]
  exact div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)

private lemma compMono_inv_pow : ∀ s : ℕ, 1 ≤ s → CompMono (fun m : ℕ => 1 / ((m : ℚ) + 1) ^ s)
  | 0, hs => by omega
  | 1, _ => by
    have hfun : (fun m : ℕ => 1 / ((m : ℚ) + 1) ^ 1) = fun m : ℕ => 1 / ((m : ℚ) + 1) := by
      funext m; rw [pow_one]
    rw [hfun]
    exact compMono_inv_one
  | s + 2, _ => by
    have hfun : (fun m : ℕ => 1 / ((m : ℚ) + 1) ^ (s + 2)) =
        fun m : ℕ => (1 / ((m : ℚ) + 1) ^ (s + 1)) * (1 / ((m : ℚ) + 1)) := by
      funext m
      rw [pow_succ, one_div_mul_one_div]
    rw [hfun]
    exact compMono_mul (compMono_inv_pow (s + 1) (by omega)) compMono_inv_one

private lemma compMono_T_iter_le {f : ℕ → ℚ} (hf : CompMono f) :
    ∀ j k : ℕ, (T^[j] f) k ≤ f k := by
  intro j
  induction j with
  | zero => intro k; exact le_rfl
  | succ j ih =>
    intro k
    rw [Function.iterate_succ_apply']
    dsimp only [T]
    have hnext : 0 ≤ (T^[j] f) (k + 1) := hf j (k + 1)
    linarith [ih k]

private lemma sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), f k = ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma tsum_even_add_odd_real {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℕ, f k = (∑' m : ℕ, f (2 * m)) + (∑' m : ℕ, f (2 * m + 1)) := by
  have he : Summable (fun m : ℕ => f (2 * m)) :=
    hf.comp_injective (fun a b h => by omega)
  have ho : Summable (fun m : ℕ => f (2 * m + 1)) :=
    hf.comp_injective (fun a b h => by omega)
  have h2mono : StrictMono (fun M : ℕ => 2 * M) := fun a b h => by dsimp only; omega
  have h1 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (2 * M), f k) atTop (𝓝 (∑' k : ℕ, f k)) :=
    hf.hasSum.tendsto_sum_nat.comp h2mono.tendsto_atTop
  have h2 : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1))) atTop
      (𝓝 ((∑' m : ℕ, f (2 * m)) + (∑' m : ℕ, f (2 * m + 1)))) := by
    rw [← he.tsum_add ho]
    exact (he.add ho).hasSum.tendsto_sum_nat
  have h1' : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1))) atTop
      (𝓝 (∑' k : ℕ, f k)) := by
    simpa only [sum_range_two_mul] using h1
  exact tendsto_nhds_unique h1' h2

private lemma alt_tsum_nonneg {g : ℕ → ℝ}
    (halt_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * g k))
    (hanti : ∀ k : ℕ, g (k + 1) ≤ g k) :
    0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * g k := by
  have he : Summable (fun m : ℕ => (-1 : ℝ) ^ (2 * m) * g (2 * m)) :=
    halt_sum.comp_injective (fun a b h => by omega)
  have ho : Summable (fun m : ℕ => (-1 : ℝ) ^ (2 * m + 1) * g (2 * m + 1)) :=
    halt_sum.comp_injective (fun a b h => by omega)
  rw [tsum_even_add_odd_real halt_sum, ← he.tsum_add ho]
  refine tsum_nonneg fun m => ?_
  have heven : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow (even_two_mul m)
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, heven]; ring
  rw [heven, hodd, one_mul, neg_one_mul]
  linarith [hanti (2 * m)]

private lemma alt_tsum_le_zero_term {g : ℕ → ℝ}
    (halt_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * g k))
    (hanti : ∀ k : ℕ, g (k + 1) ≤ g k) :
    ∑' k : ℕ, (-1 : ℝ) ^ k * g k ≤ g 0 := by
  rw [halt_sum.tsum_eq_zero_add]
  have h0 : (-1 : ℝ) ^ 0 * g 0 = g 0 := by simp
  rw [h0]
  have hshift_alt : Summable (fun k : ℕ => (-1 : ℝ) ^ k * g (k + 1)) := by
    have h1 : Summable (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * g (k + 1)) :=
      (summable_nat_add_iff 1).mpr halt_sum
    have h2 : (fun k : ℕ => (-1 : ℝ) ^ k * g (k + 1)) =
        fun k : ℕ => -((-1 : ℝ) ^ (k + 1) * g (k + 1)) := by
      funext k; rw [pow_succ]; ring
    rw [h2]
    exact h1.neg
  have hge0 := alt_tsum_nonneg hshift_alt (fun k => hanti (k + 1))
  have hneg : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * g (k + 1)) =
      -(∑' k : ℕ, (-1 : ℝ) ^ k * g (k + 1)) := by
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    rw [pow_succ]; ring
  linarith

end OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R2_H2_R1.H1 := by
  intro n hn N
  dsimp only
  set s : ℕ := 2 * n + 1
  let a : ℕ → ℚ := fun k => 1 / ((k : ℚ) + 1) ^ s
  let aR : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1) ^ s
  let gR : ℕ → ℕ → ℝ := fun j k => ((OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.T^[j] a k : ℚ) : ℝ)
  have hcm : OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.CompMono a :=
    OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.compMono_inv_pow s (by omega)
  have ha_sum : Summable aR := by
    simpa [aR] using (summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ s) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by omega))
  have hg_nonneg : ∀ j k : ℕ, 0 ≤ gR j k := fun j k => by
    dsimp only [gR]
    exact_mod_cast hcm j k
  have hg_le : ∀ j k : ℕ, gR j k ≤ aR k := fun j k => by
    have hq := OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.compMono_T_iter_le hcm j k
    have hr : gR j k ≤ ((a k : ℚ) : ℝ) := by dsimp only [gR]; exact_mod_cast hq
    simpa [a, aR] using hr
  have hg_anti : ∀ j k : ℕ, gR j (k + 1) ≤ gR j k := fun j k => by
    have hq : 0 ≤ (OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.T^[j + 1] a) k := hcm (j + 1) k
    rw [Function.iterate_succ_apply'] at hq
    dsimp only [OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.T] at hq
    have hr : (0 : ℝ) ≤ gR j k - gR j (k + 1) := by dsimp only [gR]; exact_mod_cast hq
    linarith
  have halt_sum : ∀ j : ℕ, Summable (fun k : ℕ => (-1 : ℝ) ^ k * gR j k) := fun j => by
    have hnorm : Summable (fun k : ℕ => ‖(-1 : ℝ) ^ k * gR j k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Real.norm_of_nonneg (hg_nonneg j k)]
        exact hg_le j k) ha_sum
    exact hnorm.of_norm
  have hstep : ∀ j : ℕ,
      2 * (∑' k : ℕ, (-1 : ℝ) ^ k * gR j k) =
        gR j 0 + (∑' k : ℕ, (-1 : ℝ) ^ k * gR (j + 1) k) := by
    intro j
    have hsplit := (halt_sum j).tsum_eq_zero_add
    have h0 : (-1 : ℝ) ^ 0 * gR j 0 = gR j 0 := by simp
    rw [h0] at hsplit
    have hshift : Summable (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * gR j (k + 1)) :=
      (summable_nat_add_iff 1).mpr (halt_sum j)
    have hcomb : (∑' k : ℕ, (-1 : ℝ) ^ k * gR j k) +
        (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * gR j (k + 1)) =
        ∑' k : ℕ, (-1 : ℝ) ^ k * gR (j + 1) k := by
      rw [← (halt_sum j).tsum_add hshift]
      refine tsum_congr fun k => ?_
      have hdiff : gR (j + 1) k = gR j k - gR j (k + 1) := by
        dsimp only [gR]
        rw [Function.iterate_succ_apply']
        dsimp only [OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.T]
        push_cast
        rfl
      rw [hdiff, pow_succ]
      ring
    linarith
  have heuler : ∀ M : ℕ,
      (2 : ℝ) ^ M * (∑' k : ℕ, (-1 : ℝ) ^ k * gR 0 k) =
        (∑ j ∈ Finset.range M, (2 : ℝ) ^ (M - (j + 1)) * gR j 0) +
          (∑' k : ℕ, (-1 : ℝ) ^ k * gR M k) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hmul : (2 : ℝ) ^ (M + 1) * (∑' k : ℕ, (-1 : ℝ) ^ k * gR 0 k) =
          2 * ((2 : ℝ) ^ M * (∑' k : ℕ, (-1 : ℝ) ^ k * gR 0 k)) := by
        rw [pow_succ']
        ring
      rw [hmul, ih, mul_add, hstep M]
      have hsum : 2 * (∑ j ∈ Finset.range M, (2 : ℝ) ^ (M - (j + 1)) * gR j 0) =
          ∑ j ∈ Finset.range M, (2 : ℝ) ^ (M + 1 - (j + 1)) * gR j 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < M := Finset.mem_range.mp hj
        have hexp : M + 1 - (j + 1) = (M - (j + 1)) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [hsum, Finset.sum_range_succ]
      have hlast : (2 : ℝ) ^ (M + 1 - (M + 1)) * gR M 0 = gR M 0 := by simp
      rw [hlast]
      ring
  have hg0_eq : gR 0 = aR := by
    funext k
    dsimp only [gR, a, aR]
    simp
  have heta : (∑' k : ℕ, (-1 : ℝ) ^ k * gR 0 k) =
      (1 - 2 / (2 : ℝ) ^ s) * (∑' k : ℕ, aR k) := by
    rw [hg0_eq]
    have hZ := OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.tsum_even_add_odd_real ha_sum
    have hE := OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.tsum_even_add_odd_real
      (by simpa [hg0_eq] using halt_sum 0)
    have hE_even : (∑' m : ℕ, (-1 : ℝ) ^ (2 * m) * aR (2 * m)) = ∑' m : ℕ, aR (2 * m) := by
      refine tsum_congr fun m => ?_
      rw [Even.neg_one_pow (even_two_mul m), one_mul]
    have hE_odd : (∑' m : ℕ, (-1 : ℝ) ^ (2 * m + 1) * aR (2 * m + 1)) =
        -(∑' m : ℕ, aR (2 * m + 1)) := by
      rw [← tsum_neg]
      refine tsum_congr fun m => ?_
      rw [pow_succ, Even.neg_one_pow (even_two_mul m)]
      ring
    have hodd_scale : (∑' m : ℕ, aR (2 * m + 1)) = (1 / (2 : ℝ) ^ s) * (∑' m : ℕ, aR m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      dsimp only [aR]
      have hbase : ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * ((m : ℝ) + 1) := by push_cast; ring
      rw [hbase, mul_pow]
      ring
    rw [hE, hE_even, hE_odd]
    have hlin : (1 - 2 / (2 : ℝ) ^ s) * (∑' k : ℕ, aR k) =
        (∑' k : ℕ, aR k) - 2 * ((1 / (2 : ℝ) ^ s) * (∑' k : ℕ, aR k)) := by ring
    linarith
  have hmain := heuler N
  rw [heta] at hmain
  have hrem_lo : 0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * gR N k :=
    OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.alt_tsum_nonneg (halt_sum N)
      (hg_anti N)
  have hrem_hi : (∑' k : ℕ, (-1 : ℝ) ^ k * gR N k) ≤ 1 := by
    have h1 := OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.alt_tsum_le_zero_term
      (halt_sum N) (hg_anti N)
    have h2 : gR N 0 ≤ aR 0 := hg_le N 0
    have h3 : aR 0 = 1 := by simp [aR]
    linarith
  have hU_cast :
      ((∑ j ∈ Finset.range N, (2 : ℚ) ^ (N - (j + 1)) *
        ((OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.T^[j]) a) 0 : ℚ) : ℝ) =
      ∑ j ∈ Finset.range N, (2 : ℝ) ^ (N - (j + 1)) * gR j 0 := by
    push_cast
    rfl
  have hD_cast :
      (((2 : ℚ) ^ N * (1 - 2 / (2 : ℚ) ^ s) : ℚ) : ℝ) =
      (2 : ℝ) ^ N * (1 - 2 / (2 : ℝ) ^ s) := by
    push_cast
    rfl
  change ((∑ j ∈ Finset.range N, (2 : ℚ) ^ (N - (j + 1)) *
      ((OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.T^[j]) a) 0 : ℚ) : ℝ) ≤
      (((2 : ℚ) ^ N * (1 - 2 / (2 : ℚ) ^ s) : ℚ) : ℝ) * (∑' k : ℕ, aR k) ∧
    (((2 : ℚ) ^ N * (1 - 2 / (2 : ℚ) ^ s) : ℚ) : ℝ) * (∑' k : ℕ, aR k) ≤
      ((∑ j ∈ Finset.range N, (2 : ℚ) ^ (N - (j + 1)) *
        ((OMA.P_RiemannZetaValues_irrational_odd_R2_H2_R1_H1.T^[j]) a) 0 : ℚ) : ℝ) + 1
  rw [hU_cast, hD_cast]
  constructor <;> linarith
