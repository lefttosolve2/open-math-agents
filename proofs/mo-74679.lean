import OMAStatements.S_mo_74679
import Mathlib

/-!
# Proof for mo-74679 (MathOverflow 74679)

AI-assisted (Claude). Credit: @timlantin.

Möbius inversion removes the coprimality condition:
`∑_{(k,q)=1} f(k) = ∑_{d ∣ q} μ(d) ∑_{d ∣ k} f(k)` and `φ(q)/q = ∑_{d ∣ q} μ(d)/d`.
For each `d` a first-order Euler summation bound
`|∑_{a < k ≤ b, d ∣ k} f(k) - (1/d) ∫_a^b f| ≤ 2 sup|f| + ∫_a^b |f'|`
is proved by comparing each `f(dj)` with the average of `f` over the block ending at `dj`
(the first block is cut off at `a`), using `|f(y) - f(x)| ≤ ∫_x^y |f'|`. Summing over the
`τ(q)` divisors gives the claim with `C = 2`.
-/

namespace OMA.P74679

open MeasureTheory

theorem var_bound {A B : ℝ} (hAB : A < B) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc A B))
    {x y : ℝ} (hx : A ≤ x) (hxy : x ≤ y) (hy : y ≤ B) :
    |f y - f x| ≤ ∫ t in x..y, |derivWithin f (Set.Icc A B) t| := by
  have hgc : ContinuousOn (derivWithin f (Set.Icc A B)) (Set.Icc A B) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hAB) le_rfl
  have hsub : Set.Icc x y ⊆ Set.Icc A B := Set.Icc_subset_Icc hx hy
  have hint : IntervalIntegrable (derivWithin f (Set.Icc A B)) volume x y :=
    (hgc.mono hsub).intervalIntegrable_of_Icc hxy
  have hFTC : ∫ t in x..y, derivWithin f (Set.Icc A B) t = f y - f x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hf.continuousOn.mono hsub)
      ?_ hint
    intro t ht
    have htI : Set.Icc A B ∈ nhds t :=
      Icc_mem_nhds (lt_of_le_of_lt hx ht.1) (lt_of_lt_of_le ht.2 hy)
    have hd : DifferentiableWithinAt ℝ f (Set.Icc A B) t :=
      hf.differentiableOn_one t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
    exact hd.hasDerivWithinAt.hasDerivAt htI
  rw [← hFTC]
  exact intervalIntegral.abs_integral_le_integral_abs hxy

theorem block {A B : ℝ} (hAB : A < B) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc A B))
    {M : ℝ} (hM : ∀ x ∈ Set.Icc A B, |f x| ≤ M) {x m D : ℝ} (hx : A ≤ x) (hxm : x ≤ m)
    (hm : m ≤ B) (hD : 0 < D) (hmD : m - x ≤ D) :
    |f m - 1 / D * ∫ t in x..m, f t| ≤
      (∫ t in x..m, |derivWithin f (Set.Icc A B) t|) + M * (1 - (m - x) / D) := by
  have hgc : ContinuousOn (fun t => |derivWithin f (Set.Icc A B) t|) (Set.Icc A B) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hAB) le_rfl).abs
  have hgi : ∀ u v, A ≤ u → u ≤ v → v ≤ B →
      IntervalIntegrable (fun t => |derivWithin f (Set.Icc A B) t|) volume u v :=
    fun u v hu huv hv => (hgc.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∫ t in x..m, |derivWithin f (Set.Icc A B) t| := ⟨_, rfl⟩
  rw [← hV]
  have hsub : Set.Icc x m ⊆ Set.Icc A B := Set.Icc_subset_Icc hx hm
  have hfi : IntervalIntegrable f volume x m :=
    (hf.continuousOn.mono hsub).intervalIntegrable_of_Icc hxm
  have hV0 : 0 ≤ V := by
    rw [hV]; exact intervalIntegral.integral_nonneg hxm (fun t _ => abs_nonneg _)
  have hpt : ∀ t ∈ Set.uIoc x m, ‖f m - f t‖ ≤ V := by
    intro t ht
    rw [Set.uIoc_of_le hxm] at ht
    have h1 := var_bound hAB hf (hx.trans ht.1.le) ht.2 hm
    have h2 : (∫ s in x..t, |derivWithin f (Set.Icc A B) s|) +
        ∫ s in t..m, |derivWithin f (Set.Icc A B) s| = V := by
      rw [hV]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hgi x t hx ht.1.le (ht.2.trans hm)) (hgi t m (hx.trans ht.1.le) ht.2 hm)
    have h3 : 0 ≤ ∫ s in x..t, |derivWithin f (Set.Icc A B) s| :=
      intervalIntegral.integral_nonneg ht.1.le (fun t _ => abs_nonneg _)
    rw [Real.norm_eq_abs]; linarith
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hI2 : ∫ t in x..m, (f m - f t) = (m - x) * f m - ∫ t in x..m, f t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hfi,
      intervalIntegral.integral_const, smul_eq_mul]
  have hfm : |f m| ≤ M := hM m ⟨hx.trans hxm, hm⟩
  have key : f m - 1 / D * ∫ t in x..m, f t =
      1 / D * (∫ t in x..m, (f m - f t)) + f m * (1 - (m - x) / D) := by
    rw [hI2]; field_simp; ring
  rw [key]
  have hr : 0 ≤ 1 - (m - x) / D := by rw [sub_nonneg, div_le_one hD]; exact hmD
  have hD1 : (0:ℝ) ≤ 1 / D := by positivity
  have h4 : |1 / D * ∫ t in x..m, (f m - f t)| ≤ V := by
    rw [abs_mul, abs_of_nonneg hD1]
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxm)] at hI
    calc 1 / D * |∫ t in x..m, (f m - f t)| ≤ 1 / D * (V * (m - x)) :=
          mul_le_mul_of_nonneg_left hI hD1
      _ = V * ((m - x) / D) := by ring
      _ ≤ V * 1 := mul_le_mul_of_nonneg_left ((div_le_one hD).2 hmD) hV0
      _ = V := mul_one V
  have h5 : |f m * (1 - (m - x) / D)| ≤ M * (1 - (m - x) / D) := by
    rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_right hfm hr
  exact (abs_add_le _ _).trans (add_le_add h4 h5)

theorem flt (a : ℝ) (d : ℕ) (hd : 0 < d) (c : ℤ) :
    ⌊a⌋ < (d : ℤ) * c ↔ ⌊a / (d : ℝ)⌋ < c := by
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  rw [Int.floor_lt, Int.floor_lt, div_lt_iff₀ hD]; push_cast; rw [mul_comm]

theorem fle (b : ℝ) (d : ℕ) (hd : 0 < d) (c : ℤ) :
    (d : ℤ) * c ≤ ⌊b⌋ ↔ c ≤ ⌊b / (d : ℝ)⌋ := by
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  rw [Int.le_floor, Int.le_floor, le_div_iff₀ hD]; push_cast; rw [mul_comm]

theorem perD {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc a b))
    {M : ℝ} (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) (d : ℕ) (hd : 0 < d) :
    |(∑ k ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => (d : ℤ) ∣ k), f (k : ℝ)) -
        1 / (d : ℝ) * ∫ x in a..b, f x| ≤
      2 * M + ∫ x in a..b, |derivWithin f (Set.Icc a b) x| := by
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a ⟨le_rfl, hab.le⟩)
  have hgc : ContinuousOn (fun t => |derivWithin f (Set.Icc a b) t|) (Set.Icc a b) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).abs
  have hgi : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun t => |derivWithin f (Set.Icc a b) t|) volume u v :=
    fun u v hu huv hv => (hgc.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have hfi : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v :=
    fun u v hu huv hv =>
      (hf.continuousOn.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℤ, j0 = ⌊a / (d:ℝ)⌋ := ⟨_, rfl⟩
  have hj0a : (d:ℝ) * j0 ≤ a := by
    have h := Int.floor_le (a / (d:ℝ))
    rw [← hj0, le_div_iff₀ hD] at h; linarith
  have hj0b : a < (d:ℝ) * (j0 + 1) := by
    have h := Int.lt_floor_add_one (a / (d:ℝ))
    rw [← hj0, div_lt_iff₀ hD] at h; linarith
  have hj1 : j0 ≤ ⌊b / (d:ℝ)⌋ := by
    rw [hj0]; exact Int.floor_le_floor (div_le_div_of_nonneg_right hab.le hD.le)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ⌊b / (d:ℝ)⌋ - j0 :=
    ⟨(⌊b / (d:ℝ)⌋ - j0).toNat, Int.toNat_of_nonneg (by omega)⟩
  have he : ((⌊b / (d:ℝ)⌋ : ℤ) : ℝ) = j0 + n := by
    have h := congrArg (Int.cast : ℤ → ℝ) hn
    push_cast at h; linarith
  have hnb1 : (d:ℝ) * (j0 + n) ≤ b := by
    have h := Int.floor_le (b / (d:ℝ))
    rw [he, le_div_iff₀ hD] at h; linarith
  have hnb2 : b < (d:ℝ) * (j0 + n + 1) := by
    have h := Int.lt_floor_add_one (b / (d:ℝ))
    rw [he, div_lt_iff₀ hD] at h; linarith
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, ∀ i, p i = max a ((d:ℝ) * (j0 + (i:ℝ))) := ⟨_, fun _ => rfl⟩
  have hp0 : p 0 = a := by
    rw [hp]; exact max_eq_left (by push_cast; linarith)
  have hpr : ∀ i : ℕ, (d:ℝ) * (j0 + (i:ℝ)) ≤ p i := fun i => by rw [hp]; exact le_max_right _ _
  have hpa : ∀ i, a ≤ p i := fun i => by rw [hp]; exact le_max_left _ _
  have hpS : ∀ i : ℕ, p (i+1) = (d:ℝ) * (j0 + ((i:ℝ) + 1)) := by
    intro i
    rw [hp]; push_cast
    apply max_eq_right
    have hi0 : (0:ℝ) ≤ (d:ℝ) * i := by positivity
    linarith
  have hpmono : ∀ i, p i ≤ p (i+1) := by
    intro i
    rw [hp i, hp (i+1)]
    refine max_le_max le_rfl (mul_le_mul_of_nonneg_left ?_ hD.le)
    push_cast; linarith
  have hpstep : ∀ i, p (i+1) - p i ≤ d := by
    intro i
    have h1 := hpS i
    have h2 := hpr i
    linarith
  have hpb : ∀ i : ℕ, i ≤ n → p i ≤ b := by
    intro i hi
    rw [hp]
    refine max_le hab.le (le_trans (mul_le_mul_of_nonneg_left ?_ hD.le) hnb1)
    have : (i:ℝ) ≤ n := by exact_mod_cast hi
    linarith
  have hS : ∑ k ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => (d : ℤ) ∣ k), f (k : ℝ) =
      ∑ i ∈ Finset.range n, f (p (i+1)) := by
    symm
    refine Finset.sum_bij (fun i _ => (d:ℤ) * (j0 + ((i:ℤ) + 1))) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' := Finset.mem_range.1 hi
      beta_reduce
      rw [Finset.mem_filter, Finset.mem_Ioc, flt a d hd, fle b d hd, ← hj0]
      exact ⟨⟨by omega, by omega⟩, dvd_mul_right _ _⟩
    · intro i _ i' _ h
      have h' := mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0) h
      omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      obtain ⟨⟨h1, h2⟩, c, rfl⟩ := hk
      rw [flt a d hd, ← hj0] at h1
      rw [fle b d hd] at h2
      refine ⟨(c - j0 - 1).toNat, Finset.mem_range.2 (by omega), ?_⟩
      beta_reduce
      congr 1; omega
    · intro i _
      rw [hpS]
      exact congrArg f (by push_cast; ring)
  have hsumf : ∑ i ∈ Finset.range n, ∫ t in p i..p (i+1), f t = ∫ t in p 0..p n, f t :=
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k hk => hfi _ _ (hpa k) (hpmono k) (hpb (k+1) hk))
  have hsumg : ∑ i ∈ Finset.range n, ∫ t in p i..p (i+1), |derivWithin f (Set.Icc a b) t| =
      ∫ t in p 0..p n, |derivWithin f (Set.Icc a b) t| :=
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k hk => hgi _ _ (hpa k) (hpmono k) (hpb (k+1) hk))
  have htel : ∑ i ∈ Finset.range n, M * (1 - (p (i+1) - p i) / d) =
      M * (n - (p n - p 0) / d) := by
    have h := Finset.sum_range_sub p n
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, h]
    simp
  have hblock : ∀ i ∈ Finset.range n, |f (p (i+1)) - 1 / (d:ℝ) * ∫ t in p i..p (i+1), f t| ≤
      (∫ t in p i..p (i+1), |derivWithin f (Set.Icc a b) t|) +
        M * (1 - (p (i+1) - p i) / d) :=
    fun i hi => block hab hf hM (hpa i) (hpmono i) (hpb (i+1) (Finset.mem_range.1 hi)) hD
      (hpstep i)
  have hsplit : ∫ t in a..b, f t = (∫ t in a..p n, f t) + ∫ t in p n..b, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hfi a (p n) le_rfl (hpa n) (hpb n le_rfl))
      (hfi (p n) b (hpa n) (hpb n le_rfl) le_rfl)).symm
  have hD1 : (0:ℝ) ≤ 1 / (d:ℝ) := by positivity
  have htail : |1 / (d:ℝ) * ∫ t in p n..b, f t| ≤ M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := p n) (b := b) (C := M)
      (f := f) (fun t ht => by
        rw [Set.uIoc_of_le (hpb n le_rfl)] at ht
        rw [Real.norm_eq_abs]
        exact hM t ⟨(hpa n).trans ht.1.le, ht.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hpb n le_rfl))] at h
    rw [abs_mul, abs_of_nonneg hD1]
    have hbn : b - p n ≤ d := by
      have := hpr n
      linarith
    calc 1 / (d:ℝ) * |∫ t in p n..b, f t| ≤ 1 / (d:ℝ) * (M * (b - p n)) :=
          mul_le_mul_of_nonneg_left h hD1
      _ = M * ((b - p n) / d) := by ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left ((div_le_one hD).2 hbn) hM0
      _ = M := mul_one M
  have hdecomp : (∑ k ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => (d : ℤ) ∣ k), f (k : ℝ)) -
        1 / (d : ℝ) * ∫ x in a..b, f x =
      (∑ i ∈ Finset.range n, (f (p (i+1)) - 1 / (d:ℝ) * ∫ t in p i..p (i+1), f t)) -
        1 / (d:ℝ) * ∫ t in p n..b, f t := by
    rw [hS, hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumf, hp0]; ring
  rw [hdecomp]
  have h1 : (∫ t in a..p n, |derivWithin f (Set.Icc a b) t|) ≤
      ∫ t in a..b, |derivWithin f (Set.Icc a b) t| := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hgi a (p n) le_rfl (hpa n) (hpb n le_rfl)) (hgi (p n) b (hpa n) (hpb n le_rfl) le_rfl)
    have h' : 0 ≤ ∫ t in p n..b, |derivWithin f (Set.Icc a b) t| :=
      intervalIntegral.integral_nonneg (hpb n le_rfl) (fun t _ => abs_nonneg _)
    linarith
  have h2 : (n:ℝ) - (p n - a) / d ≤ 1 := by
    have h : (n:ℝ) - 1 ≤ (p n - a) / d := by
      rw [le_div_iff₀ hD]
      have := hpr n
      linarith
    linarith
  calc |(∑ i ∈ Finset.range n, (f (p (i+1)) - 1 / (d:ℝ) * ∫ t in p i..p (i+1), f t)) -
        1 / (d:ℝ) * ∫ t in p n..b, f t|
      ≤ |∑ i ∈ Finset.range n, (f (p (i+1)) - 1 / (d:ℝ) * ∫ t in p i..p (i+1), f t)| +
        |1 / (d:ℝ) * ∫ t in p n..b, f t| := abs_sub _ _
    _ ≤ (∑ i ∈ Finset.range n, ((∫ t in p i..p (i+1), |derivWithin f (Set.Icc a b) t|) +
          M * (1 - (p (i+1) - p i) / d))) + M :=
        add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hblock)) htail
    _ = (∫ t in a..p n, |derivWithin f (Set.Icc a b) t|) + M * (n - (p n - a) / d) + M := by
        rw [Finset.sum_add_distrib, hsumg, htel, hp0]
    _ ≤ (∫ t in a..b, |derivWithin f (Set.Icc a b) t|) + M * 1 + M :=
        add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hM0)) le_rfl
    _ = 2 * M + ∫ x in a..b, |derivWithin f (Set.Icc a b) x| := by ring

end OMA.P74679

open OMA.P74679 in
theorem OMA.solution : type_of% @OMA.S_mo_74679.main := by
  refine ⟨2, ?_⟩
  intro a b hab f hf q hq
  have hbdd : BddAbove ((fun x => |f x|) '' Set.Icc a b) :=
    isCompact_Icc.bddAbove_image hf.continuousOn.abs
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = sSup ((fun x => |f x|) '' Set.Icc a b) := ⟨_, rfl⟩
  have hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M := fun x hx => by
    rw [hMdef]; exact le_csSup hbdd ⟨x, hx, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  rw [← hMdef]
  have hV0 : 0 ≤ ∫ x in a..b, |derivWithin f (Set.Icc a b) x| :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => abs_nonneg _)
  have hmu : ∀ n : ℕ, ∑ i ∈ n.divisors, ArithmeticFunction.moebius i = if n = 1 then 1 else 0 := by
    intro n
    have h := congrArg (fun F : ArithmeticFunction ℤ => F n)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  have hid1 : ∑ k ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => Int.gcd k q = 1), f (k : ℝ) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        ∑ k ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => (d : ℤ) ∣ k), f (k : ℝ) := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hfil : q.divisors.filter (fun d : ℕ => (d:ℤ) ∣ k) = (Int.gcd k q).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hg0 : Int.gcd k q ≠ 0 := by
        rw [Ne, Int.gcd_eq_zero_iff]; rintro ⟨_, h⟩; exact hq.ne' (by exact_mod_cast h)
      have hdvd : d ∣ Int.gcd k q ↔ (d:ℤ) ∣ k ∧ d ∣ q := by
        show d ∣ Nat.gcd k.natAbs (q:ℤ).natAbs ↔ _
        rw [Nat.dvd_gcd_iff, Int.natAbs_natCast, Int.natCast_dvd]
      rw [hdvd]; constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, hg0⟩
      · rintro ⟨⟨h2, h1⟩, _⟩; exact ⟨⟨h1, hq.ne'⟩, h2⟩
    rw [← Finset.sum_filter, hfil, ← Finset.sum_mul]
    have h' : (∑ i ∈ (Int.gcd k q).divisors, ((ArithmeticFunction.moebius i : ℤ) : ℝ)) =
        if Int.gcd k q = 1 then 1 else 0 := by
      rw [← Int.cast_sum, hmu]; split_ifs <;> simp
    rw [h']; split_ifs <;> simp
  have hid2 : (Nat.totient q : ℝ) / q =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 / (d:ℝ)) := by
    have h2 : ∑ x ∈ q.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (x.2 : ℝ)
        = (Nat.totient q : ℝ) :=
      (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
        (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).1
        (fun n _ => by exact_mod_cast Nat.sum_totient n) q hq
    have h3 : ∑ x ∈ q.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (x.2 : ℝ)
        = ∑ i ∈ q.divisors, ((ArithmeticFunction.moebius i : ℤ) : ℝ) * ((q / i : ℕ) : ℝ) :=
      Nat.sum_divisorsAntidiagonal (f := fun i j => ((ArithmeticFunction.moebius i : ℤ) : ℝ) * (j : ℝ))
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [← h2, h3, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Nat.dvd_of_mem_divisors hi
    have hi0 : (i:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hi).ne'
    rw [Nat.cast_div hi' hi0]
    field_simp
  have hper : ∀ d ∈ q.divisors,
      |(∑ k ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => (d : ℤ) ∣ k), f (k : ℝ)) -
        1 / (d : ℝ) * ∫ x in a..b, f x| ≤
      2 * M + ∫ x in a..b, |derivWithin f (Set.Icc a b) x| :=
    fun d hd => perD hab hf hM d (Nat.pos_of_mem_divisors hd)
  have hmu1 : ∀ d : ℕ, |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
    intro d
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [hid1, hid2, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ =>
    2 * M + ∫ x in a..b, |derivWithin f (Set.Icc a b) x|) ?_) ?_
  · intro d hd
    have e : ∀ S I : ℝ, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * S -
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 / (d:ℝ)) * I =
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (S - 1 / (d:ℝ) * I) := fun S I => by ring
    rw [e, abs_mul]
    calc _ ≤ 1 * (2 * M + ∫ x in a..b, |derivWithin f (Set.Icc a b) x|) :=
          mul_le_mul (hmu1 d) (hper d hd) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [Finset.sum_const, nsmul_eq_mul]
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) q.divisors.card) hV0
    have h' := mul_nonneg (Nat.cast_nonneg (α := ℝ) q.divisors.card) hM0
    nlinarith
