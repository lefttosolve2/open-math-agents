import OMAStatements.S_oeis_a401456

namespace OMA.R_oeis_a401456_R1

open OMA.S_oeis_a401456 Filter Set
open scoped Topology

private theorem prime_isPrime (n : ℕ) : (prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem symbol_zero {p t : ℕ} (hp : p.Prime) :
    jacobiSym (t : ℤ) p = 0 ↔ p ∣ t := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff,
    Int.cast_natCast, ZMod.natCast_eq_zero_iff]

private theorem collision_starts {p m x y : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hxy : x < y) (hy : y < p) (h : window p m x = window p m y) :
    0 < x ∧ y + m ≤ p := by
  have coord (i : ℕ) (hi : i < m) : p ∣ x + i ↔ p ∣ y + i := by
    have he := congrFun h ⟨i, hi⟩
    change jacobiSym ((x : ℤ) + (i : ℤ)) p = jacobiSym ((y : ℤ) + (i : ℤ)) p at he
    rw [← symbol_zero hp (t := x + i), ← symbol_zero hp (t := y + i)]
    push_cast
    rw [he]
  have hx : 0 < x := by
    by_contra! hx
    have h0 : x = 0 := by omega
    have hd := (coord 0 hm).mp (by simp [h0])
    exact (by omega : y ≠ 0) (Nat.eq_zero_of_dvd_of_lt (by simpa using hd) hy)
  refine ⟨hx, ?_⟩
  by_contra! hm'
  have hd : p ∣ x + (p - y) := (coord (p - y) (by omega)).mpr (by
    rw [show y + (p - y) = p by omega])
  exact (by omega : x + (p - y) ≠ 0) (Nat.eq_zero_of_dvd_of_lt hd (by omega))

private theorem injective_iff_no_collision (p m : ℕ) :
    Set.InjOn (window p m) (Set.Iio p) ↔
      ¬ ∃ x y : ℕ, x < y ∧ y < p ∧ window p m x = window p m y := by
  constructor
  · rintro h ⟨x, y, hxy, hy, he⟩
    exact hxy.ne (h (hxy.trans hy) hy he)
  · intro h x hx y hy he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact h ⟨x, y, hxy, hy, he⟩
    · exact h ⟨y, x, hyx, hx, he.symm⟩

private theorem threshold (n m : ℕ) :
    a n ≤ m ↔ Set.InjOn (window (prime n) m) (Set.Iio (prime n)) := by
  have hprime := prime_isPrime n
  have hfull : Set.InjOn (window (prime n) (prime n)) (Set.Iio (prime n)) := by
    rw [injective_iff_no_collision]
    rintro ⟨x, y, hxy, hy, he⟩
    have h := collision_starts hprime hprime.pos hxy hy he
    omega
  have hmin : Set.InjOn (window (prime n) (a n)) (Set.Iio (prime n)) :=
    csInf_mem (show {m : ℕ | Set.InjOn (window (prime n) m) (Set.Iio (prime n))}.Nonempty from
      ⟨prime n, hfull⟩)
  constructor
  · intro h x hx y hy he
    apply hmin hx hy
    funext i
    exact congrFun he (Fin.castLE h i)
  · intro h
    exact csInf_le' (show m ∈ {m : ℕ | Set.InjOn (window (prime n) m) (Set.Iio (prime n))} from h)

/-- A signed palindrome whose reflected starting position is distinct. -/
private def Reflected (p m : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ y + m ≤ p ∧ x + y + m = p + 1 ∧
    ∀ i : Fin m, window p m x i = jacobiSym (-1) p * window p m x i.rev

/-- An equal pair of nonzero windows whose starting positions are not reflected. -/
private def Ordinary (p m : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ y + m ≤ p ∧ x + y + m ≠ p + 1 ∧
    window p m x = window p m y

private theorem reflect_coord {p m x y : ℕ} (hs : x + y + m = p + 1) (i : Fin m) :
    window p m y i = jacobiSym (-1) p * window p m x i.rev := by
  unfold window
  rw [← jacobiSym.mul_left]
  apply jacobiSym.mod_left'
  have hi : (i : ℕ) < m := i.isLt
  have hr : (i.rev : ℕ) = m - ((i : ℕ) + 1) := by simp [Fin.val_rev]
  have he : (y : ℤ) + (i : ℕ) = (-1 : ℤ) * ((x : ℤ) + (i.rev : ℕ)) + (p : ℤ) := by
    have hsum : (x : ℤ) + y + m = (p : ℤ) + 1 := by exact_mod_cast hs
    omega
  rw [he, Int.add_emod]
  simp

private theorem reflected_collision {p m : ℕ} (hm : 0 < m) (h : Reflected p m) :
    ∃ x y : ℕ, x < y ∧ y < p ∧ window p m x = window p m y := by
  obtain ⟨x, y, _, hxy, hy, hs, hsign⟩ := h
  refine ⟨x, y, hxy, by omega, ?_⟩
  funext i
  exact (hsign i).trans (reflect_coord hs i).symm

private theorem split_collision {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (h : ∃ x y : ℕ, x < y ∧ y < p ∧ window p m x = window p m y) :
    Reflected p m ∨ Ordinary p m := by
  obtain ⟨x, y, hxy, hy, he⟩ := h
  obtain ⟨hx, hy'⟩ := collision_starts hp hm hxy hy he
  by_cases hs : x + y + m = p + 1
  · exact Or.inl ⟨x, y, hx, hxy, hy', hs, fun i => (congrFun he i).trans (reflect_coord hs i)⟩
  · exact Or.inr ⟨x, y, hx, hxy, hy', hs, he⟩

/-- An odd nonzero window cannot be an antipalindrome. -/
private theorem no_odd_antipalindrome {p m : ℕ} (hp : p.Prime)
    (hsign : jacobiSym (-1) p = -1) (hm : m % 2 = 1) : ¬ Reflected p m := by
  rintro ⟨x, y, hx, hxy, hy, _, hsym⟩
  let i : Fin m := ⟨m / 2, by omega⟩
  have hre : i.rev = i := by
    apply Fin.ext
    rw [Fin.val_rev]
    change m - (m / 2 + 1) = m / 2
    omega
  have h := hsym i
  rw [hre, hsign] at h
  have hz : window p m x i = 0 := by linarith
  have hd : p ∣ x + (i : ℕ) := (symbol_zero hp).mp (by
    simpa [window, Nat.cast_add] using hz)
  have hi : (i : ℕ) < m := i.isLt
  exact (by omega : x + (i : ℕ) ≠ 0) (Nat.eq_zero_of_dvd_of_lt hd (by omega))

private noncomputable def logPrime (n : ℕ) : ℝ := Real.logb 2 (prime n)

private theorem one_le_logPrime (n : ℕ) : 1 ≤ logPrime n := by
  have h : (2 : ℝ) ≤ prime n := by exact_mod_cast (prime_isPrime n).two_le
  simpa [logPrime, Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))] using
    Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ)) (by norm_num : 0 < (2 : ℝ)) h

private noncomputable def width (c : ℝ) (n : ℕ) : ℕ := ⌊c * logPrime n⌋₊

private noncomputable def evenWidth (c : ℝ) (n : ℕ) : ℕ :=
  2 * ((width c n + 1) / 2)

private theorem width_le_evenWidth (c : ℝ) (n : ℕ) : width c n ≤ evenWidth c n := by
  unfold evenWidth
  omega

private noncomputable def proportion (B : Set ℕ) (N : ℕ) : ℝ :=
  ((B ∩ Set.Iic N).ncard : ℝ) / N

private def DensityZero (B : Set ℕ) : Prop := Tendsto (proportion B) atTop (𝓝 0)

private theorem proportion_mono {B C : Set ℕ} (h : B ⊆ C) (N : ℕ) :
    proportion B N ≤ proportion C N := by
  unfold proportion
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter h (Set.Subset.rfl))
    ((Set.finite_Iic N).subset Set.inter_subset_right)

private theorem proportion_nonneg (B : Set ℕ) (N : ℕ) : 0 ≤ proportion B N := by
  unfold proportion
  positivity

private theorem density_mono {B C : Set ℕ} (h : B ⊆ C) (hC : DensityZero C) : DensityZero B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
    (proportion_nonneg B) (proportion_mono h)

private theorem density_union {B C : Set ℕ} (hB : DensityZero B) (hC : DensityZero C) :
    DensityZero (B ∪ C) := by
  unfold DensityZero at *
  have hsum : Tendsto (fun N => proportion B N + proportion C N) atTop (𝓝 0) := by
    simpa using hB.add hC
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (proportion_nonneg _)
  intro N
  unfold proportion
  dsimp only
  rw [← add_div, Set.union_inter_distrib_right]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast Set.ncard_union_le (B ∩ Set.Iic N) (C ∩ Set.Iic N)

private theorem complement_density {A : Set ℕ} (h : DensityZero Aᶜ) :
    Tendsto (proportion A) atTop (𝓝 1) := by
  have htotal : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hh : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [add_div, div_self hn]
  have ht : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N - proportion Aᶜ N) atTop (𝓝 1) := by
    simpa using htotal.sub h
  apply ht.congr
  intro N
  have hcard : (A ∩ Set.Iic N).ncard + (Aᶜ ∩ Set.Iic N).ncard = N + 1 := by
    have hd : Disjoint (A ∩ Set.Iic N) (Aᶜ ∩ Set.Iic N) :=
      disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
    rw [← Set.ncard_union_eq hd ((Set.finite_Iic N).subset Set.inter_subset_right)
      ((Set.finite_Iic N).subset Set.inter_subset_right), ← Set.union_inter_distrib_right,
      Set.union_compl_self, Set.univ_inter]
    simp
  have he : ((A ∩ Set.Iic N).ncard : ℝ) + ((Aᶜ ∩ Set.Iic N).ncard : ℝ) = N + 1 := by
    exact_mod_cast hcard
  unfold proportion
  rw [← he, add_div, add_sub_cancel_right]

private theorem density_diagonal (f : ℕ → ℝ) (l : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → DensityZero {n | ε ≤ |f n - l|}) :
    ∃ A : Set ℕ, Tendsto (proportion A) atTop (𝓝 1) ∧
      Tendsto f (atTop ⊓ principal A) (𝓝 l) := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let B : ℕ → Set ℕ := fun k => {n | δ k ≤ |f n - l|}
  have hδpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hB : Monotone B := by
    intro j k hjk n hn
    change δ j ≤ |f n - l| at hn
    change δ k ≤ |f n - l|
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hjk 1)).trans hn
  have hcut (k : ℕ) : ∃ N : ℕ, k ≤ N ∧ ∀ n ≥ N, proportion (B k) n < δ k := by
    have hb : DensityZero (B k) := h (δ k) (hδpos k)
    have he := (tendsto_order.mp hb).2 (δ k) (hδpos k)
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    exact ⟨max N k, le_max_right _ _, fun n hn => hN n ((le_max_left _ _).trans hn)⟩
  choose cutoff hcutLe hcutBound using hcut
  let A : Set ℕ := {n | ∀ k, cutoff k ≤ n → n ∉ B k}
  refine ⟨A, complement_density ?_, ?_⟩
  · apply tendsto_order.mpr
    constructor
    · intro ε hε
      exact Eventually.of_forall fun N => hε.trans_le (proportion_nonneg _ N)
    · intro ε hε
      obtain ⟨j, hj⟩ := eventually_atTop.mp ((tendsto_order.mp hδ).2 ε hε)
      filter_upwards [eventually_ge_atTop (cutoff j)] with N hN
      let k := Nat.findGreatest (fun i => cutoff i ≤ N) N
      have hjk : j ≤ k := Nat.le_findGreatest ((hcutLe j).trans hN) hN
      have hk : cutoff k ≤ N :=
        Nat.findGreatest_spec (P := fun i => cutoff i ≤ N) ((hcutLe j).trans hN) hN
      have hsub : Aᶜ ∩ Set.Iic N ⊆ B k ∩ Set.Iic N := by
        intro n hn
        have hnA : ¬ ∀ i, cutoff i ≤ n → n ∉ B i := hn.1
        push Not at hnA
        obtain ⟨i, hin, hi⟩ := hnA
        have hiN := hin.trans hn.2
        have hik : i ≤ k := Nat.le_findGreatest ((hcutLe i).trans hiN) hiN
        exact ⟨hB hik hi, hn.2⟩
      have hp : proportion Aᶜ N ≤ proportion (B k) N := by
        unfold proportion
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        exact_mod_cast Set.ncard_le_ncard hsub ((Set.finite_Iic N).subset Set.inter_subset_right)
      exact hp.trans_lt ((hcutBound k N hk).trans (hj k hjk))
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.mp hδ).2 ε hε)
    apply eventually_inf_principal.mpr
    filter_upwards [eventually_ge_atTop (cutoff k)] with n hn hnA
    have hbad : ¬ δ k ≤ |f n - l| := hnA k hn
    rw [Real.dist_eq]
    exact (lt_of_not_ge hbad).trans (hk k le_rfl)

/-- Round the short window length up to an even number so both palindromes and
antipalindromes can supply a collision on almost all indices. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    DensityZero {n | ¬ Reflected (prime n) (evenWidth (2 - ε) n)}

/-- Above the threshold, signed palindromes with distinct reflected starts are exceptional. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    DensityZero {n | Reflected (prime n) (width (2 + ε) n)}

/-- Above the threshold, collisions of nonreflected windows are exceptional. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    DensityZero {n | Ordinary (prime n) (width (2 + ε) n)}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a401456.main := by
  intro hshort href hord
  let f : ℕ → ℝ := fun n => (a n : ℝ) / logPrime n
  apply density_diagonal f 2
  intro ε hε
  let τ := min (ε / 2) (1 / 2 : ℝ)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ1 : τ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hτε : τ < ε := (min_le_left _ _).trans_lt (by linarith)
  apply density_mono _ (density_union (density_union (hshort τ hτ hτ1) (href τ hτ hτ1)) (hord τ hτ hτ1))
  intro n hn
  by_contra hnot
  have hs : Reflected (prime n) (evenWidth (2 - τ) n) := by
    by_contra h
    exact hnot (Or.inl (Or.inl h))
  have hr : ¬ Reflected (prime n) (width (2 + τ) n) := fun h => hnot (Or.inl (Or.inr h))
  have ho : ¬ Ordinary (prime n) (width (2 + τ) n) := fun h => hnot (Or.inr h)
  have hlog : 0 < logPrime n := lt_of_lt_of_le (by norm_num) (one_le_logPrime n)
  have hlow : 0 < width (2 - τ) n := by
    apply Nat.succ_le_iff.mp
    apply Nat.le_floor
    norm_num
    nlinarith [one_le_logPrime n, mul_nonneg (show 0 ≤ 1 - τ by linarith)
      (sub_nonneg.mpr (one_le_logPrime n))]
  have hupp : 0 < width (2 + τ) n := by
    apply Nat.succ_le_iff.mp
    apply Nat.le_floor
    norm_num
    nlinarith [one_le_logPrime n, mul_nonneg hτ.le hlog.le]
  have haLow : ¬ a n ≤ width (2 - τ) n := by
    intro ha
    have hw := width_le_evenWidth (2 - τ) n
    have hinj := (threshold _ _).mp (ha.trans hw)
    exact (injective_iff_no_collision _ _).mp hinj (reflected_collision (hlow.trans_le hw) hs)
  have haUpp : a n ≤ width (2 + τ) n := by
    apply (threshold _ _).mpr
    rw [injective_iff_no_collision]
    intro hc
    exact (split_collision (prime_isPrime n) hupp hc).elim hr ho
  have hfLow : 2 - τ < f n := by
    by_contra! hh
    have hh' : (a n : ℝ) ≤ (2 - τ) * logPrime n := (div_le_iff₀ hlog).mp hh
    exact haLow (Nat.le_floor hh')
  have hfUpp : f n ≤ 2 + τ := (div_le_iff₀ hlog).mpr <|
    (show (a n : ℝ) ≤ (width (2 + τ) n : ℝ) by exact_mod_cast haUpp).trans <|
      Nat.floor_le (by positivity)
  have habs : |f n - 2| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge hn) habs

end OMA.R_oeis_a401456_R1
