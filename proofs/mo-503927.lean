import OMAStatements.S_mo_503927
import Mathlib

namespace OMA.P_mo_503927

open Filter Topology

private lemma integral_sub_pow (s t : ℝ) (j : ℕ) :
    ∫ u in s..t, (u - s) ^ j = (t - s) ^ (j + 1) / ((j : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ j) s]
  rw [sub_self, integral_pow]
  simp

private lemma choose_mul_step (n j : ℕ) :
    ((n + j).choose j : ℝ) * (n : ℝ) / ((j : ℝ) + 1) = ((n + j).choose (j + 1) : ℝ) := by
  have h1 : (n + j).choose (j + 1) * (j + 1) = (n + j).choose j * n := by
    have h := Nat.choose_succ_right_eq (n + j) j
    have hsub : n + j - j = n := by omega
    rw [hsub] at h
    exact h
  have h2 : ((n + j).choose (j + 1) : ℝ) * ((j : ℝ) + 1) = ((n + j).choose j : ℝ) * (n : ℝ) := by
    exact_mod_cast h1
  rw [div_eq_iff (by positivity : (j : ℝ) + 1 ≠ 0)]
  linarith

private lemma iter_bound (C T s η M : ℝ) (f : ℕ → ℝ → ℝ)
    (hC : 0 < C) (hs : 0 ≤ s) (hη : 0 ≤ η) (hM : 0 ≤ M) :
    ∀ k n : ℕ, 1 ≤ n →
      (∀ m, n ≤ m → m ≤ n + k → ContinuousOn (f m) (Set.Icc 0 T)) →
      (∀ m, n ≤ m → m ≤ n + k → ∀ t ∈ Set.Icc s T, f m t ≤ M) →
      (∀ m, n ≤ m → m < n + k → ∀ t ∈ Set.Icc s T,
        f m t ≤ η + C * (m : ℝ) * ∫ u in s..t, (f (m + 1) u + f m u)) →
      ∀ t ∈ Set.Icc s T,
        f n t ≤ η * (∑ j ∈ Finset.range k, ((n + j - 1).choose j : ℝ) * (2 * C * (t - s)) ^ j) +
          M * ((n + k - 1).choose k : ℝ) * (2 * C * (t - s)) ^ k := by
  intro k
  induction k with
  | zero =>
    intro n hn _ hbd _ t ht
    simpa using hbd n le_rfl le_rfl t ht
  | succ k ih =>
    intro n hn hcont hbd hineq t ht
    have hst : s ≤ t := ht.1
    have htT : t ≤ T := ht.2
    have hstep := hineq n le_rfl (by omega) t ht
    have hsub : Set.uIcc s t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le hst]
      intro u hu
      exact ⟨hs.trans hu.1, hu.2.trans htT⟩
    have hint_lhs : IntervalIntegrable (fun u => f (n + 1) u + f n u) MeasureTheory.volume s t := by
      have hc1 : ContinuousOn (f (n + 1)) (Set.uIcc s t) :=
        (hcont (n + 1) (by omega) (by omega)).mono hsub
      have hc2 : ContinuousOn (f n) (Set.uIcc s t) :=
        (hcont n le_rfl (by omega)).mono hsub
      exact (hc1.add hc2).intervalIntegrable
    let g : ℝ → ℝ := fun u =>
      2 * η * (∑ j ∈ Finset.range k, ((n + j).choose j : ℝ) * (2 * C * (u - s)) ^ j) +
      2 * M * ((n + k).choose k : ℝ) * (2 * C * (u - s)) ^ k
    have hint_rhs : IntervalIntegrable g MeasureTheory.volume s t := by
      have hc : Continuous g := by
        unfold g
        fun_prop
      exact hc.intervalIntegrable s t
    have hmono : ∀ u ∈ Set.Icc s t, f (n + 1) u + f n u ≤ g u := by
      intro u hu
      have huT : u ∈ Set.Icc s T := ⟨hu.1, hu.2.trans htT⟩
      have h1 := ih (n + 1) (by omega)
        (fun m hm1 hm2 => hcont m (by omega) (by omega))
        (fun m hm1 hm2 => hbd m (by omega) (by omega))
        (fun m hm1 hm2 => hineq m (by omega) (by omega))
        u huT
      have h2 := ih n hn
        (fun m hm1 hm2 => hcont m hm1 (by omega))
        (fun m hm1 hm2 => hbd m hm1 (by omega))
        (fun m hm1 hm2 => hineq m hm1 (by omega))
        u huT
      have hnonneg : 0 ≤ 2 * C * (u - s) := by nlinarith [hu.1]
      have hsum_le :
          ∑ j ∈ Finset.range k, ((n + j - 1).choose j : ℝ) * (2 * C * (u - s)) ^ j ≤
          ∑ j ∈ Finset.range k, ((n + j).choose j : ℝ) * (2 * C * (u - s)) ^ j := by
        apply Finset.sum_le_sum
        intro j _
        have hch : (n + j - 1).choose j ≤ (n + j).choose j := Nat.choose_le_choose j (by omega)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (pow_nonneg hnonneg j)
      have htail_le :
          ((n + k - 1).choose k : ℝ) * (2 * C * (u - s)) ^ k ≤
          ((n + k).choose k : ℝ) * (2 * C * (u - s)) ^ k := by
        have hch : (n + k - 1).choose k ≤ (n + k).choose k := Nat.choose_le_choose k (by omega)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (pow_nonneg hnonneg k)
      have h1' : f (n + 1) u ≤
          η * (∑ j ∈ Finset.range k, ((n + j).choose j : ℝ) * (2 * C * (u - s)) ^ j) +
          M * ((n + k).choose k : ℝ) * (2 * C * (u - s)) ^ k := by
        convert h1 using 2 <;> simp [Nat.add_sub_cancel]
      have h2' : f n u ≤
          η * (∑ j ∈ Finset.range k, ((n + j).choose j : ℝ) * (2 * C * (u - s)) ^ j) +
          M * ((n + k).choose k : ℝ) * (2 * C * (u - s)) ^ k := by
        have hm1 := mul_le_mul_of_nonneg_left hsum_le hη
        have hm2 := mul_le_mul_of_nonneg_left htail_le hM
        linarith
      unfold g
      linarith
    have hint_le : ∫ u in s..t, (f (n + 1) u + f n u) ≤ ∫ u in s..t, g u :=
      intervalIntegral.integral_mono_on hst hint_lhs hint_rhs hmono
    have hterm : ∀ (c : ℝ) (j : ℕ),
        ∫ u in s..t, c * (2 * C * (u - s)) ^ j =
          c * (2 * C) ^ j * ((t - s) ^ (j + 1) / ((j : ℝ) + 1)) := by
      intro c j
      have hrew : (fun u => c * (2 * C * (u - s)) ^ j) =
          (fun u => (c * (2 * C) ^ j) * (u - s) ^ j) := by
        funext u
        rw [mul_pow, mul_assoc]
      rw [hrew, intervalIntegral.integral_const_mul, integral_sub_pow]
    have hg_int : ∫ u in s..t, g u =
        2 * η * (∑ j ∈ Finset.range k,
          ((n + j).choose j : ℝ) * (2 * C) ^ j * ((t - s) ^ (j + 1) / ((j : ℝ) + 1))) +
        2 * M * ((n + k).choose k : ℝ) * (2 * C) ^ k * ((t - s) ^ (k + 1) / ((k : ℝ) + 1)) := by
      have hc1 : Continuous (fun u => 2 * η * ∑ j ∈ Finset.range k,
          ((n + j).choose j : ℝ) * (2 * C * (u - s)) ^ j) := by fun_prop
      have hc2 : Continuous (fun u => 2 * M * ((n + k).choose k : ℝ) * (2 * C * (u - s)) ^ k) := by
        fun_prop
      change ∫ u in s..t, ((2 * η * ∑ j ∈ Finset.range k,
          ((n + j).choose j : ℝ) * (2 * C * (u - s)) ^ j) +
          2 * M * ((n + k).choose k : ℝ) * (2 * C * (u - s)) ^ k) = _
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable s t) (hc2.intervalIntegrable s t)]
      rw [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_finset_sum]
      · congr 1
        · congr 1
          apply Finset.sum_congr rfl
          intro j _
          exact hterm ((n + j).choose j : ℝ) j
        · exact hterm (2 * M * ((n + k).choose k : ℝ)) k
      · intro j _
        exact (by fun_prop : Continuous fun u => ((n + j).choose j : ℝ) * (2 * C * (u - s)) ^ j).intervalIntegrable s t
    have hmul : C * (n : ℝ) * ∫ u in s..t, (f (n + 1) u + f n u) ≤
        C * (n : ℝ) * ∫ u in s..t, g u :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    have hsimpl_term : ∀ j : ℕ,
        C * (n : ℝ) * (2 * (((n + j).choose j : ℝ) * (2 * C) ^ j *
          ((t - s) ^ (j + 1) / ((j : ℝ) + 1)))) =
        ((n + j).choose (j + 1) : ℝ) * (2 * C * (t - s)) ^ (j + 1) := by
      intro j
      have hch := choose_mul_step n j
      rw [← hch, mul_pow (2 * C) (t - s) (j + 1), pow_succ (2 * C) j]
      ring
    have hsimpl_sum :
        C * (n : ℝ) * (2 * η * ∑ j ∈ Finset.range k,
          ((n + j).choose j : ℝ) * (2 * C) ^ j * ((t - s) ^ (j + 1) / ((j : ℝ) + 1))) =
        η * ∑ j ∈ Finset.range k,
          ((n + j).choose (j + 1) : ℝ) * (2 * C * (t - s)) ^ (j + 1) := by
      rw [show C * (n : ℝ) * (2 * η * ∑ j ∈ Finset.range k,
            ((n + j).choose j : ℝ) * (2 * C) ^ j * ((t - s) ^ (j + 1) / ((j : ℝ) + 1))) =
          η * ∑ j ∈ Finset.range k,
            C * (n : ℝ) * (2 * (((n + j).choose j : ℝ) * (2 * C) ^ j *
              ((t - s) ^ (j + 1) / ((j : ℝ) + 1)))) by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact hsimpl_term j
    have hsimpl_tail :
        C * (n : ℝ) * (2 * M * ((n + k).choose k : ℝ) * (2 * C) ^ k *
          ((t - s) ^ (k + 1) / ((k : ℝ) + 1))) =
        M * ((n + (k + 1) - 1).choose (k + 1) : ℝ) * (2 * C * (t - s)) ^ (k + 1) := by
      have hsubk : n + (k + 1) - 1 = n + k := by omega
      rw [hsubk]
      have h := hsimpl_term k
      calc C * (n : ℝ) * (2 * M * ((n + k).choose k : ℝ) * (2 * C) ^ k *
              ((t - s) ^ (k + 1) / ((k : ℝ) + 1)))
          = M * (C * (n : ℝ) * (2 * (((n + k).choose k : ℝ) * (2 * C) ^ k *
              ((t - s) ^ (k + 1) / ((k : ℝ) + 1))))) := by ring
        _ = M * (((n + k).choose (k + 1) : ℝ) * (2 * C * (t - s)) ^ (k + 1)) := by rw [h]
        _ = M * ((n + k).choose (k + 1) : ℝ) * (2 * C * (t - s)) ^ (k + 1) := by ring
    have hsum_succ :
        ∑ j ∈ Finset.range (k + 1), ((n + j - 1).choose j : ℝ) * (2 * C * (t - s)) ^ j =
        1 + ∑ j ∈ Finset.range k, ((n + j).choose (j + 1) : ℝ) * (2 * C * (t - s)) ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      rw [add_comm]
      rfl
    rw [hg_int, mul_add, hsimpl_sum, hsimpl_tail] at hmul
    rw [hsum_succ]
    linarith

private lemma choose_half_tendsto_zero (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ => ((n + k - 1).choose k : ℝ) * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun k => ((n + k - 1).choose k : ℝ) * (1 / 2 : ℝ) ^ k
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => by positivity
  have hstep : ∀ k, 2 * n ≤ k → a (k + 1) ≤ (3 / 4 : ℝ) * a k := by
    intro k hk
    have hch : (n + k).choose (k + 1) * (k + 1) = (n + k) * (n + k - 1).choose k := by
      have h := Nat.add_one_mul_choose_eq (n + k - 1) k
      have h1 : n + k - 1 + 1 = n + k := by omega
      rw [h1] at h
      linarith
    have hchR : ((n + k).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((n : ℝ) + (k : ℝ)) * ((n + k - 1).choose k : ℝ) := by
      exact_mod_cast hch
    have hsub : n + (k + 1) - 1 = n + k := by omega
    have hratio : ((n : ℝ) + (k : ℝ)) / ((k : ℝ) + 1) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hkR : (2 * n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hch_div : ((n + k).choose (k + 1) : ℝ) =
        (((n : ℝ) + (k : ℝ)) / ((k : ℝ) + 1)) * ((n + k - 1).choose k : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)]
      exact hchR
    change ((n + (k + 1) - 1).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤ _
    rw [hsub, hch_div, pow_succ]
    have hnn : 0 ≤ ((n + k - 1).choose k : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
    calc (((n : ℝ) + (k : ℝ)) / ((k : ℝ) + 1)) * ((n + k - 1).choose k : ℝ) *
            ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ))
        = ((((n : ℝ) + (k : ℝ)) / ((k : ℝ) + 1)) * (1 / 2 : ℝ)) *
            (((n + k - 1).choose k : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
      _ ≤ ((3 / 2 : ℝ) * (1 / 2 : ℝ)) * (((n + k - 1).choose k : ℝ) * (1 / 2 : ℝ) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ hnn
          linarith
      _ = (3 / 4 : ℝ) * a k := by unfold a; ring
  have hgeom : ∀ r : ℕ, a (2 * n + r) ≤ (3 / 4 : ℝ) ^ r * a (2 * n) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hs := hstep (2 * n + r) (by omega)
      calc a (2 * n + (r + 1)) = a ((2 * n + r) + 1) := by ring_nf
        _ ≤ (3 / 4 : ℝ) * a (2 * n + r) := hs
        _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ r * a (2 * n)) := by
            apply mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 4 : ℝ) ^ (r + 1) * a (2 * n) := by rw [pow_succ']; ring
  have hpow : Tendsto (fun r : ℕ => (3 / 4 : ℝ) ^ r * a (2 * n)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_const (a (2 * n))
  have hshift : Tendsto (fun r : ℕ => a (2 * n + r)) atTop (nhds 0) :=
    squeeze_zero (fun r => ha_nonneg _) hgeom hpow
  have hshift' : Tendsto (fun r : ℕ => a (r + 2 * n)) atTop (nhds 0) := by
    convert hshift using 1
    funext r
    rw [add_comm]
  exact (tendsto_add_atTop_iff_nat (2 * n)).mp hshift'

end OMA.P_mo_503927

theorem OMA.solution : type_of% @OMA.S_mo_503927.main := by
  intro C T f hC hcont hmem hzero hineq
  let δ : ℝ := 1 / (4 * C)
  have hδ : 0 < δ := by positivity
  have hstep_ind : ∀ m : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, t ≤ (m : ℝ) * δ →
        f N n t ≤ ε := by
    intro m
    induction m with
    | zero =>
      intro n hn ε hε
      refine ⟨n, fun N hN t ht ht0 => ?_⟩
      have ht_eq : t = 0 := le_antisymm (by simpa using ht0) ht.1
      rw [ht_eq, hzero N n hn hN]
      exact hε.le
    | succ m ih =>
      intro n hn ε hε
      let s : ℝ := (m : ℝ) * δ
      have hs : 0 ≤ s := by positivity
      have htend := OMA.P_mo_503927.choose_half_tendsto_zero n hn
      have hsmall : ∀ᶠ k : ℕ in Filter.atTop,
          ((n + k - 1).choose k : ℝ) * (1 / 2 : ℝ) ^ k < ε / 4 := by
        exact htend.eventually (gt_mem_nhds (by linarith))
      obtain ⟨k, hk⟩ := hsmall.exists
      let S : ℝ := ∑ j ∈ Finset.range k, ((n + j - 1).choose j : ℝ) * (1 / 2 : ℝ) ^ j
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
      let η : ℝ := (ε / 2) / (S + 1)
      have hη : 0 < η := by positivity
      let η₁ : ℝ := min ε (η / (4 * C * ((n + k : ℕ) : ℝ) * (s + 1)))
      have hη₁ : 0 < η₁ := by
        apply lt_min hε
        have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k)
        positivity
      have hfin : ∀ r ∈ Finset.Icc n (n + k),
          ∃ Nr : ℕ, ∀ N : ℕ, Nr ≤ N → ∀ u ∈ Set.Icc (0 : ℝ) T, u ≤ s → f N r u ≤ η₁ := by
        intro r hr
        have hr1 : 1 ≤ r := by
          have := (Finset.mem_Icc.mp hr).1
          omega
        exact ih r hr1 η₁ hη₁
      choose Nr hNr using hfin
      let N₁ : ℕ := (Finset.Icc n (n + k)).sup (fun r => if h : r ∈ Finset.Icc n (n + k) then Nr r h else 0)
      have hN₁ : ∀ r ∈ Finset.Icc n (n + k), ∀ N : ℕ, N₁ ≤ N →
          ∀ u ∈ Set.Icc (0 : ℝ) T, u ≤ s → f N r u ≤ η₁ := by
        intro r hr N hN u hu hus
        have hle : Nr r hr ≤ N₁ := by
          have hsup := Finset.le_sup (f := fun r => if h : r ∈ Finset.Icc n (n + k) then Nr r h else 0) hr
          rw [dif_pos hr] at hsup
          exact hsup
        exact hNr r hr N (hle.trans hN) u hu hus
      let Mterm : ℝ := C * ((n + k : ℕ) : ℝ) ^ 2 * max T 0
      obtain ⟨K, hK⟩ := exists_nat_gt ((2 * Mterm / η) ^ 2)
      let N₀ : ℕ := max N₁ (n + k + K + 1)
      refine ⟨N₀, fun N hN t ht ht_le => ?_⟩
      by_cases hts : t ≤ s
      · have hn_mem : n ∈ Finset.Icc n (n + k) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        exact (hN₁ n hn_mem N ((le_max_left _ _).trans hN) t ht hts).trans (min_le_left _ _)
      · push_neg at hts
        have hN_ge1 : N₁ ≤ N := (le_max_left _ _).trans hN
        have hN_gt : n + k + K + 1 ≤ N := (le_max_right _ _).trans hN
        have hiter := OMA.P_mo_503927.iter_bound C T s η 2 (f N) hC hs hη.le (by norm_num) k n hn
          (fun r hr1 hr2 => hcont N r (by omega) (by omega))
          (fun r hr1 hr2 u hu => (hmem N r (by omega) (by omega) u ⟨hs.trans hu.1, hu.2⟩).2)
          (fun r hr1 hr2 u hu => by
            have hu0T : u ∈ Set.Icc (0 : ℝ) T := ⟨hs.trans hu.1, hu.2⟩
            have hmain := hineq N r (by omega) (by omega) u hu0T
            have hsub1 : Set.uIcc 0 s ⊆ Set.Icc 0 T := by
              rw [Set.uIcc_of_le hs]
              intro x hx
              exact ⟨hx.1, hx.2.trans (hu.1.trans hu.2)⟩
            have hsub2 : Set.uIcc s u ⊆ Set.Icc 0 T := by
              rw [Set.uIcc_of_le hu.1]
              intro x hx
              exact ⟨hs.trans hx.1, hx.2.trans hu.2⟩
            have hint1 : IntervalIntegrable (fun x => f N (r + 1) x + f N r x) MeasureTheory.volume 0 s := by
              have hc1 := (hcont N (r + 1) (by omega) (by omega)).mono hsub1
              have hc2 := (hcont N r (by omega) (by omega)).mono hsub1
              exact (hc1.add hc2).intervalIntegrable
            have hint2 : IntervalIntegrable (fun x => f N (r + 1) x + f N r x) MeasureTheory.volume s u := by
              have hc1 := (hcont N (r + 1) (by omega) (by omega)).mono hsub2
              have hc2 := (hcont N r (by omega) (by omega)).mono hsub2
              exact (hc1.add hc2).intervalIntegrable
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2] at hmain
            have hint1_le : ∫ x in (0 : ℝ)..s, (f N (r + 1) x + f N r x) ≤ s * (2 * η₁) := by
              have hmono : ∀ x ∈ Set.Icc (0 : ℝ) s, f N (r + 1) x + f N r x ≤ 2 * η₁ := by
                intro x hx
                have hxT : x ∈ Set.Icc (0 : ℝ) T := ⟨hx.1, hx.2.trans (hu.1.trans hu.2)⟩
                have hb1 := hN₁ (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) N hN_ge1 x hxT hx.2
                have hb2 := hN₁ r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) N hN_ge1 x hxT hx.2
                linarith
              have hle := intervalIntegral.integral_mono_on hs hint1 intervalIntegrable_const hmono
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
              exact hle
            have hpart1 : C * (r : ℝ) * ∫ x in (0 : ℝ)..s, (f N (r + 1) x + f N r x) ≤ η / 2 := by
              have hr_le : (r : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ n + k)
              have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k)
              have hη₁_le : η₁ ≤ η / (4 * C * ((n + k : ℕ) : ℝ) * (s + 1)) := min_le_right _ _
              calc C * (r : ℝ) * ∫ x in (0 : ℝ)..s, (f N (r + 1) x + f N r x)
                  ≤ C * ((n + k : ℕ) : ℝ) * (s * (2 * η₁)) := by
                    have h1 : C * (r : ℝ) ≤ C * ((n + k : ℕ) : ℝ) :=
                      mul_le_mul_of_nonneg_left hr_le hC.le
                    have h2 : 0 ≤ ∫ x in (0 : ℝ)..s, (f N (r + 1) x + f N r x) := by
                      apply intervalIntegral.integral_nonneg hs
                      intro x hx
                      have hxT : x ∈ Set.Icc (0 : ℝ) T := ⟨hx.1, hx.2.trans (hu.1.trans hu.2)⟩
                      have hp1 := (hmem N (r + 1) (by omega) (by omega) x hxT).1
                      have hp2 := (hmem N r (by omega) (by omega) x hxT).1
                      linarith
                    exact mul_le_mul h1 hint1_le h2 (by positivity)
                _ ≤ C * ((n + k : ℕ) : ℝ) * ((s + 1) * (2 * (η / (4 * C * ((n + k : ℕ) : ℝ) * (s + 1))))) := by
                    have h1 : s * (2 * η₁) ≤ (s + 1) * (2 * (η / (4 * C * ((n + k : ℕ) : ℝ) * (s + 1)))) := by
                      have h2 : 2 * η₁ ≤ 2 * (η / (4 * C * ((n + k : ℕ) : ℝ) * (s + 1))) := by linarith
                      nlinarith [hs, hη₁]
                    exact mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = η / 2 := by
                    have hden : 4 * C * ((n + k : ℕ) : ℝ) * (s + 1) ≠ 0 := by positivity
                    field_simp
                    ring
            have hpart2 : C * (r : ℝ) ^ 2 / Real.sqrt ((N : ℝ) - (r : ℝ)) * u ≤ η / 2 := by
              have hNmr : (K : ℝ) + 1 ≤ (N : ℝ) - (r : ℝ) := by
                have : r + K + 1 ≤ N := by omega
                have hR : (r : ℝ) + (K : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
                linarith
              have hpos_diff : 0 < (N : ℝ) - (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
              have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) - (r : ℝ)) := Real.sqrt_pos.mpr hpos_diff
              have hsqrt_gt : 2 * Mterm / η ≤ Real.sqrt ((N : ℝ) - (r : ℝ)) := by
                have hM_nn : 0 ≤ Mterm := by positivity
                have h1 : (2 * Mterm / η) ^ 2 ≤ (N : ℝ) - (r : ℝ) := by linarith
                calc 2 * Mterm / η = Real.sqrt ((2 * Mterm / η) ^ 2) := (Real.sqrt_sq (by positivity)).symm
                  _ ≤ Real.sqrt ((N : ℝ) - (r : ℝ)) := Real.sqrt_le_sqrt h1
              have hnum_le : C * (r : ℝ) ^ 2 * u ≤ Mterm := by
                have hr_le : (r : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ n + k)
                have hu_le : u ≤ max T 0 := hu.2.trans (le_max_left T 0)
                have hu_nn : 0 ≤ u := hs.trans hu.1
                unfold Mterm
                have hsq : (r : ℝ) ^ 2 ≤ ((n + k : ℕ) : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
                have h1 : C * (r : ℝ) ^ 2 ≤ C * ((n + k : ℕ) : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq hC.le
                exact mul_le_mul h1 hu_le hu_nn (by positivity)
              have hdiv_le : C * (r : ℝ) ^ 2 / Real.sqrt ((N : ℝ) - (r : ℝ)) * u ≤
                  Mterm / Real.sqrt ((N : ℝ) - (r : ℝ)) := by
                rw [div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_right hnum_le hsqrt_pos.le
              have hM_div : Mterm / Real.sqrt ((N : ℝ) - (r : ℝ)) ≤ η / 2 := by
                rw [div_le_iff₀ hsqrt_pos]
                have h2 := mul_le_mul_of_nonneg_left hsqrt_gt (by positivity : 0 ≤ η / 2)
                have hsimp : η / 2 * (2 * Mterm / η) = Mterm := by
                  field_simp
                linarith
              exact hdiv_le.trans hM_div
            linarith)
          t ⟨hts.le, ht.2⟩
        have hts_le : 2 * C * (t - s) ≤ 1 / 2 := by
          have h1 : t - s ≤ δ := by
            have : ((m + 1 : ℕ) : ℝ) * δ = s + δ := by push_cast; unfold s; ring
            linarith
          calc 2 * C * (t - s) ≤ 2 * C * δ := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 1 / 2 := by unfold δ; field_simp; ring
        have hts_nn : 0 ≤ 2 * C * (t - s) := by nlinarith
        have hsum_le :
            ∑ j ∈ Finset.range k, ((n + j - 1).choose j : ℝ) * (2 * C * (t - s)) ^ j ≤ S := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts_nn hts_le j) (by positivity)
        have htail_le :
            2 * ((n + k - 1).choose k : ℝ) * (2 * C * (t - s)) ^ k ≤ ε / 2 := by
          have hpow : (2 * C * (t - s)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_left₀ hts_nn hts_le k
          have h1 : 2 * ((n + k - 1).choose k : ℝ) * (2 * C * (t - s)) ^ k ≤
              2 * (((n + k - 1).choose k : ℝ) * (1 / 2 : ℝ) ^ k) := by
            have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * ((n + k - 1).choose k : ℝ))
            linarith
          linarith
        have hηS : η * S ≤ ε / 2 := by
          unfold η
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < S + 1)]
          nlinarith
        have hη_sum := mul_le_mul_of_nonneg_left hsum_le hη.le
        linarith
  intro n hn t ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (T / δ)
  have ht_le : t ≤ (m : ℝ) * δ := by
    have hT : T < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    linarith [ht.2]
  obtain ⟨N₀, hN₀⟩ := hstep_ind m n hn (ε / 2) (by linarith)
  refine ⟨max N₀ n, fun N hN => ?_⟩
  have h1 : f N n t ≤ ε / 2 := hN₀ N ((le_max_left _ _).trans hN) t ht ht_le
  have h0 : 0 ≤ f N n t := (hmem N n hn ((le_max_right _ _).trans hN) t ht).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith
