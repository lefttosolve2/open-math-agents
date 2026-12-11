import OMAStatements.S_oeis_a070916

/-!
Source: https://oeis.org/A070916

Truncate the greedy first-hit gaps after dividing each by the logarithm of its
index. The capped empirical means and a uniform first-moment tail bound determine
the full mean. Restoring the logarithmic weights and telescoping gives the
claimed growth constant.
-/

namespace OMA.R_oeis_a070916_R1

open OMA.S_oeis_a070916 Filter
open scoped Topology

private theorem admissible_successor (x : ℕ) (hx : 0 < x) :
    ∃ m : ℕ, x ≤ m ∧ (m * x - 1).Prime := by
  have hcop : (x - 1).Coprime x := by
    exact (Nat.coprime_sub_self_right (show x - 1 ≤ x by omega)).1 (by
      rw [show x - (x - 1) = 1 by omega]
      exact Nat.coprime_one_right (x - 1))
  obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (x * x) hx.ne' hcop
  have hxmul : x ≤ x * x := Nat.le_mul_of_pos_right x hx
  have hxp : x - 1 ≤ p := by omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hxp).1 hmod.symm
  have heq : (k + 1) * x - 1 = p := by
    rw [Nat.add_mul, one_mul, mul_comm k x]
    have hxk : x ≤ x * k + x := by omega
    omega
  refine ⟨k + 1, ?_, by rwa [heq]⟩
  by_contra! h
  have hmul : (k + 1) * x ≤ x * x := Nat.mul_le_mul_right x h.le
  omega

private theorem greedy_mono_step (n : ℕ) : 0 < a n ∧ a n ≤ a (n + 1) := by
  induction n with
  | zero =>
    have hm := Nat.sInf_mem (show Set.Nonempty {m : ℕ | 1 ≤ m ∧ (m * 1 - 1).Prime} from
      admissible_successor 1 (by decide))
    exact ⟨by decide, hm.1⟩
  | succ n ih =>
    have hpos : 0 < a (n + 1) := ih.1.trans_le ih.2
    have hm := Nat.sInf_mem (show Set.Nonempty {m : ℕ | a (n + 1) ≤ m ∧
      (m * a (n + 1) - 1).Prime} from admissible_successor _ hpos)
    exact ⟨hpos, hm.1⟩

private theorem log_two_pos (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) :=
  Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem tendsto_log_two : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono
    (fun n => show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) tendsto_natCast_atTop_atTop)

private theorem log_weight_close (u : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ B) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N,
      u i * (1 - Real.log ((i : ℝ) + 2) / Real.log ((N : ℝ) + 2))) / N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨K : ℕ, hK⟩ := exists_nat_gt (max 1 (2 * B / ε))
  have hK0 : 0 < K := by exact_mod_cast (show (0 : ℝ) < (K : ℝ) by linarith [le_max_left (1 : ℝ) (2 * B / ε)])
  have hsmall : B / (K : ℝ) < ε / 2 := by
    have hKreal : (0 : ℝ) < K := by exact_mod_cast hK0
    have hk := (div_lt_iff₀ hε).1 ((le_max_right (1 : ℝ) (2 * B / ε)).trans_lt hK)
    exact (div_lt_iff₀ hKreal).2 (by linarith)
  have hlog := tendsto_log_two
  have htail : Tendsto (fun N : ℕ => B * ((K : ℝ) + 1) / Real.log ((N : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htail (ε / 2) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
  let v := fun i : ℕ => u i * (1 - Real.log ((i : ℝ) + 2) / Real.log ((N : ℝ) + 2))
  have hv (i : ℕ) (hi : i ∈ Finset.range N) : 0 ≤ v i ∧ v i ≤ B := by
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hi).le
    have hli : 0 ≤ Real.log ((i : ℝ) + 2) := (log_two_pos i).le
    have hle := Real.log_le_log (show 0 < (i : ℝ) + 2 by positivity) (by linarith : (i : ℝ) + 2 ≤ (N : ℝ) + 2)
    have hq0 := div_nonneg hli hlogpos.le
    have hq1 := (div_le_one hlogpos).2 hle
    exact ⟨mul_nonneg (hu i).1 (by linarith), (mul_le_of_le_one_right (hu i).1 (by linarith)).trans (hu i).2⟩
  have hlater (i : ℕ) (hi : i ∈ Finset.range N) (hcut : N / K ≤ i) :
      v i ≤ B * ((K : ℝ) + 1) / Real.log ((N : ℝ) + 2) := by
    have hn : N < (i + 1) * K := (Nat.div_lt_iff_lt_mul hK0).1 (by omega)
    have hn' : (N : ℝ) < ((i : ℝ) + 1) * K := by exact_mod_cast hn
    have hi₂ : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hN₂ : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hratio : ((N : ℝ) + 2) / ((i : ℝ) + 2) ≤ (K : ℝ) + 1 := by
      apply (div_le_iff₀ hi₂).2
      nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) K]
    have hlogs : Real.log ((N : ℝ) + 2) - Real.log ((i : ℝ) + 2) ≤ (K : ℝ) + 1 := by
      rw [← Real.log_div hN₂.ne' hi₂.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hN₂ hi₂), hratio]
    have hm : 1 - Real.log ((i : ℝ) + 2) / Real.log ((N : ℝ) + 2) ≤
        ((K : ℝ) + 1) / Real.log ((N : ℝ) + 2) := by
      calc
        _ = (Real.log ((N : ℝ) + 2) - Real.log ((i : ℝ) + 2)) / Real.log ((N : ℝ) + 2) := by
          rw [sub_div, div_self hlogpos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right hlogs hlogpos.le
    calc
      v i ≤ u i * (((K : ℝ) + 1) / Real.log ((N : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hm (hu i).1
      _ = (u i * ((K : ℝ) + 1)) / Real.log ((N : ℝ) + 2) := by rw [mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hu i).2 (by positivity)) hlogpos.le
  have hsum : (∑ i ∈ Finset.range N, v i) ≤ (N / K : ℕ) * B +
      (N : ℝ) * (B * ((K : ℝ) + 1) / Real.log ((N : ℝ) + 2)) := by
    let early := (Finset.range N).filter (fun i => i < N / K)
    let late := (Finset.range N).filter (fun i => ¬ i < N / K)
    have he : early.card ≤ N / K := by
      rw [← Finset.card_range (N / K)]
      exact Finset.card_le_card (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
    have hl : late.card ≤ N := by
      rw [← Finset.card_range N]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hsplit : (∑ i ∈ early, v i) + (∑ i ∈ late, v i) = ∑ i ∈ Finset.range N, v i :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [← hsplit]
    apply add_le_add
    · calc
        _ ≤ ∑ _i ∈ early, B := Finset.sum_le_sum (fun i hi => (hv i (Finset.mem_filter.1 hi).1).2)
        _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
    · calc
        _ ≤ ∑ _i ∈ late, B * ((K : ℝ) + 1) / Real.log ((N : ℝ) + 2) :=
          Finset.sum_le_sum (fun i hi =>
            hlater i (Finset.mem_filter.1 hi).1 (le_of_not_gt (Finset.mem_filter.1 hi).2))
        _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
  have hcut : ((N / K : ℕ) : ℝ) * B / (N : ℝ) ≤ B / (K : ℝ) := by
    have hcast : ((N / K : ℕ) : ℝ) * K ≤ N := by exact_mod_cast Nat.div_mul_le_self N K
    have hKreal : (0 : ℝ) < K := by exact_mod_cast hK0
    apply (div_le_div_iff₀ hNpos hKreal).2
    nlinarith [mul_le_mul_of_nonneg_right hcast hB]
  have hupper := div_le_div_of_nonneg_right hsum hNpos.le
  rw [add_div, mul_comm (N : ℝ), mul_div_cancel_right₀ _ hNpos.ne'] at hupper
  have htn := hN₀ N ((le_max_left _ _).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htn
  have hnonneg : 0 ≤ (∑ i ∈ Finset.range N, v i) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun i hi => (hv i hi).1)) hNpos.le
  change dist ((∑ i ∈ Finset.range N, v i) / (N : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- The limits of the capped empirical gap averages converge to the proposed constant. -/
def H1 : Prop :=
  let gap := fun i : ℕ => ((a (i + 1) : ℝ) - a i) / Real.log ((i : ℝ) + 2)
  ∃ (C : ℝ) (L : ℕ → ℝ), 1.075 ≤ C ∧ C < 1.076 ∧ Tendsto L atTop (𝓝 C) ∧
    ∀ b : ℕ, Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, min (gap i) (b : ℝ)) / N) atTop (𝓝 (L b))

/-- The mean excess of the normalized gaps above the cap vanishes uniformly at large indices. -/
def H2 : Prop :=
  let gap := fun i : ℕ => ((a (i + 1) : ℝ) - a i) / Real.log ((i : ℝ) + 2)
  ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, ∀ᶠ N : ℕ in atTop,
    (∑ i ∈ Finset.range N, max (gap i - (b : ℝ)) 0) / N ≤ ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a070916.main := by
  intro hmean htail
  let gap := fun i : ℕ => ((a (i + 1) : ℝ) - a i) / Real.log ((i : ℝ) + 2)
  let w := fun N i : ℕ => Real.log ((i : ℝ) + 2) / Real.log ((N : ℝ) + 2)
  let cap := fun b i : ℕ => min (gap i) (b : ℝ)
  let A := fun N : ℕ => (∑ i ∈ Finset.range N, gap i * w N i) / (N : ℝ)
  obtain ⟨C, L, hc₁, hc₂, hL, hcap⟩ := hmean
  have hgap (i : ℕ) : 0 ≤ gap i := by
    have hi : (a i : ℝ) ≤ a (i + 1) := by exact_mod_cast (greedy_mono_step i).2
    exact div_nonneg (sub_nonneg.2 hi) (log_two_pos i).le
  have hcapw (b : ℕ) : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, cap b i * w N i) / N)
      atTop (𝓝 (L b)) := by
    have hh := log_weight_close (cap b) b (Nat.cast_nonneg _) (fun i =>
      ⟨le_min (hgap i) (Nat.cast_nonneg _), min_le_right _ _⟩)
    have ht := (hcap b).sub hh
    refine (by simpa only [sub_zero] using ht : Tendsto _ atTop (𝓝 (L b))).congr (fun N => ?_)
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by dsimp [w, cap, gap]; ring)
  have hA : Tendsto A atTop (𝓝 C) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨b₀, hb₀⟩ := htail (ε / 3) (by positivity)
    obtain ⟨b₁, hb₁⟩ := Metric.tendsto_atTop.1 hL (ε / 3) (by positivity)
    let b := max b₀ b₁
    have hC := hb₁ b (le_max_right _ _)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hb₀
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (hcapw b) (ε / 3) (by positivity)
    refine ⟨max N₀ N₁, fun N hN => ?_⟩
    have htailN := hN₀ N ((le_max_left _ _).trans hN)
    have hcapN := hN₁ N ((le_max_right _ _).trans hN)
    have hweights (i : ℕ) (hi : i ∈ Finset.range N) : 0 ≤ w N i ∧ w N i ≤ 1 := by
      have hi' : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hi).le
      have hpos := log_two_pos N
      exact ⟨div_nonneg (log_two_pos i).le hpos.le, (div_le_one hpos).2
        (Real.log_le_log (by positivity) (by linarith))⟩
    have hdiff : 0 ≤ A N - (∑ i ∈ Finset.range N, cap b i * w N i) / (N : ℝ) ∧
        A N - (∑ i ∈ Finset.range N, cap b i * w N i) / (N : ℝ) ≤ ε / 3 := by
      change 0 ≤ (∑ i ∈ Finset.range N, gap i * w N i) / (N : ℝ) - _ ∧ _
      simp only [A, ← sub_div, ← Finset.sum_sub_distrib, ← sub_mul]
      constructor
      · exact div_nonneg (Finset.sum_nonneg (fun i hi =>
          mul_nonneg (sub_nonneg.2 (min_le_left _ _)) (hweights i hi).1)) (Nat.cast_nonneg _)
      · refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i hi => ?_)) (Nat.cast_nonneg _)).trans htailN
        have hh : (gap i - cap b i) * w N i ≤ gap i - cap b i :=
          mul_le_of_le_one_right (sub_nonneg.2 (min_le_left _ _)) (hweights i hi).2
        refine hh.trans ?_
        have hb : (b₀ : ℝ) ≤ b := by exact_mod_cast (le_max_left b₀ b₁)
        dsimp [cap]
        by_cases hg : gap i ≤ (b : ℝ)
        · rw [min_eq_left hg, sub_self]; exact le_max_right _ _
        · rw [min_eq_right (le_of_not_ge hg)]
          exact (sub_le_sub_left hb _).trans (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hC hcapN ⊢
    constructor <;> linarith only [hC.1, hC.2, hcapN.1, hcapN.2, hdiff.1, hdiff.2]
  have htel (N : ℕ) : (∑ i ∈ Finset.range N, ((a (i + 1) : ℝ) - a i)) = (a N : ℝ) - 1 := by
    induction N with
    | zero => norm_num [a]
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hAeq (N : ℕ) : A N = ((a N : ℝ) - 1) / ((N : ℝ) * Real.log ((N : ℝ) + 2)) := by
    change (∑ i ∈ Finset.range N, gap i * w N i) / (N : ℝ) = _
    have hterm (i : ℕ) : gap i * w N i = ((a (i + 1) : ℝ) - a i) / Real.log ((N : ℝ) + 2) := by
      have hi := (log_two_pos i).ne'
      dsimp [gap, w]
      rw [div_mul_div_comm, mul_comm (Real.log ((i : ℝ) + 2)), mul_div_mul_right _ _ hi]
    simp_rw [hterm, ← Finset.sum_div, htel, div_div, mul_comm (Real.log ((N : ℝ) + 2))]
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hone : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) * Real.log ((N : ℝ) + 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hnat.atTop_mul_atTop₀ tendsto_log_two)
  have hplus : Tendsto (fun N : ℕ => (a N : ℝ) / ((N : ℝ) * Real.log ((N : ℝ) + 2))) atTop (𝓝 C) := by
    have hh := hA.add hone
    refine (by simpa only [add_zero] using hh : Tendsto _ atTop (𝓝 C)).congr (fun N => ?_)
    rw [hAeq, ← add_div, sub_add_cancel]
  have hshift : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2) - Real.log (N : ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_log_comp_add_sub_log 2).comp hnat
    have hh : Tendsto (fun N : ℕ =>
        (Real.log ((N : ℝ) + 2) - Real.log (N : ℝ)) / Real.log (N : ℝ) + 1) atTop (𝓝 1) := by
      simpa only [zero_add] using (hdiff.div_atTop hlog).add_const 1
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have hne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hN)).ne'
    change (Real.log ((N : ℝ) + 2) - Real.log (N : ℝ)) / Real.log (N : ℝ) + 1 = _
    rw [sub_div, div_self hne, sub_add_cancel]
  refine ⟨C, hc₁, hc₂, ?_⟩
  have hh := hplus.mul hshift
  refine (by simpa only [mul_one] using hh : Tendsto _ atTop (𝓝 C)).congr (fun N => ?_)
  have hne := (log_two_pos N).ne'
  change ((a N : ℝ) / ((N : ℝ) * Real.log ((N : ℝ) + 2))) *
    (Real.log ((N : ℝ) + 2) / Real.log (N : ℝ)) = _
  rw [div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ hne]

end OMA.R_oeis_a070916_R1
