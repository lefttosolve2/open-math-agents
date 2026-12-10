import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1
import Mathlib.Analysis.Complex.ExponentialBounds

-- Reduction Erdos3.erdos_3.variants.gowers.R1.H1.R1 of step Erdos3.erdos_3.variants.gowers.R1.H1

/-!
# Affine-progression rescaling and Leng–Sah–Sawhney density-increment iteration for `r_l(N)` (`l ≥ 5`)

The target step `OMA.R_Erdos3_erdos_3_variants_gowers_R1.H1` asks that for every `l ≥ 5`, there
exists `c > 0` such that `Erdos3.r l N =O[atTop] (N * exp(-(log (log N)) ^ c))`.

Inside this reduction we prove unconditionally:
1. **Affine-progression pullback invariance of `IsAPOfLengthFree`** (`isAPOfLengthFree_pullback_affine`):
   for any `a, d, M : ℕ` with `0 < d`, pulling back an `l`-AP-free set `A` along the arithmetic
   progression `i ↦ a + i * d` on `Finset.Icc 1 M` produces an `l`-AP-free subset
   `B ⊆ Finset.Icc 1 M`.
2. **Multiplicative density-increment iteration engine** (`level_bound` and `lss_iteration_bound`):
   whenever every state `(N, A)` either satisfies `log (log N) ≤ C' * (1 + log (N / |A|))^D` or
   admits a step lowering `gap = log (N / |A|)` by at least `η > 0` at a cost of at most
   `C' * (1 + gap)^D` in `level = log (log N)`, induction on `⌊gap / η⌋₊` and AM-GM yield
   `exp(-gap) ≤ K * exp(-(max level 0)^c)` with `c = 1 / (2 * (D + 1))`.
3. **Transfer to `Erdos3.r l N`** (`bigO_of_state_bound`): converts the state bound on `l`-AP-free
   subsets of `Finset.Icc 1 N` into the `IsBigO` bound for `Erdos3.r l N`.

This reduces `OMA.R_Erdos3_erdos_3_variants_gowers_R1.H1` cleanly to two genuine classical results:
- `H1`: Qualitative Szemerédi theorem at fixed density `1/4` (`4 * A.card < N` for `N ≥ N₀(l)`).
- `H2`: Leng–Sah–Sawhney single-step multiplicative density increment on an arithmetic progression
  for sparse `l`-AP-free subsets (`4 * A.card < N`).
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1

open Erdos3 Filter Real Asymptotics

/-- Qualitative Szemerédi theorem at fixed density `1/4` for lengths `l ≥ 5`. -/
def H1 : Prop :=
  ∀ l : ℕ, 5 ≤ l → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree l →
      4 * A.card < N

/-- Leng–Sah–Sawhney single-step multiplicative density increment on an arithmetic progression
for sparse `l`-AP-free sets (`4 * A.card < N`). -/
def H2 : Prop :=
  ∀ l : ℕ, 5 ≤ l →
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∃ D : ℕ,
      ∀ (N : ℕ) (A : Finset ℕ), 3 ≤ N → 0 < A.card → 4 * A.card < N →
        A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree l →
        let gap := Real.log ((N : ℝ) / A.card)
        let level := Real.log (Real.log (N : ℝ))
        level ≤ C * (1 + gap) ^ D ∨
          ∃ (a d M : ℕ), 0 < d ∧ 3 ≤ M ∧
            let B := (Finset.Icc 1 M).filter (fun i => a + i * d ∈ A)
            0 < B.card ∧
            Real.log ((M : ℝ) / B.card) ≤ gap - η ∧
            level ≤ Real.log (Real.log (M : ℝ)) + C * (1 + gap) ^ D

section Proof

private lemma isAPOfLengthFree_pullback_affine {l a d M : ℕ} (hd : 0 < d)
    {A : Finset ℕ} (hA : (A : Set ℕ).IsAPOfLengthFree l) :
    (((Finset.Icc 1 M).filter (fun i => a + i * d ∈ A) : Finset ℕ) : Set ℕ).IsAPOfLengthFree l := by
  intro t ht htap
  obtain ⟨x₀, s, hcard, hteq⟩ := htap
  let f : ℕ → ℕ := fun i => a + i * d
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hmul : i * d = j * d := Nat.add_left_cancel hij
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  have hft_sub : f '' t ⊆ (A : Set ℕ) := by
    rintro _ ⟨i, hi, rfl⟩
    have hiB : i ∈ (Finset.Icc 1 M).filter (fun i => a + i * d ∈ A) :=
      Finset.mem_coe.mp (ht hi)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp hiB).2
  have hft_ap : (f '' t).IsAPOfLength l := by
    refine ⟨a + x₀ * d, s * d, ?_, ?_⟩
    · rw [ENat.card_image_of_injective f t hf_inj, hcard]
    · ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hteq] at hi
        rcases hi with ⟨n, hn, rfl⟩
        refine ⟨n, hn, ?_⟩
        simp only [f, smul_eq_mul]
        ring
      · rintro ⟨n, hn, rfl⟩
        refine ⟨x₀ + n * s, ?_, ?_⟩
        · rw [hteq]
          exact ⟨n, hn, rfl⟩
        · simp only [f]
          ring
  exact hA (f '' t) hft_sub hft_ap

private lemma level_bound {State : Type} (gap level : State → ℝ) (η C : ℝ) (D : ℕ)
    (hη : 0 < η) (hC : 0 < C) (hg : ∀ s, 0 ≤ gap s)
    (h : ∀ s, level s ≤ C * (1 + gap s) ^ D ∨
      ∃ t, gap t ≤ gap s - η ∧ level s ≤ level t + C * (1 + gap s) ^ D) :
    ∀ n : ℕ, ∀ s, gap s < (n + 1) * η → level s ≤ (n + 1) * (C * (1 + gap s) ^ D) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rcases h s with h1 | ⟨t, ht, -⟩
    · simpa using h1
    · have := hg t
      push_cast at hs
      linarith
  | succ n ih =>
    intro s hs
    have hX : 0 ≤ C * (1 + gap s) ^ D := by have := hg s; positivity
    rcases h s with h1 | ⟨t, ht, h2⟩
    · push_cast
      nlinarith
    · have htlt : gap t < (n + 1) * η := by push_cast at hs; linarith
      have h3 := ih t htlt
      have hmono : (1 + gap t) ^ D ≤ (1 + gap s) ^ D :=
        pow_le_pow_left₀ (by linarith [hg t]) (by linarith) D
      have h4 : (n + 1 : ℝ) * (C * (1 + gap t) ^ D) ≤ (n + 1) * (C * (1 + gap s) ^ D) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hmono hC.le
      push_cast
      linarith

private lemma lss_iteration_bound {State : Type} (gap level : State → ℝ) (η C : ℝ) (D : ℕ)
    (hη : 0 < η) (hC : 0 < C) (hg : ∀ s, 0 ≤ gap s)
    (h : ∀ s, level s ≤ C * (1 + gap s) ^ D ∨
      ∃ t, gap t ≤ gap s - η ∧ level s ≤ level t + C * (1 + gap s) ^ D) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ s, Real.exp (-gap s) ≤ K * Real.exp (-(max (level s) 0) ^ c) := by
  set A : ℝ := (1 / η + 1) * C with hA
  have hApos : 0 < A := by positivity
  set c : ℝ := 1 / (2 * ((D : ℝ) + 1)) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨c, Real.exp ((A ^ (2 * c) + 1) / 2), hcpos, Real.exp_pos _, ?_⟩
  intro s
  set g := gap s
  have hg0 : 0 ≤ g := hg s
  have hlev : level s ≤ A * (1 + g) ^ (D + 1) := by
    set n := ⌊g / η⌋₊
    have hlt : g < (n + 1) * η := by
      have := Nat.lt_floor_add_one (g / η)
      rw [div_lt_iff₀ hη] at this
      linarith
    have hb := level_bound gap level η C D hη hC hg h n s hlt
    have hnle : (n : ℝ) ≤ g / η := Nat.floor_le (div_nonneg hg0 hη.le)
    have hX : 0 ≤ C * (1 + g) ^ D := by positivity
    calc level s ≤ (n + 1) * (C * (1 + g) ^ D) := hb
      _ ≤ (g / η + 1) * (C * (1 + g) ^ D) := mul_le_mul_of_nonneg_right (by linarith) hX
      _ ≤ ((1 / η + 1) * (1 + g)) * (C * (1 + g) ^ D) := by
          apply mul_le_mul_of_nonneg_right _ hX
          have h1 : 0 ≤ 1 / η := by positivity
          rw [show (1 / η + 1) * (1 + g) = 1 / η + g / η + 1 + g by ring]
          linarith
      _ = A * (1 + g) ^ (D + 1) := by rw [hA, pow_succ]; ring
  set L := max (level s) 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hLle : L ≤ A * (1 + g) ^ (D + 1) := max_le hlev (by positivity)
  have hpow : L ^ c ≤ A ^ c * Real.sqrt (1 + g) := by
    calc L ^ c ≤ (A * (1 + g) ^ (D + 1)) ^ c := Real.rpow_le_rpow hL0 hLle hcpos.le
      _ = A ^ c * ((1 + g) ^ (D + 1)) ^ c := Real.mul_rpow hApos.le (by positivity)
      _ = A ^ c * Real.sqrt (1 + g) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
          congr 1
          rw [hc]; push_cast; field_simp
  have hsq : Real.sqrt (1 + g) ^ 2 = 1 + g := Real.sq_sqrt (by linarith)
  have hAc : (A ^ c) ^ 2 = A ^ (2 * c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le]; push_cast; ring_nf
  have hamgm : A ^ c * Real.sqrt (1 + g) ≤ g + (A ^ (2 * c) + 1) / 2 := by
    nlinarith [sq_nonneg (A ^ c - Real.sqrt (1 + g))]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end Proof

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R1.H1 := by
  intro hszem hinc l hl
  obtain ⟨N₀, hN₀⟩ := hszem l hl
  obtain ⟨η, C, hη, hC, D, advance⟩ := hinc l hl
  let State := {p : ℕ × Finset ℕ // 3 ≤ p.1 ∧ 0 < p.2.card ∧
    p.2 ⊆ Finset.Icc 1 p.1 ∧ (p.2 : Set ℕ).IsAPOfLengthFree l}
  let gap (s : State) : ℝ := Real.log ((s.1.1 : ℝ) / s.1.2.card)
  let level (s : State) : ℝ := Real.log (Real.log (s.1.1 : ℝ))
  let C' : ℝ := max C (max (Real.log (Real.log (max N₀ 3 : ℝ))) 1)
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  have hgap_nn (s : State) : 0 ≤ gap s := by
    have hcard : s.1.2.card ≤ s.1.1 := by
      simpa using Finset.card_le_card s.2.2.2.1
    have hpos : (0 : ℝ) < (s.1.2.card : ℝ) := by exact_mod_cast s.2.2.1
    exact Real.log_nonneg ((le_div_iff₀ hpos).mpr (by
      simpa only [one_mul] using (show (s.1.2.card : ℝ) ≤ s.1.1 by exact_mod_cast hcard)))
  have hstep (s : State) : level s ≤ C' * (1 + gap s) ^ D ∨
      ∃ t, gap t ≤ gap s - η ∧ level s ≤ level t + C' * (1 + gap s) ^ D := by
    obtain ⟨⟨N, A⟩, hN, hcard, hsubset, hfree⟩ := s
    have hpow_ge1 : (1 : ℝ) ≤ (1 + gap ⟨(N, A), hN, hcard, hsubset, hfree⟩) ^ D :=
      one_le_pow₀ (by linarith [hgap_nn ⟨(N, A), hN, hcard, hsubset, hfree⟩])
    by_cases hsparse : 4 * A.card < N
    · rcases advance N A hN hcard hsparse hsubset hfree with hsmall | hnext
      · left
        exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · obtain ⟨a, d, M, hd, hM, hBpos, hgap_dec, hlev_dec⟩ := hnext
        let B := (Finset.Icc 1 M).filter (fun i => a + i * d ∈ A)
        have hBsub : B ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
        have hBfree : (B : Set ℕ).IsAPOfLengthFree l :=
          isAPOfLengthFree_pullback_affine hd hfree
        refine Or.inr ⟨⟨(M, B), hM, hBpos, hBsub, hBfree⟩, hgap_dec, ?_⟩
        have hC_le : C * (1 + gap ⟨(N, A), hN, hcard, hsubset, hfree⟩) ^ D ≤
            C' * (1 + gap ⟨(N, A), hN, hcard, hsubset, hfree⟩) ^ D :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        exact hlev_dec.trans (by linarith)
    · left
      have hN_lt : N < N₀ := by
        by_contra hge
        exact hsparse (hN₀ N (le_of_not_gt hge) A hsubset hfree)
      have hN_le : (N : ℝ) ≤ (max N₀ 3 : ℝ) := by exact_mod_cast (le_trans hN_lt.le (le_max_left _ _))
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hlev_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (max N₀ 3 : ℝ)) :=
        Real.log_le_log hlogN_pos (Real.log_le_log hN_pos hN_le)
      have hlev_C' : Real.log (Real.log (N : ℝ)) ≤ C' :=
        hlev_le.trans (le_trans (le_max_left _ _) (le_max_right _ _))
      calc level ⟨(N, A), hN, hcard, hsubset, hfree⟩
          = Real.log (Real.log (N : ℝ)) := rfl
        _ ≤ C' := hlev_C'
        _ = C' * 1 := (mul_one C').symm
        _ ≤ C' * (1 + gap ⟨(N, A), hN, hcard, hsubset, hfree⟩) ^ D :=
            mul_le_mul_of_nonneg_left hpow_ge1 hC'_pos.le
  obtain ⟨c, K, hc, hK, bound⟩ :=
    lss_iteration_bound gap level η C' D hη hC'_pos hgap_nn hstep
  refine ⟨c, hc, isBigO_iff.mpr ⟨K, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hNpos).mpr (Real.exp_one_lt_three.le.trans (by exact_mod_cast hN))
  have hlevel : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlog
  have hnonneg : 0 ≤ (N : ℝ) * Real.exp (-Real.log (Real.log N) ^ c) := by positivity
  have hboundNonneg : 0 ≤ K * ((N : ℝ) * Real.exp (-Real.log (Real.log N) ^ c)) :=
    mul_nonneg hK.le hnonneg
  have hmax : Erdos3.r l N ≤
      ⌊K * ((N : ℝ) * Real.exp (-Real.log (Real.log N) ^ c))⌋₊ := by
    apply csSup_le'
    rintro _ ⟨A, hA, hfree, rfl⟩
    rw [Nat.le_floor_iff hboundNonneg]
    by_cases hApos : 0 < A.card
    · let s : State := ⟨(N, A), hN, hApos, hA, hfree⟩
      have hAreal : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
      have hratio : Real.exp (-gap s) = (A.card : ℝ) / N := by
        change Real.exp (-Real.log ((N : ℝ) / A.card)) = _
        rw [Real.exp_neg, Real.exp_log (div_pos hNpos hAreal), inv_div]
      have h := bound s
      rw [hratio, show level s = Real.log (Real.log (N : ℝ)) from rfl,
        max_eq_left hlevel] at h
      calc
        (A.card : ℝ) ≤ (K * Real.exp (-Real.log (Real.log N) ^ c)) * N :=
          (div_le_iff₀ hNpos).mp h
        _ = _ := by ring
    · simpa [Nat.eq_zero_of_not_pos hApos] using hboundNonneg
  have hreal : (Erdos3.r l N : ℝ) ≤ K * ((N : ℝ) * Real.exp (-Real.log (Real.log N) ^ c)) :=
    (show (Erdos3.r l N : ℝ) ≤ (⌊K * ((N : ℝ) * Real.exp (-Real.log (Real.log N) ^ c))⌋₊ : ℕ)
      by exact_mod_cast hmax).trans (Nat.floor_le hboundNonneg)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (Nat.cast_nonneg (Erdos3.r l N)), abs_of_nonneg hnonneg]
  exact hreal

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1
