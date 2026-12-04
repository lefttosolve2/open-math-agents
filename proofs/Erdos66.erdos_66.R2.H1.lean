import OMAReductions.R_Erdos66_erdos_66_R2
import Mathlib

/-!
# Proof of Erdos66.erdos_66.R2.H1

Proves the high-moment Markov, weighted union-bound, and Cantor-space compactness
extraction for `Erdos66.erdos_66.R2`:

1. **Finite-horizon high-moment extraction**: For each `N`, if the weighted sum of
   normalized `2k`-th central moments over `n ≤ N` is strictly smaller than `∑ w S`,
   then some `S ⊆ range (N + 1)` satisfies `|(sumRep S n : ℝ) - c * log n| ≤ e n`
   for every `n ≤ N`. Indeed, if every `S` violated the bound at some `n_S ≤ N`,
   then for that `n_S` the term `((sumRep S n_S - c log n_S) / e n_S) ^ (2k) ≥ 1`,
   forcing the double sum to be `≥ ∑ w S`, a contradiction.
2. **Cantor-space compactness**: Extending each finite witness `S ⊆ range (N + 1)` to
   an indicator `x : ℕ → Bool`, the sets `K N = {x | ∀ n ≤ N, |sumRep x n - c log n| ≤ e n}`
   are nested, nonempty, and closed in the compact space `ℕ → Bool` (because `sumRep A n`
   depends only on `A ∩ range (n + 1)`). Hence `⋂ N, K N` is nonempty, giving the
   required infinite set `A : Set ℕ`.
-/

open AdditiveCombinatorics Finset

theorem OMA.solution : OMA.R_Erdos66_erdos_66_R2.H1 := by
  classical
  unfold OMA.R_Erdos66_erdos_66_R2.H1
  intro c k e hc hk he_pos hw
  -- Step 1: Extract a finite-horizon indicator `x : ℕ → Bool` for every `N`.
  have hfin : ∀ N : ℕ, ∃ x : ℕ → Bool, ∀ n ≤ N,
      |(sumRep {i | x i = true} n : ℝ) - c * Real.log n| ≤ e n := by
    intro N
    obtain ⟨w, hw_nonneg, hmoment⟩ := hw N
    let Ω : Finset (Finset ℕ) := (range (N + 1)).powerset
    have hexists_S : ∃ S ∈ Ω, ∀ n ≤ N,
        |(sumRep (S : Set ℕ) n : ℝ) - c * Real.log n| ≤ e n := by
      by_contra hbad
      push Not at hbad
      -- For every `S ∈ Ω`, the sum over `n ≤ N` of `((sumRep S n - c log n) / e n) ^ (2k)` is ≥ 1.
      have hterm_ge : ∀ S ∈ Ω,
          w S ≤ ∑ n ∈ range (N + 1),
            w S * ((sumRep (S : Set ℕ) n : ℝ) - c * Real.log n) ^ (2 * k) / (e n) ^ (2 * k) := by
        intro S hS
        obtain ⟨n₀, hn₀_le, hn₀_gt⟩ := hbad S hS
        have hn₀_mem : n₀ ∈ range (N + 1) := Finset.mem_range.mpr (by omega)
        have hnonneg : ∀ n ∈ range (N + 1),
            0 ≤ w S * ((sumRep (S : Set ℕ) n : ℝ) - c * Real.log n) ^ (2 * k) / (e n) ^ (2 * k) := by
          intro n _
          have hwS : 0 ≤ w S := hw_nonneg S hS
          have hpow1 : 0 ≤ ((sumRep (S : Set ℕ) n : ℝ) - c * Real.log n) ^ (2 * k) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
          have hpow2 : 0 ≤ (e n) ^ (2 * k) := pow_nonneg (he_pos n).le _
          exact div_nonneg (mul_nonneg hwS hpow1) hpow2
        have hsingle : w S ≤
            w S * ((sumRep (S : Set ℕ) n₀ : ℝ) - c * Real.log n₀) ^ (2 * k) / (e n₀) ^ (2 * k) := by
          have he0 : 0 < e n₀ := he_pos n₀
          have hratio : 1 ≤ |((sumRep (S : Set ℕ) n₀ : ℝ) - c * Real.log n₀)| / e n₀ :=
            (one_le_div he0).mpr hn₀_gt.le
          have hpow_ge1 : (1 : ℝ) ≤
              (((sumRep (S : Set ℕ) n₀ : ℝ) - c * Real.log n₀) ^ (2 * k)) / (e n₀) ^ (2 * k) := by
            have h1 : (1 : ℝ) ≤
                (|(sumRep (S : Set ℕ) n₀ : ℝ) - c * Real.log n₀| / e n₀) ^ (2 * k) :=
              one_le_pow₀ hratio
            rw [div_pow, pow_mul, sq_abs, ← pow_mul] at h1
            exact h1
          calc w S = w S * 1 := (mul_one _).symm
            _ ≤ w S * ((((sumRep (S : Set ℕ) n₀ : ℝ) - c * Real.log n₀) ^ (2 * k)) /
                  (e n₀) ^ (2 * k)) := mul_le_mul_of_nonneg_left hpow_ge1 (hw_nonneg S hS)
            _ = _ := by rw [mul_div_assoc]
        exact hsingle.trans (Finset.single_le_sum hnonneg hn₀_mem)
      have hsum_ge : ∑ S ∈ Ω, w S ≤
          ∑ n ∈ range (N + 1),
            (∑ S ∈ Ω, w S * ((sumRep (S : Set ℕ) n : ℝ) - c * Real.log n) ^ (2 * k)) /
              (e n) ^ (2 * k) := by
        calc ∑ S ∈ Ω, w S
            ≤ ∑ S ∈ Ω, ∑ n ∈ range (N + 1),
                w S * ((sumRep (S : Set ℕ) n : ℝ) - c * Real.log n) ^ (2 * k) / (e n) ^ (2 * k) :=
              Finset.sum_le_sum hterm_ge
          _ = ∑ n ∈ range (N + 1), ∑ S ∈ Ω,
                w S * ((sumRep (S : Set ℕ) n : ℝ) - c * Real.log n) ^ (2 * k) / (e n) ^ (2 * k) :=
              Finset.sum_comm
          _ = ∑ n ∈ range (N + 1),
                (∑ S ∈ Ω, w S * ((sumRep (S : Set ℕ) n : ℝ) - c * Real.log n) ^ (2 * k)) /
                  (e n) ^ (2 * k) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.sum_div]
      linarith
    obtain ⟨S, _, hS⟩ := hexists_S
    refine ⟨fun i => decide (i ∈ S), fun n hn => ?_⟩
    have hset : {i : ℕ | decide (i ∈ S) = true} = (S : Set ℕ) := by
      ext i; simp
    rw [hset]
    exact hS n hn
  -- Step 2: Cantor-space compactness on `ℕ → Bool`.
  let K : ℕ → Set (ℕ → Bool) := fun N =>
    {x | ∀ n ≤ N, |(sumRep {i | x i = true} n : ℝ) - c * Real.log n| ≤ e n}
  have hclosed : ∀ N, IsClosed (K N) := by
    intro N
    rw [← isOpen_compl_iff]
    refine isOpen_pi_iff.mpr fun x hx => ?_
    refine ⟨range (N + 1), fun i => {x i}, fun i _ => ⟨isOpen_discrete _, rfl⟩, ?_⟩
    intro y hy hyK
    apply hx
    intro n hn
    have heq : ∀ i ≤ n, y i = x i := fun i hi =>
      Set.mem_singleton_iff.mp (Set.mem_pi.mp hy i (Finset.mem_range.mpr (by omega)))
    have hrep : sumRep {i | x i = true} n = sumRep {i | y i = true} n := by
      simp only [sumRep_def]
      congr 1
      ext ij
      simp only [Finset.mem_filter]
      by_cases hij : ij ∈ Finset.HasAntidiagonal.antidiagonal n
      · have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        simp only [hij, true_and, Set.mem_setOf_eq]
        rw [heq ij.1 (by omega), heq ij.2 (by omega)]
      · simp [hij]
    rw [hrep]
    exact hyK n hn
  have hanti : Antitone K := fun i j hij x hx n hn => hx n (hn.trans hij)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K (fun i => hanti (Nat.le_succ i)) hfin (hclosed 0).isCompact hclosed
  exact ⟨{i | x i = true}, fun n => Set.mem_iInter.mp hx n n le_rfl⟩
