import OMAStatements.S_mo_355222
import Mathlib

/-!
# Proof of MO 355222: `M(κ) → BW(κ)` and failure under the post's gloss `BWGloss`

1. Assuming `M κ`, any pointwise bounded sequence `f : ℕ → κ → ℝ` admits an infinite set `A ⊆ ℕ`
   along which each coordinate `n ↦ f n α` is eventually monotone or antitone. A bounded monotone
   (or antitone, by negation) sequence on an infinite subset of `ℕ` converges to its supremum (or
   infimum) along `atTop ⊓ 𝓟 A`, giving `BW κ`.
2. For `κ = Unit`, `M Unit` holds by the standard peak-element proof of the monotone subsequence
   theorem (either infinitely many peaks yield an antitone subsequence, or past the last peak we
   inductively extract a strictly increasing subsequence). However, `f n () = n` satisfies the
   post's gloss `∀ n, ∃ C, ∀ α : Unit, |f n α| ≤ C` while having no convergent subsequence along
   any infinite `A ⊆ ℕ`, refuting `∀ κ, M κ → BWGloss κ`.
-/

-- Credit: @Oceanswave

open Filter Topology OMA.S_mo_355222

private lemma exists_gt_of_infinite {A : Set ℕ} (hA : A.Infinite) (N : ℕ) :
    ∃ n ∈ A, N < n := by
  by_contra h
  push Not at h
  exact hA ((Finset.range (N + 1)).finite_toSet.subset fun n hn =>
    Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (h n hn))))

private lemma tendsto_of_monotoneOn_bdd {g : ℕ → ℝ} {A : Set ℕ} (hA : A.Infinite) {N : ℕ}
    (hg : MonotoneOn g (A ∩ Set.Ici N)) {C : ℝ} (hC : ∀ n, |g n| ≤ C) :
    ∃ l : ℝ, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
  have hS_ne : (A ∩ Set.Ici N).Nonempty := by
    obtain ⟨n, hnA, hnN⟩ := exists_gt_of_infinite hA N
    exact ⟨n, hnA, le_of_lt hnN⟩
  have hbdd : BddAbove (g '' (A ∩ Set.Ici N)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact le_trans (le_abs_self (g n)) (hC n)
  let l : ℝ := sSup (g '' (A ∩ Set.Ici N))
  refine ⟨l, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  have hlt : l - ε < sSup (g '' (A ∩ Set.Ici N)) := by
    dsimp only [l]
    linarith
  obtain ⟨_, ⟨m, hmS, rfl⟩, hml⟩ := exists_lt_of_lt_csSup (hS_ne.image g) hlt
  refine ⟨m, fun n hmn hnA => ?_⟩
  have hnS : n ∈ A ∩ Set.Ici N := ⟨hnA, le_trans hmS.2 hmn⟩
  have hgm_le : g m ≤ g n := hg hmS hnS hmn
  have hgn_le : g n ≤ l := le_csSup hbdd ⟨n, hnS, rfl⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma m_unit : M Unit := by
  intro f
  let g : ℕ → ℝ := fun n => f n ()
  let P : Set ℕ := {n : ℕ | ∀ m, n ≤ m → g m ≤ g n}
  by_cases hP : P.Infinite
  · refine ⟨P, hP, fun α => ?_⟩
    cases α
    refine ⟨0, Or.inr ?_⟩
    intro x hx y _ hxy
    exact hx.1 y hxy
  · have hPfin : P.Finite := not_not.mp hP
    let N : ℕ := hPfin.toFinset.sup id + 1
    have hnotP : ∀ n, N ≤ n → n ∉ P := by
      intro n hn hnP
      have hle : n ≤ hPfin.toFinset.sup id := Finset.le_sup (f := id) (hPfin.mem_toFinset.mpr hnP)
      omega
    have hnext : ∀ n, N ≤ n → ∃ m, n < m ∧ g n < g m := by
      intro n hn
      have h' := hnotP n hn
      change ¬ ∀ m, n ≤ m → g m ≤ g n at h'
      push Not at h'
      obtain ⟨m, hnm, hgnm⟩ := h'
      have hne : n ≠ m := by
        rintro rfl
        exact lt_irrefl _ hgnm
      exact ⟨m, lt_of_le_of_ne hnm hne, hgnm⟩
    let step : ℕ → ℕ := fun n => if h : N ≤ n then Classical.choose (hnext n h) else N
    let u : ℕ → ℕ := Nat.rec N (fun _ prev => step prev)
    have hu_ge : ∀ k, N ≤ u k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        change N ≤ step (u k)
        dsimp only [step]
        rw [dif_pos ih]
        exact le_trans ih (le_of_lt (Classical.choose_spec (hnext (u k) ih)).1)
    have hu_lt : ∀ k, u k < u (k + 1) := by
      intro k
      change u k < step (u k)
      dsimp only [step]
      rw [dif_pos (hu_ge k)]
      exact (Classical.choose_spec (hnext (u k) (hu_ge k))).1
    have hgu_lt : ∀ k, g (u k) < g (u (k + 1)) := by
      intro k
      change g (u k) < g (step (u k))
      dsimp only [step]
      rw [dif_pos (hu_ge k)]
      exact (Classical.choose_spec (hnext (u k) (hu_ge k))).2
    have hu_mono : StrictMono u := strictMono_nat_of_lt_succ hu_lt
    have hgu_mono : StrictMono (g ∘ u) := strictMono_nat_of_lt_succ hgu_lt
    refine ⟨Set.range u, Set.infinite_range_of_injective hu_mono.injective, fun α => ?_⟩
    cases α
    refine ⟨0, Or.inl ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := hx.1
    obtain ⟨j, rfl⟩ := hy.1
    exact hgu_mono.monotone (hu_mono.le_iff_le.mp hxy)

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  constructor
  · intro κ hM f hbdd
    obtain ⟨A, hAinf, hmono⟩ := hM f
    refine ⟨A, hAinf, fun α => ?_⟩
    obtain ⟨C, hC⟩ := hbdd α
    obtain ⟨N, hN | hN⟩ := hmono α
    · exact tendsto_of_monotoneOn_bdd hAinf hN hC
    · have hmono_neg : MonotoneOn (fun n => -f n α) (A ∩ Set.Ici N) :=
        fun x hx y hy hxy => neg_le_neg (hN hx hy hxy)
      have hC_neg : ∀ n, |-f n α| ≤ C := fun n => by rw [abs_neg]; exact hC n
      obtain ⟨l, hl⟩ := tendsto_of_monotoneOn_bdd hAinf hmono_neg hC_neg
      exact ⟨-l, by simpa only [neg_neg] using hl.neg⟩
  · intro hall
    have hBW : BWGloss Unit := hall Unit m_unit
    let f : ℕ → Unit → ℝ := fun n _ => (n : ℝ)
    have hbdd : ∀ n : ℕ, ∃ C : ℝ, ∀ α : Unit, |f n α| ≤ C :=
      fun n => ⟨(n : ℝ), fun _ => by dsimp only [f]; rw [abs_of_nonneg (Nat.cast_nonneg n)]⟩
    obtain ⟨A, hAinf, hconv⟩ := hBW f hbdd
    obtain ⟨l, hl⟩ := hconv ()
    rw [Metric.tendsto_nhds] at hl
    have h1 := hl 1 zero_lt_one
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at h1
    obtain ⟨M, hM⟩ := h1
    let K : ℕ := max M (Nat.ceil (l + 1))
    obtain ⟨n, hnA, hnK⟩ := exists_gt_of_infinite hAinf K
    have hMn : M ≤ n := le_trans (le_max_left _ _) (le_of_lt hnK)
    have hdist : dist (n : ℝ) l < 1 := hM n hMn hnA
    rw [Real.dist_eq, abs_lt] at hdist
    have hceil : l + 1 ≤ (Nat.ceil (l + 1) : ℝ) := Nat.le_ceil (l + 1)
    have hlt_n : (Nat.ceil (l + 1) : ℝ) < (n : ℝ) :=
      Nat.cast_lt.mpr (lt_of_le_of_lt (le_max_right _ _) hnK)
    linarith
