import OMAStatements.S_arxiv_2010_03340

/-!
Source: Xaver Kriechbaum, Subsequential tightness for branching random walk in
random environment, Electronic Communications in Probability 26 (2021), 1-12,
https://doi.org/10.1214/21-ECP386 (refereed), https://arxiv.org/abs/2010.03340,
Lemma 4 and Sections 2.1-2.2. The counting/density idea is credited to the source.
All finite-prefix counting, increasing-enumeration, limit assembly and Lean here
are newly authored. No external target Lean or other agent's mathematical note
is used. This proves the whole registered deterministic dense-subsequence lemma,
not the broader stochastic tightness statement. In particular, the proof gives
actual boundedness and does not rely on the default real limsup of an unbounded
sequence.
-/

namespace OwnDense
open OMA.S_arxiv_2010_03340 Filter
open scoped Topology
open Finset

lemma dense_indices (a : ℕ → ℝ) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (ha : ∀ n, 0 ≤ a n) (hsum : ∀ N : ℕ, (∑ n ∈ range N,a n) ≤ C*(N : ℝ)) :
    ∃ (k : ℕ → ℕ) (M : ℝ), StrictMono k ∧
      (∀ j, (k j : ℝ) ≤ (1+δ)*(j : ℝ)) ∧
      ∀ j, 0 ≤ a (k j) ∧ a (k j) ≤ M := by
  classical
  let M := C*(1+δ)/δ
  let p (n : ℕ) : Prop := a n ≤ M
  have hMδ : M*δ=C*(1+δ) := by dsimp [M];field_simp
  have hcount (N : ℕ) : (N : ℝ) ≤ (1+δ)*(Nat.count p N : ℝ) := by
    let bad := (range N).filter (fun n => ¬p n)
    have hbad : M*(bad.card : ℝ) ≤ ∑ n ∈ bad,a n := by
      have hle : (∑ n ∈ bad,M) ≤ ∑ n ∈ bad,a n := by
        apply sum_le_sum
        intro n hn
        have hp := (mem_filter.mp hn).2
        exact le_of_lt (lt_of_not_ge hp)
      simpa [mul_comm] using hle
    have hbudget : M*(bad.card : ℝ) ≤ C*(N : ℝ) := hbad.trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => ha n)).trans (hsum N))
    have hcards : Nat.count p N+bad.card=N := by
      simpa only [Nat.count_eq_card_filter_range,bad,card_range] using
        (card_filter_add_card_filter_not (s:=range N) p)
    have hcardsR : (Nat.count p N : ℝ)+(bad.card : ℝ)=(N : ℝ) := by exact_mod_cast hcards
    have hscale : C*((1+δ)*(bad.card : ℝ)) ≤ C*(δ*(N : ℝ)) := by
      calc
        _ = (M*δ)*(bad.card : ℝ) := by rw [hMδ];ring
        _ = (M*(bad.card : ℝ))*δ := by ring
        _ ≤ (C*(N : ℝ))*δ := mul_le_mul_of_nonneg_right hbudget hδ.le
        _ = _ := by ring
    have hb := le_of_mul_le_mul_left hscale hC
    rw [←hcardsR] at hb ⊢
    nlinarith
  have hi : (Set.ofPred p).Infinite := by
    by_contra hh
    have hf : (Set.ofPred p).Finite := Set.not_infinite.mp hh
    obtain ⟨N,hN⟩ := exists_nat_gt ((1+δ)*(hf.toFinset.card : ℝ))
    have hcnt := hcount N
    have hc : (Nat.count p N : ℝ) ≤ (hf.toFinset.card : ℝ) := by
      exact_mod_cast Nat.count_le_card hf N
    have hpos : 0 ≤ 1+δ := by linarith
    exact (not_le_of_gt hN) (hcnt.trans (mul_le_mul_of_nonneg_left hc hpos))
  refine ⟨Nat.nth p,M,Nat.nth_strictMono hi,?_,?_⟩
  · intro j
    simpa only [Nat.count_nth_of_infinite hi j] using hcount (Nat.nth p j)
  · intro j
    exact ⟨ha _,Nat.nth_mem_of_infinite hi j⟩

lemma own_root :
    ∀ (mean : ℝ → ℝ) (L : ℕ) (η δ : ℝ),
      0 < L → 0 ≤ η → η < 1 / (L : ℝ) → 0 < δ →
      Monotone mean →
      (∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ,
        mean (timeGrid L η n) - mean (timeGrid L η 0) ≤ c * (n : ℝ)) →
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Filter.limsup (fun j : ℕ => timeGrid L η (k j) / (j : ℝ)) Filter.atTop
          ≤ (1 + δ) / (L : ℝ) ∧
        ∃ M : ℝ, ∀ j : ℕ,
          let Δ := mean (timeGrid L η (k j) + 1 / (L : ℝ)) - mean (timeGrid L η (k j))
          0 ≤ Δ ∧ Δ ≤ M := by
  intro mean L η δ hL hη hη1 hδ hmean ⟨c,hc0,hgrowth⟩
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hgrid (n : ℕ) : timeGrid L η (n+1)=timeGrid L η n+1/(L : ℝ) := by
    dsimp [timeGrid]
    push_cast
    ring
  let a (n : ℕ) := mean (timeGrid L η (n+1))-mean (timeGrid L η n)
  have ha (n : ℕ) : 0 ≤ a n := by
    apply sub_nonneg.mpr
    apply hmean
    rw [hgrid]
    have hp : 0 ≤ 1/(L : ℝ) := by positivity
    linarith
  have hsum (N : ℕ) : (∑ n ∈ range N,a n) ≤ (c+1)*(N : ℝ) := by
    calc
      (∑ n ∈ range N,a n)=mean (timeGrid L η N)-mean (timeGrid L η 0) :=
        Finset.sum_range_sub (fun n => mean (timeGrid L η n)) N
      _ ≤ c*(N : ℝ) := hgrowth N
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  obtain ⟨k,M,hk,hkb,hka⟩ := dense_indices a (c+1) δ (by linarith) hδ ha hsum
  refine ⟨k,hk,?_,M,?_⟩
  · have hupper : (fun j : ℕ => timeGrid L η (k j)/(j : ℝ)) ≤ᶠ[atTop]
        (fun j : ℕ => η/(j : ℝ)+(1+δ)/(L : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with j hj
      have hjR : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj)
      have hb : (k j : ℝ)/(j : ℝ) ≤ 1+δ := (div_le_iff₀ hjR).mpr (hkb j)
      dsimp [timeGrid]
      calc
        (η+(k j : ℝ)/(L : ℝ))/(j : ℝ)=η/(j : ℝ)+((k j : ℝ)/(j : ℝ))/(L : ℝ) := by ring
        _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hb hLR.le)
    have hηlim : Tendsto (fun j : ℕ => η/(j : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun j : ℕ => η/(j : ℝ)+(1+δ)/(L : ℝ)) atTop
        (𝓝 ((1+δ)/(L : ℝ))) := by
      simpa only [zero_add] using hηlim.add_const ((1+δ)/(L : ℝ))
    have hlow : IsCoboundedUnder (· ≤ ·) atTop (fun j : ℕ => timeGrid L η (k j)/(j : ℝ)) :=
      isCoboundedUnder_le_of_le atTop (x:=0) (fun j => by dsimp [timeGrid];positivity)
    have hb := limsup_le_limsup hupper hlow hlim.isBoundedUnder_le
    rwa [hlim.limsup_eq] at hb
  · intro j
    simpa only [a,hgrid] using hka j

end OwnDense

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_03340.main := OwnDense.own_root
