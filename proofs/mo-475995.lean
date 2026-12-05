import OMAStatements.S_mo_475995
import Mathlib

open Finset Filter Classical

namespace OMA.Sol

noncomputable section

def S (a : ℕ → ℝ) (ψ : ℕ → ℕ) (n : ℕ) : ℝ := ∑ i ∈ range n, a (ψ i)

lemma S_succ (a : ℕ → ℝ) (ψ : ℕ → ℕ) (n : ℕ) : S a ψ (n+1) = S a ψ n + a (ψ n) :=
  sum_range_succ _ _

lemma sum_range_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (U : Finset ℕ) (m : ℕ)
    (h : ∀ i < m, f i ≠ 0 → i ∈ U) : ∑ i ∈ range m, f i ≤ ∑ i ∈ U, f i := by
  rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ U) (fun i hi hne => h i (mem_range.1 hi) hne)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.1 hi).2) (fun i _ _ => hf i)

lemma decomp (r : ℝ) : r = max r 0 - max (-r) 0 := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma unb (b : ℕ → ℝ) (hc : ∃ L, Tendsto (fun n => ∑ i ∈ range n, b i) atTop (nhds L))
    (hn : ¬ Summable (fun n => |b n|)) : ∀ C : ℝ, ∃ m, C < ∑ i ∈ range m, max (b i) 0 := by
  intro C
  by_contra hcon
  push_neg at hcon
  obtain ⟨L, hL⟩ := hc
  have hs : Summable (fun i => max (b i) 0) :=
    summable_of_sum_range_le (fun i => le_max_right _ _) hcon
  apply hn
  have h1 : Tendsto (fun n => ∑ i ∈ range n, max (b i) 0) atTop
      (nhds (∑' i, max (b i) 0)) := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ range n, |b i|) atTop
      (nhds (2 * ∑' i, max (b i) 0 - L)) := by
    have := (h1.const_mul 2).sub hL
    refine this.congr (fun n => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases le_total (b i) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun i => abs_nonneg _) _).2 h2).summable

lemma fin_cover (U : ℕ → Finset ℕ) (hm : Monotone U) (P : ℕ → Prop)
    (h : ∀ k, P k → ∃ n, k ∈ U n) (m : ℕ) : ∃ n0, ∀ i < m, P i → i ∈ U n0 := by
  induction m with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨n0, h0⟩ := ih
    by_cases hP : P m
    · obtain ⟨n1, h1⟩ := h m hP
      refine ⟨max n0 n1, fun i hi hPi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hm (le_max_left _ _) (h0 i hi hPi)
      · exact hm (le_max_right _ _) h1
    · refine ⟨n0, fun i hi hPi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h0 i hi hPi
      · exact absurd hPi hP

lemma key (a : ℕ → ℝ) (ha : Tendsto a atTop (nhds 0)) (x : ℝ)
    (hp : ∀ C : ℝ, ∃ m, C < ∑ i ∈ range m, max (a i) 0)
    (hq : ∀ C : ℝ, ∃ m, C < ∑ i ∈ range m, max (-a i) 0)
    (ψ : ℕ → ℕ) (hinj : Function.Injective ψ)
    (H3 : ∀ n, S a ψ n ≤ x → 0 < a (ψ n) ∧
      ∀ k, k ∉ (range n).image ψ → 0 < a k → ψ n ≤ k)
    (H4 : ∀ n, x < S a ψ n → a (ψ n) ≤ 0 ∧
      ∀ k, k ∉ (range n).image ψ → a k ≤ 0 → ψ n ≤ k) :
    Function.Surjective ψ ∧ Tendsto (S a ψ) atTop (nhds x) := by
  have htop : Tendsto ψ atTop atTop := hinj.nat_tendsto_atTop
  have hsum : ∀ (f : ℕ → ℝ) (n : ℕ), ∑ i ∈ range n, f (ψ i) = ∑ k ∈ (range n).image ψ, f k :=
    fun f n => (Finset.sum_image (fun i _ j _ h => hinj h)).symm
  have mono : Monotone (fun n => (range n).image ψ) :=
    fun m n h => Finset.image_subset_image (Finset.range_mono h)
  have hcovP : (∀ N, ∃ n, N ≤ n ∧ S a ψ n ≤ x) →
      ∀ k, 0 < a k → ∃ n, k ∈ (range n).image ψ := by
    intro hA k hk
    by_contra h
    push_neg at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually_gt_atTop k)
    obtain ⟨n, hn, hS⟩ := hA N
    have h1 := (H3 n hS).2 k (h n) hk
    have h2 := hN n hn
    omega
  have hcovN : (∀ N, ∃ n, N ≤ n ∧ x < S a ψ n) →
      ∀ k, a k ≤ 0 → ∃ n, k ∈ (range n).image ψ := by
    intro hA k hk
    by_contra h
    push_neg at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually_gt_atTop k)
    obtain ⟨n, hn, hS⟩ := hA N
    have h1 := (H4 n hS).2 k (h n) hk
    have h2 := hN n hn
    omega
  have hSdec : ∀ n, S a ψ n = ∑ i ∈ range n, max (a (ψ i)) 0 - ∑ i ∈ range n, max (-a (ψ i)) 0 := by
    intro n
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => decomp _)
  have hA : ∀ N, ∃ n, N ≤ n ∧ S a ψ n ≤ x := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨N, hN⟩ := hcon
    have hcov := hcovN (fun M => ⟨max M N, le_max_left _ _, hN _ (le_max_right _ _)⟩)
    have hC : ∀ n, N ≤ n → ∑ i ∈ range n, max (a (ψ i)) 0 ≤ ∑ i ∈ range N, max (a (ψ i)) 0 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_refl _
      | succ n hn ih =>
        rw [sum_range_succ]
        have := (H4 n (hN n hn)).1
        rw [max_eq_right this]; linarith
    obtain ⟨m, hm⟩ := hq (∑ i ∈ range N, max (a (ψ i)) 0 - x)
    obtain ⟨n0, hn0⟩ := fin_cover _ mono (fun k => a k ≤ 0) hcov m
    have hn0' : ∀ i < m, a i ≤ 0 → i ∈ (range (max n0 N)).image ψ :=
      fun i hi h => mono (le_max_left n0 N) (hn0 i hi h)
    have e : ∑ i ∈ range (max n0 N), max (-a (ψ i)) 0
        = ∑ k ∈ (range (max n0 N)).image ψ, max (-a k) 0 := hsum (fun k => max (-a k) 0) _
    have b2 := sum_range_le (fun k => max (-a k) 0) (fun i => le_max_right _ _)
      ((range (max n0 N)).image ψ) m (fun i hi hne => hn0' i hi (by
        by_contra hc; push_neg at hc; apply hne; exact max_eq_right (by linarith)))
    have b1 := hC (max n0 N) (le_max_right _ _)
    have h3 := hSdec (max n0 N)
    have h4 := hN (max n0 N) (le_max_right _ _)
    linarith
  have hB : ∀ N, ∃ n, N ≤ n ∧ x < S a ψ n := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨N, hN⟩ := hcon
    have hcov := hcovP (fun M => ⟨max M N, le_max_left _ _, hN _ (le_max_right _ _)⟩)
    have hC : ∀ n, N ≤ n → ∑ i ∈ range n, max (-a (ψ i)) 0 ≤ ∑ i ∈ range N, max (-a (ψ i)) 0 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_refl _
      | succ n hn ih =>
        rw [sum_range_succ]
        have := (H3 n (hN n hn)).1
        rw [max_eq_right (by linarith)]; linarith
    obtain ⟨m, hm⟩ := hp (x + ∑ i ∈ range N, max (-a (ψ i)) 0)
    obtain ⟨n0, hn0⟩ := fin_cover _ mono (fun k => 0 < a k) hcov m
    have hn0' : ∀ i < m, 0 < a i → i ∈ (range (max n0 N)).image ψ :=
      fun i hi h => mono (le_max_left n0 N) (hn0 i hi h)
    have e : ∑ i ∈ range (max n0 N), max (a (ψ i)) 0
        = ∑ k ∈ (range (max n0 N)).image ψ, max (a k) 0 := hsum (fun k => max (a k) 0) _
    have b2 := sum_range_le (fun k => max (a k) 0) (fun i => le_max_right _ _)
      ((range (max n0 N)).image ψ) m (fun i hi hne => hn0' i hi (by
        by_contra hc; push_neg at hc; exact hne (max_eq_right hc)))
    have b1 := hC (max n0 N) (le_max_right _ _)
    have h3 := hSdec (max n0 N)
    have h4 := hN (max n0 N) (le_max_right _ _)
    linarith
  refine ⟨?_, ?_⟩
  · intro k
    rcases lt_or_ge 0 (a k) with h | h
    · obtain ⟨n, hn⟩ := hcovP hA k h
      obtain ⟨j, _, rfl⟩ := mem_image.1 hn
      exact ⟨j, rfl⟩
    · obtain ⟨n, hn⟩ := hcovN hB k h
      obtain ⟨j, _, rfl⟩ := mem_image.1 hn
      exact ⟨j, rfl⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (ha.comp htop) ε hε
    have hN0' : ∀ n ≥ N0, |a (ψ n)| < ε := fun n hn => by
      have := hN0 n hn
      simpa [Real.dist_eq] using this
    obtain ⟨n1, hn1, hS1⟩ := hA N0
    obtain ⟨n2, hn2, hS2⟩ := hB N0
    have up : ∀ n, n1 ≤ n → S a ψ n < x + ε := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => have := hN0' n1 hn1; have := abs_lt.1 this; linarith
      | succ n hn ih =>
        have hn' : N0 ≤ n := le_trans hn1 hn
        have hl := abs_lt.1 (hN0' n hn')
        rw [S_succ]
        by_cases h : S a ψ n ≤ x
        · linarith
        · push_neg at h
          have := (H4 n h).1
          linarith
    have lo : ∀ n, n2 ≤ n → x - ε < S a ψ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => have := hN0' n2 hn2; have := abs_lt.1 this; linarith
      | succ n hn ih =>
        have hn' : N0 ≤ n := le_trans hn2 hn
        have hl := abs_lt.1 (hN0' n hn')
        rw [S_succ]
        by_cases h : S a ψ n ≤ x
        · have := (H3 n h).1
          linarith
        · push_neg at h
          linarith
    refine ⟨max n1 n2, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have := up n (le_trans (le_max_left _ _) hn)
    have := lo n (le_trans (le_max_right _ _) hn)
    constructor <;> linarith

def pick (a : ℕ → ℝ) (x : ℝ) (U : Finset ℕ) : ℕ :=
  if ∑ k ∈ U, a k ≤ x then sInf {k | k ∉ U ∧ 0 < a k} else sInf {k | k ∉ U ∧ a k ≤ 0}

def Uf (a : ℕ → ℝ) (x : ℝ) : ℕ → Finset ℕ := fun n =>
  Nat.rec ∅ (fun _ U => insert (pick a x U) U) n

def psi (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℕ := pick a x (Uf a x n)

lemma ex1 (a : ℕ → ℝ) (hp : ∀ C : ℝ, ∃ m, C < ∑ i ∈ range m, max (a i) 0) (U : Finset ℕ) :
    ∃ k, k ∉ U ∧ 0 < a k := by
  by_contra h
  push_neg at h
  obtain ⟨m, hm⟩ := hp (∑ i ∈ U, max (a i) 0)
  have := sum_range_le (fun i => max (a i) 0) (fun i => le_max_right _ _) U m
    (fun i _ hne => by by_contra hi; exact hne (max_eq_right (h i hi)))
  linarith

lemma ex2 (a : ℕ → ℝ) (hq : ∀ C : ℝ, ∃ m, C < ∑ i ∈ range m, max (-a i) 0) (U : Finset ℕ) :
    ∃ k, k ∉ U ∧ a k ≤ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨m, hm⟩ := hq (∑ i ∈ U, max (-a i) 0)
  have := sum_range_le (fun i => max (-a i) 0) (fun i => le_max_right _ _) U m
    (fun i _ hne => by by_contra hi; exact hne (max_eq_right (by linarith [h i hi])))
  linarith

lemma pick_pos (a : ℕ → ℝ) (x : ℝ) (hp : ∀ C : ℝ, ∃ m, C < ∑ i ∈ range m, max (a i) 0)
    (U : Finset ℕ) (h : ∑ k ∈ U, a k ≤ x) :
    pick a x U ∉ U ∧ 0 < a (pick a x U) ∧ ∀ k, k ∉ U → 0 < a k → pick a x U ≤ k := by
  unfold pick
  rw [if_pos h]
  have hne : {k | k ∉ U ∧ 0 < a k}.Nonempty := ex1 a hp U
  exact ⟨(Nat.sInf_mem hne).1, (Nat.sInf_mem hne).2, fun k hk1 hk2 => Nat.sInf_le ⟨hk1, hk2⟩⟩

lemma pick_neg (a : ℕ → ℝ) (x : ℝ) (hq : ∀ C : ℝ, ∃ m, C < ∑ i ∈ range m, max (-a i) 0)
    (U : Finset ℕ) (h : ¬ ∑ k ∈ U, a k ≤ x) :
    pick a x U ∉ U ∧ a (pick a x U) ≤ 0 ∧ ∀ k, k ∉ U → a k ≤ 0 → pick a x U ≤ k := by
  unfold pick
  rw [if_neg h]
  have hne : {k | k ∉ U ∧ a k ≤ 0}.Nonempty := ex2 a hq U
  exact ⟨(Nat.sInf_mem hne).1, (Nat.sInf_mem hne).2, fun k hk1 hk2 => Nat.sInf_le ⟨hk1, hk2⟩⟩

lemma construct (a : ℕ → ℝ) (x : ℝ) (hp : ∀ C : ℝ, ∃ m, C < ∑ i ∈ range m, max (a i) 0)
    (hq : ∀ C : ℝ, ∃ m, C < ∑ i ∈ range m, max (-a i) 0) :
    ∃ ψ : ℕ → ℕ, Function.Injective ψ ∧
      (∀ n, S a ψ n ≤ x → 0 < a (ψ n) ∧
        ∀ k, k ∉ (range n).image ψ → 0 < a k → ψ n ≤ k) ∧
      (∀ n, x < S a ψ n → a (ψ n) ≤ 0 ∧
        ∀ k, k ∉ (range n).image ψ → a k ≤ 0 → ψ n ≤ k) := by
  have hU : ∀ n, Uf a x n = (range n).image (psi a x) := by
    intro n
    induction n with
    | zero => show (∅ : Finset ℕ) = (range 0).image (psi a x); simp
    | succ n ih =>
      rw [Finset.range_add_one,Finset.image_insert, ← ih]
      rfl
  have hnot : ∀ n, psi a x n ∉ Uf a x n := by
    intro n
    by_cases h : ∑ k ∈ Uf a x n, a k ≤ x
    · exact (pick_pos a x hp _ h).1
    · exact (pick_neg a x hq _ h).1
  have hinj : Function.Injective (psi a x) := by
    have lt : ∀ i j, i < j → psi a x i ≠ psi a x j := by
      intro i j hij heq
      apply hnot j
      rw [hU j, ← heq]
      exact mem_image.2 ⟨i, mem_range.2 hij, rfl⟩
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt i j h hij
    · exact lt j i h hij.symm
  have hS : ∀ n, S a (psi a x) n = ∑ k ∈ Uf a x n, a k := by
    intro n
    rw [hU n]
    exact (Finset.sum_image (fun i _ j _ h => hinj h)).symm
  refine ⟨psi a x, hinj, ?_, ?_⟩
  · intro n h
    rw [hS] at h
    obtain ⟨_, h2, h3⟩ := pick_pos a x hp _ h
    refine ⟨h2, fun k hk hk' => h3 k ?_ hk'⟩
    rw [hU n]; exact hk
  · intro n h
    rw [hS] at h
    obtain ⟨_, h2, h3⟩ := pick_neg a x hq _ (not_le.2 h)
    refine ⟨h2, fun k hk hk' => h3 k ?_ hk'⟩
    rw [hU n]; exact hk

end

end OMA.Sol

theorem OMA.solution : type_of% @OMA.S_mo_475995.main := by
  intro a hc hn x
  obtain ⟨L, hL⟩ := hc
  have ha : Filter.Tendsto a Filter.atTop (nhds 0) := by
    have h1 := (hL.comp (Filter.tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at h1
    refine h1.congr (fun n => ?_)
    simp [Finset.sum_range_succ]
  have hp := OMA.Sol.unb a ⟨L, hL⟩ hn
  have hq : ∀ C : ℝ, ∃ m, C < ∑ i ∈ Finset.range m, max (-a i) 0 :=
    OMA.Sol.unb (fun i => -a i) ⟨-L, by simpa [Finset.sum_neg_distrib] using hL.neg⟩
      (by simpa [abs_neg] using hn)
  obtain ⟨ψ, hinj, H3, H4⟩ := OMA.Sol.construct a x hp hq
  obtain ⟨hs, ht⟩ := OMA.Sol.key a ha x hp hq ψ hinj H3 H4
  exact ⟨ψ, ⟨hinj, hs⟩, ht⟩
