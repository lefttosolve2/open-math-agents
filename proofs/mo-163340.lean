import OMAStatements.S_mo_163340
import Mathlib

namespace OMA.S_mo_163340.Pf
open OMA.S_mo_163340 Finset

lemma sumRange_eq (m : ℕ) (h : ℕ → ℤ) : sumRange m h = ∑ i ∈ range m, h i := by
  induction m with
  | zero => rfl
  | succ k ih => rw [sumRange, ih, Finset.sum_range_succ]

lemma T1 (M : UrnMatrix) (s : ℕ) (hM : isBalanced M s) (P : BivarPoly) (d : ℕ) (φ : ℕ → ℤ) :
    ∑ a ∈ range (d + s + 1), φ a *
      (if M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a then
        ((a + 1 - M.αp1 : ℕ) : ℤ) * P (a + 1 - M.αp1) (d + s - a - M.β) else 0) =
    ∑ b ∈ range (d + 1), φ (b + M.αp1 - 1) * (b : ℤ) * P b (d - b) := by
  obtain ⟨h1, h2⟩ := hM
  apply Finset.sum_bij_ne_zero (fun a _ _ => a + 1 - M.αp1)
  · intro a ha hne
    rw [Finset.mem_range] at ha ⊢
    by_cases hg : M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a
    · omega
    · exact absurd (by rw [if_neg hg, mul_zero]) hne
  · intro a1 ha1 hne1 a2 ha2 hne2 heq
    have g1 : M.αp1 ≤ a1 + 1 := by
      by_contra hg; exact hne1 (by rw [if_neg (fun h => hg h.1), mul_zero])
    have g2 : M.αp1 ≤ a2 + 1 := by
      by_contra hg; exact hne2 (by rw [if_neg (fun h => hg h.1), mul_zero])
    omega
  · intro b hb hne
    rw [Finset.mem_range] at hb
    have hb0 : b ≠ 0 := by
      rintro rfl; exact hne (by simp)
    refine ⟨b + M.αp1 - 1, by rw [Finset.mem_range]; omega, ?_, by omega⟩
    rw [if_pos ⟨by omega, by omega⟩]
    rw [show b + M.αp1 - 1 + 1 - M.αp1 = b by omega,
      show d + s - (b + M.αp1 - 1) - M.β = d - b by omega]
    intro h0
    apply hne
    have : φ (b + M.αp1 - 1) * ((b : ℕ) : ℤ) * P b (d - b) = 0 := by
      rw [mul_assoc]; exact h0
    exact this
  · intro a ha hne
    have hg : M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a := by
      by_contra hg; exact hne (by rw [if_neg hg, mul_zero])
    rw [if_pos hg]
    rw [show a + 1 - M.αp1 + M.αp1 - 1 = a by omega,
      show d + s - a - M.β = d - (a + 1 - M.αp1) by omega]
    ring

lemma T2 (M : UrnMatrix) (s : ℕ) (hM : isBalanced M s) (P : BivarPoly) (d : ℕ) (φ : ℕ → ℤ) :
    ∑ a ∈ range (d + s + 1), φ a *
      (if M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 then
        ((d + s - a + 1 - M.δp1 : ℕ) : ℤ) * P (a - M.γ) (d + s - a + 1 - M.δp1) else 0) =
    ∑ b ∈ range (d + 1), φ (b + M.γ) * ((d - b : ℕ) : ℤ) * P b (d - b) := by
  obtain ⟨h1, h2⟩ := hM
  apply Finset.sum_bij_ne_zero (fun a _ _ => a - M.γ)
  · intro a ha hne
    rw [Finset.mem_range] at ha ⊢
    by_cases hg : M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1
    · omega
    · exact absurd (by rw [if_neg hg, mul_zero]) hne
  · intro a1 ha1 hne1 a2 ha2 hne2 heq
    have g1 : M.γ ≤ a1 := by
      by_contra hg; exact hne1 (by rw [if_neg (fun h => hg h.1), mul_zero])
    have g2 : M.γ ≤ a2 := by
      by_contra hg; exact hne2 (by rw [if_neg (fun h => hg h.1), mul_zero])
    omega
  · intro b hb hne
    rw [Finset.mem_range] at hb
    have hb0 : b < d := by
      by_contra hc
      exact hne (by rw [show d - b = 0 by omega]; simp)
    refine ⟨b + M.γ, by rw [Finset.mem_range]; omega, ?_, by omega⟩
    rw [if_pos ⟨by omega, by omega⟩]
    rw [show b + M.γ - M.γ = b by omega,
      show d + s - (b + M.γ) + 1 - M.δp1 = d - b by omega]
    intro h0
    apply hne
    rw [mul_assoc]; exact h0
  · intro a ha hne
    have hg : M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 := by
      by_contra hg; exact hne (by rw [if_neg hg, mul_zero])
    rw [Finset.mem_range] at ha
    rw [if_pos hg]
    rw [show a - M.γ + M.γ = a by omega,
      show d + s - a + 1 - M.δp1 = d - (a - M.γ) by omega]
    ring

lemma step_sum (M : UrnMatrix) (s : ℕ) (hM : isBalanced M s) (P : BivarPoly) (d : ℕ)
    (φ : ℕ → ℤ) :
    ∑ a ∈ range (d + s + 1), φ a * urnStep M P a (d + s - a) =
    ∑ b ∈ range (d + 1), (φ (b + M.αp1 - 1) * (b : ℤ) + φ (b + M.γ) * ((d - b : ℕ) : ℤ)) *
      P b (d - b) := by
  simp only [urnStep, mul_add, Finset.sum_add_distrib]
  rw [T1 M s hM P d φ, T2 M s hM P d φ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _; ring

lemma total_step (M : UrnMatrix) (s d : ℕ) (hM : isBalanced M s) (P : BivarPoly) :
    totalMass (d + s) (urnStep M P) = (d : ℤ) * totalMass d P := by
  unfold totalMass
  rw [sumRange_eq, sumRange_eq, Finset.mul_sum]
  have := step_sum M s hM P d (fun _ => 1)
  simp only [one_mul] at this
  rw [this]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_range] at hb
  rw [Nat.cast_sub (by omega)]
  ring

lemma red_step (M : UrnMatrix) (s d : ℕ) (hM : isBalanced M s) (P : BivarPoly) :
    redMoment (d + s) (urnStep M P) =
      ((d : Int) + ((M.αp1 : Int) - 1) - (M.γ : Int)) * redMoment d P +
        (M.γ : Int) * (d : Int) * totalMass d P := by
  unfold redMoment totalMass
  rw [sumRange_eq, sumRange_eq, sumRange_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have := step_sum M s hM P d (fun a => (a : ℤ))
  rw [this]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_range] at hb
  rw [Nat.cast_sub (by omega : b ≤ d)]
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · simp <;> ring
  · rw [Nat.cast_sub (by omega : 1 ≤ b + M.αp1)]
    push_cast; ring

lemma homog_step (M : UrnMatrix) (s d : ℕ) (hM : isBalanced M s) (P : BivarPoly)
    (hP : isHomog d P) : isHomog (d + s) (urnStep M P) := by
  obtain ⟨h1, h2⟩ := hM
  intro a b hab
  unfold urnStep
  split_ifs with g1 g2 g2
  · rw [hP (a + 1 - M.αp1) (b - M.β) (by omega), hP (a - M.γ) (b + 1 - M.δp1) (by omega)]; simp
  · rw [hP (a + 1 - M.αp1) (b - M.β) (by omega)]; simp
  · rw [hP (a - M.γ) (b + 1 - M.δp1) (by omega)]; simp
  · simp

lemma hist_succ (M : UrnMatrix) (a0 b0 n : ℕ) :
    urnHist M a0 b0 (n + 1) = urnStep M (urnHist M a0 b0 n) := rfl

lemma init_sum (a0 b0 : ℕ) (φ : ℕ → ℤ) :
    ∑ a ∈ range (a0 + b0 + 1), φ a * initUrn a0 b0 a (a0 + b0 - a) = φ a0 := by
  rw [Finset.sum_eq_single a0]
  · simp [initUrn]
  · intro b _ hb; simp [initUrn, hb]
  · intro h; simp at h <;> omega

lemma init_total (a0 b0 : ℕ) : totalMass (a0 + b0) (initUrn a0 b0) = 1 := by
  unfold totalMass; rw [sumRange_eq]
  have := init_sum a0 b0 (fun _ => 1)
  simpa using this

lemma init_red (a0 b0 : ℕ) : redMoment (a0 + b0) (initUrn a0 b0) = a0 := by
  unfold redMoment; rw [sumRange_eq]
  exact init_sum a0 b0 (fun a => (a : ℤ))

lemma homog_hist (M : UrnMatrix) (s a0 b0 : ℕ) (hM : isBalanced M s) :
    ∀ n, isHomog (a0 + b0 + n * s) (urnHist M a0 b0 n) := by
  intro n
  induction n with
  | zero =>
    intro a b h
    show initUrn a0 b0 a b = 0
    simp only [initUrn]
    rw [if_neg]
    rintro ⟨h1, h2⟩; apply h; subst h1; subst h2; simp
  | succ n ih =>
    rw [hist_succ, show a0 + b0 + (n + 1) * s = (a0 + b0 + n * s) + s by ring]
    exact homog_step M s _ hM _ ih

lemma total_hist (M : UrnMatrix) (s a0 b0 : ℕ) (hM : isBalanced M s) :
    ∀ n, totalMass (a0 + b0 + n * s) (urnHist M a0 b0 n) = risingStep (a0 + b0) s n := by
  intro n
  induction n with
  | zero =>
    rw [Nat.zero_mul, add_zero]
    exact init_total a0 b0
  | succ n ih =>
    rw [hist_succ, show a0 + b0 + (n + 1) * s = (a0 + b0 + n * s) + s by ring,
      total_step M s _ hM, ih]
    simp only [risingStep]

lemma polya_step (P : BivarPoly) (a b : ℕ) :
    urnStep polyaUrn P a b = (if 1 ≤ a then ((a - 1 : ℕ) : ℤ) * P (a - 1) b else 0) +
      (if 1 ≤ b then ((b - 1 : ℕ) : ℤ) * P a (b - 1) else 0) := by
  simp only [urnStep, polyaUrn]
  rw [show a + 1 - 2 = a - 1 by omega, show b + 1 - 2 = b - 1 by omega, Nat.sub_zero,
    Nat.sub_zero]
  split_ifs <;> first | rfl | omega

lemma polya_supp (a0 b0 : ℕ) : ∀ n a b, urnHist polyaUrn a0 b0 n a b ≠ 0 →
    a0 ≤ a ∧ b0 ≤ b ∧ a + b = a0 + b0 + n := by
  intro n
  induction n with
  | zero =>
    intro a b h
    change initUrn a0 b0 a b ≠ 0 at h
    simp only [initUrn] at h
    split_ifs at h with hh
    · omega
    · exact absurd rfl h
  | succ n ih =>
    intro a b h
    have hs : a + b = a0 + b0 + (n + 1) := by
      by_contra hc
      exact h (homog_hist polyaUrn 1 a0 b0 ⟨rfl, rfl⟩ (n + 1) a b (by simpa using hc))
    refine ⟨?_, ?_, hs⟩ <;>
    · by_contra hc
      apply h
      rw [hist_succ, polya_step]
      have z1 : urnHist polyaUrn a0 b0 n (a - 1) b = 0 := by
        by_contra hz; have := ih _ _ hz; omega
      have z2 : urnHist polyaUrn a0 b0 n a (b - 1) = 0 := by
        by_contra hz; have := ih _ _ hz; omega
      rw [z1, z2]; simp

lemma binom_gt : ∀ n k, n < k → binom n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rcases k with _ | k
    · omega
    · rfl
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · omega
    · simp only [binom]; rw [ih k (by omega), ih (k + 1) (by omega)]; rfl

lemma binom_self : ∀ n, binom n n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [binom]; rw [ih, binom_gt n (n + 1) (by omega)]; rfl

lemma binom_choose : ∀ n k, binom n k = (n.choose k : ℤ) := by
  intro n
  induction n with
  | zero => intro k; rcases k with _ | k <;> simp [binom]
  | succ n ih =>
    intro k
    rcases k with _ | k
    · simp [binom]
    · simp only [binom]; rw [ih, ih, Nat.choose_succ_succ]; push_cast; ring

lemma rising_one : ∀ m, risingStep 1 1 m = (m.factorial : ℤ) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => simp only [risingStep, ih]; push_cast [Nat.factorial_succ]; ring

lemma polya_formula (a0 b0 : ℕ) : ∀ n k, k ≤ n →
    urnHist polyaUrn a0 b0 n (a0 + k) (b0 + (n - k)) =
      binom n k * risingStep a0 1 k * risingStep b0 1 (n - k) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    show initUrn a0 b0 (a0 + 0) (b0 + (0 - 0)) = _
    simp [initUrn, binom, risingStep]
  | succ n ih =>
    intro k hk
    rw [hist_succ, polya_step]
    rcases k with _ | k
    · have hz : urnHist polyaUrn a0 b0 n (a0 + 0 - 1) (b0 + (n + 1 - 0)) = 0 := by
        by_contra h; have := polya_supp a0 b0 n _ _ h; omega
      rw [hz, mul_zero, ite_self, zero_add, if_pos (by omega)]
      rw [show b0 + (n + 1 - 0) - 1 = b0 + (n - 0) by omega, show a0 + 0 = a0 + 0 from rfl,
        ih 0 (by omega)]
      simp only [binom, risingStep, Nat.sub_zero]
      push_cast; ring
    · rcases (show k = n ∨ k < n by omega) with rfl | hkn
      · have hz : urnHist polyaUrn a0 b0 k (a0 + (k + 1)) (b0 + (k + 1 - (k + 1)) - 1) = 0 := by
          by_contra h; have := polya_supp a0 b0 k _ _ h; omega
        rw [hz, mul_zero, ite_self, add_zero, if_pos (by omega)]
        have e := ih k le_rfl
        rw [show a0 + (k + 1) - 1 = a0 + k by omega, show b0 + (k + 1 - (k + 1)) = b0 + (k - k) by omega,
          e]
        simp only [binom, risingStep, Nat.sub_self, binom_self, binom_gt k (k + 1) (by omega)]
        push_cast; ring
      · obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
        have e1 := ih k (by omega)
        have e2 := ih (k + 1) (by omega)
        rw [show k + 1 + j - k = j + 1 by omega] at e1
        rw [show k + 1 + j - (k + 1) = j by omega] at e2
        rw [show k + 1 + j + 1 - (k + 1) = j + 1 by omega]
        rw [if_pos (by omega), if_pos (by omega), show a0 + (k + 1) - 1 = a0 + k by omega,
          show b0 + (j + 1) - 1 = b0 + j by omega, e1, e2]
        simp only [binom, risingStep]
        push_cast; ring

end OMA.S_mo_163340.Pf

open OMA.S_mo_163340 OMA.S_mo_163340.Pf in
/-- Reindex the two terms of the urn operator to get exact total-mass and first-moment
recursions; Pólya's closed form by induction with Pascal's rule; Ehrenfest from the moment
recursion with s = 0; Friedman values by computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_163340.main := by
  refine ⟨fun M s a0 b0 n hM => ⟨homog_hist M s a0 b0 hM n, total_hist M s a0 b0 hM n⟩,
    fun M s d P hM _ => red_step M s d hM P, polya_formula, ?_, ?_, ?_⟩
  · intro n k hk
    rw [polya_formula 1 1 n k hk, binom_choose, rising_one, rising_one, rising_one]
    have := Nat.choose_mul_factorial_mul_factorial hk
    exact_mod_cast this
  · intro a0 b0 n
    show totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) = ((a0 + b0 : ℕ) : ℤ) ^ n ∧
      2 * redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) -
        ((a0 + b0 : ℕ) : ℤ) * totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) =
          (((a0 + b0 : ℕ) : ℤ) - 2) ^ n * (2 * (a0 : Int) - ((a0 + b0 : ℕ) : ℤ))
    have hM : isBalanced ehrenfestUrn 0 := ⟨rfl, rfl⟩
    have hT : ∀ n, totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) = ((a0 + b0 : ℕ) : ℤ) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact init_total a0 b0
      | succ n ih =>
        rw [hist_succ]
        have := total_step ehrenfestUrn 0 (a0 + b0) hM (urnHist ehrenfestUrn a0 b0 n)
        rw [Nat.add_zero] at this
        rw [this, ih, pow_succ]; ring
    refine ⟨hT n, ?_⟩
    induction n with
    | zero =>
      rw [show urnHist ehrenfestUrn a0 b0 0 = initUrn a0 b0 from rfl, pow_zero, one_mul,
        init_red, init_total]
      push_cast; ring
    | succ n ih =>
      rw [hist_succ]
      have h1 := total_step ehrenfestUrn 0 (a0 + b0) hM (urnHist ehrenfestUrn a0 b0 n)
      have h2 := red_step ehrenfestUrn 0 (a0 + b0) hM (urnHist ehrenfestUrn a0 b0 n)
      rw [Nat.add_zero] at h1 h2
      rw [h1, h2, pow_succ, show ((ehrenfestUrn.αp1 : ℕ) : ℤ) = 0 from rfl,
        show ((ehrenfestUrn.γ : ℕ) : ℤ) = 1 from rfl]
      push_cast at ih ⊢
      linear_combination ((a0 : ℤ) + b0 - 2) * ih
  · decide +kernel
