-- Upstream: statements/mo-163340.lean (declaration OMA.S_mo_163340.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_163340
import Mathlib

namespace OMA.S_mo_163340

theorem sb_sumRange (m : Nat) (h : Nat → Int) : sumRange m h = ∑ i ∈ Finset.range m, h i := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show sumRange k h + h k = _
    rw [ih, Finset.sum_range_succ]

theorem sb_eq_range (g : Nat → Int) (K L m : Nat) (hK : m ≤ K) (hL : m ≤ L)
    (hg : ∀ x, m ≤ x → g x = 0) :
    ∑ x ∈ Finset.range K, g x = ∑ x ∈ Finset.range L, g x := by
  have key : ∀ K, m ≤ K → ∑ x ∈ Finset.range K, g x = ∑ x ∈ Finset.range m, g x := by
    intro K hK
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hK
    have h0 : ∑ x ∈ Finset.range t, g (m + x) = 0 := Finset.sum_eq_zero (fun x _ => hg _ (by omega))
    rw [Finset.sum_range_add, h0, add_zero]
  rw [key K hK, key L hL]

theorem sb_shift (g : Nat → Int) (c N : Nat) (hc : c ≤ N) :
    ∑ a ∈ Finset.range N, (if c ≤ a then g (a - c) else 0) = ∑ x ∈ Finset.range (N - c), g x := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun a ha => if_neg (by rw [Finset.mem_range] at ha; omega)),
    zero_add, Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro x _
  rw [if_pos (Nat.le_add_right c x), Nat.add_sub_cancel_left]

theorem sb_T1 (αp1 β s d : Nat) (hb : αp1 + β = s + 1) (P : BivarPoly) (w : Nat → Int) :
    ∑ a ∈ Finset.range (d + s + 1), w a *
      (if αp1 ≤ a + 1 ∧ β ≤ d + s - a then
        ((a + 1 - αp1 : Nat) : Int) * P (a + 1 - αp1) (d + s - a - β) else 0)
    = ∑ x ∈ Finset.range (d + 1), w (x + αp1 - 1) * (x : Int) * P x (d - x) := by
  let g : Nat → Int := fun x => if x ≤ d then w (x + αp1 - 1) * (x : Int) * P x (d - x) else 0
  have hpt : ∀ a ∈ Finset.range (d + s + 1), w a *
      (if αp1 ≤ a + 1 ∧ β ≤ d + s - a then
        ((a + 1 - αp1 : Nat) : Int) * P (a + 1 - αp1) (d + s - a - β) else 0)
      = if αp1 ≤ a + 1 then g (a + 1 - αp1) else 0 := by
    intro a ha
    rw [Finset.mem_range] at ha
    by_cases h1 : αp1 ≤ a + 1
    · rw [if_pos h1]
      simp only [g]
      by_cases h2 : a + 1 - αp1 ≤ d
      · rw [if_pos ⟨h1, by omega⟩, if_pos h2]
        have e1 : d + s - a - β = d - (a + 1 - αp1) := by omega
        by_cases h0 : a + 1 - αp1 = 0
        · rw [h0]; simp
        · have e3 : a + 1 - αp1 + αp1 - 1 = a := by omega
          rw [e1, e3]; ring
      · rw [if_neg (by omega), if_neg h2, mul_zero]
    · rw [if_neg (by omega), if_neg h1, mul_zero]
  refine (Finset.sum_congr rfl hpt).trans ?_
  have hs := Finset.sum_range_succ' (fun y => if αp1 ≤ y then g (y - αp1) else 0) (d + s + 1)
  beta_reduce at hs
  have hF0 : (if αp1 ≤ 0 then g (0 - αp1) else 0) = 0 := by
    split_ifs
    · simp [g]
    · rfl
  rw [hF0, add_zero] at hs
  refine hs.symm.trans ?_
  rw [sb_shift g αp1 _ (by omega), sb_eq_range g _ _ (d + 1) (by omega) le_rfl
    (fun x hx => by simp only [g]; rw [if_neg (by omega)])]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  simp only [g, if_pos (show x ≤ d by omega)]

theorem sb_T2 (γ δp1 s d : Nat) (hb : γ + δp1 = s + 1) (P : BivarPoly) (w : Nat → Int) :
    ∑ a ∈ Finset.range (d + s + 1), w a *
      (if γ ≤ a ∧ δp1 ≤ d + s - a + 1 then
        ((d + s - a + 1 - δp1 : Nat) : Int) * P (a - γ) (d + s - a + 1 - δp1) else 0)
    = ∑ x ∈ Finset.range (d + 1), w (x + γ) * ((d - x : Nat) : Int) * P x (d - x) := by
  let g : Nat → Int := fun x => if x ≤ d then w (x + γ) * ((d - x : Nat) : Int) * P x (d - x) else 0
  have hpt : ∀ a ∈ Finset.range (d + s + 1), w a *
      (if γ ≤ a ∧ δp1 ≤ d + s - a + 1 then
        ((d + s - a + 1 - δp1 : Nat) : Int) * P (a - γ) (d + s - a + 1 - δp1) else 0)
      = if γ ≤ a then g (a - γ) else 0 := by
    intro a ha
    rw [Finset.mem_range] at ha
    by_cases h1 : γ ≤ a
    · rw [if_pos h1]
      simp only [g]
      by_cases h2 : a - γ ≤ d
      · rw [if_pos ⟨h1, by omega⟩, if_pos h2]
        have e1 : d + s - a + 1 - δp1 = d - (a - γ) := by omega
        have e3 : a - γ + γ = a := by omega
        rw [e1, e3]; ring
      · rw [if_neg (by omega), if_neg h2, mul_zero]
    · rw [if_neg (by omega), if_neg h1, mul_zero]
  refine (Finset.sum_congr rfl hpt).trans ?_
  rw [sb_shift g γ _ (by omega), sb_eq_range g (d + s + 1 - γ) (d + 1) d (by omega) (by omega) (fun x hx => ?_)]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    simp only [g, if_pos (show x ≤ d by omega)]
  · simp only [g]
    split_ifs with h
    · have : d - x = 0 := by omega
      rw [this]; simp
    · rfl

theorem sb_step (M : UrnMatrix) (s d : Nat) (hM : isBalanced M s) (P : BivarPoly) (w : Nat → Int) :
    ∑ a ∈ Finset.range (d + s + 1), w a * urnStep M P a (d + s - a) =
      ∑ x ∈ Finset.range (d + 1),
        (w (x + M.αp1 - 1) * x + w (x + M.γ) * ((d - x : Nat) : Int)) * P x (d - x) := by
  obtain ⟨h1, h2⟩ := hM
  simp only [urnStep, mul_add, Finset.sum_add_distrib]
  rw [sb_T1 M.αp1 M.β s d h1 P w, sb_T2 M.γ M.δp1 s d h2 P w, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; ring

theorem sb_mass_step (M : UrnMatrix) (s d : Nat) (hM : isBalanced M s) (P : BivarPoly) :
    totalMass (d + s) (urnStep M P) = (d : Int) * totalMass d P := by
  have h := sb_step M s d hM P (fun _ => 1)
  simp only [one_mul] at h
  rw [totalMass, sb_sumRange, h, totalMass, sb_sumRange, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  rw [Nat.cast_sub (by omega)]
  ring

theorem sb_cast (x c : Nat) : ((x + c - 1 : Nat) : Int) * (x : Int) = ((x : Int) + c - 1) * x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem sb_red_step (M : UrnMatrix) (s d : Nat) (hM : isBalanced M s) (P : BivarPoly) :
    redMoment (d + s) (urnStep M P) =
      ((d : Int) + ((M.αp1 : Int) - 1) - (M.γ : Int)) * redMoment d P +
        (M.γ : Int) * (d : Int) * totalMass d P := by
  have h := sb_step M s d hM P (fun a => (a : Int))
  rw [redMoment, sb_sumRange, h, redMoment, sb_sumRange, totalMass, sb_sumRange,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  rw [sb_cast, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem sb_homog_step (M : UrnMatrix) (s d : Nat) (hM : isBalanced M s) (P : BivarPoly)
    (hP : isHomog d P) : isHomog (d + s) (urnStep M P) := by
  obtain ⟨h1, h2⟩ := hM
  intro a b hab
  have t1 : (if M.αp1 ≤ a + 1 ∧ M.β ≤ b then
      ((a + 1 - M.αp1 : Nat) : Int) * P (a + 1 - M.αp1) (b - M.β) else 0) = 0 := by
    split_ifs with h
    · rw [hP _ _ (by omega), mul_zero]
    · rfl
  have t2 : (if M.γ ≤ a ∧ M.δp1 ≤ b + 1 then
      ((b + 1 - M.δp1 : Nat) : Int) * P (a - M.γ) (b + 1 - M.δp1) else 0) = 0 := by
    split_ifs with h
    · rw [hP _ _ (by omega), mul_zero]
    · rfl
  show _ + _ = (0 : Int)
  rw [t1, t2, add_zero]

theorem sb_init (a0 b0 : Nat) : totalMass (a0 + b0) (initUrn a0 b0) = 1 ∧
    redMoment (a0 + b0) (initUrn a0 b0) = a0 := by
  constructor
  · rw [totalMass, sb_sumRange, Finset.sum_eq_single a0]
    · simp [initUrn]
    · intro x _ hx; simp [initUrn, hx]
    · intro h; simp at h
  · rw [redMoment, sb_sumRange, Finset.sum_eq_single a0]
    · simp [initUrn]
    · intro x _ hx; simp [initUrn, hx]
    · intro h; simp at h

theorem sb_part1 (M : UrnMatrix) (s a0 b0 n : Nat) (hM : isBalanced M s) :
    isHomog (a0 + b0 + n * s) (urnHist M a0 b0 n) ∧
      totalMass (a0 + b0 + n * s) (urnHist M a0 b0 n) = risingStep (a0 + b0) s n := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, add_zero]
    refine ⟨fun a b hab => ?_, (sb_init a0 b0).1⟩
    show (if a = a0 ∧ b = b0 then 1 else 0 : Int) = 0
    rw [if_neg (by omega)]
  | succ n ih =>
    have e : a0 + b0 + (n + 1) * s = (a0 + b0 + n * s) + s := by ring
    rw [e]
    refine ⟨sb_homog_step M s _ hM _ ih.1, ?_⟩
    show totalMass _ (urnStep M (urnHist M a0 b0 n)) = _
    rw [sb_mass_step M s _ hM, ih.2]
    rfl


theorem sb_ite0 (p : Prop) [Decidable p] (x : Int) (h : p → x = 0) : (if p then x else 0) = 0 := by
  split_ifs with hp
  · exact h hp
  · rfl

theorem sb_pstep (a0 b0 n a b : Nat) : urnHist polyaUrn a0 b0 (n + 1) a b =
    (if 2 ≤ a + 1 ∧ 0 ≤ b then
      ((a + 1 - 2 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a + 1 - 2) (b - 0) else 0) +
    (if 0 ≤ a ∧ 2 ≤ b + 1 then
      ((b + 1 - 2 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a - 0) (b + 1 - 2) else 0) := rfl

theorem sb_pstep' (a0 b0 n a b : Nat) : urnHist polyaUrn a0 b0 (n + 1) a b =
    (if 1 ≤ a then ((a - 1 : Nat) : Int) * urnHist polyaUrn a0 b0 n (a - 1) b else 0) +
    (if 1 ≤ b then ((b - 1 : Nat) : Int) * urnHist polyaUrn a0 b0 n a (b - 1) else 0) := by
  rw [sb_pstep]
  have e1 : a + 1 - 2 = a - 1 := by omega
  have e2 : b + 1 - 2 = b - 1 := by omega
  rw [e1, e2, Nat.sub_zero, Nat.sub_zero]
  congr 1
  · by_cases h : 1 ≤ a
    · rw [if_pos ⟨by omega, Nat.zero_le _⟩, if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · by_cases h : 1 ≤ b
    · rw [if_pos ⟨Nat.zero_le _, by omega⟩, if_pos h]
    · rw [if_neg (by omega), if_neg h]

theorem sb_psupp (a0 b0 n : Nat) :
    ∀ a b, ¬ (a0 ≤ a ∧ b0 ≤ b) → urnHist polyaUrn a0 b0 n a b = 0 := by
  induction n with
  | zero =>
    intro a b h
    show (if a = a0 ∧ b = b0 then 1 else 0 : Int) = 0
    rw [if_neg (by omega)]
  | succ n ih =>
    intro a b h
    rw [sb_pstep', ih (a - 1) b (by omega), ih a (b - 1) (by omega)]
    simp

theorem sb_binom (n k : Nat) : binom n k = (Nat.choose n k : Int) := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k => simp [binom, ih, Nat.choose_succ_succ]

theorem sb_rise_succ (t k : Nat) :
    risingStep t 1 (k + 1) = ((t + k : Nat) : Int) * risingStep t 1 k := by
  simp [risingStep]

theorem sb_pval (a0 b0 n : Nat) : ∀ k, k ≤ n →
    urnHist polyaUrn a0 b0 n (a0 + k) (b0 + (n - k)) =
      binom n k * risingStep a0 1 k * risingStep b0 1 (n - k) := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    show (if a0 + 0 = a0 ∧ b0 + (0 - 0) = b0 then 1 else 0 : Int) = _
    simp [binom, risingStep]
  | succ n ih =>
    intro k hk
    rw [sb_pstep']
    cases k with
    | zero =>
      rw [sb_ite0 (1 ≤ a0 + 0)]
      · rw [if_pos (by omega : 1 ≤ b0 + (n + 1 - 0))]
        rw [show b0 + (n + 1 - 0) - 1 = b0 + (n - 0) by omega, ih 0 (by omega)]
        simp only [Nat.sub_zero, sb_rise_succ]
        simp [binom, risingStep]
      · intro h
        rw [sb_psupp a0 b0 n _ _ (by omega), mul_zero]
    | succ j =>
      rw [if_pos (by omega : 1 ≤ a0 + (j + 1))]
      rw [show a0 + (j + 1) - 1 = a0 + j by omega,
        show b0 + (n + 1 - (j + 1)) = b0 + (n - j) by omega, ih j (by omega)]
      rcases Nat.lt_or_ge j n with hj | hj
      · rw [if_pos (by omega : 1 ≤ b0 + (n - j))]
        obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
        rw [show b0 + (j + 1 + m - j) - 1 = b0 + (j + 1 + m - (j + 1)) by omega, ih (j + 1) (by omega)]
        rw [show j + 1 + m - j = m + 1 by omega, show j + 1 + m - (j + 1) = m by omega,
          show j + 1 + m + 1 - (j + 1) = m + 1 by omega]
        rw [show binom (j + 1 + m + 1) (j + 1) = binom (j + 1 + m) j + binom (j + 1 + m) (j + 1) from rfl]
        rw [sb_rise_succ a0 j, sb_rise_succ b0 m]
        push_cast; ring
      · rw [show j = n by omega]
        rw [sb_ite0 (1 ≤ b0 + (n - n))]
        · rw [show binom (n + 1) (n + 1) = binom n n + binom n (n + 1) from rfl, sb_binom n (n + 1),
            Nat.choose_eq_zero_of_lt (by omega), sb_rise_succ a0 n]
          simp only [Nat.sub_self]
          push_cast; ring
        · intro h
          rw [sb_psupp a0 b0 n _ _ (by omega), mul_zero]

theorem sb_rise1 (m : Nat) : risingStep 1 1 m = (m.factorial : Int) := by
  induction m with
  | zero => simp [risingStep]
  | succ m ih => rw [sb_rise_succ, ih, Nat.factorial_succ]; push_cast; ring

theorem sb_p11 (n k : Nat) (hk : k ≤ n) :
    urnHist polyaUrn 1 1 n (1 + k) (1 + (n - k)) = risingStep 1 1 n := by
  rw [sb_pval 1 1 n k hk, sb_binom, sb_rise1, sb_rise1, sb_rise1]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

theorem sb_ehren (a0 b0 n : Nat) :
    totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) = ((a0 + b0 : Nat) : Int) ^ n ∧
    2 * redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) -
        ((a0 + b0 : Nat) : Int) * totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) =
      (((a0 + b0 : Nat) : Int) - 2) ^ n * (2 * (a0 : Int) - ((a0 + b0 : Nat) : Int)) := by
  have hb : isBalanced ehrenfestUrn 0 := ⟨rfl, rfl⟩
  induction n with
  | zero =>
    obtain ⟨h1, h2⟩ := sb_init a0 b0
    show totalMass _ (initUrn a0 b0) = _ ∧
      2 * redMoment _ (initUrn a0 b0) - _ * totalMass _ (initUrn a0 b0) = _
    rw [h1, h2]; simp
  | succ n ih =>
    have hT := sb_mass_step ehrenfestUrn 0 (a0 + b0) hb (urnHist ehrenfestUrn a0 b0 n)
    have hR := sb_red_step ehrenfestUrn 0 (a0 + b0) hb (urnHist ehrenfestUrn a0 b0 n)
    simp only [add_zero] at hT hR
    show totalMass _ (urnStep ehrenfestUrn _) = _ ∧
      2 * redMoment _ (urnStep ehrenfestUrn _) - _ * totalMass _ (urnStep ehrenfestUrn _) = _
    refine ⟨by rw [hT, ih.1]; ring, ?_⟩
    rw [hR, hT]
    rw [show ehrenfestUrn.αp1 = 0 from rfl, show ehrenfestUrn.γ = 1 from rfl, Nat.cast_zero, Nat.cast_one]
    linear_combination (((a0 + b0 : Nat) : Int) - 2) * ih.2

end OMA.S_mo_163340

open OMA.S_mo_163340 in
theorem OMA.solution : type_of% @OMA.S_mo_163340.main :=
  ⟨fun M s a0 b0 n hM => sb_part1 M s a0 b0 n hM,
   fun M s d P hM _ => sb_red_step M s d hM P,
   fun a0 b0 n k hk => sb_pval a0 b0 n k hk,
   fun n k hk => sb_p11 n k hk,
   fun a0 b0 n => sb_ehren a0 b0 n,
   by decide⟩
