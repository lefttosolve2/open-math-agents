import OMAStatements.S_mo_448683
import Mathlib

/-!
Write `U = {0, …, 2m-1}`, `A` a uniformly random `m`-subset and `B = U \ A`.  A sum `s` is
exceptional only if all the pairs `{x, s-x}` (with `x < s-x`, both in `U`) are monochromatic
(when `s ∉ A + B`) or all are bichromatic (when `s ∉ 2A ∪ 2B`).  Fix any `r` of these pairs.  Once
`A` is known on the smaller elements of the pairs, it is known on all `2r` paired elements, so
the number of such `A` is at most `2^r · C(2m-2r, m-r)`.  The central binomial estimate
`a · C(2a,a)^2 · 16^r ≤ (a+r) · C(2a+2r,a+r)^2` gives `4^r C(2m-2r, m-r) ≤ 2 C(2m,m)` when
`2r ≤ m`, so the probability is at most `4 · 2^(-r)`.  Using `r = min(#pairs, m/2)`, where the
number of pairs is at least `min(s/2, (4m-1-s)/2)`, and summing over `s < 4m` gives a bound
`64` for the expectation.
-/

namespace OMA.S_mo_448683.Proof

open Finset OMA.S_mo_448683

theorem cb_ratio (a r : ℕ) :
    a * (Nat.centralBinom a) ^ 2 * 16 ^ r ≤ (a + r) * (Nat.centralBinom (a + r)) ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Nat.succ_mul_centralBinom_succ (a + r)
    rw [show a + (r + 1) = a + r + 1 by omega]
    set b := a + r
    set c := Nat.centralBinom b
    set c' := Nat.centralBinom (b + 1)
    have key : 16 * b * c ^ 2 ≤ (b + 1) * c' ^ 2 := by
      have h2 : (b + 1) ^ 2 * ((b + 1) * c' ^ 2) = (b + 1) * (2 * (2 * b + 1) * c) ^ 2 := by
        rw [← h]; ring
      have h3 : (b + 1) ^ 2 * (16 * b * c ^ 2) ≤ (b + 1) * (2 * (2 * b + 1) * c) ^ 2 := by
        have : (b + 1) * (16 * b) ≤ 4 * (2 * b + 1) ^ 2 := by nlinarith
        calc (b + 1) ^ 2 * (16 * b * c ^ 2) = (b + 1) * ((b + 1) * (16 * b)) * c ^ 2 := by ring
          _ ≤ (b + 1) * (4 * (2 * b + 1) ^ 2) * c ^ 2 := by gcongr
          _ = (b + 1) * (2 * (2 * b + 1) * c) ^ 2 := by ring
      rw [← h2] at h3
      exact Nat.le_of_mul_le_mul_left h3 (by positivity)
    calc a * (Nat.centralBinom a) ^ 2 * 16 ^ (r + 1)
        = (a * (Nat.centralBinom a) ^ 2 * 16 ^ r) * 16 := by ring
      _ ≤ b * c ^ 2 * 16 := by gcongr
      _ = 16 * b * c ^ 2 := by ring
      _ ≤ _ := key

theorem four_pow_cb (m r : ℕ) (h : 2 * r ≤ m) :
    4 ^ r * Nat.centralBinom (m - r) ≤ 2 * Nat.centralBinom m := by
  set a := m - r with ha
  have hm : m = a + r := by omega
  by_cases ha0 : a = 0
  · have hr : r = 0 := by omega
    subst hr
    rw [show a = m by omega]
    simp only [pow_zero, one_mul]
    omega
  have h1 := cb_ratio a r
  rw [← hm] at h1
  have hma : m ≤ 2 * a := by omega
  have h2 : a * (Nat.centralBinom a ^ 2 * 16 ^ r) ≤ a * (2 * Nat.centralBinom m ^ 2) := by
    calc a * (Nat.centralBinom a ^ 2 * 16 ^ r) = a * Nat.centralBinom a ^ 2 * 16 ^ r := by ring
      _ ≤ m * Nat.centralBinom m ^ 2 := h1
      _ ≤ (2 * a) * Nat.centralBinom m ^ 2 := by gcongr
      _ = a * (2 * Nat.centralBinom m ^ 2) := by ring
  have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero ha0)
  have h4 : (4 ^ r * Nat.centralBinom a) ^ 2 ≤ (2 * Nat.centralBinom m) ^ 2 := by
    calc (4 ^ r * Nat.centralBinom a) ^ 2 = Nat.centralBinom a ^ 2 * 16 ^ r := by
          rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; ring
      _ ≤ 2 * Nat.centralBinom m ^ 2 := h3
      _ ≤ (2 * Nat.centralBinom m) ^ 2 := by nlinarith
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h4

/-- Counting sets whose trace on `P` is determined by their trace on `X`. -/
theorem count_le (m : ℕ) (X P : Finset ℕ) (hP : P ⊆ range (2 * m))
    (𝒜 : Finset (Finset ℕ)) (h𝒜 : 𝒜 ⊆ (range (2 * m)).powersetCard m)
    (hdet : ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, (∀ x ∈ X, x ∈ A ↔ x ∈ A') → ∀ y ∈ P, (y ∈ A ↔ y ∈ A')) :
    #𝒜 ≤ (#(range (2 * m) \ P)).choose (#(range (2 * m) \ P) / 2) * 2 ^ #X := by
  have himg : #(𝒜.image (fun A => A ∩ X)) ≤ 2 ^ #X := by
    rw [← card_powerset]
    apply card_le_card
    intro T hT
    rw [mem_image] at hT
    obtain ⟨A, _, rfl⟩ := hT
    exact mem_powerset.mpr inter_subset_right
  refine (card_le_mul_card_image 𝒜 _ ?_).trans (Nat.mul_le_mul_left _ himg)
  intro T _
  set S := {A ∈ 𝒜 | A ∩ X = T}
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS, card_empty]; exact Nat.zero_le _
  obtain ⟨A₀, hA₀⟩ := hS
  have hmemS : ∀ A ∈ S, A ∈ 𝒜 ∧ A ∩ X = T := fun A hA => mem_filter.mp hA
  have hA₀' := hmemS A₀ hA₀
  -- elements of `S` agree on `P`
  have hagree : ∀ A ∈ S, ∀ y ∈ P, (y ∈ A ↔ y ∈ A₀) := by
    intro A hA
    have hA' := hmemS A hA
    apply hdet A hA'.1 A₀ hA₀'.1
    intro x hx
    have e1 : x ∈ A ∩ X ↔ x ∈ A₀ ∩ X := by rw [hA'.2, hA₀'.2]
    simpa [hx] using e1
  have hcardA : ∀ A ∈ S, #A = m := by
    intro A hA
    exact (mem_powersetCard.mp (h𝒜 (hmemS A hA).1)).2
  have hsubA : ∀ A ∈ S, A ⊆ range (2 * m) := by
    intro A hA
    exact (mem_powersetCard.mp (h𝒜 (hmemS A hA).1)).1
  have hinterP : ∀ A ∈ S, A ∩ P = A₀ ∩ P := by
    intro A hA
    ext y
    simp only [mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hagree A hA y h2).mp h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hagree A hA y h2).mpr h1, h2⟩
  have hcard_sd : ∀ A ∈ S, #(A \ P) = #(A₀ \ P) := by
    intro A hA
    have e1 := card_sdiff_add_card_inter A P
    have e2 := card_sdiff_add_card_inter A₀ P
    rw [hinterP A hA, hcardA A hA] at e1
    rw [hcardA A₀ hA₀] at e2
    omega
  calc #S ≤ #((range (2 * m) \ P).powersetCard #(A₀ \ P)) := by
        apply card_le_card_of_injOn (fun A => A \ P)
        · intro A hA
          rw [mem_coe] at hA
          rw [mem_coe, mem_powersetCard]
          refine ⟨?_, hcard_sd A hA⟩
          exact sdiff_subset_sdiff (hsubA A hA) le_rfl
        · intro A hA A' hA' heq
          simp only at heq
          have hP1 := hinterP A hA
          have hP2 := hinterP A' hA'
          ext y
          by_cases hy : y ∈ P
          · have := congrArg (fun Z => y ∈ Z) (hP1.trans hP2.symm)
            simpa [hy] using this
          · have := congrArg (fun Z => y ∈ Z) heq
            simpa [hy] using this
    _ = (#(range (2 * m) \ P)).choose #(A₀ \ P) := card_powersetCard _ _
    _ ≤ _ := Nat.choose_le_middle _ _

/-- The pairs for the sum `s`, indexed by their smaller element. -/
def pairs (m s : ℕ) : Finset ℕ := (range (2 * m)).filter (fun x => x < s - x ∧ s - x < 2 * m)

theorem pairs_card_ge (m s : ℕ) (hs : s < 4 * m) :
    min (s / 2) ((4 * m - 1 - s) / 2) ≤ #(pairs m s) := by
  have hsub : Ico (s + 1 - 2 * m) ((s + 1) / 2) ⊆ pairs m s := by
    intro x hx
    rw [mem_Ico] at hx
    simp only [pairs, mem_filter, mem_range]
    omega
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

theorem bad_count (m s : ℕ) (X : Finset ℕ) (hX : X ⊆ pairs m s) (hXm : 2 * #X ≤ m) :
    #{A ∈ (range (2 * m)).powersetCard m | s ∈ exceptional A (range (2 * m) \ A)} * 2 ^ #X
      ≤ 4 * Nat.centralBinom m := by
  set U := range (2 * m)
  set F := U.powersetCard m
  have hXp : ∀ x ∈ X, x < s - x ∧ s - x < 2 * m := by
    intro x hx
    have := hX hx
    simp only [pairs, mem_filter] at this
    exact this.2
  set P := X ∪ X.image (fun x => s - x)
  have hPU : P ⊆ U := by
    intro y hy
    rw [mem_union, mem_image] at hy
    simp only [U, mem_range]
    rcases hy with hy | ⟨x, hx, rfl⟩
    · have := hXp y hy; omega
    · exact (hXp x hx).2
  have hPcard : #P = 2 * #X := by
    rw [card_union_of_disjoint, card_image_of_injOn]
    · ring
    · intro x hx x' hx' h
      have h1 := hXp x hx
      have h2 := hXp x' hx'
      simp only at h
      omega
    · rw [disjoint_left]
      intro y hy hy'
      rw [mem_image] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      have h1 := hXp x hx
      have h2 := hXp (s - x) hy
      omega
  have hRcard : #(U \ P) = 2 * (m - #X) := by
    rw [card_sdiff_of_subset hPU, hPcard]
    simp only [U, card_range]
    omega
  have hchoose : (#(U \ P)).choose (#(U \ P) / 2) = Nat.centralBinom (m - #X) := by
    rw [hRcard, Nat.centralBinom_eq_two_mul_choose]
    congr 1
    omega
  -- monochromatic and bichromatic families
  set M := {A ∈ F | ∀ x ∈ X, (x ∈ A ↔ s - x ∈ A)}
  set Bi := {A ∈ F | ∀ x ∈ X, (x ∈ A ↔ s - x ∉ A)}
  have hM : #M ≤ Nat.centralBinom (m - #X) * 2 ^ #X := by
    rw [← hchoose]
    apply count_le m X P hPU M (filter_subset _ _)
    intro A hA A' hA' hXX y hy
    have hA1 := (mem_filter.mp hA).2
    have hA2 := (mem_filter.mp hA').2
    rw [mem_union, mem_image] at hy
    rcases hy with hy | ⟨x, hx, rfl⟩
    · exact hXX y hy
    · rw [← hA1 x hx, ← hA2 x hx]; exact hXX x hx
  have hBi : #Bi ≤ Nat.centralBinom (m - #X) * 2 ^ #X := by
    rw [← hchoose]
    apply count_le m X P hPU Bi (filter_subset _ _)
    intro A hA A' hA' hXX y hy
    have hA1 := (mem_filter.mp hA).2
    have hA2 := (mem_filter.mp hA').2
    rw [mem_union, mem_image] at hy
    rcases hy with hy | ⟨x, hx, rfl⟩
    · exact hXX y hy
    · have e1 := hA1 x hx
      have e2 := hA2 x hx
      have e3 := hXX x hx
      tauto
  have hsub : {A ∈ F | s ∈ exceptional A (U \ A)} ⊆ M ∪ Bi := by
    intro A hA
    rw [mem_filter] at hA
    obtain ⟨hAF, hex⟩ := hA
    have hAU : A ⊆ U := (mem_powersetCard.mp hAF).1
    simp only [exceptional, mem_union, mem_sdiff, mem_image₂] at hex
    rw [mem_union]
    rcases hex with ⟨_, hmix⟩ | ⟨_, hsame⟩
    · left
      rw [mem_filter]
      refine ⟨hAF, fun x hx => ?_⟩
      have hx' := hXp x hx
      have hxU : x ∈ U := by simp only [U, mem_range]; omega
      have hyU : s - x ∈ U := by simp only [U, mem_range]; omega
      constructor
      · intro hxA
        by_contra hy
        exact hmix ⟨x, hxA, s - x, ⟨hyU, hy⟩, by simp only [Nat.add_eq]; omega⟩
      · intro hyA
        by_contra hxA
        exact hmix ⟨s - x, hyA, x, ⟨hxU, hxA⟩, by simp only [Nat.add_eq]; omega⟩
    · right
      rw [mem_filter]
      refine ⟨hAF, fun x hx => ?_⟩
      have hx' := hXp x hx
      have hxU : x ∈ U := by simp only [U, mem_range]; omega
      have hyU : s - x ∈ U := by simp only [U, mem_range]; omega
      constructor
      · intro hxA hyA
        exact hsame (Or.inl ⟨x, hxA, s - x, hyA, by simp only [Nat.add_eq]; omega⟩)
      · intro hy
        by_contra hxA
        exact hy (by
          by_contra hyA
          exact hsame (Or.inr ⟨x, ⟨hxU, hxA⟩, s - x, ⟨hyU, hyA⟩,
            by simp only [Nat.add_eq]; omega⟩))
  have hfour := four_pow_cb m #X hXm
  calc #{A ∈ F | s ∈ exceptional A (U \ A)} * 2 ^ #X ≤ #(M ∪ Bi) * 2 ^ #X := by
        gcongr
    _ ≤ (#M + #Bi) * 2 ^ #X := by gcongr; exact card_union_le _ _
    _ ≤ (Nat.centralBinom (m - #X) * 2 ^ #X + Nat.centralBinom (m - #X) * 2 ^ #X) * 2 ^ #X := by
        gcongr
    _ = 2 * (4 ^ #X * Nat.centralBinom (m - #X)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    _ ≤ 2 * (2 * Nat.centralBinom m) := by gcongr
    _ = 4 * Nat.centralBinom m := by ring

theorem geom_half (n : ℕ) : ∑ s ∈ range n, (1 / 2 : ℝ) ^ (s / 2) ≤ 4 := by
  have h2 : ∀ k : ℕ, ∑ s ∈ range (2 * k), (1 / 2 : ℝ) ^ (s / 2) = 4 - 4 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
      rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega, pow_succ]
      ring
  calc ∑ s ∈ range n, (1 / 2 : ℝ) ^ (s / 2) ≤ ∑ s ∈ range (2 * n), (1 / 2 : ℝ) ^ (s / 2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx; simp only [mem_range] at hx ⊢; omega
        · intros; positivity
    _ = 4 - 4 * (1 / 2 : ℝ) ^ n := h2 n
    _ ≤ 4 := by have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
                linarith

theorem lin_le (m : ℕ) : (m : ℝ) * (1 / 2 : ℝ) ^ (m / 2) ≤ 2 := by
  have h1 : m / 2 < 2 ^ (m / 2) := Nat.lt_two_pow_self
  have h2 : (m : ℝ) ≤ 2 * 2 ^ (m / 2) := by
    have : m ≤ 2 * 2 ^ (m / 2) := by omega
    exact_mod_cast this
  have h3 : (2 : ℝ) ^ (m / 2) * (1 / 2) ^ (m / 2) = 1 := by
    rw [← mul_pow]; norm_num
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ (m / 2) := by positivity
  nlinarith

theorem expected_le (m : ℕ) : expected m ≤ 64 := by
  set U := range (2 * m)
  set F := U.powersetCard m
  have hF : #F = Nat.centralBinom m := by
    simp only [F, U, card_powersetCard, card_range, Nat.centralBinom_eq_two_mul_choose]
  have hcb : (0 : ℝ) < Nat.centralBinom m := by exact_mod_cast Nat.centralBinom_pos m
  -- the exceptional set lies in `range (4m)`
  have hexc : ∀ A ∈ F, exceptional A (U \ A) ⊆ range (4 * m) := by
    intro A hA x hx
    have hAU : A ⊆ U := (mem_powersetCard.mp hA).1
    simp only [exceptional, mem_union, mem_sdiff, mem_image₂] at hx
    rw [mem_range]
    have hlt : ∀ a ∈ A, a < 2 * m := fun a ha => by simpa [U] using hAU ha
    have hlt' : ∀ b, b ∈ U ∧ b ∉ A → b < 2 * m := fun b hb => by
      simpa [U] using hb.1
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · rcases h1 with ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · have := hlt a ha; have := hlt b hb; simp only [Nat.add_eq]; omega
      · have := hlt' a ha; have := hlt' b hb; simp only [Nat.add_eq]; omega
    · obtain ⟨a, ha, b, hb, rfl⟩ := h1
      have := hlt a ha; have := hlt' b hb; simp only [Nat.add_eq]; omega
  have hswap : (∑ A ∈ F, (#(exceptional A (U \ A)) : ℝ))
      = ∑ s ∈ range (4 * m), (#{A ∈ F | s ∈ exceptional A (U \ A)} : ℝ) := by
    have e1 : ∀ A ∈ F, (#(exceptional A (U \ A)) : ℝ)
        = ∑ s ∈ range (4 * m), if s ∈ exceptional A (U \ A) then (1 : ℝ) else 0 := by
      intro A hA
      rw [sum_ite_mem, inter_eq_right.mpr (hexc A hA)]
      simp
    rw [sum_congr rfl e1, sum_comm]
    apply sum_congr rfl
    intro s _
    rw [← sum_filter]
    simp
  -- the bound for one sum `s`
  have hs : ∀ s ∈ range (4 * m), (#{A ∈ F | s ∈ exceptional A (U \ A)} : ℝ)
      ≤ 4 * Nat.centralBinom m *
        ((1 / 2 : ℝ) ^ (s / 2) + (1 / 2 : ℝ) ^ ((4 * m - 1 - s) / 2) + (1 / 2 : ℝ) ^ (m / 2)) := by
    intro s hs
    rw [mem_range] at hs
    set r := min #(pairs m s) (m / 2)
    obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq (s := pairs m s) (n := r) (min_le_left _ _)
    have hXm : 2 * #X ≤ m := by rw [hXc]; have := min_le_right #(pairs m s) (m / 2); omega
    have hb := bad_count m s X hX hXm
    rw [hXc] at hb
    have hb' : (#{A ∈ F | s ∈ exceptional A (U \ A)} : ℝ) * 2 ^ r ≤ 4 * Nat.centralBinom m := by
      exact_mod_cast hb
    have hpos : (0 : ℝ) < 2 ^ r := by positivity
    have hle : (#{A ∈ F | s ∈ exceptional A (U \ A)} : ℝ) ≤ 4 * Nat.centralBinom m * (1 / 2) ^ r := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
      exact hb'
    refine hle.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hlo := pairs_card_ge m s hs
    have hr : min (min (s / 2) ((4 * m - 1 - s) / 2)) (m / 2) ≤ r := by
      simp only [r]; omega
    have hmono : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ (min (min (s / 2) ((4 * m - 1 - s) / 2)) (m / 2)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    refine hmono.trans ?_
    have p1 : (0 : ℝ) ≤ (1 / 2) ^ (s / 2) := by positivity
    have p2 : (0 : ℝ) ≤ (1 / 2) ^ ((4 * m - 1 - s) / 2) := by positivity
    have p3 : (0 : ℝ) ≤ (1 / 2) ^ (m / 2) := by positivity
    rcases min_choice (min (s / 2) ((4 * m - 1 - s) / 2)) (m / 2) with h | h <;> rw [h]
    · rcases min_choice (s / 2) ((4 * m - 1 - s) / 2) with h' | h' <;> rw [h'] <;> linarith
    · linarith
  have hsum := sum_le_sum hs
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at hsum
  have g1 := geom_half (4 * m)
  have g2 : ∑ s ∈ range (4 * m), (1 / 2 : ℝ) ^ ((4 * m - 1 - s) / 2) ≤ 4 := by
    rw [sum_range_reflect (fun s => (1 / 2 : ℝ) ^ (s / 2)) (4 * m)]
    exact geom_half _
  have g3 : ∑ s ∈ range (4 * m), (1 / 2 : ℝ) ^ (m / 2) ≤ 8 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have := lin_le m
    push_cast
    nlinarith
  unfold expected
  simp only
  rw [← hswap] at hsum
  rw [show (F.card : ℝ) = Nat.centralBinom m by rw [hF]]
  rw [div_le_iff₀ hcb]
  calc ∑ A ∈ F, (#(exceptional A (U \ A)) : ℝ) ≤ _ := hsum
    _ ≤ 4 * Nat.centralBinom m * (4 + 4 + 8) := by gcongr
    _ = 64 * Nat.centralBinom m := by ring

end OMA.S_mo_448683.Proof

open OMA.S_mo_448683 OMA.S_mo_448683.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_448683.main := by
  apply Asymptotics.IsBigO.of_bound 64
  apply Filter.Eventually.of_forall
  intro n
  have hnn : 0 ≤ expected (n + 1) := by
    unfold expected
    apply div_nonneg
    · apply Finset.sum_nonneg; intros; positivity
    · positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, norm_one, mul_one]
  exact expected_le (n + 1)
