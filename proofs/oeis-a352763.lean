import OMAStatements.S_oeis_a352763
import Mathlib

namespace OeisA352763Proof

open OMA.S_oeis_a352763

private noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

private theorem b_zero : b 0 = 2 := rfl

private theorem terms_succ (k : ℕ) : terms (k + 1) = b (k + 1) :: terms k := rfl

private theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

private def good (k x : ℕ) : Prop :=
  0 < x ∧ x ∉ terms k ∧ ¬ Nat.Coprime x (b k) ∧ x &&& b k = 0

private theorem candidate_le {k x : ℕ} (h : good k x) : b (k + 1) ≤ x := by
  rw [b_succ]
  exact Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
    ¬ Nat.Coprime m ((terms k).headD 0) ∧ m &&& (terms k).headD 0 = 0}) h

private theorem next_good {k : ℕ} (h : ∃ x, good k x) : good k (b (k + 1)) := by
  have hm := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
    ¬ Nat.Coprime m ((terms k).headD 0) ∧ m &&& (terms k).headD 0 = 0}) h
  rw [b_succ]
  exact hm

private theorem step_exists {k : ℕ} (hk : 1 < b k) : ∃ x, good k x := by
  have ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {x | x ∈ terms k}) (List.finite_toSet _))
  obtain ⟨j, hjdef⟩ : ∃ j, j = B + b k := ⟨_, rfl⟩
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  have hle : 2 ^ j ≤ b k * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨b k * 2 ^ j, Nat.mul_pos (by omega) (Nat.two_pow_pos j), ?_, ?_, ?_⟩
  · intro hm
    have h1 : b k * 2 ^ j ≤ B := hB hm
    omega
  · exact Nat.not_coprime_of_dvd_of_dvd hk (dvd_mul_right _ _) dvd_rfl
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hi : j ≤ i
    · have hlt : b k < 2 ^ i :=
        lt_of_lt_of_le (show b k < 2 ^ j by omega)
          (Nat.pow_le_pow_right (by decide) hi)
      rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
    · simp [hi]

private theorem step (k : ℕ) : 1 < b k ∧ good k (b (k + 1)) := by
  induction k with
  | zero =>
    have h : 1 < b 0 := by rw [b_zero]; decide
    exact ⟨h, next_good (step_exists h)⟩
  | succ k ih =>
    have hk : 1 < b (k + 1) := by
      have hpos : 0 < b (k + 1) := ih.2.1
      have hne : b (k + 1) ≠ 1 := by
        intro he
        apply ih.2.2.2.1
        rw [he]
        exact Nat.coprime_one_left _
      omega
    exact ⟨hk, next_good (step_exists hk)⟩

private theorem history (k x : ℕ) : x ∈ terms k ↔ x = 1 ∨ ∃ i ≤ k, b i = x := by
  induction k with
  | zero =>
    have h0 : terms 0 = [2, 1] := by simp [terms]
    rw [h0]
    constructor
    · intro h
      simp at h
      rcases h with h | h
      · exact Or.inr ⟨0, le_rfl, by rw [b_zero, h]⟩
      · exact Or.inl h
    · rintro (h | ⟨i, hi, h⟩)
      · simp [h]
      · have : i = 0 := by omega
        subst this
        rw [b_zero] at h
        simp [← h]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases e : i = k + 1
        · subst e
          exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨i, by omega, h⟩)

private theorem b_injective : Function.Injective b := by
  have aux : ∀ i j, i < j → b i ≠ b j := by
    intro i j hlt he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step k).2.2.1 ((history _ _).2 (Or.inr ⟨i, by omega, he⟩))
  intro i j h
  by_contra e
  rcases lt_or_gt_of_ne e with hlt | hlt
  · exact aux i j hlt h
  · exact aux j i hlt h.symm

private theorem eventually_gt (x : ℕ) : ∃ K : ℕ, ∀ k > K, x < b k := by
  have hf := (Set.finite_Iic x).preimage b_injective.injOn
  obtain ⟨K, hK⟩ := hf.bddAbove
  refine ⟨K, fun k hk => ?_⟩
  by_contra h
  have hmem : k ∈ b ⁻¹' Set.Iic x := by
    simp only [Set.mem_preimage, Set.mem_Iic]
    omega
  have := hK hmem
  omega

private theorem frequently_even (K : ℕ) : ∃ k, K ≤ k ∧ 2 ∣ b k := by
  by_cases h1 : 2 ∣ b K
  · exact ⟨K, le_rfl, h1⟩
  by_cases h2 : 2 ∣ b (K + 1)
  · exact ⟨K + 1, by omega, h2⟩
  exfalso
  have h := congrArg (fun x => Nat.testBit x 0) (step K).2.2.2.2
  have e1 : b K % 2 = 1 := by omega
  have e2 : b (K + 1) % 2 = 1 := by omega
  simp [Nat.testBit_zero, e1, e2] at h

private theorem even_appears (m : ℕ) (hm : 0 < m) (h2 : 2 ∣ m) : ∃ i, b i = m := by
  by_contra hne
  have unused : ∀ k, m ∉ terms k := by
    intro k hk
    rcases (history _ _).1 hk with h | ⟨i, _, h⟩
    · omega
    · exact hne ⟨i, h⟩
  obtain ⟨K, hK⟩ := eventually_gt m
  have meets : ∀ k > K, 2 ∣ b k → m &&& b k ≠ 0 := by
    intro k hk he hz
    have hle : b (k + 1) ≤ m := candidate_le
      ⟨hm, unused k, Nat.not_coprime_of_dvd_of_dvd (by decide) h2 he, hz⟩
    have := hK (k + 1) (by omega)
    omega
  obtain ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {x | x ∈ terms K}) (List.finite_toSet _))
  obtain ⟨F, hF⟩ : ∃ F, F = B + m + 1 := ⟨_, rfl⟩
  have powers : ∀ f, F ≤ f → ∀ i, b i ≠ 2 ^ f := by
    intro f hf i hi
    have hlt : f < 2 ^ f := Nat.lt_two_pow_self
    by_cases hiK : i ≤ K
    · have h1 : b i ≤ B := hB ((history _ _).2 (Or.inr ⟨i, hiK, rfl⟩))
      omega
    · have he : 2 ∣ b i := by
        rw [hi]
        exact dvd_pow_self 2 (by omega)
      apply meets i (by omega) he
      rw [hi]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
      by_cases e : f = j
      · subst e
        rw [Nat.testBit_lt_two_pow (show m < 2 ^ f by omega), Bool.false_and]
      · simp [e]
  have small : ∀ k, 2 ∣ b k → b (k + 1) < 2 ^ F := by
    intro k he
    have hex : ∃ f, F ≤ f ∧ (b k).testBit f = false := by
      refine ⟨F + b k, by omega, Nat.testBit_lt_two_pow ?_⟩
      have h1 : F + b k < 2 ^ (F + b k) := Nat.lt_two_pow_self
      omega
    classical
    obtain ⟨f, hfdef⟩ : ∃ f, f = Nat.find hex := ⟨_, rfl⟩
    have hspec : F ≤ f ∧ (b k).testBit f = false := by
      rw [hfdef]
      exact Nat.find_spec hex
    have hfresh : 2 ^ f ∉ terms k := by
      intro hmem
      rcases (history _ _).1 hmem with h | ⟨i, _, h⟩
      · have h1 : 1 < 2 ^ f := Nat.one_lt_two_pow (by omega)
        omega
      · exact powers f hspec.1 i h
    have hgood : good k (2 ^ f) := by
      refine ⟨Nat.two_pow_pos f, hfresh,
        Nat.not_coprime_of_dvd_of_dvd (by decide) (dvd_pow_self 2 (by omega)) he, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
      by_cases e : f = j
      · subst e
        rw [hspec.2, Bool.and_false]
      · simp [e]
    have hle := candidate_le hgood
    have hneq : b (k + 1) ≠ 2 ^ f := by
      intro h
      exact powers f hspec.1 (k + 1) h
    have hlt : b (k + 1) < 2 ^ f := by omega
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hif : f ≤ i
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hif))
    · have hmin : ¬ (F ≤ i ∧ (b k).testBit i = false) :=
        Nat.find_min hex (show i < Nat.find hex by omega)
      have hbit : (b k).testBit i = true := by
        cases hc : (b k).testBit i with
        | false => exact absurd ⟨hi, hc⟩ hmin
        | true => rfl
      have h := congrArg (fun x => Nat.testBit x i) (step k).2.2.2.2
      simp only [Nat.testBit_and, Nat.zero_testBit, hbit, Bool.and_true] at h
      exact h
  obtain ⟨K2, hK2⟩ := eventually_gt (2 ^ F)
  obtain ⟨k, hk, he⟩ := frequently_even (K2 + 1)
  have h1 := small k he
  have h2' := hK2 (k + 1) (by omega)
  omega

private theorem all_appear (m : ℕ) (hm : 1 < m) : ∃ i, b i = m := by
  by_contra hne
  have unused : ∀ k, m ∉ terms k := by
    intro k hk
    rcases (history _ _).1 hk with h | ⟨i, _, h⟩
    · omega
    · exact hne ⟨i, h⟩
  obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨K, hK⟩ := eventually_gt m
  obtain ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {x | x ∈ terms K}) (List.finite_toSet _))
  obtain ⟨s, hs⟩ : ∃ s, s = B + m + 1 := ⟨_, rfl⟩
  have hslt : s < 2 ^ s := Nat.lt_two_pow_self
  have hxle : 2 ^ s ≤ r * 2 ^ s := Nat.le_mul_of_pos_left _ hr.pos
  have hxpos : 0 < r * 2 ^ s := Nat.mul_pos hr.pos (Nat.two_pow_pos s)
  have hxeven : 2 ∣ r * 2 ^ s :=
    dvd_mul_of_dvd_right (dvd_pow_self 2 (show s ≠ 0 by omega)) r
  obtain ⟨i, hi⟩ := even_appears _ hxpos hxeven
  have hiK : K < i := by
    by_contra h
    have h1 : r * 2 ^ s ≤ B :=
      hB ((history _ _).2 (Or.inr ⟨i, by omega, hi⟩))
    omega
  have hand : m &&& r * 2 ^ s = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hj : s ≤ j
    · have hlt : m < 2 ^ j :=
        lt_of_lt_of_le (show m < 2 ^ s by omega)
          (Nat.pow_le_pow_right (by decide) hj)
      rw [Nat.testBit_lt_two_pow hlt, Bool.false_and]
    · simp [hj]
  have hgood : good i m := by
    refine ⟨by omega, unused i, ?_, ?_⟩
    · rw [hi]
      exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt hrm (dvd_mul_right _ _)
    · rw [hi]
      exact hand
  have hle := candidate_le hgood
  have hgt := hK (i + 1) (by omega)
  omega

private noncomputable def c : ℕ → ℕ
  | 0 => 1
  | k + 1 => b k

private theorem reverse_terms (k : ℕ) :
    (terms k).reverse = (List.range (k + 2)).map c := by
  induction k with
  | zero =>
    have h0 : terms 0 = [2, 1] := by simp [terms]
    have h1 : List.range 2 = [0, 1] := by decide
    rw [h0, Nat.zero_add, h1]
    simp [c, b_zero]
  | succ k ih =>
    rw [terms_succ, List.reverse_cons, ih,
      show k + 1 + 2 = (k + 2) + 1 by omega, List.range_succ (n := k + 2),
      List.map_append]
    rfl

private theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = c (n - 1) := by
  unfold a
  rw [if_neg (by omega), reverse_terms, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show n - 1 < n + 2 by omega)]
  rfl

private theorem c_pos (k : ℕ) : 1 ≤ c k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    have h := (step k).1
    show 1 ≤ b k
    omega

private theorem c_injective : Function.Injective c := by
  intro i j h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      have h1 := (step j).1
      change 1 = b j at h
      omega
  | succ i =>
    cases j with
    | zero =>
      have h1 := (step i).1
      change b i = 1 at h
      omega
    | succ j =>
      change b i = b j at h
      rw [b_injective h]

private theorem result : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    show 1 ≤ a n
    rw [a_eq n hn]
    exact c_pos _
  · intro x hx y hy h
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    rw [a_eq x hx, a_eq y hy] at h
    have := c_injective h
    omega
  · intro m hm
    change 1 ≤ m at hm
    by_cases h1 : m = 1
    · refine ⟨1, show 1 ≤ 1 from le_rfl, ?_⟩
      rw [a_eq 1 le_rfl, h1]
      rfl
    · obtain ⟨i, hi⟩ := all_appear m (by omega)
      refine ⟨i + 2, show 1 ≤ i + 2 by omega, ?_⟩
      rw [a_eq (i + 2) (by omega)]
      exact hi

end OeisA352763Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a352763.main := by
  exact OeisA352763Proof.result
