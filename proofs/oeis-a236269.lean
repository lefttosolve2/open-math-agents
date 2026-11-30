import OMAStatements.S_oeis_a236269

/-!
The Stanley sequence S(0,4) is the greedy 3-AP-free sequence starting 0, 4. If its first
differences were bounded by D, the first M terms would lie in [0, D*M) and form a 3-AP-free set
of density at least 1/D, contradicting Roth's theorem (Mathlib, roth_3ap_theorem_nat).
-/

namespace A236269Proof

open OMA.S_oeis_a236269

theorem nxt_gt (L : List ℕ) : L.headD 0 < nxt L := by
  unfold nxt
  cases h : (List.range' (L.headD 0 + 1) (L.headD 0 + 1)).find?
      (fun m => L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y)))) with
  | none =>
    simp only [Option.getD_none]
    omega
  | some m =>
    simp only [Option.getD_some]
    have hm := List.mem_of_find?_eq_some h
    simp only [List.mem_range'_1] at hm
    omega

theorem nxt_ok (L : List ℕ) (hL : ∀ x ∈ L, x ≤ L.headD 0) :
    ∀ x ∈ L, ∀ y ∈ L, x + nxt L ≠ 2 * y := by
  intro x hx y hy
  unfold nxt
  cases h : (List.range' (L.headD 0 + 1) (L.headD 0 + 1)).find?
      (fun m => L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y)))) with
  | none =>
    simp only [Option.getD_none]
    have := hL y hy
    omega
  | some m =>
    simp only [Option.getD_some]
    have hm := List.find?_some h
    simp only [List.all_eq_true, decide_eq_true_eq] at hm
    exact hm x hx y hy

theorem terms_le (n : ℕ) : ∀ x ∈ terms n, x ≤ (terms n).headD 0 := by
  induction n with
  | zero =>
    intro x hx
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  | succ n ih =>
    intro x hx
    simp only [terms, List.mem_cons, List.headD_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (ih x hx).trans (nxt_gt _).le

theorem s_lt_succ (n : ℕ) : s n < s (n + 1) := by
  cases n with
  | zero => decide
  | succ n =>
    show (terms n).headD 0 < nxt (terms n)
    exact nxt_gt (terms n)

theorem mem_terms (n : ℕ) : ∀ i ≤ n + 1, s i ∈ terms n := by
  induction n with
  | zero =>
    intro i hi
    interval_cases i <;> decide
  | succ n ih =>
    intro i hi
    show s i ∈ nxt (terms n) :: terms n
    rcases Nat.lt_or_ge i (n + 2) with h | h
    · exact List.mem_cons.2 (Or.inr (ih i (by omega)))
    · have hi2 : i = n + 2 := by omega
      subst hi2
      exact List.mem_cons.2 (Or.inl rfl)

theorem no_ap (i j k : ℕ) (hij : i < j) (hjk : j < k) : s i + s k ≠ 2 * s j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  show s i + nxt (terms m) ≠ 2 * s j
  exact nxt_ok (terms m) (terms_le m) _ (mem_terms m i (by omega)) _ (mem_terms m j (by omega))

theorem s_strictMono : StrictMono s := strictMono_nat_of_lt_succ s_lt_succ

theorem apfree : ThreeAPFree (Set.range s) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h
  have hs := s_strictMono
  by_contra hne
  rcases lt_trichotomy i j with hij | hij | hij
  · have h1 : s i < s j := hs hij
    have hjk : j < k := by
      by_contra hc
      push_neg at hc
      have := hs.monotone hc
      omega
    exact no_ap i j k hij hjk (by omega)
  · exact hne (by rw [hij])
  · have h1 : s j < s i := hs hij
    have hkj : k < j := by
      by_contra hc
      push_neg at hc
      have := hs.monotone hc
      omega
    exact no_ap k j i hkj hij (by omega)

theorem bound (D : ℕ) (hD : ∀ n ≥ 1, a n ≤ D) : ∀ n, s n ≤ D * n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 : s (n + 1) - s n ≤ D := hD (n + 1) (by omega)
    have h2 := s_lt_succ n
    rw [Nat.mul_succ]
    omega

end A236269Proof

open A236269Proof OMA.S_oeis_a236269 in
theorem OMA.solution : type_of% @OMA.S_oeis_a236269.main := by
  rintro ⟨D, hD⟩
  have hD' : ∀ n ≥ 1, a n ≤ D := fun n hn => hD ⟨n, hn, rfl⟩
  have hb := bound D hD'
  have ha1 : a 1 = 4 := by decide
  have hD1 : 1 ≤ D := by
    have := hD' 1 le_rfl
    omega
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hε : (0 : ℝ) < 1 / (D : ℝ) := by positivity
  have hs := s_strictMono
  have hroth := roth_3ap_theorem_nat (1 / (D : ℝ)) hε
    (n := D * cornersTheoremBound (1 / (D : ℝ) / 3))
    (by simpa using Nat.mul_le_mul_right (cornersTheoremBound (1 / (D : ℝ) / 3)) hD1)
    ((Finset.range (cornersTheoremBound (1 / (D : ℝ) / 3))).image s)
    (by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [Finset.mem_range]
      have h1 := hb i
      have h2 : D * i < D * cornersTheoremBound (1 / (D : ℝ) / 3) := by
        first
          | exact (Nat.mul_lt_mul_left hD1).2 hi
          | exact Nat.mul_lt_mul_of_pos_left hi hD1
          | nlinarith
      omega)
    (by
      rw [Finset.card_image_of_injective _ hs.injective, Finset.card_range]
      push_cast
      have hne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ hne, one_mul])
  apply hroth
  apply apfree.mono
  intro x hx
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact ⟨i, rfl⟩
