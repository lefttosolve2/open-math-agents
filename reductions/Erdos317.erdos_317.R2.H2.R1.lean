import OMAReductions.R_Erdos317_erdos_317_R2

namespace OMA.R_Erdos317_erdos_317_R2_H2_R1

/-!
Reserve the denominators 1, 2, ..., 2^m along the geometric progression.
Project all remaining subset sums in [0,1] onto one cell of length 1/2^m.
A close pair of distinct projections suffices even if the original sums are far apart.
-/

/-- Binary expansion of the grid point below x, including the endpoint 1. -/
def H1 : Prop :=
  let weight (n : ℕ) (a : Fin n → Bool) : ℚ :=
    ∑ k, (if a k then (1 : ℚ) else 0) / ((k : ℚ) + 1)
  let reserved (m : ℕ) (d : ℕ) : Prop :=
    ∃ j ≤ m, d = 2^j
  ∀ (n m : ℕ), 2^m ≤ n → ∀ x : ℚ, 0 ≤ x → x ≤ 1 →
    ∃ b : Fin n → Bool, (∀ k, b k = true → reserved m (k.val + 1)) ∧
      weight n b = (⌊(2 : ℚ)^m * x⌋ : ℚ) / 2^m

/-- Minimum spacing problem for residues of ordinary subset sums off the dyadic chain. -/
def H2 : Prop :=
  let weight (n : ℕ) (a : Fin n → Bool) : ℚ :=
    ∑ k, (if a k then (1 : ℚ) else 0) / ((k : ℚ) + 1)
  let cell (m : ℕ) (x : ℚ) : ℚ :=
    x - (⌊(2 : ℚ)^m * x⌋ : ℚ) / 2^m
  let reserved (m : ℕ) (d : ℕ) : Prop :=
    ∃ j ≤ m, d = 2^j
  ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ m : ℕ, 2^m ≤ n → n < 2^(m+1) →
    ∃ a b : Fin n → Bool,
      (∀ k, reserved m (k.val + 1) → a k = false ∧ b k = false) ∧
      weight n a ∈ Set.Icc (0 : ℚ) 1 ∧ weight n b ∈ Set.Icc (0 : ℚ) 1 ∧
      cell m (weight n a) ≠ cell m (weight n b) ∧
      2^n * |cell m (weight n a) - cell m (weight n b)| < C

theorem main : H1 → H2 → OMA.R_Erdos317_erdos_317_R2.H2 := by
  let weight (n : ℕ) (a : Fin n → Bool) : ℚ :=
    ∑ k, (if a k then (1 : ℚ) else 0) / ((k : ℚ) + 1)
  let cell (m : ℕ) (x : ℚ) : ℚ :=
    x - (⌊(2 : ℚ)^m * x⌋ : ℚ) / 2^m
  let reserved (m : ℕ) (d : ℕ) : Prop :=
    ∃ j ≤ m, d = 2^j
  rintro hbin ⟨C, hgap⟩
  refine ⟨C + 5, fun n hn => ?_⟩
  by_cases h : 3 ≤ n
  · let m := Nat.log 2 n
    have hm : 2^m ≤ n := Nat.pow_log_le_self 2 (by omega)
    obtain ⟨a,b,hoff,ha,hb,hne,hl⟩ :=
      hgap n h m hm (Nat.lt_pow_succ_log_self (by decide) n)
    obtain ⟨u,hu,eu⟩ := hbin n m hm _ ha.1 ha.2
    obtain ⟨v,hv,ev⟩ := hbin n m hm _ hb.1 hb.2
    let bit : Bool → ℚ := fun t => if t then 1 else 0
    let δ : Fin n → ℚ := fun k => bit (a k) - bit (u k) - (bit (b k) - bit (v k))
    refine ⟨δ, ?_, ?_⟩
    · rintro _ ⟨k,rfl⟩
      by_cases hk : reserved m (k.val + 1)
      · obtain ⟨e,f⟩ := hoff k hk
        cases p : u k <;> cases q : v k <;> norm_num [δ, bit, e, f, p, q]
      · have e : u k = false := Bool.eq_false_iff.mpr (fun t => hk (hu k t))
        have f : v k = false := Bool.eq_false_iff.mpr (fun t => hk (hv k t))
        cases p : a k <;> cases q : b k <;> norm_num [δ, bit, e, f, p, q]
    · have eq : (∑ k, δ k / ((k : ℚ) + 1)) =
          cell m (weight n a) - cell m (weight n b) := by
        unfold cell
        rw [← eu, ← ev]
        simp only [δ, bit, sub_div, Finset.sum_sub_distrib, weight]
      rw [eq]
      exact ⟨abs_pos.mpr (sub_ne_zero.mpr hne), hl.trans (by push_cast; linarith)⟩
  · let i : Fin n := ⟨0, hn⟩
    refine ⟨fun k => if k = i then 1 else 0, ?_, ?_⟩
    · rintro _ ⟨k,rfl⟩
      by_cases hk : k = i <;> simp [hk]
    · have e : (∑ k : Fin n, (if k = i then (1 : ℚ) else 0) / ((k : ℚ) + 1)) = 1 := by
        simp [ite_div, i]
      rw [e, abs_one]
      interval_cases n <;> norm_num <;> linarith

end OMA.R_Erdos317_erdos_317_R2_H2_R1
