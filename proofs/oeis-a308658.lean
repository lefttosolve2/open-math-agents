import OMAStatements.S_oeis_a308658

namespace OMA.S_oeis_a308658

lemma powers_infinite : (Set.ofPred IsPerfectPower).Infinite := by
  apply Set.infinite_of_injective_forall_mem
    (f := fun i : ℕ => (i + 1) ^ 2)
  · exact (Nat.pow_left_strictMono (by decide : (2 : ℕ) ≠ 0)).injective.comp
      (fun a b h => Nat.add_right_cancel h)
  · intro i
    exact ⟨i + 1, 2, by omega, by decide, rfl⟩

lemma pp_strict {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    perfectPower m < perfectPower n := by
  unfold perfectPower
  exact Nat.nth_strictMono powers_infinite (by omega)

lemma pp_mem (n : ℕ) : IsPerfectPower (perfectPower n) := by
  exact Nat.nth_mem_of_infinite powers_infinite (n - 1)

lemma pp_large {a : ℕ} (h : IsPerfectPower a) :
    a = 1 ∨ ∃ x e : ℕ, 1 < x ∧ 1 < e ∧ a = x ^ e := by
  obtain ⟨x, e, hx, he, rfl⟩ := h
  by_cases h1 : x = 1
  · left
    simp [h1]
  · exact Or.inr ⟨x, e, by omega, he, rfl⟩

lemma pp_exception (rs : RedmondSun) {a b : ℕ} (ha : IsPerfectPower a)
    (hb : IsPerfectPower b) (hab : a < b)
    (hn : ¬ ∃ p : ℕ, Nat.Prime p ∧ a < p ∧ p < b) :
    (a, b) ∈ redmondSunExceptions := by
  rcases pp_large hb with hb1 | ⟨y, f, hy, hf, rfl⟩
  · exfalso
    obtain ⟨x, e, hx, _, rfl⟩ := ha
    have hp : 0 < x ^ e := pow_pos hx e
    omega
  rcases pp_large ha with rfl | ⟨x, e, hx, he, rfl⟩
  · exfalso
    have hp : 4 ≤ y ^ f :=
      (Nat.pow_le_pow_left (show 2 ≤ y by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) (show 2 ≤ f by omega))
    exact hn ⟨2, Nat.prime_two, by decide, by omega⟩
  · exact (rs x y e f hx hy he hf hab).mpr hn

lemma pp_no_chain {a b c : ℕ} (hab : (a, b) ∈ redmondSunExceptions)
    (hbc : (b, c) ∈ redmondSunExceptions) : False := by
  norm_num [redmondSunExceptions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hbc
  rcases hab with h | h | h | h | h | h | h | h | h | h <;>
    rw [h.2] at hbc <;> norm_num at hbc

lemma pp_exception_bound {a b : ℕ} (h : (a, b) ∈ redmondSunExceptions) :
    a ≤ 503284356 := by
  norm_num [redmondSunExceptions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> omega

lemma pp_A_pos {n k : ℕ} : 0 < A n k ↔
    ∃ p : ℕ, Nat.Prime p ∧ perfectPower n < p ∧ p < perfectPower (n + k) := by
  rw [A, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_Ioo]
  tauto

end OMA.S_oeis_a308658

open OMA.S_oeis_a308658

theorem OMA.solution : type_of% @OMA.S_oeis_a308658.main := by
  intro rs
  constructor
  · refine (Set.finite_Iic (a := (503284357 : ℕ))).subset ?_
    intro n hn
    obtain ⟨hn, hz⟩ : 0 < n ∧ A n 1 = 0 := hn
    have h := pp_exception rs (pp_mem n) (pp_mem (n + 1)) (pp_strict hn (by omega))
      (fun hp => (Nat.ne_of_gt (pp_A_pos.mpr hp)) hz)
    have hb := pp_exception_bound h
    have hi : n - 1 ≤ perfectPower n := by
      apply Nat.le_nth
      intro hf
      exact (powers_infinite hf).elim
    change n ≤ 503284357
    omega
  · intro n k hn hk
    by_contra hz
    have h₁ : perfectPower n < perfectPower (n + 1) := pp_strict hn (by omega)
    have h₂ : perfectPower (n + 1) < perfectPower (n + k) := pp_strict (by omega) (by omega)
    apply pp_no_chain (b := perfectPower (n + 1))
      (pp_exception rs (pp_mem n) (pp_mem (n + 1)) h₁
        (fun ⟨p, hp, hp₁, hp₂⟩ => hz (pp_A_pos.mpr ⟨p, hp, hp₁, hp₂.trans h₂⟩)))
      (pp_exception rs (pp_mem (n + 1)) (pp_mem (n + k)) h₂
        (fun ⟨p, hp, hp₁, hp₂⟩ => hz (pp_A_pos.mpr ⟨p, hp, h₁.trans hp₁, hp₂⟩)))