import OMAReductions.R_oeis_a352628_R1_H2_R1

-- Reduction of oeis-a352628.R1.H2.R1.H2.
-- A least counterexample has no fourth-power divisor other than 1.
-- It also lies outside the shifts coming from the first few quartic pairs.

namespace OMA.R_oeis_a352628_R1_H2_R1_H2_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small (n : ℕ) (hn : n ≤ 200) :
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  let check (m c d b : ℕ) : Bool :=
    let rest := 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2
    decide (m = (Nat.sqrt (m - rest)) ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2)
  have certificate : ∀ m : Fin 201,
      ((List.range 4).any fun c => (List.range 4).any fun d =>
        (List.range 11).any fun b => check m.val c d b) = true := by
    decide +kernel
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp (certificate ⟨n, by omega⟩)
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hc
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hd
  exact ⟨_, b, c, d, of_decide_eq_true hb⟩

private theorem scale {m : ℕ}
    (h : ∃ a b c d : ℕ, m = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2)
    (k : ℕ) :
    ∃ a b c d : ℕ, k ^ 4 * m = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
  obtain ⟨a, b, c, d, rfl⟩ := h
  exact ⟨k ^ 2 * a, k ^ 2 * b, k * c, k * d, by ring⟩

/-- The odd fourth-power-free cases outside the small shifts. -/
def H1 : Prop :=
  ∀ n : ℕ, 350 < n → Odd n → (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) →
    (∀ a b c d : ℕ, c ≤ 4 → d ≤ 3 →
      n ≠ a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2) →
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2

/-- The even fourth-power-free cases outside the small shifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 350 < n → Even n → (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) →
    (∀ a b c d : ℕ, c ≤ 4 → d ≤ 3 →
      n ≠ a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2) →
    ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a352628_R1_H2_R1.H2 := by
  intro oddCase evenCase
  have all (n : ℕ) :
      ∃ a b c d : ℕ, n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h200 : n ≤ 200
      · exact small n h200
      by_cases h350 : n ≤ 350
      · exact OMA.R_oeis_a352628_R1_H2_R1.H1_holds n (by omega) h350
      by_cases hd : ∃ k : ℕ, 1 < k ∧ k ^ 4 ∣ n
      · obtain ⟨k, hk, m, rfl⟩ := hd
        have hm : 0 < m := by
          by_contra! h
          have hm : m = 0 := by omega
          simp [hm] at h350
        have hk4 : 1 < k ^ 4 := Nat.one_lt_pow (by decide) hk
        have hlt : m < k ^ 4 * m := by simpa using Nat.mul_lt_mul_of_pos_right hk4 hm
        exact scale (ih m hlt) k
      have hfree (k : ℕ) (hk : 1 < k) (hkdiv : k ^ 4 ∣ n) : False := hd ⟨k, hk, hkdiv⟩
      by_cases heasy : ∃ a b c d : ℕ, c ≤ 4 ∧ d ≤ 3 ∧
          n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2
      · obtain ⟨a, b, c, d, _, _, h⟩ := heasy
        exact ⟨a, b, c, d, h⟩
      have hshifts (a b c d : ℕ) (hc : c ≤ 4) (hd' : d ≤ 3)
          (h : n = a ^ 2 + 2 * b ^ 2 + c ^ 4 + 2 * d ^ 4 + 3 * c ^ 2 * d ^ 2) : False :=
        heasy ⟨a, b, c, d, hc, hd', h⟩
      rcases Nat.even_or_odd n with he | ho
      · exact evenCase n (by omega) he hfree hshifts
      · exact oddCase n (by omega) ho hfree hshifts
  exact fun n _ => all n

end OMA.R_oeis_a352628_R1_H2_R1_H2_R1
