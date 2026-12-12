import OMAReductions.R_oeis_a342348_R1

-- Reduction oeis-a342348.R1.H1.R1 of step oeis-a342348.R1.H1
-- Credit: @para1lel
-- Enumerate the base-eight words of length at most eight. In the tail,
-- strip trailing zero digits and split on the lowest nonzero octal digit.

namespace OMA.R_oeis_a342348_R1_H1_R1

private def octalWords : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (octalWords k).flatMap fun q => [8 * q, 8 * q + 1, 8 * q + 2, 8 * q + 3]

private theorem div_digits {m : ℕ} (h : ∀ k : ℕ, (m / 8 ^ k) % 8 ≤ 3) :
    ∀ k : ℕ, (m / 8 / 8 ^ k) % 8 ≤ 3 := by
  intro k
  rw [Nat.div_div_eq_div_mul, ← pow_succ']
  exact h (k + 1)

private theorem mem_octalWords {depth m : ℕ} (hm : m < 8 ^ depth)
    (h : ∀ k : ℕ, (m / 8 ^ k) % 8 ≤ 3) : m ∈ octalWords depth := by
  induction depth generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have : m = 0 := by omega
    simp [octalWords, this]
  | succ depth ih =>
    have hquot : m / 8 < 8 ^ depth :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using hm)
    have hmem := ih hquot (div_digits h)
    have hdigit : m % 8 ≤ 3 := by simpa using h 0
    unfold octalWords
    refine List.mem_flatMap.mpr ⟨m / 8, hmem, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

private def reject (m : ℕ) : Bool :=
  ([10, 9, 7, 6, 5] : List ℕ).any fun b =>
    (List.range 10).any fun k => decide (3 < (m / b ^ k) % b)

private theorem reject_spec {m : ℕ} (h : reject m = true)
    (hd : ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3) : False := by
  rcases List.any_eq_true.mp h with ⟨b, hb, hk⟩
  rcases List.any_eq_true.mp hk with ⟨k, _, hbad⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have hgood := hd b (by omega) (by omega) k
  exact (not_lt_of_ge hgood) (of_decide_eq_true hbad)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem checked : (octalWords 8).all
    (fun m => decide (m < 10000) || decide (m % 2 = 1) || reject m) = true := by
  decide +kernel

/-- No even number in the eight-octal-digit search interval meets all the digit bounds. -/
theorem finite_exclusion {m : ℕ} (hm : 10000 ≤ m) (hb : m < 8 ^ 8) (he : m % 2 = 0) :
    ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3 := by
  intro hd
  have hmem := mem_octalWords hb (hd 8 (by decide) (by decide))
  have checked_m := List.all_eq_true.mp checked m hmem
  have hre : reject m = true := by simpa [not_lt.mpr hm, he] using checked_m
  exact reject_spec hre hd

private theorem strip_zeros {m : ℕ} (hm : 0 < m)
    (hd : ∀ k : ℕ, (m / 8 ^ k) % 8 ≤ 3) :
    ∃ e q : ℕ, m = 8 ^ e * q ∧ 1 ≤ q % 8 ∧ q % 8 ≤ 3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m % 8 = 0
    · obtain ⟨e, q, heq, hpos, hle⟩ := ih (m / 8) (by omega) (by omega) (div_digits hd)
      refine ⟨e + 1, q, ?_, hpos, hle⟩
      calc
        m = 8 * (m / 8) := by omega
        _ = 8 ^ (e + 1) * q := by rw [heq, pow_succ', Nat.mul_assoc]
    · exact ⟨0, m, by simp, by omega, by simpa using hd 0⟩

/-- The lowest nonzero octal digit is odd, so an even number has a trailing octal zero. -/
def H1 : Prop := ∀ e q : ℕ, 0 < e → (q % 8 = 1 ∨ q % 8 = 3) → 8 ^ 8 ≤ 8 ^ e * q →
  ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (8 ^ e * q / b ^ k) % b ≤ 3

/-- The lowest nonzero octal digit is two. -/
def H2 : Prop := ∀ e q : ℕ, q % 8 = 2 → 8 ^ 8 ≤ 8 ^ e * q →
  ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (8 ^ e * q / b ^ k) % b ≤ 3

theorem main : H1 → H2 → OMA.R_oeis_a342348_R1.H1 := by
  intro hodd htwo m hm he hd
  by_cases hb : m < 8 ^ 8
  · exact finite_exclusion hm hb he hd
  obtain ⟨e, q, rfl, hpos, hle⟩ := strip_zeros (by omega : 0 < m) (hd 8 (by decide) (by decide))
  by_cases hq : q % 8 = 2
  · exact htwo e q hq (by omega) hd
  have horr : q % 8 = 1 ∨ q % 8 = 3 := by omega
  have hpos_e : 0 < e := by
    by_contra! hz
    have hz' : e = 0 := by omega
    subst e
    simp only [pow_zero, one_mul] at he
    omega
  exact hodd e q hpos_e horr (by omega) hd

end OMA.R_oeis_a342348_R1_H1_R1
