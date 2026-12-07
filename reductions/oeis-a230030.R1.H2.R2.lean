import OMAReductions.R_oeis_a230030_R1

-- Reduction oeis-a230030.R1.H2.R2 of step oeis-a230030.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_oeis_a230030_R1_H2_R2

/-- All three listed roots have just one nonzero digit in the middle block. -/
def H1 : Prop :=
  ∀ e u v : ℕ, 0 < e → u % 5 = 2 → 2 * u + 1 = 5 ^ e * v →
    v ≤ u ^ 2 → (∀ d ∈ Nat.digits 5 (u ^ 2 - v), d ≤ 1) →
    5 ^ e * u = 972800 ∨ 5 ^ e * u = 3051273375 ∨ 5 ^ e * u = 839228035910

/-- A nontrivial middle block would give two simultaneous restricted-digit numbers. -/
def H2 : Prop :=
  ∀ e u v r : ℕ, 0 < e → u % 5 = 2 → 6 ≤ r → r % 5 = 1 → 4 * r < 5 ^ e →
    2 * u + r = 5 ^ e * v → v ≤ u ^ 2 →
    (∀ d ∈ Nat.digits 5 r, d ≤ 1) → (∀ d ∈ Nat.digits 5 (u ^ 2 - v), d ≤ 1) → False

lemma peel {x : ℕ} (hx : ∀ d ∈ Nat.digits 5 x, d ≤ 1) :
    x % 5 ≤ 1 ∧ ∀ d ∈ Nat.digits 5 (x / 5), d ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) h] at hx
  simpa using hx

lemma blocks (e x : ℕ) (hx : ∀ d ∈ Nat.digits 5 x, d ≤ 1) :
    ∃ r h : ℕ, x = r + 5 ^ e * h ∧ 4 * r < 5 ^ e ∧
      (∀ d ∈ Nat.digits 5 r, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 h, d ≤ 1) := by
  induction e generalizing x with
  | zero => exact ⟨0, x, by simp, by simp, by simp, hx⟩
  | succ e ih =>
    obtain ⟨lo, tail⟩ := peel hx
    obtain ⟨r, h, eq, bound, hr, hh⟩ := ih (x / 5) tail
    refine ⟨x % 5 + 5 * r, h, ?_, ?_, ?_, hh⟩
    · rw [pow_succ]
      nlinarith [Nat.mod_add_div x 5]
    · rw [pow_succ]
      omega
    · by_cases z : x % 5 + 5 * r = 0
      · simp [z]
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) z,
        Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by decide : 0 < 5),
        Nat.div_eq_of_lt (Nat.mod_lt x (by decide : 0 < 5)), zero_add]
      simpa using And.intro lo hr

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1.H2 := by
  intro single multi n hn residue
  obtain ⟨e, u, hu, factor⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.succ_ne_zero n) 5 (by decide)
  have ep : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero, one_mul] at factor
    omega
  let B := 5 ^ e
  have bp : 0 < B := by unfold B; positivity
  have bd : 5 ∣ B := dvd_pow_self _ ep.ne'
  change n + 1 = B * u at factor
  obtain ⟨a, x, eq, ba, _, hx⟩ := blocks e (n ^ 2) hn.2
  change n ^ 2 = a + B * x at eq
  change 4 * a < B at ba
  have base : n ^ 2 = 1 + B * (u * (n - 1)) := by
    rw [← mul_assoc, ← factor]
    have sub : n - 1 + 1 = n := by omega
    nlinarith
  have ax : a = 1 := by
    have big : 1 < B := by have := Nat.le_of_dvd bp bd; omega
    have modEq := congrArg (fun z => z % B) (eq.symm.trans base)
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show a < B by omega),
      Nat.mod_eq_of_lt big] using modEq
  have xe : x = u * (n - 1) := Nat.eq_of_mul_eq_mul_left bp (by omega)
  obtain ⟨r, h, split, br, hr, hh⟩ := blocks e x hx
  change x = r + B * h at split
  have prod : 2 * u + r + B * h = B * u ^ 2 := by
    have sub : n - 1 + 2 = B * u := by omega
    have mul := congrArg (fun z => u * z) sub
    nlinarith
  have le : h ≤ u ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ bp
    omega
  let v := u ^ 2 - h
  have ve : 2 * u + r = B * v := by
    unfold v
    rw [Nat.mul_sub]
    omega
  have dv : 5 ∣ 2 * u + r := ve.symm ▸ dvd_mul_of_dvd_left bd v
  have units := (peel hr).1
  have ur : u % 5 = 2 := by
    have modEq := Nat.mod_eq_zero_of_dvd dv
    rw [Nat.add_mod, Nat.mul_mod] at modEq
    have nz : u % 5 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
    have cases : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
    have rr : r % 5 = 0 ∨ r % 5 = 1 := by omega
    rcases cases with h | h | h | h <;> rcases rr with z | z <;>
      norm_num [h, z] at modEq
    exact h
  have high : ∀ d ∈ Nat.digits 5 (u ^ 2 - v), d ≤ 1 := by
    rwa [show u ^ 2 - v = h by unfold v; omega]
  by_cases one : r = 1
  · subst r
    have sol := single e u v ep ur ve (Nat.sub_le _ _) high
    change B * u = 972800 ∨ B * u = 3051273375 ∨ B * u = 839228035910 at sol
    omega
  · exact (multi e u v r ep ur (by omega) (by omega) br ve (Nat.sub_le _ _) hr high).elim

end OMA.R_oeis_a230030_R1_H2_R2
