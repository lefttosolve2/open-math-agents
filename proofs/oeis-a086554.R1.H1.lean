import OMAReductions.R_oeis_a086554_R1
-- Step oeis-a086554.R1.H1: hypothesis H1 of reduction oeis-a086554.R1
-- Credit: @ehsanmok
-- The greedy chain adds 2, 6, 3, 45, 253. Each step checks that the new term is admissible and that
-- every smaller number is not (it is already present, or some product plus one is composite).
-- Primality and compositeness are certified by trial division and decide +kernel.

namespace OMA.Aoeis_a086554Tab

open OMA.S_oeis_a086554


/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 650 (enough for every number below 650 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 650 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 650 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- `notPrimeB x = true` certifies that `x` is not prime: `x < 2` or a divisor below 650 exists. -/
def notPrimeB (x : ℕ) : Bool :=
  Nat.blt x 2 || (List.range 650).any fun d => Nat.ble 2 d && Nat.blt d x && Nat.beq (x % d) 0

theorem notPrimeB_sound (x : ℕ) (h : notPrimeB x = true) : ¬ x.Prime := by
  simp only [notPrimeB, Bool.or_eq_true, Nat.blt_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  intro hp
  rcases h with h | ⟨d, -, ⟨h2, hdx⟩, hmod⟩
  · exact absurd hp.two_le (by omega)
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

theorem mem_cand (T : Finset ℕ) (v : ℕ) (h1 : v ∉ T)
    (h2 : ∀ s ∈ (insert v T).powersetCard ((insert v T).card - 1), isPrimeB ((∏ x ∈ s, x) + 1) = true) :
    v ∈ cand T :=
  ⟨h1, fun s hs => isPrimeB_sound _ (h2 s hs)⟩

theorem not_mem_cand (T : Finset ℕ) (j : ℕ)
    (h : j ∈ T ∨ ∃ s ∈ (insert j T).powersetCard ((insert j T).card - 1),
      notPrimeB ((∏ x ∈ s, x) + 1) = true) : j ∉ cand T := by
  rintro ⟨hj, hg⟩
  rcases h with h | ⟨s, hs, hn⟩
  · exact hj h
  · exact notPrimeB_sound _ hn (hg s hs)

theorem sInf_eq (T : Finset ℕ) (v : ℕ) (hv : v ∈ cand T) (hlow : ∀ j < v, j ∉ cand T) :
    sInf (cand T) = v := by
  apply le_antisymm (Nat.sInf_le hv)
  exact le_csInf ⟨v, hv⟩ fun j hj => by
    by_contra h
    exact hlow j (by omega) hj

abbrev S0 : Finset ℕ := {1}
abbrev S1 : Finset ℕ := insert 2 S0
abbrev S2 : Finset ℕ := insert 6 S1
abbrev S3 : Finset ℕ := insert 3 S2
abbrev S4 : Finset ℕ := insert 45 S3

theorem step (T : Finset ℕ) (v : ℕ) (h1 : v ∉ T)
    (h2 : ∀ s ∈ (insert v T).powersetCard ((insert v T).card - 1), isPrimeB ((∏ x ∈ s, x) + 1) = true)
    (h3 : ∀ j < v, j ∈ T ∨ ∃ s ∈ (insert j T).powersetCard ((insert j T).card - 1),
      notPrimeB ((∏ x ∈ s, x) + 1) = true) :
    insert (sInf (cand T)) T = insert v T := by
  rw [sInf_eq T v (mem_cand T v h1 h2) fun j hj => not_mem_cand T j (h3 j hj)]

end OMA.Aoeis_a086554Tab

open OMA.S_oeis_a086554 OMA.Aoeis_a086554Tab

theorem OMA.solution : OMA.R_oeis_a086554_R1.H1 := by
  have e1 : T 1 = S1 := step S0 2 (by decide) (by decide +kernel) (by decide +kernel)
  have e2 : T 2 = S2 := by
    show insert (sInf (cand (T 1))) (T 1) = _
    rw [e1]
    exact step S1 6 (by decide) (by decide +kernel) (by decide +kernel)
  have e3 : T 3 = S3 := by
    show insert (sInf (cand (T 2))) (T 2) = _
    rw [e2]
    exact step S2 3 (by decide) (by decide +kernel) (by decide +kernel)
  have e4 : T 4 = S4 := by
    show insert (sInf (cand (T 3))) (T 3) = _
    rw [e3]
    exact step S3 45 (by decide) (by decide +kernel) (by decide +kernel)
  show insert (sInf (cand (T 4))) (T 4) = _
  rw [e4, step S4 253 (by decide) (by decide +kernel) (by decide +kernel)]
  decide
