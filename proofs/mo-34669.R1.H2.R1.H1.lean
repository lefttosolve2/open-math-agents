import OMAReductions.R_mo_34669_R1_H2_R1

/-!
# A row-64 certificate for the first 4096 rows of Gilbreath's triangle

The row lookup lemmas are adapted from
proofs/mo-34669.R1.H1.lean and proofs/Gilbreath.gilbreath_conjecture.R1.H1.lean.
Only 64 rows are evaluated. The reduction propagates this one binary
boundary all the way through row 4096 by closure under absolute differences.
-/

namespace OMA.Boundary34669

/-- Above 197, coprimality to 197! is a complete primality test up to 38891. -/
def isPrimeB (m : ℕ) : Bool :=
  if m ≤ 197 then decide m.Prime else m.gcd (Nat.factorial 197) == 1

theorem prime_test {m : ℕ} (hm : m < 38892) : isPrimeB m = true ↔ m.Prime := by
  unfold isPrimeB
  split
  · simp
  rename_i h
  rw [beq_iff_eq]
  constructor
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < m by omega) hn
    have hl : m.minFac ≤ 197 := by
      by_contra! hgt
      have := Nat.pow_le_pow_left hgt 2
      norm_num at this
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (Nat.dvd_factorial hp.pos hl)
    rw [hc] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))

def primesTo (m : ℕ) : List ℕ := (List.range m).filter isPrimeB

theorem primesTo_spec (m : ℕ) (h : m ≤ 38892) :
    (primesTo m).length = Nat.count Nat.Prime m ∧
    ∀ j (hj : j < (primesTo m).length), (primesTo m)[j] = Nat.nth Nat.Prime j := by
  induction m with
  | zero => simp [primesTo]
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih (by omega)
    have he : primesTo (m+1) = primesTo m ++ (if m.Prime then [m] else []) := by
      simp [primesTo, List.range_succ, List.filter_append, List.filter_cons, prime_test h]
    rw [he, Nat.count_succ]
    split_ifs with hp
    · refine ⟨by simp [hlen], ?_⟩
      intro j hj
      by_cases hlt : j < (primesTo m).length
      · rw [List.getElem_append_left hlt, hget]
      · have heq : j = (primesTo m).length := by simp at hj; omega
        subst j
        rw [List.getElem_append_right (by omega)]
        simp [hlen, Nat.nth_count hp]
    · simpa using And.intro hlen hget

def L := primesTo 38892

theorem L_length : L.length = 4097 := by decide +kernel

theorem nth_eq (j : ℕ) (hj : j ≤ 4096) : Nat.nth Nat.Prime j = L.getD j 0 := by
  have h : j < L.length := by rw [L_length]; omega
  rw [List.getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact
    ((primesTo_spec 38892 le_rfl).2 j h).symm

-- ### Rows of absolute differences

/-- `|a - b|` on natural numbers. -/
def ad (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

/-- Absolute differences of neighbours. -/
def diffs : List ℕ → List ℕ
  | a :: b :: t => ad a b :: diffs (b :: t)
  | _ => []

theorem diffs_length : ∀ l : List ℕ, (diffs l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by simp [diffs, diffs_length (b :: t)]

theorem diffs_getD : ∀ (l : List ℕ) (n : ℕ), n + 1 < l.length →
    (diffs l).getD n 0 = ad (l.getD n 0) (l.getD (n + 1) 0)
  | [], n, h => by simp at h
  | [_], n, h => by simp at h
  | a :: b :: t, 0, _ => by simp [diffs]
  | a :: b :: t, n + 1, h => by
    simp only [diffs, List.getD_cons_succ]
    exact diffs_getD (b :: t) n (by simp at h ⊢; omega)

/-- Row `k` of the difference table of the first 4097 primes. -/
def row : ℕ → List ℕ
  | 0 => L
  | k + 1 => diffs (row k)

theorem row_length (k : ℕ) : (row k).length = 4097 - k := by
  induction k with
  | zero => exact L_length
  | succ k ih => rw [row, diffs_length, ih]; omega

theorem d_succ (k n : ℕ) :
    OMA.S_mo_34669.d (k + 1) n = Int.natAbs ((OMA.S_mo_34669.d k (n + 1) : ℤ) - OMA.S_mo_34669.d k n) := by
  show Nat.dist _ _ = _
  unfold Nat.dist
  omega

theorem d_eq_row : ∀ k n : ℕ, n + k ≤ 4096 → OMA.S_mo_34669.d k n = (row k).getD n 0 := by
  intro k
  induction k with
  | zero => intro n hn; exact nth_eq n (by omega)
  | succ k ih =>
    intro n hn
    rw [d_succ, ih n (by omega), ih (n + 1) (by omega), row,
      diffs_getD _ _ (by rw [row_length]; omega), ad]
    split_ifs with h <;> omega


def check : List ℕ → Bool
  | [] => false
  | a :: t => a == 1 && t.all (fun x => x == 0 || x == 2)

theorem check_spec (l : List ℕ) (h : check l = true) :
    l.getD 0 0 = 1 ∧ ∀ i : ℕ, 0 < i → i < l.length →
    l.getD i 0 = 0 ∨ l.getD i 0 = 2 := by
  cases l with
  | nil => simp [check] at h
  | cons a t =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h
    refine ⟨h.1, ?_⟩
    intro i hi hlen
    cases i with
    | zero => omega
    | succ j =>
      have hj : j < t.length := by simpa using hlen
      simpa [List.getD, hj] using h.2 _ (List.getElem_mem hj)

theorem boundary : check (row 64) = true := by decide +kernel

theorem cert : OMA.R_mo_34669_R1_H2_R1.H1 := by
  have h := check_spec _ boundary
  constructor
  · rw [d_eq_row _ _ (by omega)]
    exact h.1
  · intro i hi hn
    rw [d_eq_row _ _ hn]
    exact h.2 i hi (by rw [row_length]; omega)

end OMA.Boundary34669

theorem OMA.solution : OMA.R_mo_34669_R1_H2_R1.H1 :=
  OMA.Boundary34669.cert
