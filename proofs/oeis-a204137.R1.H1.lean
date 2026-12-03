import OMAReductions.R_oeis_a204137_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Credit: @shino49. Statement by Sudharsan Rajendiran, reduction by @perturbedmuffin.

namespace A204137Extension

/-- Choosing a prime one below a multiple of the factorial leaves only composite
differences throughout the preceding interval of length `bound`. -/
lemma extension_prime (bound : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 * bound < p ∧
      ∀ s : ℕ, 0 < s → s ≤ bound → ¬ (p - s).Prime := by
  let modulus := (bound + 1).factorial
  let : NeZero modulus := ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨p, hp, hprime, hres⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := modulus) (a := -1)
      (by simp) (2 * bound + 1)
  have hmultiple : modulus ∣ p + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    simp [hres])
  refine ⟨p, hprime, by omega, ?_⟩
  intro s hs hsb hprime_diff
  have hd : s + 1 ∣ p + 1 :=
    (Nat.dvd_factorial (Nat.succ_pos s) (Nat.succ_le_succ hsb)).trans hmultiple
  have hdifference : s + 1 ∣ p - s := by
    simpa using Nat.dvd_sub hd (dvd_refl (s + 1))
  rcases hprime_diff.eq_one_or_self_of_dvd (s + 1) hdifference with h | h <;> omega

end A204137Extension


namespace A204137Extension

open OMA.S_oeis_a204137 (tab Valid rowList)

abbrev entry (L : List ℕ) := tab (fun i => L.getD i 0)

lemma entry_old (L : List ℕ) (p r c : ℕ) (h : r + c < L.length) :
    entry (L ++ [p]) r c = entry L r c := by
  induction r generalizing c with
  | zero =>
    change (L ++ [p]).getD c 0 = L.getD c 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : c < L.length)]
  | succ r ih =>
    change Int.natAbs ((entry (L ++ [p]) r c : ℤ) - entry (L ++ [p]) r (c + 1)) =
      Int.natAbs ((entry L r c : ℤ) - entry L r (c + 1))
    rw [ih c (by omega), ih (c+1) (by omega)]

/-- Partial sums down the previous last antidiagonal. -/
def offset (L : List ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => offset L r + entry L r (L.length - 1 - r)

lemma offset_mono (L : List ℕ) : Monotone (offset L) := by
  apply monotone_nat_of_le_succ
  intro r
  simp [offset]

lemma offset_strict {L : List ℕ} (valid : Valid L) {r t : ℕ} (hrt : r < t)
    (ht : t ≤ L.length) : offset L r < offset L t := by
  have h := (valid.1 r (L.length - 1 - r) (by omega)).1
  have hstep : offset L r < offset L (r + 1) := by
    simpa only [offset, Nat.lt_add_right_iff_pos] using h
  exact hstep.trans_le (offset_mono L (by omega))

lemma entry_edge (L : List ℕ) (p : ℕ) (hp : offset L L.length ≤ p) (r : ℕ)
    (hr : r ≤ L.length) : entry (L ++ [p]) r (L.length - r) = p - offset L r := by
  induction r with
  | zero =>
    simp [entry, tab, offset, List.getD_eq_getElem?_getD]
  | succ r ih =>
    let c := L.length - 1 - r
    have hc : L.length - (r + 1) = c := by dsimp [c]; omega
    have hc' : c + 1 = L.length - r := by dsimp [c]; omega
    rw [hc]
    change Int.natAbs ((entry (L ++ [p]) r c : ℤ) - entry (L ++ [p]) r (c + 1)) = _
    rw [entry_old L p r c (by dsimp [c]; omega), hc', ih (by omega)]
    have hsum : offset L r + entry L r c ≤ p := (offset_mono L hr).trans hp
    change _ = p - (offset L r + entry L r c)
    have hz : (entry L r c : ℤ) - ↑(p - offset L r) =
        - (↑(p - (offset L r + entry L r c)) : ℤ) := by omega
    simp [hz]

def oldMax (L : List ℕ) : ℕ :=
  (Finset.range (L.length + 1)).sup fun r =>
    (Finset.range (L.length + 1)).sup (entry L r)

lemma entry_le_oldMax (L : List ℕ) (r c : ℕ) (h : r + c < L.length) :
    entry L r c ≤ oldMax L := by
  exact (Finset.le_sup (f := entry L r) (Finset.mem_range.mpr (by omega : c < L.length+1))).trans
    (Finset.le_sup (f := fun i => (Finset.range (L.length+1)).sup (entry L i))
      (Finset.mem_range.mpr (by omega : r < L.length+1)))

end A204137Extension

namespace A204137Extension

open OMA.S_oeis_a204137 (tab Valid rowList)

/-- A sufficiently large prime gap gives a valid extension of any valid prefix. -/
lemma extend {L : List ℕ} (valid : Valid L) : ∃ p : ℕ, p.Prime ∧ Valid (L ++ [p]) := by
  let bound := oldMax L + offset L L.length + 1
  obtain ⟨p, prime, big, gap⟩ := extension_prime bound
  have hb : 2 * (oldMax L + offset L L.length + 1) < p := big
  have fits : offset L L.length ≤ p := by omega
  have high (r : ℕ) (hr : r ≤ L.length) : oldMax L < p - offset L r := by
    have := offset_mono L hr
    omega
  have edge (r c : ℕ) (he : r + c = L.length) :
      entry (L ++ [p]) r c = p - offset L r := by
    rw [show c = L.length - r by omega]
    exact entry_edge L p fits r (by omega)
  have separated (r c t d : ℕ) (old : r + c < L.length) (new : t + d = L.length) :
      entry (L ++ [p]) r c < entry (L ++ [p]) t d := by
    rw [entry_old L p r c old, edge t d new]
    exact (entry_le_oldMax L r c old).trans_lt (high t (by omega))
  refine ⟨p, prime, ?_, ?_⟩
  · intro r c inside
    change 0 < entry (L ++ [p]) r c ∧ ((entry (L ++ [p]) r c).Prime ↔ r = 0)
    have inside' : r + c < L.length + 1 := by simpa using inside
    by_cases old : r + c < L.length
    · rw [entry_old L p r c old]
      exact valid.1 r c old
    · rw [edge r c (by omega)]
      refine ⟨by have := high r (by omega); omega, ?_⟩
      cases r with
      | zero => simp [offset, prime]
      | succ r =>
        have hs := offset_strict valid (Nat.succ_pos r) (by omega : r + 1 ≤ L.length)
        have hpos : 0 < offset L (r + 1) := hs
        have hle := offset_mono L (by omega : r + 1 ≤ L.length)
        have composite := gap (offset L (r + 1)) hpos (by dsimp [bound]; omega)
        simp [composite]
  · intro r c t d inside₁ inside₂ same
    change entry (L ++ [p]) r c = entry (L ++ [p]) t d at same
    have h₁ : r + c < L.length + 1 := by simpa using inside₁
    have h₂ : t + d < L.length + 1 := by simpa using inside₂
    by_cases o₁ : r + c < L.length
    · by_cases o₂ : t + d < L.length
      · rw [entry_old L p r c o₁, entry_old L p t d o₂] at same
        exact valid.2 r c t d o₁ o₂ same
      · exact False.elim ((separated r c t d o₁ (by omega)).ne same)
    · by_cases o₂ : t + d < L.length
      · exact False.elim ((separated t d r c o₂ (by omega)).ne same.symm)
      · rw [edge r c (by omega), edge t d (by omega)] at same
        have hr : r ≤ L.length := by omega
        have ht : t ≤ L.length := by omega
        have hrp := (offset_mono L hr).trans fits
        have htp := (offset_mono L ht).trans fits
        have offsets : offset L r = offset L t := by omega
        have rows : r = t := by
          rcases lt_trichotomy r t with h | h | h
          · exact False.elim ((offset_strict valid h ht).ne offsets)
          · exact h
          · exact False.elim ((offset_strict valid h hr).ne offsets.symm)
        exact ⟨rows, by omega⟩

lemma valid_rowList (n : ℕ) : Valid (rowList n) := by
  induction n with
  | zero => simp [rowList, Valid]
  | succ n ih =>
    obtain ⟨p, prime, valid⟩ := extend ih
    have existsPrime : Set.Nonempty {q : ℕ | q.Prime ∧ Valid (rowList n ++ [q])} := ⟨p, prime, valid⟩
    rw [rowList]
    exact (Nat.sInf_mem existsPrime).2

end A204137Extension

theorem OMA.solution : OMA.R_oeis_a204137_R1.H1 := fun n =>
  A204137Extension.extend (A204137Extension.valid_rowList n)
