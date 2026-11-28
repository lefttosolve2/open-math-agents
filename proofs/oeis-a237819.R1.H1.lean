import OMAReductions.R_oeis_a237819_R1
import Mathlib

-- Step oeis-a237819.R1.H1: hypothesis H1 of reduction oeis-a237819.R1
-- Credit: @prathameshnium. Finite check for 6 ≤ n ≤ 1005.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 389.

/-! Step oeis-a237819.R1.H1. -/

namespace OMA.Aoeis_a237819Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `21` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 21 2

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
  have hnd := noDiv_sound p 21 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p] => (isPrimeB (p) && (decide (p < n) && (isPrimeB (Nat.sqrt (n - p)) && isPrimeB (2 * Nat.sqrt (n - p) + 1))))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := core n w

/-- `checkList n l`: entry `i` of `l` is a witness that `good (n + i) _` holds. -/
def checkList : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List (List ℕ)) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

theorem core_sound (n : ℕ) (w : List ℕ) (h : core n w = true) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime := by
  unfold core at h
  split at h
  next p =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3⟩ := h
    exact ⟨p, isPrimeB_sound _ a0, a1, isPrimeB_sound _ a2, isPrimeB_sound _ a3⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 6, …, 1005`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [3], [5], [5], [7], [7], [11], [11], [11], [11], [2], [2], [2], [2]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 6 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [3], [5], [5], [7], [7], [11], [11], [11], [11], [13], [13], [17], [17], [17], [17], [19], [19], [23]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 31 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[23], [23], [23], [29], [29], [29], [29], [29], [29], [31], [31], [37], [37], [37], [37], [37], [37], [41], [41], [41], [41], [43], [43], [47], [47]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 56 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[47], [47], [53], [53], [53], [53], [53], [53], [59], [59], [59], [59], [59], [59], [61], [61], [67], [67], [67], [67], [67], [67], [71], [71], [71]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 81 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[71], [73], [73], [79], [79], [79], [79], [79], [79], [83], [83], [83], [83], [89], [89], [89], [89], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 106 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [3], [5], [5], [7], [7], [11], [11], [11], [11], [13]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 131 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[13], [17], [17], [17], [17], [19], [19], [23], [23], [23], [23], [29], [29], [29], [29], [29], [29], [31], [31], [37], [37], [37], [37], [37], [37]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 156 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[41], [41], [41], [41], [43], [43], [47], [47], [47], [47], [53], [53], [53], [53], [53], [53], [59], [59], [59], [59], [59], [59], [61], [61], [67]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 181 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[67], [67], [67], [67], [67], [71], [71], [71], [71], [73], [73], [79], [79], [79], [79], [79], [79], [83], [83], [83], [83], [89], [89], [89], [89]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 206 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[89], [89], [97], [97], [97], [97], [97], [97], [97], [97], [101], [101], [101], [101], [103], [103], [107], [107], [107], [107], [109], [109], [113], [113], [113]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 231 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[113], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [131], [131], [131], [131], [137], [137], [137], [137], [137], [137]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 256 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[139], [139], [149], [149], [149], [149], [149], [149], [149], [149], [149], [149], [151], [151], [157], [157], [157], [157], [157], [157], [163], [163], [163], [163], [163]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 281 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[163], [167], [167], [167], [167], [173], [173], [173], [173], [173], [173], [179], [179], [179], [179], [179], [179], [181], [181], [191], [191], [191], [191], [191], [191]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 306 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[191], [191], [191], [191], [193], [193], [197], [197], [197], [197], [199], [199], [211], [211], [211], [211], [211], [211], [211], [211], [211], [211], [211], [211], [223]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 331 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[223], [223], [223], [223], [223], [223], [223], [223], [223], [223], [223], [227], [227], [227], [227], [229], [229], [233], [233], [233], [233], [239], [239], [239], [239]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 356 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[239], [239], [241], [241], [251], [251], [251], [251], [251], [251], [251], [251], [251], [251], [257], [257], [257], [257], [257], [257], [263], [263], [263], [263], [263]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 381 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[263], [269], [269], [269], [269], [269], [269], [271], [271], [277], [277], [277], [277], [277], [277], [281], [281], [281], [281], [283], [283], [293], [293], [293], [293]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 406 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[293], [293], [293], [293], [293], [293], [307], [307], [307], [307], [307], [307], [307], [307], [307], [307], [307], [307], [307], [307], [311], [311], [311], [311], [313]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 431 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[313], [317], [317], [317], [317], [331], [331], [331], [331], [331], [331], [331], [331], [331], [331], [331], [331], [331], [331], [337], [337], [337], [337], [337], [337]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 456 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[347], [347], [347], [347], [347], [347], [347], [347], [347], [347], [349], [349], [353], [353], [353], [353], [359], [359], [359], [359], [359], [359], [367], [367], [367]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 481 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[367], [367], [367], [367], [367], [373], [373], [373], [373], [373], [373], [379], [379], [379], [379], [379], [379], [383], [383], [383], [383], [389], [389], [389], [389]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 506 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 531 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [3], [5], [5]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 556 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[7], [7], [11], [11], [11], [11], [13], [13], [17], [17], [17], [17], [19], [19], [23], [23], [23], [23], [29], [29], [29], [29], [29], [29], [31]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 581 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[31], [37], [37], [37], [37], [37], [37], [41], [41], [41], [41], [43], [43], [47], [47], [47], [47], [53], [53], [53], [53], [53], [53], [59], [59]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 606 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[59], [59], [59], [59], [61], [61], [67], [67], [67], [67], [67], [67], [71], [71], [71], [71], [73], [73], [79], [79], [79], [79], [79], [79], [83]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 631 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[83], [83], [83], [89], [89], [89], [89], [89], [89], [97], [97], [97], [97], [97], [97], [97], [97], [101], [101], [101], [101], [103], [103], [107], [107]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 656 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[107], [107], [109], [109], [113], [113], [113], [113], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [127], [131], [131], [131]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 681 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[131], [137], [137], [137], [137], [137], [137], [139], [139], [149], [149], [149], [149], [149], [149], [149], [149], [149], [149], [151], [151], [157], [157], [157], [157]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 706 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[157], [157], [163], [163], [163], [163], [163], [163], [167], [167], [167], [167], [173], [173], [173], [173], [173], [173], [179], [179], [179], [179], [179], [179], [181]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 731 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[181], [191], [191], [191], [191], [191], [191], [191], [191], [191], [191], [193], [193], [197], [197], [197], [197], [199], [199], [211], [211], [211], [211], [211], [211]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 756 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[211], [211], [211], [211], [211], [211], [223], [223], [223], [223], [223], [223], [223], [223], [223], [223], [223], [223], [227], [227], [227], [227], [229], [229], [233]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 781 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[233], [233], [233], [239], [239], [239], [239], [239], [239], [241], [241], [251], [251], [251], [251], [251], [251], [251], [251], [251], [251], [257], [257], [257], [257]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 806 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[257], [257], [263], [263], [263], [263], [263], [263], [269], [269], [269], [269], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 831 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 856 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [3], [5], [5], [7]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 881 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[7], [11], [11], [11], [11], [13], [13], [17], [17], [17], [17], [19], [19], [23], [23], [23], [23], [29], [29], [29], [29], [29], [29], [31], [31]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 906 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[37], [37], [37], [37], [37], [37], [41], [41], [41], [41], [43], [43], [47], [47], [47], [47], [53], [53], [53], [53], [53], [53], [59], [59], [59]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 931 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[59], [59], [59], [61], [61], [67], [67], [67], [67], [67], [67], [71], [71], [71], [71], [73], [73], [79], [79], [79], [79], [79], [79], [83], [83]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 956 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[83], [83], [89], [89], [89], [89], [89], [89], [97], [97], [97], [97], [97], [97], [97], [97], [101], [101], [101], [101], [103], [103], [107], [107], [107]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 981 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `6 ≤ n ≤ 1005` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 1005) : ∃ x, good n x = true := by
  by_cases c0 : n < 31
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 56
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 81
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 106
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 131
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 156
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 181
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 206
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 231
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 256
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 281
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 306
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 331
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 356
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 381
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 406
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 431
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 456
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 481
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 506
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 531
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 556
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 581
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 606
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 631
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 656
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 681
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 706
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 731
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 756
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 781
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 806
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 831
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 856
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 881
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 906
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 931
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 956
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 981
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a237819Tab

open OMA.Aoeis_a237819Tab in
theorem OMA.solution : OMA.R_oeis_a237819_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
