import OMAReductions.R_oeis_a087243_R1
import Mathlib

-- Step oeis-a087243.R1.H1: hypothesis H1 of reduction oeis-a087243.R1
-- Credit: @prathameshnium. Finite check for 1 ≤ n ≤ 1000.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 1013.

/-! Step oeis-a087243.R1.H1. -/

namespace OMA.Aoeis_a087243Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `33` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 33 2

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
  have hnd := noDiv_sound p 33 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p] => (isPrimeB (p) && (decide (n < p) && isPrimeB (p - n)))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := (!(decide (Even n)) || core n w)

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
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n).Prime := by
  unfold core at h
  split at h
  next p =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2⟩ := h
    exact ⟨p, isPrimeB_sound _ a0, a1, isPrimeB_sound _ a2⟩
  next => exact absurd h Bool.false_ne_true

theorem good_sound (n : ℕ) (w : List ℕ) (hh0 : 0 < n) (hh1 : Even n)
    (h : good n w = true) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n).Prime := by
  simp only [good, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd hh1 (by simpa using h)
  · exact core_sound n w h

/-! One witness for each `n = 1, …, 1000`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[], [5], [], [7], [], [11], [], [11], [], [13], [], [17], [], [17], [], [19], [], [23], [], [23], [], [29], [], [29], []]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 1 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[29], [], [31], [], [37], [], [37], [], [37], [], [41], [], [41], [], [43], [], [47], [], [47], [], [53], [], [53], [], [53]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 26 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[], [59], [], [59], [], [59], [], [61], [], [67], [], [67], [], [67], [], [71], [], [71], [], [73], [], [79], [], [79], []]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 51 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[79], [], [83], [], [83], [], [89], [], [89], [], [89], [], [101], [], [97], [], [97], [], [97], [], [101], [], [101], [], [103]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 76 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[], [107], [], [107], [], [109], [], [113], [], [113], [], [131], [], [127], [], [127], [], [131], [], [127], [], [127], [], [127], []]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 101 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[131], [], [131], [], [137], [], [137], [], [137], [], [139], [], [149], [], [151], [], [149], [], [149], [], [149], [], [151], [], [157]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 126 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[], [157], [], [157], [], [163], [], [163], [], [163], [], [167], [], [167], [], [173], [], [173], [], [173], [], [179], [], [179], []]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 151 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[179], [], [181], [], [191], [], [193], [], [191], [], [191], [], [191], [], [193], [], [197], [], [197], [], [199], [], [211], [], [211]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 176 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[], [233], [], [211], [], [211], [], [211], [], [223], [], [223], [], [227], [], [223], [], [223], [], [223], [], [227], [], [227], []]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 201 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[229], [], [233], [], [233], [], [239], [], [239], [], [239], [], [241], [], [251], [], [271], [], [251], [], [251], [], [251], [], [257]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 226 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[], [257], [], [257], [], [263], [], [263], [], [263], [], [269], [], [269], [], [269], [], [271], [], [277], [], [277], [], [277], []]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 251 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[281], [], [281], [], [283], [], [293], [], [307], [], [293], [], [293], [], [293], [], [311], [], [307], [], [307], [], [311], [], [307]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 276 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[], [307], [], [307], [], [311], [], [311], [], [313], [], [317], [], [317], [], [347], [], [331], [], [331], [], [353], [], [331], []]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 301 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[331], [], [331], [], [337], [], [337], [], [337], [], [347], [], [349], [], [347], [], [347], [], [347], [], [349], [], [353], [], [353]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 326 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[], [359], [], [359], [], [359], [], [389], [], [367], [], [367], [], [367], [], [373], [], [373], [], [373], [], [379], [], [379], []]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 351 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[379], [], [383], [], [383], [], [389], [], [389], [], [389], [], [401], [], [397], [], [397], [], [397], [], [401], [], [401], [], [419]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 376 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[], [409], [], [409], [], [409], [], [419], [], [421], [], [419], [], [419], [], [419], [], [421], [], [431], [], [433], [], [431], []]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 401 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[431], [], [431], [], [433], [], [439], [], [439], [], [439], [], [443], [], [443], [], [449], [], [449], [], [449], [], [461], [], [457]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 426 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[], [457], [], [457], [], [461], [], [461], [], [463], [], [467], [], [467], [], [479], [], [479], [], [487], [], [479], [], [479], []]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 451 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[479], [], [491], [], [487], [], [487], [], [487], [], [491], [], [491], [], [503], [], [499], [], [499], [], [499], [], [503], [], [503]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 476 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[], [509], [], [509], [], [509], [], [521], [], [521], [], [523], [], [521], [], [521], [], [521], [], [523], [], [541], [], [541], []]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 501 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[557], [], [541], [], [541], [], [563], [], [541], [], [541], [], [541], [], [547], [], [547], [], [547], [], [557], [], [571], [], [557]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 526 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[], [557], [], [557], [], [563], [], [563], [], [563], [], [569], [], [569], [], [569], [], [571], [], [577], [], [577], [], [577], []]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 551 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[587], [], [601], [], [587], [], [587], [], [587], [], [593], [], [593], [], [593], [], [599], [], [599], [], [599], [], [601], [], [607]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 576 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[], [607], [], [607], [], [613], [], [613], [], [613], [], [617], [], [617], [], [619], [], [631], [], [631], [], [641], [], [631], []]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 601 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[631], [], [631], [], [641], [], [643], [], [641], [], [641], [], [641], [], [643], [], [647], [], [647], [], [653], [], [653], [], [653]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 626 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[], [659], [], [659], [], [659], [], [661], [], [673], [], [673], [], [677], [], [673], [], [673], [], [673], [], [677], [], [677], []]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 651 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[683], [], [683], [], [683], [], [701], [], [691], [], [691], [], [691], [], [701], [], [709], [], [701], [], [701], [], [701], [], [719]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 676 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[], [709], [], [709], [], [709], [], [719], [], [727], [], [719], [], [719], [], [719], [], [761], [], [727], [], [727], [], [727], []]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 701 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[733], [], [733], [], [733], [], [739], [], [739], [], [739], [], [743], [], [743], [], [761], [], [751], [], [751], [], [751], [], [757]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 726 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[], [757], [], [757], [], [761], [], [761], [], [773], [], [769], [], [769], [], [769], [], [773], [], [773], [], [809], [], [787], []]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 751 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[787], [], [797], [], [787], [], [787], [], [787], [], [797], [], [811], [], [797], [], [797], [], [797], [], [809], [], [809], [], [811]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 776 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[], [809], [], [809], [], [809], [], [811], [], [821], [], [823], [], [821], [], [821], [], [821], [], [823], [], [827], [], [827], []]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 801 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[829], [], [839], [], [853], [], [839], [], [839], [], [839], [], [857], [], [853], [], [853], [], [857], [], [853], [], [853], [], [853]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 826 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[], [857], [], [857], [], [859], [], [863], [], [863], [], [881], [], [877], [], [877], [], [881], [], [877], [], [877], [], [877], []]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 851 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[881], [], [881], [], [883], [], [887], [], [887], [], [929], [], [907], [], [907], [], [911], [], [907], [], [907], [], [911], [], [907]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 876 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[], [907], [], [907], [], [911], [], [911], [], [929], [], [919], [], [919], [], [919], [], [929], [], [937], [], [929], [], [929], []]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 901 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[929], [], [941], [], [937], [], [937], [], [937], [], [941], [], [941], [], [947], [], [947], [], [947], [], [953], [], [953], [], [953]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 926 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[], [971], [], [967], [], [967], [], [971], [], [967], [], [967], [], [967], [], [971], [], [971], [], [977], [], [977], [], [977], []]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 951 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[983], [], [983], [], [983], [], [1013], [], [991], [], [991], [], [991], [], [997], [], [997], [], [997], [], [1009], [], [1009], [], [1013]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 976 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `1 ≤ n ≤ 1000` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1000) : ∃ x, good n x = true := by
  by_cases c0 : n < 26
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 51
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 76
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 101
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 126
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 151
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 176
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 201
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 226
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 251
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 276
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 301
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 326
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 351
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 376
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 401
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 426
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 451
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 476
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 501
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 526
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 551
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 576
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 601
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 626
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 651
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 676
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 701
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 726
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 751
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 776
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 801
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 826
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 851
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 876
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 901
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 926
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 951
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 976
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a087243Tab

open OMA.Aoeis_a087243Tab in
theorem OMA.solution : OMA.R_oeis_a087243_R1.H1 := by
  intro n hh0 hh1 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact good_sound n w hh0 hh1 hw
