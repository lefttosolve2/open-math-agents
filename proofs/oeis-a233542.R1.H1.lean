import OMAReductions.R_oeis_a233542_R1
import Mathlib

-- Step oeis-a233542.R1.H1: hypothesis H1 of reduction oeis-a233542.R1
-- Credit: @prathameshnium. Finite check for 6 ≤ n ≤ 1005.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 75679.

/-! Step oeis-a233542.R1.H1. -/

namespace OMA.Aoeis_a233542Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `277` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 277 2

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
  have hnd := noDiv_sound p 277 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k, m] => (decide (0 < k) && (decide (0 < m) && (decide (n = k ^ 2 + m) && isPrimeB (Nat.totient (k ^ 2) * Nat.totient m - 1))))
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  unfold core at h
  split at h
  next k m =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3⟩ := h
    exact ⟨k, m, a0, a1, a2, isPrimeB_sound _ a3⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 6, …, 1005`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[1, 5], [2, 3], [1, 7], [1, 8], [1, 9], [1, 10], [2, 8], [1, 12], [1, 13], [1, 14], [1, 15], [1, 16], [2, 14], [1, 18], [1, 19], [1, 20], [1, 21], [4, 7], [3, 15], [1, 24], [1, 25], [1, 26], [1, 27], [1, 28], [2, 26]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 6 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[1, 30], [1, 31], [3, 24], [1, 33], [2, 31], [1, 35], [1, 36], [2, 34], [1, 38], [1, 39], [2, 37], [6, 6], [1, 42], [1, 43], [1, 44], [1, 45], [2, 43], [4, 32], [2, 45], [1, 49], [1, 50], [1, 51], [1, 52], [6, 18], [1, 54]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 31 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[2, 52], [1, 56], [3, 49], [2, 55], [2, 56], [2, 57], [1, 61], [1, 62], [2, 60], [1, 64], [1, 65], [1, 66], [3, 59], [1, 68], [1, 69], [1, 70], [4, 56], [1, 72], [1, 73], [2, 71], [2, 72], [3, 68], [1, 77], [1, 78], [2, 76]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 56 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[1, 80], [1, 81], [9, 2], [3, 75], [1, 84], [2, 82], [1, 86], [2, 84], [2, 85], [2, 86], [1, 90], [1, 91], [1, 92], [1, 93], [3, 86], [1, 95], [1, 96], [5, 73], [1, 98], [1, 99], [2, 97], [2, 98], [1, 102], [1, 103], [1, 104]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 81 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[1, 105], [3, 98], [3, 99], [3, 100], [1, 109], [2, 107], [1, 111], [1, 112], [2, 110], [3, 106], [5, 91], [2, 113], [1, 117], [3, 110], [3, 111], [1, 120], [1, 121], [1, 122], [1, 123], [1, 124], [3, 117], [3, 118], [4, 112], [2, 125], [1, 129]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 106 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[1, 130], [2, 128], [2, 129], [1, 133], [6, 99], [1, 135], [3, 128], [2, 134], [1, 138], [1, 139], [1, 140], [3, 133], [7, 94], [3, 135], [1, 144], [2, 142], [1, 146], [1, 147], [1, 148], [5, 125], [2, 147], [1, 151], [1, 152], [2, 150], [1, 154]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 131 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[3, 147], [1, 156], [3, 149], [2, 155], [1, 159], [2, 157], [1, 161], [1, 162], [2, 160], [1, 164], [1, 165], [3, 158], [5, 143], [1, 168], [2, 166], [2, 167], [1, 171], [1, 172], [2, 170], [3, 166], [2, 172], [1, 176], [4, 162], [2, 175], [3, 171]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 156 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[1, 180], [1, 181], [1, 182], [3, 175], [2, 181], [6, 150], [1, 186], [6, 152], [6, 153], [1, 189], [1, 190], [3, 183], [6, 157], [1, 193], [2, 191], [2, 192], [1, 196], [2, 194], [1, 198], [1, 199], [1, 200], [1, 201], [4, 187], [1, 203], [2, 201]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 181 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[2, 202], [1, 206], [1, 207], [3, 200], [1, 209], [1, 210], [2, 208], [1, 212], [1, 213], [2, 211], [1, 215], [1, 216], [1, 217], [1, 218], [3, 211], [1, 220], [1, 221], [1, 222], [6, 188], [2, 221], [4, 210], [2, 223], [2, 224], [1, 228], [1, 229]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 206 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[3, 222], [7, 183], [4, 217], [3, 225], [1, 234], [2, 232], [2, 233], [3, 229], [2, 235], [3, 231], [2, 237], [1, 241], [1, 242], [2, 240], [2, 241], [1, 245], [1, 246], [2, 244], [3, 240], [1, 249], [2, 247], [2, 248], [1, 252], [2, 250], [2, 251]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 231 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[1, 255], [1, 256], [2, 254], [1, 258], [3, 251], [3, 252], [1, 261], [2, 259], [2, 260], [1, 264], [5, 241], [1, 266], [7, 219], [1, 268], [5, 245], [1, 270], [1, 271], [1, 272], [6, 238], [3, 266], [1, 275], [5, 252], [2, 274], [1, 278], [1, 279]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 256 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[4, 265], [3, 273], [2, 279], [1, 283], [1, 284], [5, 261], [2, 283], [1, 287], [4, 273], [1, 289], [2, 287], [1, 291], [3, 284], [2, 290], [1, 294], [3, 287], [4, 281], [1, 297], [2, 295], [1, 299], [1, 300], [1, 301], [1, 302], [1, 303], [2, 301]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 281 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[1, 305], [3, 298], [3, 299], [2, 305], [2, 306], [5, 286], [2, 308], [3, 304], [1, 313], [2, 311], [2, 312], [3, 308], [2, 314], [1, 318], [2, 316], [1, 320], [1, 321], [1, 322], [3, 315], [1, 324], [1, 325], [5, 302], [7, 279], [2, 325], [5, 305]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 306 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[1, 330], [9, 251], [1, 332], [3, 325], [2, 331], [1, 335], [2, 333], [2, 334], [3, 330], [1, 339], [1, 340], [2, 338], [1, 342], [1, 343], [1, 344], [6, 310], [2, 343], [6, 312], [7, 300], [1, 349], [2, 347], [2, 348], [4, 337], [2, 350], [2, 351]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 331 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[5, 331], [4, 341], [1, 357], [3, 350], [5, 335], [2, 357], [3, 353], [1, 362], [2, 360], [2, 361], [2, 362], [2, 363], [4, 352], [5, 344], [1, 369], [4, 355], [1, 371], [2, 369], [4, 358], [3, 366], [1, 375], [2, 373], [3, 369], [1, 378], [2, 376]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 356 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[3, 372], [1, 381], [4, 367], [5, 359], [1, 384], [1, 385], [1, 386], [1, 387], [1, 388], [2, 386], [2, 387], [2, 388], [1, 392], [2, 390], [3, 386], [1, 395], [3, 388], [12, 254], [1, 398], [2, 396], [7, 352], [3, 393], [1, 402], [1, 403], [1, 404]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 381 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[2, 402], [1, 406], [1, 407], [1, 408], [3, 401], [2, 407], [1, 411], [4, 397], [1, 413], [1, 414], [4, 400], [1, 416], [2, 414], [1, 418], [2, 416], [3, 412], [1, 421], [4, 407], [2, 420], [2, 421], [2, 422], [1, 426], [1, 427], [1, 428], [1, 429]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 406 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[1, 430], [6, 396], [2, 429], [1, 433], [1, 434], [1, 435], [2, 433], [2, 434], [4, 423], [2, 436], [3, 432], [1, 441], [1, 442], [7, 395], [2, 441], [2, 442], [2, 443], [4, 432], [1, 448], [2, 446], [3, 442], [2, 448], [1, 452], [2, 450], [5, 430]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 431 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[4, 440], [2, 453], [3, 449], [1, 458], [3, 451], [2, 457], [5, 437], [5, 438], [1, 463], [1, 464], [1, 465], [3, 458], [5, 443], [2, 465], [2, 466], [3, 462], [1, 471], [6, 437], [1, 473], [5, 450], [1, 475], [1, 476], [1, 477], [2, 475], [2, 476]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 456 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[1, 480], [1, 481], [1, 482], [1, 483], [2, 481], [1, 485], [3, 478], [2, 484], [1, 488], [3, 481], [1, 490], [2, 488], [2, 489], [5, 469], [3, 486], [1, 495], [1, 496], [1, 497], [1, 498], [2, 496], [1, 500], [1, 501], [5, 478], [3, 495], [3, 496]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 481 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[2, 502], [3, 498], [1, 507], [1, 508], [2, 506], [1, 510], [1, 511], [3, 504], [3, 505], [2, 511], [3, 507], [1, 516], [4, 502], [6, 483], [3, 511], [1, 520], [2, 518], [1, 522], [1, 523], [2, 521], [1, 525], [5, 502], [1, 527], [2, 525], [2, 526]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 506 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[6, 495], [1, 531], [3, 524], [1, 533], [3, 526], [2, 532], [1, 536], [6, 502], [5, 514], [1, 539], [5, 516], [3, 533], [1, 542], [1, 543], [3, 536], [1, 545], [2, 543], [8, 484], [1, 548], [1, 549], [1, 550], [1, 551], [2, 549], [1, 553], [3, 546]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 531 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[4, 540], [12, 413], [8, 494], [1, 558], [1, 559], [1, 560], [2, 558], [9, 482], [2, 560], [4, 549], [5, 541], [1, 566], [2, 564], [3, 560], [2, 566], [2, 567], [1, 571], [1, 572], [1, 573], [1, 574], [1, 575], [1, 576], [2, 574], [1, 578], [1, 579]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 556 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[1, 580], [1, 581], [1, 582], [4, 568], [2, 581], [2, 582], [2, 583], [5, 563], [1, 588], [7, 541], [2, 587], [3, 583], [12, 449], [2, 590], [1, 594], [1, 595], [5, 572], [2, 594], [1, 598], [3, 591], [14, 405], [1, 601], [1, 602], [6, 568], [12, 461]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 581 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[1, 605], [1, 606], [2, 604], [11, 488], [4, 594], [1, 610], [5, 587], [1, 612], [2, 610], [2, 611], [2, 612], [1, 616], [5, 593], [3, 610], [1, 619], [1, 620], [3, 613], [5, 598], [2, 620], [1, 624], [1, 625], [1, 626], [1, 627], [1, 628], [4, 614]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 606 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[2, 627], [3, 623], [1, 632], [1, 633], [2, 631], [1, 635], [2, 633], [1, 637], [3, 630], [1, 639], [3, 632], [6, 606], [1, 642], [1, 643], [1, 644], [3, 637], [2, 643], [5, 623], [4, 633], [6, 614], [1, 650], [1, 651], [3, 644], [2, 650], [2, 651]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 631 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[2, 652], [2, 653], [1, 657], [2, 655], [4, 644], [2, 657], [1, 661], [4, 647], [1, 663], [2, 661], [1, 665], [4, 651], [3, 659], [1, 668], [1, 669], [1, 670], [1, 671], [1, 672], [3, 665], [5, 650], [1, 675], [1, 676], [3, 669], [1, 678], [5, 655]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 656 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[3, 672], [13, 513], [2, 679], [5, 659], [3, 676], [2, 682], [1, 686], [2, 684], [2, 685], [2, 686], [2, 687], [3, 683], [4, 677], [1, 693], [5, 670], [10, 596], [1, 696], [2, 694], [1, 698], [1, 699], [1, 700], [4, 686], [15, 478], [1, 703], [2, 701]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 681 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[1, 705], [3, 698], [1, 707], [3, 700], [4, 694], [5, 686], [1, 711], [4, 697], [1, 713], [1, 714], [1, 715], [2, 713], [2, 714], [7, 670], [6, 684], [1, 720], [5, 697], [3, 714], [1, 723], [1, 724], [2, 722], [9, 646], [2, 724], [3, 720], [2, 726]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 706 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[2, 727], [3, 723], [1, 732], [3, 725], [3, 726], [2, 732], [5, 712], [1, 737], [1, 738], [4, 724], [2, 737], [1, 741], [1, 742], [8, 680], [1, 744], [5, 721], [2, 743], [1, 747], [6, 713], [2, 746], [1, 750], [3, 743], [1, 752], [1, 753], [2, 751]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 731 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[1, 755], [5, 732], [5, 733], [12, 615], [1, 759], [2, 757], [3, 753], [1, 762], [1, 763], [1, 764], [1, 765], [3, 758], [6, 732], [5, 744], [4, 754], [1, 770], [5, 747], [1, 772], [2, 770], [1, 774], [1, 775], [1, 776], [1, 777], [3, 770], [1, 779]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 756 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[1, 780], [6, 746], [2, 779], [1, 783], [2, 781], [3, 777], [5, 762], [5, 763], [3, 780], [1, 789], [1, 790], [3, 783], [1, 792], [1, 793], [3, 786], [2, 792], [2, 793], [5, 773], [3, 790], [4, 784], [3, 792], [2, 798], [2, 799], [1, 803], [1, 804]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 781 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[5, 781], [1, 806], [5, 783], [5, 784], [2, 806], [3, 802], [1, 811], [3, 804], [2, 810], [1, 814], [1, 815], [3, 808], [2, 814], [5, 794], [1, 819], [2, 817], [4, 806], [1, 822], [1, 823], [6, 789], [5, 801], [1, 826], [3, 819], [1, 828], [1, 829]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 806 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[7, 782], [3, 823], [1, 832], [3, 825], [2, 831], [14, 640], [1, 836], [3, 829], [2, 835], [2, 836], [1, 840], [1, 841], [1, 842], [2, 840], [1, 844], [2, 842], [6, 811], [1, 847], [3, 840], [1, 849], [2, 847], [3, 843], [5, 828], [4, 838], [1, 854]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 831 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[1, 855], [6, 821], [2, 854], [1, 858], [1, 859], [6, 825], [1, 861], [4, 847], [3, 855], [3, 856], [2, 862], [1, 866], [3, 859], [1, 868], [2, 866], [1, 870], [2, 868], [1, 872], [3, 865], [2, 871], [1, 875], [2, 873], [3, 869], [6, 843], [3, 871]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 856 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[3, 872], [12, 738], [1, 882], [1, 883], [1, 884], [1, 885], [5, 862], [5, 863], [6, 853], [2, 886], [3, 882], [6, 856], [1, 892], [1, 893], [12, 751], [2, 892], [1, 896], [5, 873], [2, 895], [1, 899], [1, 900], [3, 893], [15, 678], [1, 903], [2, 901]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 881 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[1, 905], [3, 898], [3, 899], [2, 905], [1, 909], [2, 907], [3, 903], [3, 904], [4, 898], [4, 899], [1, 915], [3, 908], [2, 914], [9, 838], [2, 916], [2, 917], [3, 913], [4, 907], [1, 923], [1, 924], [1, 925], [1, 926], [2, 924], [2, 925], [3, 921]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 906 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[1, 930], [3, 923], [1, 932], [1, 933], [2, 931], [3, 927], [3, 928], [6, 902], [2, 935], [7, 891], [1, 940], [3, 933], [1, 942], [4, 928], [1, 944], [1, 945], [1, 946], [7, 899], [1, 948], [1, 949], [1, 950], [1, 951], [1, 952], [2, 950], [1, 954]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 931 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[8, 892], [3, 948], [6, 922], [4, 943], [5, 935], [15, 736], [1, 961], [1, 962], [5, 939], [1, 964], [2, 962], [1, 966], [5, 943], [1, 968], [6, 934], [1, 970], [5, 947], [2, 969], [1, 973], [3, 966], [1, 975], [1, 976], [2, 974], [4, 963], [5, 955]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 956 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[2, 977], [1, 981], [2, 979], [3, 975], [3, 976], [11, 865], [4, 971], [3, 979], [1, 988], [5, 965], [1, 990], [2, 988], [1, 992], [1, 993], [1, 994], [4, 980], [2, 993], [2, 994], [2, 995], [1, 999], [3, 992], [1, 1001], [1, 1002], [3, 995], [1, 1004]]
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

end OMA.Aoeis_a233542Tab

open OMA.Aoeis_a233542Tab in
theorem OMA.solution : OMA.R_oeis_a233542_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
