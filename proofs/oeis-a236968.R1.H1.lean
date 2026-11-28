import OMAReductions.R_oeis_a236968_R1
import Mathlib

-- Step oeis-a236968.R1.H1: hypothesis H1 of reduction oeis-a236968.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 1001.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 1951.

/-! Step oeis-a236968.R1.H1. -/

namespace OMA.Aoeis_a236968Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `46` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 46 2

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
  have hnd := noDiv_sound p 46 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k, m] => (decide (0 < k) && (decide (0 < m) && (decide (k + m = n) && (isPrimeB (6 * k - 1) && (isPrimeB (6 * k + 1) && isPrimeB (k + Nat.totient m))))))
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  unfold core at h
  split at h
  next k m =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
    exact ⟨k, m, a0, a1, a2, isPrimeB_sound _ a3, isPrimeB_sound _ a4, isPrimeB_sound _ a5⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 2, …, 1001`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 10], [1, 11], [1, 12], [1, 13], [1, 14], [7, 9], [7, 10], [1, 17], [1, 18], [1, 19], [5, 16], [1, 21], [1, 22], [1, 23], [3, 22], [5, 21]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 2 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[1, 26], [1, 27], [1, 28], [1, 29], [5, 26], [1, 31], [1, 32], [25, 9], [1, 34], [3, 33], [1, 36], [1, 37], [1, 38], [5, 35], [1, 40], [1, 41], [1, 42], [1, 43], [17, 28], [7, 39], [1, 46], [1, 47], [1, 48], [1, 49], [3, 48]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 27 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[7, 45], [3, 50], [1, 53], [1, 54], [1, 55], [5, 52], [1, 57], [1, 58], [1, 59], [1, 60], [1, 61], [1, 62], [1, 63], [25, 40], [17, 49], [7, 60], [1, 67], [3, 66], [5, 65], [25, 46], [1, 71], [5, 68], [1, 73], [1, 74], [1, 75]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 52 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[1, 76], [1, 77], [5, 74], [1, 79], [5, 76], [7, 75], [1, 82], [1, 83], [3, 82], [5, 81], [1, 86], [3, 85], [1, 88], [1, 89], [3, 88], [1, 91], [17, 76], [1, 93], [1, 94], [1, 95], [7, 90], [1, 97], [1, 98], [1, 99], [1, 100]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 77 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[1, 101], [3, 100], [1, 103], [45, 60], [7, 99], [1, 106], [1, 107], [1, 108], [1, 109], [1, 110], [1, 111], [3, 110], [1, 113], [1, 114], [1, 115], [5, 112], [1, 117], [1, 118], [1, 119], [3, 118], [23, 99], [1, 122], [3, 121], [1, 124], [1, 125]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 102 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[1, 126], [1, 127], [7, 122], [25, 105], [3, 128], [1, 131], [1, 132], [1, 133], [1, 134], [1, 135], [23, 114], [1, 137], [3, 136], [1, 139], [3, 138], [7, 135], [1, 142], [95, 49], [3, 142], [1, 145], [1, 146], [103, 45], [1, 148], [1, 149], [1, 150]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 127 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[1, 151], [1, 152], [1, 153], [1, 154], [23, 133], [7, 150], [1, 157], [1, 158], [7, 153], [5, 156], [3, 159], [3, 160], [1, 163], [17, 148], [5, 161], [1, 166], [1, 167], [7, 162], [1, 169], [25, 146], [1, 171], [3, 170], [1, 173], [33, 142], [5, 171]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 152 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[3, 174], [17, 161], [1, 178], [1, 179], [17, 164], [1, 181], [1, 182], [103, 81], [1, 184], [17, 169], [1, 186], [23, 165], [7, 182], [1, 189], [1, 190], [1, 191], [5, 188], [1, 193], [1, 194], [1, 195], [7, 190], [1, 197], [1, 198], [1, 199], [5, 196]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 177 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[7, 195], [1, 202], [45, 159], [3, 202], [5, 201], [1, 206], [3, 205], [1, 208], [1, 209], [5, 206], [1, 211], [5, 208], [7, 207], [1, 214], [147, 69], [1, 216], [1, 217], [1, 218], [5, 215], [7, 214], [1, 221], [1, 222], [1, 223], [1, 224], [5, 221]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 202 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[1, 226], [1, 227], [1, 228], [1, 229], [1, 230], [7, 225], [1, 232], [1, 233], [1, 234], [23, 213], [17, 220], [1, 237], [1, 238], [1, 239], [7, 234], [1, 241], [3, 240], [1, 243], [3, 242], [33, 213], [7, 240], [5, 243], [3, 246], [5, 245], [1, 250]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 227 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[1, 251], [1, 252], [7, 247], [1, 254], [3, 253], [7, 250], [1, 257], [3, 256], [7, 253], [1, 260], [25, 237], [1, 262], [1, 263], [5, 260], [5, 261], [1, 266], [3, 265], [7, 262], [1, 269], [1, 270], [1, 271], [5, 268], [103, 171], [1, 274], [17, 259]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 252 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[1, 276], [1, 277], [1, 278], [1, 279], [1, 280], [1, 281], [25, 258], [1, 283], [5, 280], [25, 261], [5, 282], [1, 287], [1, 288], [5, 285], [1, 290], [1, 291], [5, 288], [1, 293], [7, 288], [1, 295], [5, 292], [1, 297], [1, 298], [45, 255], [3, 298]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 277 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[7, 295], [1, 302], [5, 299], [17, 288], [1, 305], [1, 306], [1, 307], [5, 304], [23, 287], [5, 306], [1, 311], [1, 312], [1, 313], [1, 314], [7, 309], [1, 316], [1, 317], [7, 312], [1, 319], [3, 318], [3, 319], [3, 320], [77, 247], [1, 324], [1, 325]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 302 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[1, 326], [5, 323], [5, 324], [1, 329], [3, 328], [1, 331], [3, 330], [5, 329], [1, 334], [7, 329], [1, 336], [1, 337], [1, 338], [5, 335], [5, 336], [3, 339], [1, 342], [5, 339], [7, 338], [17, 329], [1, 346], [1, 347], [1, 348], [1, 349], [33, 318]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 327 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[17, 335], [7, 346], [1, 353], [3, 352], [1, 355], [7, 350], [1, 357], [1, 358], [1, 359], [1, 360], [5, 357], [1, 362], [7, 357], [5, 360], [3, 363], [7, 360], [1, 367], [5, 364], [1, 369], [3, 368], [1, 371], [5, 368], [1, 373], [5, 370], [5, 371]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 352 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[3, 374], [1, 377], [1, 378], [1, 379], [7, 374], [47, 335], [1, 382], [1, 383], [3, 382], [1, 385], [1, 386], [23, 365], [1, 388], [1, 389], [1, 390], [1, 391], [5, 388], [17, 377], [1, 394], [1, 395], [3, 394], [1, 397], [1, 398], [5, 395], [23, 378]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 377 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[1, 401], [3, 400], [17, 387], [87, 318], [7, 399], [5, 402], [23, 385], [7, 402], [1, 409], [3, 408], [7, 405], [3, 410], [1, 413], [23, 392], [5, 411], [1, 416], [1, 417], [1, 418], [1, 419], [1, 420], [1, 421], [1, 422], [1, 423], [5, 420], [23, 403]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 402 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[3, 424], [5, 423], [23, 406], [1, 429], [17, 414], [1, 431], [33, 400], [1, 433], [1, 434], [45, 391], [5, 432], [1, 437], [7, 432], [1, 439], [137, 304], [5, 437], [1, 442], [1, 443], [7, 438], [1, 445], [1, 446], [77, 371], [1, 448], [1, 449], [5, 446]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 427 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[1, 451], [5, 448], [217, 237], [1, 454], [45, 411], [3, 454], [1, 457], [1, 458], [5, 455], [5, 456], [1, 461], [3, 460], [1, 463], [5, 460], [1, 465], [1, 466], [1, 467], [5, 464], [1, 469], [107, 364], [1, 471], [1, 472], [1, 473], [1, 474], [5, 471]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 452 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[1, 476], [1, 477], [1, 478], [1, 479], [3, 478], [1, 481], [1, 482], [25, 459], [33, 452], [325, 161], [1, 486], [1, 487], [1, 488], [5, 485], [5, 486], [1, 491], [47, 446], [1, 493], [3, 492], [1, 495], [1, 496], [1, 497], [7, 492], [1, 499], [3, 498]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 477 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[17, 485], [1, 502], [1, 503], [17, 488], [1, 505], [47, 460], [1, 507], [3, 506], [1, 509], [7, 504], [1, 511], [1, 512], [25, 489], [1, 514], [1, 515], [23, 494], [1, 517], [7, 512], [3, 517], [1, 520], [1, 521], [23, 500], [1, 523], [5, 520], [1, 525]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 502 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[1, 526], [17, 511], [107, 422], [47, 483], [3, 528], [1, 531], [3, 530], [7, 527], [7, 528], [5, 531], [3, 534], [23, 515], [1, 538], [1, 539], [3, 538], [1, 541], [1, 542], [47, 497], [1, 544], [1, 545], [7, 540], [1, 547], [7, 542], [7, 543], [5, 546]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 527 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[7, 545], [5, 548], [17, 537], [1, 554], [5, 551], [1, 556], [1, 557], [1, 558], [5, 555], [1, 560], [17, 545], [1, 562], [1, 563], [3, 562], [1, 565], [1, 566], [17, 551], [1, 568], [1, 569], [3, 568], [1, 571], [1, 572], [7, 567], [1, 574], [3, 573]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 552 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[1, 576], [1, 577], [47, 532], [25, 555], [5, 576], [45, 537], [1, 582], [1, 583], [5, 580], [3, 583], [1, 586], [1, 587], [5, 584], [1, 589], [1, 590], [17, 575], [5, 588], [1, 593], [1, 594], [5, 591], [5, 592], [1, 597], [47, 552], [1, 599], [33, 568]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 577 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[1, 601], [3, 600], [1, 603], [7, 598], [17, 589], [5, 602], [1, 607], [25, 584], [1, 609], [1, 610], [17, 595], [1, 612], [1, 613], [1, 614], [5, 611], [1, 616], [1, 617], [5, 614], [1, 619], [1, 620], [1, 621], [1, 622], [87, 537], [1, 624], [5, 621]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 602 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[1, 626], [3, 625], [1, 628], [1, 629], [5, 626], [1, 631], [1, 632], [1, 633], [1, 634], [25, 611], [5, 632], [47, 591], [1, 638], [1, 639], [1, 640], [1, 641], [23, 620], [1, 643], [47, 598], [1, 645], [7, 640], [1, 647], [5, 644], [23, 627], [1, 650]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 627 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[17, 635], [23, 630], [1, 653], [7, 648], [1, 655], [25, 632], [1, 657], [1, 658], [1, 659], [7, 654], [1, 661], [1, 662], [7, 657], [7, 658], [1, 665], [3, 664], [1, 667], [7, 662], [3, 667], [17, 654], [1, 671], [1, 672], [1, 673], [1, 674], [95, 581]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 652 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[1, 676], [1, 677], [7, 672], [1, 679], [1, 680], [7, 675], [5, 678], [1, 683], [17, 668], [5, 681], [7, 680], [1, 687], [1, 688], [25, 665], [7, 684], [1, 691], [3, 690], [7, 687], [1, 694], [7, 689], [3, 694], [1, 697], [1, 698], [3, 697], [1, 700]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 677 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[1, 701], [5, 698], [7, 697], [17, 688], [17, 689], [1, 706], [1, 707], [1, 708], [1, 709], [1, 710], [17, 695], [1, 712], [1, 713], [1, 714], [23, 693], [17, 700], [33, 685], [1, 718], [1, 719], [1, 720], [1, 721], [23, 700], [17, 707], [5, 720], [5, 721]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 702 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[5, 722], [1, 727], [3, 726], [1, 729], [7, 724], [1, 731], [1, 732], [1, 733], [1, 734], [1, 735], [1, 736], [1, 737], [1, 738], [1, 739], [7, 734], [1, 741], [1, 742], [1, 743], [1, 744], [1, 745], [1, 746], [7, 741], [17, 732], [33, 717], [17, 734]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 727 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[1, 751], [7, 746], [5, 749], [1, 754], [1, 755], [5, 752], [1, 757], [1, 758], [23, 737], [17, 744], [1, 761], [5, 758], [17, 747], [5, 760], [17, 749], [1, 766], [5, 763], [1, 768], [1, 769], [1, 770], [5, 767], [7, 766], [1, 773], [7, 768], [1, 775]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 752 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[5, 772], [1, 777], [1, 778], [143, 637], [1, 780], [1, 781], [1, 782], [7, 777], [1, 784], [7, 779], [7, 780], [1, 787], [3, 786], [23, 767], [1, 790], [1, 791], [1, 792], [17, 777], [1, 794], [5, 791], [1, 796], [1, 797], [5, 794], [5, 795], [5, 796]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 777 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[3, 799], [1, 802], [87, 717], [7, 798], [7, 799], [23, 784], [23, 785], [1, 808], [1, 809], [7, 804], [1, 811], [1, 812], [1, 813], [17, 798], [23, 793], [1, 816], [1, 817], [1, 818], [1, 819], [7, 814], [1, 821], [7, 816], [1, 823], [1, 824], [1, 825]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 802 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[1, 826], [1, 827], [17, 812], [1, 829], [5, 826], [33, 799], [3, 830], [1, 833], [1, 834], [5, 831], [5, 832], [1, 837], [1, 838], [1, 839], [1, 840], [47, 795], [1, 842], [7, 837], [1, 844], [3, 843], [1, 846], [1, 847], [17, 832], [137, 713], [3, 848]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 827 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[7, 845], [1, 852], [1, 853], [3, 852], [1, 855], [25, 832], [1, 857], [1, 858], [1, 859], [1, 860], [7, 855], [1, 862], [1, 863], [3, 862], [47, 819], [1, 866], [3, 865], [5, 864], [3, 867], [23, 848], [17, 855], [1, 872], [1, 873], [1, 874], [1, 875]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 852 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[17, 860], [1, 877], [1, 878], [25, 855], [5, 876], [1, 881], [5, 878], [1, 883], [33, 852], [17, 869], [1, 886], [1, 887], [5, 884], [1, 889], [1, 890], [1, 891], [5, 888], [1, 893], [33, 862], [17, 879], [5, 892], [7, 891], [1, 898], [33, 867], [1, 900]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 877 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[7, 895], [1, 902], [103, 801], [1, 904], [17, 889], [25, 882], [1, 907], [17, 892], [1, 909], [17, 894], [1, 911], [5, 908], [1, 913], [1, 914], [3, 913], [1, 916], [25, 893], [5, 914], [1, 919], [1, 920], [1, 921], [1, 922], [7, 917], [1, 924], [5, 921]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 902 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[1, 926], [1, 927], [1, 928], [1, 929], [1, 930], [1, 931], [23, 910], [7, 927], [1, 934], [1, 935], [23, 914], [1, 937], [1, 938], [17, 923], [5, 936], [1, 941], [1, 942], [1, 943], [5, 940], [1, 945], [1, 946], [1, 947], [1, 948], [7, 943], [25, 926]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 927 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[7, 945], [5, 948], [1, 953], [1, 954], [1, 955], [5, 952], [177, 781], [1, 958], [3, 957], [1, 960], [17, 945], [1, 962], [5, 959], [45, 920], [1, 965], [7, 960], [1, 967], [7, 962], [1, 969], [3, 968], [1, 971], [7, 966], [1, 973], [1, 974], [107, 869]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 952 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[25, 952], [1, 977], [5, 974], [1, 979], [1, 980], [3, 979], [1, 982], [1, 983], [7, 978], [5, 981], [1, 986], [3, 985], [1, 988], [33, 957], [1, 990], [1, 991], [47, 946], [1, 993], [1, 994], [45, 951], [17, 980], [1, 997], [1, 998], [5, 995], [1, 1000]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 977 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `2 ≤ n ≤ 1001` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 1001) : ∃ x, good n x = true := by
  by_cases c0 : n < 27
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 52
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 77
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 102
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 127
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 152
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 177
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 202
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 227
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 252
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 277
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 302
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 327
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 352
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 377
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 402
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 427
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 452
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 477
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 502
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 527
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 552
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 577
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 602
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 627
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 652
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 677
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 702
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 727
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 752
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 777
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 802
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 827
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 852
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 877
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 902
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 927
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 952
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 977
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a236968Tab

open OMA.Aoeis_a236968Tab in
theorem OMA.solution : OMA.R_oeis_a236968_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
