import OMAReductions.R_oeis_a076768_R1

-- Step oeis-a076768.R1.H2: hypothesis H2 of reduction oeis-a076768.R1. Credit: @vadimloginov
-- Finite check for every n <= 10^6 except 216: n is triangular or a triangular number plus a prime.
-- The Lean kernel scans all n in blocks (decide +kernel). For each n with T(k) <= n < T(k+1) it tries
-- n - T(k), n - T(k-1), ... until one is prime. Primality below 1369 is read from a bit table that is
-- itself checked by trial division; above it, x is prime iff gcd(x, 1000!) = 1 (valid for x < 1001^2).

namespace OMA.A076768Scan

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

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

/-- Trial division. -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 40 2

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 40 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- Bit `x` is set iff `x < 1369` is prime. -/
def msk : ℕ := 3271428669324304458719926844956397109091508299558326578281840063733054157562222331796728904428428861729902995153255708993609584113238888567637770295124004905446106075896376954240409834316673085080119426768787884444880064232777926780050722692073778484310392327309441786499121277996222919590762344151164284999472621855061707195477504113823000080779641207129948211733494667232246525278464820120856577933929762924716

def bitM (x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight msk x) 1) 1

/-- `mskOk m x`: every set bit `y` of `msk` with `x ≤ y < x + m` passes trial division. -/
def mskOk : ℕ → ℕ → Bool
  | 0, _ => true
  | m + 1, x => (!bitM x || isPrimeB x) && mskOk m (x + 1)

theorem mskOk_sound : ∀ m x, mskOk m x = true → ∀ y, x ≤ y → y < x + m → bitM y = true → y.Prime := by
  intro m
  induction m with
  | zero => intro x _ y h1 h2; omega
  | succ m ih =>
    intro x h y h1 h2 hb
    simp only [mskOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      rcases h.1 with h4 | h4
      · rw [h4] at hb; exact absurd hb Bool.false_ne_true
      · exact isPrimeB_sound _ h4
    · exact ih (x + 1) h.2 y (by omega) (by omega) hb

theorem mskOk_all : mskOk 1369 0 = true := by decide +kernel

/-- `1000!`. -/
def fct : ℕ := 402387260077093773543702433923003985719374864210714632543799910429938512398629020592044208486969404800479988610197196058631666872994808558901323829669944590997424504087073759918823627727188732519779505950995276120874975462497043601418278094646496291056393887437886487337119181045825783647849977012476632889835955735432513185323958463075557409114262417474349347553428646576611667797396668820291207379143853719588249808126867838374559731746136085379534524221586593201928090878297308431392844403281231558611036976801357304216168747609675871348312025478589320767169132448426236131412508780208000261683151027341827977704784635868170164365024153691398281264810213092761244896359928705114964975419909342221566832572080821333186116811553615836546984046708975602900950537616475847728421889679646244945160765353408198901385442487984959953319101723355556602139450399736280750137837615307127761926849034352625200015888535147331611702103968175921510907788019393178114194545257223865541461062892187960223838971476088506276862967146674697562911234082439208160153780889893964518263243671616762179168909779911903754031274622289988005195444414282012187361745992642956581746628302955570299024324153181617210465832036786906117260158783520751516284225540265170483304226143974286933061690897968482590125458327168226458066526769958652682272807075781391858178889652208164348344825993266043367660176999612831860788386150279465955131156552036093988180612138558600301435694527224206344631797460594682573103790084024432438465657245014402821885252470935190620929023136493273497565513958720559654228749774011413346962715422845862377387538230483865688976461927383814900140767310446640259899490222221765904339901886018566526485061799702356193897017860040811889729918311021171229845901641921068884387121855646124960798722908519296819372388642614839657382291123125024186649353143970137428531926649875337218940694281434118520158014123344828015051399694290153483077644569099073152433278288269864602789864321139083506217095002597389863554277196742822248757586765752344220207573630569498825087968928162753848863396909959826280956121450994871701244516461260379029309120889086942028510640182154399457156805941872748998094254742173582401063677404595741785160829230135358081840096996372524230560855903700624271243416909004153690105933983835777939410970027753472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem fct_eq : Nat.factorial 1000 = fct := by decide +kernel

/-- Primality test for numbers below `1001 ^ 2`: a table below `1369`, one gcd with `1000!` above. -/
def isP (x : ℕ) : Bool :=
  bif Nat.blt x 1369 then bitM x else Nat.beq (Nat.gcd x fct) 1

theorem isP_sound (x : ℕ) (hx : x < 1002001) (h : isP x = true) : x.Prime := by
  unfold isP at h
  by_cases hs : Nat.blt x 1369 = true
  · rw [hs, cond_true] at h
    rw [Nat.blt_eq] at hs
    exact mskOk_sound 1369 0 mskOk_all x (Nat.zero_le _) (by omega) h
  · have hf : Nat.blt x 1369 = false := Bool.eq_false_iff.mpr hs
    rw [hf, cond_false, Nat.beq_eq, ← fct_eq] at h
    have hge : 1369 ≤ x := by simpa [Nat.blt_eq] using hs
    by_contra hp
    have hmin := (Nat.coprime_factorial_iff (by omega : x ≠ 1)).mp h
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hp
    rw [pow_two] at hsq
    nlinarith

/-- The target disjunction. -/
def Good (n : ℕ) : Prop :=
  (∃ k : ℕ, n = k * (k + 1) / 2) ∨ (∃ k p : ℕ, Nat.Prime p ∧ n = k * (k + 1) / 2 + p)

/-- Downward search: `x = n - T(j)`; test `x`, then `n - T(j - 1) = x + j`, and so on. -/
def go : ℕ → ℕ → Bool
  | 0, x => isP x
  | j + 1, x => isP x || go j (x + j + 1)

theorem go_sound (n : ℕ) (hn : n ≤ 1000000) : ∀ j x, x + j * (j + 1) / 2 = n → go j x = true → Good n := by
  intro j
  induction j with
  | zero => intro x hx h; exact Or.inr ⟨0, x, isP_sound x (by omega) h, by simp at hx ⊢; omega⟩
  | succ j ih =>
    intro x hx h
    simp only [go, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inr ⟨j + 1, x, isP_sound x (by omega) h, by omega⟩
    · refine ih (x + j + 1) ?_ h
      have e : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
      rw [e] at hx
      omega

/-- `allOk m n k t` with `t = T(k) ≤ n < T(k + 1)`: every `y` with `n ≤ y < n + m`, `y ≠ 216` is good. -/
def allOk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m + 1, n, k, t =>
    (Nat.beq n t || Nat.beq n 216 || go k (n - t)) &&
    bif Nat.beq (n + 1) (t + k + 1) then allOk m (n + 1) (k + 1) (n + 1) else allOk m (n + 1) k t

theorem allOk_sound : ∀ m n k t, allOk m n k t = true → n + m ≤ 1000001 → 2 * t = k * (k + 1) → t ≤ n →
    n < t + k + 1 → ∀ y, n ≤ y → y < n + m → y ≠ 216 → Good y := by
  intro m
  induction m with
  | zero => intro n k t _ _ _ _ _ y h1 h2; omega
  | succ m ih =>
    intro n k t h hb ht htn hnt y h1 h2 h3
    simp only [allOk, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      rcases h.1 with (h4 | h4) | h4
      · exact Or.inl ⟨k, by omega⟩
      · exact absurd h4 h3
      · exact go_sound _ (by omega) k (n - t) (by omega) h4
    · have h5 := h.2
      by_cases hc : n + 1 = t + k + 1
      · have hc' : Nat.beq (n + 1) (t + k + 1) = true := by rw [Nat.beq_eq]; exact hc
        rw [hc', cond_true] at h5
        refine ih (n + 1) (k + 1) (n + 1) h5 (by omega) ?_ (by omega) ?_ y (by omega) (by omega) h3
        · have e2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
          rw [e2]; omega
        · omega
      · have hc' : Nat.beq (n + 1) (t + k + 1) = false := Bool.eq_false_iff.mpr (fun h' => hc (Nat.eq_of_beq_eq_true h'))
        rw [hc', cond_false] at h5
        exact ih (n + 1) k t h5 (by omega) ht (by omega) (by omega) y (by omega) (by omega) h3

/-- Every `y < b` other than `216` is good. -/
def Upto (b : ℕ) : Prop := ∀ y, y < b → y ≠ 216 → Good y

theorem upto_zero : Upto 0 := fun y h _ => absurd h (Nat.not_lt_zero y)

theorem ext {lo L k t hi : ℕ} (h0 : Upto lo) (hb : allOk L lo k t = true) (hh : lo + L = hi) (h1 : hi ≤ 1000001)
    (h2 : 2 * t = k * (k + 1)) (h3 : t ≤ lo) (h4 : lo < t + k + 1) : Upto hi := by
  intro y hy hne
  by_cases hl : y < lo
  · exact h0 y hl hne
  · exact allOk_sound L lo k t hb (by omega) h2 h3 h4 y (by omega) (by omega) hne


def blk0 : allOk 5000 0 0 0 = true := by decide +kernel
def blk1 : allOk 5000 5000 99 4950 = true := by decide +kernel
def blk2 : allOk 5000 10000 140 9870 = true := by decide +kernel
def blk3 : allOk 5000 15000 172 14878 = true := by decide +kernel
def blk4 : allOk 5000 20000 199 19900 = true := by decide +kernel
def blk5 : allOk 5000 25000 223 24976 = true := by decide +kernel
def blk6 : allOk 5000 30000 244 29890 = true := by decide +kernel
def blk7 : allOk 5000 35000 264 34980 = true := by decide +kernel
def blk8 : allOk 5000 40000 282 39903 = true := by decide +kernel
def blk9 : allOk 5000 45000 299 44850 = true := by decide +kernel
def blk10 : allOk 5000 50000 315 49770 = true := by decide +kernel
def blk11 : allOk 5000 55000 331 54946 = true := by decide +kernel
def blk12 : allOk 5000 60000 345 59685 = true := by decide +kernel
def blk13 : allOk 5000 65000 360 64980 = true := by decide +kernel
def blk14 : allOk 5000 70000 373 69751 = true := by decide +kernel
def blk15 : allOk 5000 75000 386 74691 = true := by decide +kernel
def blk16 : allOk 5000 80000 399 79800 = true := by decide +kernel
def blk17 : allOk 5000 85000 411 84666 = true := by decide +kernel
def blk18 : allOk 5000 90000 423 89676 = true := by decide +kernel
def blk19 : allOk 5000 95000 435 94830 = true := by decide +kernel
def blk20 : allOk 5000 100000 446 99681 = true := by decide +kernel
def blk21 : allOk 5000 105000 457 104653 = true := by decide +kernel
def blk22 : allOk 5000 110000 468 109746 = true := by decide +kernel
def blk23 : allOk 5000 115000 479 114960 = true := by decide +kernel
def blk24 : allOk 5000 120000 489 119805 = true := by decide +kernel
def blk25 : allOk 5000 125000 499 124750 = true := by decide +kernel
def blk26 : allOk 5000 130000 509 129795 = true := by decide +kernel
def blk27 : allOk 5000 135000 519 134940 = true := by decide +kernel
def blk28 : allOk 5000 140000 528 139656 = true := by decide +kernel
def blk29 : allOk 5000 145000 538 144991 = true := by decide +kernel
def blk30 : allOk 5000 150000 547 149878 = true := by decide +kernel
def blk31 : allOk 5000 155000 556 154846 = true := by decide +kernel
def blk32 : allOk 5000 160000 565 159895 = true := by decide +kernel
def blk33 : allOk 5000 165000 573 164451 = true := by decide +kernel
def blk34 : allOk 5000 170000 582 169653 = true := by decide +kernel
def blk35 : allOk 5000 175000 591 174936 = true := by decide +kernel
def blk36 : allOk 5000 180000 599 179700 = true := by decide +kernel
def blk37 : allOk 5000 185000 607 184528 = true := by decide +kernel
def blk38 : allOk 5000 190000 615 189420 = true := by decide +kernel
def blk39 : allOk 5000 195000 624 195000 = true := by decide +kernel
def blk40 : allOk 5000 200000 631 199396 = true := by decide +kernel
def blk41 : allOk 5000 205000 639 204480 = true := by decide +kernel
def blk42 : allOk 5000 210000 647 209628 = true := by decide +kernel
def blk43 : allOk 5000 215000 655 214840 = true := by decide +kernel
def blk44 : allOk 5000 220000 662 219453 = true := by decide +kernel
def blk45 : allOk 5000 225000 670 224785 = true := by decide +kernel
def blk46 : allOk 5000 230000 677 229503 = true := by decide +kernel
def blk47 : allOk 5000 235000 685 234955 = true := by decide +kernel
def blk48 : allOk 5000 240000 692 239778 = true := by decide +kernel
def blk49 : allOk 5000 245000 699 244650 = true := by decide +kernel
def blk50 : allOk 5000 250000 706 249571 = true := by decide +kernel
def blk51 : allOk 5000 255000 713 254541 = true := by decide +kernel
def blk52 : allOk 5000 260000 720 259560 = true := by decide +kernel
def blk53 : allOk 5000 265000 727 264628 = true := by decide +kernel
def blk54 : allOk 5000 270000 734 269745 = true := by decide +kernel
def blk55 : allOk 5000 275000 741 274911 = true := by decide +kernel
def blk56 : allOk 5000 280000 747 279378 = true := by decide +kernel
def blk57 : allOk 5000 285000 754 284635 = true := by decide +kernel
def blk58 : allOk 5000 290000 761 289941 = true := by decide +kernel
def blk59 : allOk 5000 295000 767 294528 = true := by decide +kernel
def blk60 : allOk 5000 300000 774 299925 = true := by decide +kernel
def blk61 : allOk 5000 305000 780 304590 = true := by decide +kernel
def blk62 : allOk 5000 310000 786 309291 = true := by decide +kernel
def blk63 : allOk 5000 315000 793 314821 = true := by decide +kernel
def blk64 : allOk 5000 320000 799 319600 = true := by decide +kernel
def blk65 : allOk 5000 325000 805 324415 = true := by decide +kernel
def blk66 : allOk 5000 330000 811 329266 = true := by decide +kernel
def blk67 : allOk 5000 335000 818 334971 = true := by decide +kernel
def blk68 : allOk 5000 340000 824 339900 = true := by decide +kernel
def blk69 : allOk 5000 345000 830 344865 = true := by decide +kernel
def blk70 : allOk 5000 350000 836 349866 = true := by decide +kernel
def blk71 : allOk 5000 355000 842 354903 = true := by decide +kernel
def blk72 : allOk 5000 360000 848 359976 = true := by decide +kernel
def blk73 : allOk 5000 365000 853 364231 = true := by decide +kernel
def blk74 : allOk 5000 370000 859 369370 = true := by decide +kernel
def blk75 : allOk 5000 375000 865 374545 = true := by decide +kernel
def blk76 : allOk 5000 380000 871 379756 = true := by decide +kernel
def blk77 : allOk 5000 385000 876 384126 = true := by decide +kernel
def blk78 : allOk 5000 390000 882 389403 = true := by decide +kernel
def blk79 : allOk 5000 395000 888 394716 = true := by decide +kernel
def blk80 : allOk 5000 400000 893 399171 = true := by decide +kernel
def blk81 : allOk 5000 405000 899 404550 = true := by decide +kernel
def blk82 : allOk 5000 410000 905 409965 = true := by decide +kernel
def blk83 : allOk 5000 415000 910 414505 = true := by decide +kernel
def blk84 : allOk 5000 420000 916 419986 = true := by decide +kernel
def blk85 : allOk 5000 425000 921 424581 = true := by decide +kernel
def blk86 : allOk 5000 430000 926 429201 = true := by decide +kernel
def blk87 : allOk 5000 435000 932 434778 = true := by decide +kernel
def blk88 : allOk 5000 440000 937 439453 = true := by decide +kernel
def blk89 : allOk 5000 445000 942 444153 = true := by decide +kernel
def blk90 : allOk 5000 450000 948 449826 = true := by decide +kernel
def blk91 : allOk 5000 455000 953 454581 = true := by decide +kernel
def blk92 : allOk 5000 460000 958 459361 = true := by decide +kernel
def blk93 : allOk 5000 465000 963 464166 = true := by decide +kernel
def blk94 : allOk 5000 470000 969 469965 = true := by decide +kernel
def blk95 : allOk 5000 475000 974 474825 = true := by decide +kernel
def blk96 : allOk 5000 480000 979 479710 = true := by decide +kernel
def blk97 : allOk 5000 485000 984 484620 = true := by decide +kernel
def blk98 : allOk 5000 490000 989 489555 = true := by decide +kernel
def blk99 : allOk 5000 495000 994 494515 = true := by decide +kernel
def blk100 : allOk 5000 500000 999 499500 = true := by decide +kernel
def blk101 : allOk 5000 505000 1004 504510 = true := by decide +kernel
def blk102 : allOk 5000 510000 1009 509545 = true := by decide +kernel
def blk103 : allOk 5000 515000 1014 514605 = true := by decide +kernel
def blk104 : allOk 5000 520000 1019 519690 = true := by decide +kernel
def blk105 : allOk 5000 525000 1024 524800 = true := by decide +kernel
def blk106 : allOk 5000 530000 1029 529935 = true := by decide +kernel
def blk107 : allOk 5000 535000 1033 534061 = true := by decide +kernel
def blk108 : allOk 5000 540000 1038 539241 = true := by decide +kernel
def blk109 : allOk 5000 545000 1043 544446 = true := by decide +kernel
def blk110 : allOk 5000 550000 1048 549676 = true := by decide +kernel
def blk111 : allOk 5000 555000 1053 554931 = true := by decide +kernel
def blk112 : allOk 5000 560000 1057 559153 = true := by decide +kernel
def blk113 : allOk 5000 565000 1062 564453 = true := by decide +kernel
def blk114 : allOk 5000 570000 1067 569778 = true := by decide +kernel
def blk115 : allOk 5000 575000 1071 574056 = true := by decide +kernel
def blk116 : allOk 5000 580000 1076 579426 = true := by decide +kernel
def blk117 : allOk 5000 585000 1081 584821 = true := by decide +kernel
def blk118 : allOk 5000 590000 1085 589155 = true := by decide +kernel
def blk119 : allOk 5000 595000 1090 594595 = true := by decide +kernel
def blk120 : allOk 5000 600000 1094 598965 = true := by decide +kernel
def blk121 : allOk 5000 605000 1099 604450 = true := by decide +kernel
def blk122 : allOk 5000 610000 1104 609960 = true := by decide +kernel
def blk123 : allOk 5000 615000 1108 614386 = true := by decide +kernel
def blk124 : allOk 5000 620000 1113 619941 = true := by decide +kernel
def blk125 : allOk 5000 625000 1117 624403 = true := by decide +kernel
def blk126 : allOk 5000 630000 1121 628881 = true := by decide +kernel
def blk127 : allOk 5000 635000 1126 634501 = true := by decide +kernel
def blk128 : allOk 5000 640000 1130 639015 = true := by decide +kernel
def blk129 : allOk 5000 645000 1135 644680 = true := by decide +kernel
def blk130 : allOk 5000 650000 1139 649230 = true := by decide +kernel
def blk131 : allOk 5000 655000 1144 654940 = true := by decide +kernel
def blk132 : allOk 5000 660000 1148 659526 = true := by decide +kernel
def blk133 : allOk 5000 665000 1152 664128 = true := by decide +kernel
def blk134 : allOk 5000 670000 1157 669903 = true := by decide +kernel
def blk135 : allOk 5000 675000 1161 674541 = true := by decide +kernel
def blk136 : allOk 5000 680000 1165 679195 = true := by decide +kernel
def blk137 : allOk 5000 685000 1169 683865 = true := by decide +kernel
def blk138 : allOk 5000 690000 1174 689725 = true := by decide +kernel
def blk139 : allOk 5000 695000 1178 694431 = true := by decide +kernel
def blk140 : allOk 5000 700000 1182 699153 = true := by decide +kernel
def blk141 : allOk 5000 705000 1186 703891 = true := by decide +kernel
def blk142 : allOk 5000 710000 1191 709836 = true := by decide +kernel
def blk143 : allOk 5000 715000 1195 714610 = true := by decide +kernel
def blk144 : allOk 5000 720000 1199 719400 = true := by decide +kernel
def blk145 : allOk 5000 725000 1203 724206 = true := by decide +kernel
def blk146 : allOk 5000 730000 1207 729028 = true := by decide +kernel
def blk147 : allOk 5000 735000 1211 733866 = true := by decide +kernel
def blk148 : allOk 5000 740000 1216 739936 = true := by decide +kernel
def blk149 : allOk 5000 745000 1220 744810 = true := by decide +kernel
def blk150 : allOk 5000 750000 1224 749700 = true := by decide +kernel
def blk151 : allOk 5000 755000 1228 754606 = true := by decide +kernel
def blk152 : allOk 5000 760000 1232 759528 = true := by decide +kernel
def blk153 : allOk 5000 765000 1236 764466 = true := by decide +kernel
def blk154 : allOk 5000 770000 1240 769420 = true := by decide +kernel
def blk155 : allOk 5000 775000 1244 774390 = true := by decide +kernel
def blk156 : allOk 5000 780000 1248 779376 = true := by decide +kernel
def blk157 : allOk 5000 785000 1252 784378 = true := by decide +kernel
def blk158 : allOk 5000 790000 1256 789396 = true := by decide +kernel
def blk159 : allOk 5000 795000 1260 794430 = true := by decide +kernel
def blk160 : allOk 5000 800000 1264 799480 = true := by decide +kernel
def blk161 : allOk 5000 805000 1268 804546 = true := by decide +kernel
def blk162 : allOk 5000 810000 1272 809628 = true := by decide +kernel
def blk163 : allOk 5000 815000 1276 814726 = true := by decide +kernel
def blk164 : allOk 5000 820000 1280 819840 = true := by decide +kernel
def blk165 : allOk 5000 825000 1284 824970 = true := by decide +kernel
def blk166 : allOk 5000 830000 1287 828828 = true := by decide +kernel
def blk167 : allOk 5000 835000 1291 833986 = true := by decide +kernel
def blk168 : allOk 5000 840000 1295 839160 = true := by decide +kernel
def blk169 : allOk 5000 845000 1299 844350 = true := by decide +kernel
def blk170 : allOk 5000 850000 1303 849556 = true := by decide +kernel
def blk171 : allOk 5000 855000 1307 854778 = true := by decide +kernel
def blk172 : allOk 5000 860000 1310 858705 = true := by decide +kernel
def blk173 : allOk 5000 865000 1314 863955 = true := by decide +kernel
def blk174 : allOk 5000 870000 1318 869221 = true := by decide +kernel
def blk175 : allOk 5000 875000 1322 874503 = true := by decide +kernel
def blk176 : allOk 5000 880000 1326 879801 = true := by decide +kernel
def blk177 : allOk 5000 885000 1329 883785 = true := by decide +kernel
def blk178 : allOk 5000 890000 1333 889111 = true := by decide +kernel
def blk179 : allOk 5000 895000 1337 894453 = true := by decide +kernel
def blk180 : allOk 5000 900000 1341 899811 = true := by decide +kernel
def blk181 : allOk 5000 905000 1344 903840 = true := by decide +kernel
def blk182 : allOk 5000 910000 1348 909226 = true := by decide +kernel
def blk183 : allOk 5000 915000 1352 914628 = true := by decide +kernel
def blk184 : allOk 5000 920000 1355 918690 = true := by decide +kernel
def blk185 : allOk 5000 925000 1359 924120 = true := by decide +kernel
def blk186 : allOk 5000 930000 1363 929566 = true := by decide +kernel
def blk187 : allOk 5000 935000 1366 933661 = true := by decide +kernel
def blk188 : allOk 5000 940000 1370 939135 = true := by decide +kernel
def blk189 : allOk 5000 945000 1374 944625 = true := by decide +kernel
def blk190 : allOk 5000 950000 1377 948753 = true := by decide +kernel
def blk191 : allOk 5000 955000 1381 954271 = true := by decide +kernel
def blk192 : allOk 5000 960000 1385 959805 = true := by decide +kernel
def blk193 : allOk 5000 965000 1388 963966 = true := by decide +kernel
def blk194 : allOk 5000 970000 1392 969528 = true := by decide +kernel
def blk195 : allOk 5000 975000 1395 973710 = true := by decide +kernel
def blk196 : allOk 5000 980000 1399 979300 = true := by decide +kernel
def blk197 : allOk 5000 985000 1403 984906 = true := by decide +kernel
def blk198 : allOk 5000 990000 1406 989121 = true := by decide +kernel
def blk199 : allOk 5000 995000 1410 994755 = true := by decide +kernel
def blk200 : allOk 1 1000000 1413 998991 = true := by decide +kernel

theorem cover : Upto 1000001 := by
  have c0 : Upto 5000 := ext upto_zero blk0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1 : Upto 10000 := ext c0 blk1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 : Upto 15000 := ext c1 blk2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c3 : Upto 20000 := ext c2 blk3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c4 : Upto 25000 := ext c3 blk4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c5 : Upto 30000 := ext c4 blk5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c6 : Upto 35000 := ext c5 blk6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c7 : Upto 40000 := ext c6 blk7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c8 : Upto 45000 := ext c7 blk8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c9 : Upto 50000 := ext c8 blk9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c10 : Upto 55000 := ext c9 blk10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c11 : Upto 60000 := ext c10 blk11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c12 : Upto 65000 := ext c11 blk12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c13 : Upto 70000 := ext c12 blk13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c14 : Upto 75000 := ext c13 blk14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c15 : Upto 80000 := ext c14 blk15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c16 : Upto 85000 := ext c15 blk16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c17 : Upto 90000 := ext c16 blk17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c18 : Upto 95000 := ext c17 blk18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c19 : Upto 100000 := ext c18 blk19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c20 : Upto 105000 := ext c19 blk20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c21 : Upto 110000 := ext c20 blk21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c22 : Upto 115000 := ext c21 blk22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c23 : Upto 120000 := ext c22 blk23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c24 : Upto 125000 := ext c23 blk24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c25 : Upto 130000 := ext c24 blk25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c26 : Upto 135000 := ext c25 blk26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c27 : Upto 140000 := ext c26 blk27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c28 : Upto 145000 := ext c27 blk28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c29 : Upto 150000 := ext c28 blk29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c30 : Upto 155000 := ext c29 blk30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c31 : Upto 160000 := ext c30 blk31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c32 : Upto 165000 := ext c31 blk32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c33 : Upto 170000 := ext c32 blk33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c34 : Upto 175000 := ext c33 blk34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c35 : Upto 180000 := ext c34 blk35 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c36 : Upto 185000 := ext c35 blk36 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c37 : Upto 190000 := ext c36 blk37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c38 : Upto 195000 := ext c37 blk38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c39 : Upto 200000 := ext c38 blk39 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c40 : Upto 205000 := ext c39 blk40 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c41 : Upto 210000 := ext c40 blk41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c42 : Upto 215000 := ext c41 blk42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c43 : Upto 220000 := ext c42 blk43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c44 : Upto 225000 := ext c43 blk44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c45 : Upto 230000 := ext c44 blk45 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c46 : Upto 235000 := ext c45 blk46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c47 : Upto 240000 := ext c46 blk47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c48 : Upto 245000 := ext c47 blk48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c49 : Upto 250000 := ext c48 blk49 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c50 : Upto 255000 := ext c49 blk50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c51 : Upto 260000 := ext c50 blk51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c52 : Upto 265000 := ext c51 blk52 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c53 : Upto 270000 := ext c52 blk53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c54 : Upto 275000 := ext c53 blk54 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c55 : Upto 280000 := ext c54 blk55 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c56 : Upto 285000 := ext c55 blk56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c57 : Upto 290000 := ext c56 blk57 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c58 : Upto 295000 := ext c57 blk58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c59 : Upto 300000 := ext c58 blk59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c60 : Upto 305000 := ext c59 blk60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c61 : Upto 310000 := ext c60 blk61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c62 : Upto 315000 := ext c61 blk62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c63 : Upto 320000 := ext c62 blk63 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c64 : Upto 325000 := ext c63 blk64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c65 : Upto 330000 := ext c64 blk65 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c66 : Upto 335000 := ext c65 blk66 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c67 : Upto 340000 := ext c66 blk67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c68 : Upto 345000 := ext c67 blk68 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c69 : Upto 350000 := ext c68 blk69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c70 : Upto 355000 := ext c69 blk70 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c71 : Upto 360000 := ext c70 blk71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c72 : Upto 365000 := ext c71 blk72 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c73 : Upto 370000 := ext c72 blk73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c74 : Upto 375000 := ext c73 blk74 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c75 : Upto 380000 := ext c74 blk75 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c76 : Upto 385000 := ext c75 blk76 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c77 : Upto 390000 := ext c76 blk77 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c78 : Upto 395000 := ext c77 blk78 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c79 : Upto 400000 := ext c78 blk79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c80 : Upto 405000 := ext c79 blk80 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c81 : Upto 410000 := ext c80 blk81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c82 : Upto 415000 := ext c81 blk82 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c83 : Upto 420000 := ext c82 blk83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c84 : Upto 425000 := ext c83 blk84 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c85 : Upto 430000 := ext c84 blk85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c86 : Upto 435000 := ext c85 blk86 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c87 : Upto 440000 := ext c86 blk87 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c88 : Upto 445000 := ext c87 blk88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c89 : Upto 450000 := ext c88 blk89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c90 : Upto 455000 := ext c89 blk90 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c91 : Upto 460000 := ext c90 blk91 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c92 : Upto 465000 := ext c91 blk92 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c93 : Upto 470000 := ext c92 blk93 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c94 : Upto 475000 := ext c93 blk94 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c95 : Upto 480000 := ext c94 blk95 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c96 : Upto 485000 := ext c95 blk96 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c97 : Upto 490000 := ext c96 blk97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c98 : Upto 495000 := ext c97 blk98 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c99 : Upto 500000 := ext c98 blk99 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c100 : Upto 505000 := ext c99 blk100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c101 : Upto 510000 := ext c100 blk101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c102 : Upto 515000 := ext c101 blk102 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c103 : Upto 520000 := ext c102 blk103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c104 : Upto 525000 := ext c103 blk104 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c105 : Upto 530000 := ext c104 blk105 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c106 : Upto 535000 := ext c105 blk106 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c107 : Upto 540000 := ext c106 blk107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c108 : Upto 545000 := ext c107 blk108 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c109 : Upto 550000 := ext c108 blk109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c110 : Upto 555000 := ext c109 blk110 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c111 : Upto 560000 := ext c110 blk111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c112 : Upto 565000 := ext c111 blk112 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c113 : Upto 570000 := ext c112 blk113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c114 : Upto 575000 := ext c113 blk114 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c115 : Upto 580000 := ext c114 blk115 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c116 : Upto 585000 := ext c115 blk116 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c117 : Upto 590000 := ext c116 blk117 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c118 : Upto 595000 := ext c117 blk118 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c119 : Upto 600000 := ext c118 blk119 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c120 : Upto 605000 := ext c119 blk120 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c121 : Upto 610000 := ext c120 blk121 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c122 : Upto 615000 := ext c121 blk122 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c123 : Upto 620000 := ext c122 blk123 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c124 : Upto 625000 := ext c123 blk124 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c125 : Upto 630000 := ext c124 blk125 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c126 : Upto 635000 := ext c125 blk126 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c127 : Upto 640000 := ext c126 blk127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c128 : Upto 645000 := ext c127 blk128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c129 : Upto 650000 := ext c128 blk129 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c130 : Upto 655000 := ext c129 blk130 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c131 : Upto 660000 := ext c130 blk131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c132 : Upto 665000 := ext c131 blk132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c133 : Upto 670000 := ext c132 blk133 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c134 : Upto 675000 := ext c133 blk134 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c135 : Upto 680000 := ext c134 blk135 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c136 : Upto 685000 := ext c135 blk136 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c137 : Upto 690000 := ext c136 blk137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c138 : Upto 695000 := ext c137 blk138 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c139 : Upto 700000 := ext c138 blk139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c140 : Upto 705000 := ext c139 blk140 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c141 : Upto 710000 := ext c140 blk141 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c142 : Upto 715000 := ext c141 blk142 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c143 : Upto 720000 := ext c142 blk143 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c144 : Upto 725000 := ext c143 blk144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c145 : Upto 730000 := ext c144 blk145 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c146 : Upto 735000 := ext c145 blk146 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c147 : Upto 740000 := ext c146 blk147 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c148 : Upto 745000 := ext c147 blk148 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c149 : Upto 750000 := ext c148 blk149 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c150 : Upto 755000 := ext c149 blk150 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c151 : Upto 760000 := ext c150 blk151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c152 : Upto 765000 := ext c151 blk152 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c153 : Upto 770000 := ext c152 blk153 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c154 : Upto 775000 := ext c153 blk154 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c155 : Upto 780000 := ext c154 blk155 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c156 : Upto 785000 := ext c155 blk156 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c157 : Upto 790000 := ext c156 blk157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c158 : Upto 795000 := ext c157 blk158 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c159 : Upto 800000 := ext c158 blk159 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c160 : Upto 805000 := ext c159 blk160 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c161 : Upto 810000 := ext c160 blk161 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c162 : Upto 815000 := ext c161 blk162 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c163 : Upto 820000 := ext c162 blk163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c164 : Upto 825000 := ext c163 blk164 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c165 : Upto 830000 := ext c164 blk165 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c166 : Upto 835000 := ext c165 blk166 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c167 : Upto 840000 := ext c166 blk167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c168 : Upto 845000 := ext c167 blk168 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c169 : Upto 850000 := ext c168 blk169 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c170 : Upto 855000 := ext c169 blk170 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c171 : Upto 860000 := ext c170 blk171 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c172 : Upto 865000 := ext c171 blk172 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c173 : Upto 870000 := ext c172 blk173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c174 : Upto 875000 := ext c173 blk174 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c175 : Upto 880000 := ext c174 blk175 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c176 : Upto 885000 := ext c175 blk176 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c177 : Upto 890000 := ext c176 blk177 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c178 : Upto 895000 := ext c177 blk178 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c179 : Upto 900000 := ext c178 blk179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c180 : Upto 905000 := ext c179 blk180 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c181 : Upto 910000 := ext c180 blk181 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c182 : Upto 915000 := ext c181 blk182 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c183 : Upto 920000 := ext c182 blk183 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c184 : Upto 925000 := ext c183 blk184 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c185 : Upto 930000 := ext c184 blk185 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c186 : Upto 935000 := ext c185 blk186 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c187 : Upto 940000 := ext c186 blk187 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c188 : Upto 945000 := ext c187 blk188 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c189 : Upto 950000 := ext c188 blk189 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c190 : Upto 955000 := ext c189 blk190 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c191 : Upto 960000 := ext c190 blk191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c192 : Upto 965000 := ext c191 blk192 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c193 : Upto 970000 := ext c192 blk193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c194 : Upto 975000 := ext c193 blk194 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c195 : Upto 980000 := ext c194 blk195 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c196 : Upto 985000 := ext c195 blk196 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c197 : Upto 990000 := ext c196 blk197 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c198 : Upto 995000 := ext c197 blk198 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c199 : Upto 1000000 := ext c198 blk199 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c200 : Upto 1000001 := ext c199 blk200 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact c200

end OMA.A076768Scan

theorem OMA.solution : OMA.R_oeis_a076768_R1.H2 := by
  intro n hn hne
  exact OMA.A076768Scan.cover n (by omega) hne
