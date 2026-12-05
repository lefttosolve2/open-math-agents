import OMAReductions.R_oeis_a306833_R2

namespace OMA.A306833R2H1

inductive BST where
  | leaf
  | node (m d : ℕ) (l r : BST)

def BST.lookup : BST → ℕ → Option ℕ
  | .leaf, _ => none
  | .node m d l r, k =>
    if k == m then some d
    else if k < m then l.lookup k
    else r.lookup k

def pow2Mod : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | fuel + 1, e, m =>
    if e == 0 then 1 % m
    else
      let half := pow2Mod fuel (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * 2) % m else sq

theorem pow2Mod_eq : ∀ fuel e m, e < 2 ^ fuel → pow2Mod fuel e m = 2 ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e m he
    have : e = 0 := by omega
    subst this; simp [pow2Mod]
  | succ f ih =>
    intro e m he
    unfold pow2Mod
    by_cases he0 : e == 0
    · rw [if_pos he0]; have : e = 0 := beq_iff_eq.mp he0; subst this; simp
    · rw [if_neg he0]; dsimp only
      have hhalf : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 ^ f * 2 := by rw [pow_succ]
        omega
      rw [ih (e / 2) m hhalf]
      have hsq : (2 ^ (e / 2) % m * (2 ^ (e / 2) % m)) % m = 2 ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      by_cases hodd : e % 2 == 1
      · rw [if_pos hodd, hsq]
        have hodd' : e % 2 = 1 := beq_iff_eq.mp hodd
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
        congr 2; omega
      · rw [if_neg hodd, hsq]
        have heven : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h)
          omega
        congr 2; omega

def checkPrimeDivs : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, t, _ => t == 1
  | fuel + 1, d, t, m =>
    if t ≤ 1 then true
    else
      let q := t.minFac
      (pow2Mod 18 (d / q) m != 1) && checkPrimeDivs fuel d (t / q) m

theorem checkPrimeDivs_sound : ∀ fuel d t m, 0 < t → checkPrimeDivs fuel d t m = true →
    ∀ r, r.Prime → r ∣ t → pow2Mod 18 (d / r) m ≠ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro d t m _ hc r hr hrt
    simp only [checkPrimeDivs, beq_iff_eq] at hc
    subst hc
    exact absurd (Nat.dvd_one.mp hrt) hr.ne_one
  | succ f ih =>
    intro d t m ht hc r hr hrt
    unfold checkPrimeDivs at hc
    by_cases ht1 : t ≤ 1
    · have : t = 1 := by omega
      subst this; exact absurd (Nat.dvd_one.mp hrt) hr.ne_one
    · rw [if_neg ht1] at hc
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      set q := t.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqt : q ∣ t := Nat.minFac_dvd t
      have hmul : q * (t / q) = t := Nat.mul_div_cancel' hqt
      have hdiv_pos : 0 < t / q := by
        by_contra h0
        have h0' : t / q = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', mul_zero] at hmul; omega
      rw [← hmul] at hrt
      rcases hr.dvd_mul.mp hrt with hrq | hrt'
      · rcases hq.eq_one_or_self_of_dvd r hrq with h1 | rfl
        · exact absurd h1 hr.ne_one
        · exact hc.1
      · exact ih d (t / q) m hdiv_pos hc.2 r hr hrt'

def certNode (m d : ℕ) : Bool :=
  decide (3 ≤ m) && (m % 2 == 1) && decide (1 ≤ d) && decide (d < 2 ^ 18) &&
  (pow2Mod 18 d m == 1) && checkPrimeDivs 20 d d m

theorem next_eq_of_certNode (m d : ℕ) (hc : certNode m d = true) :
    OMA.S_oeis_a306833.next m = d * ((m - 1) / d + 1) + 1 := by
  simp only [certNode, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hm3, hmodd⟩, hd1⟩, hd18⟩, hpow⟩, hdivs⟩ := hc
  have hodd : Odd m := Nat.odd_iff.mpr hmodd
  have hpow' : 2 ^ d % m = 1 := by rw [← pow2Mod_eq 18 d m hd18]; exact hpow
  -- In ZMod m, orderOf (2 : ZMod m) = d
  set u : ZMod m := 2
  haveI : NeZero m := ⟨by omega⟩
  have hu_pow : u ^ d = 1 := by
    have hcast : ((2 ^ d : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      rw [← ZMod.natCast_mod, hpow']
    simpa [u] using hcast
  have hord_dvd : orderOf u ∣ d := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_pos : 0 < orderOf u := Nat.pos_of_dvd_of_pos hord_dvd (by omega)
  have hord_eq : orderOf u = d := by
    by_contra hne
    have hqgt : 1 < d / orderOf u := by
      have hmul := Nat.mul_div_cancel' hord_dvd
      have hle := Nat.le_of_dvd (by omega) hord_dvd
      have hqpos : 0 < d / orderOf u := by
        by_contra h0
        have h0' : d / orderOf u = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', mul_zero] at hmul; omega
      by_contra hqle
      have : d / orderOf u = 1 := by omega
      rw [this, mul_one] at hmul
      exact hne hmul
    set r := (d / orderOf u).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrq : r ∣ d / orderOf u := Nat.minFac_dvd _
    have hrd : r ∣ d := dvd_trans hrq (Nat.div_dvd_of_dvd hord_dvd)
    have hord_dvd_dr : orderOf u ∣ d / r := by
      obtain ⟨t, ht⟩ := hord_dvd
      obtain ⟨s, hs⟩ := hrq
      have ht' : d / orderOf u = t := by rw [ht, Nat.mul_div_cancel_left t hord_pos]
      rw [ht'] at hs
      have hd_eq : d = (orderOf u * s) * r := by rw [ht, hs]; ring
      rw [hd_eq, Nat.mul_div_cancel _ hr.pos]
      exact dvd_mul_right _ _
    have hu_dr : u ^ (d / r) = 1 := by
      obtain ⟨t, ht⟩ := hord_dvd_dr
      rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
    have hval : 2 ^ (d / r) % m = 1 := by
      have hcast : ((2 ^ (d / r) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa [u] using hu_dr
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
      exact hv
    have hlt18 : d / r < 2 ^ 18 := lt_of_le_of_lt (Nat.div_le_self _ _) hd18
    have hneq := checkPrimeDivs_sound 20 d d m (by omega) hdivs r hr hrd
    rw [pow2Mod_eq 18 (d / r) m hlt18] at hneq
    exact hneq hval
  -- Equivalence: 2 ^ e ≡ 1 [MOD m] ↔ d ∣ e
  have hiff : ∀ e : ℕ, 2 ^ e ≡ 1 [MOD m] ↔ d ∣ e := by
    intro e
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < m)]
    constructor
    · intro hmod
      have hu_e : u ^ e = 1 := by
        have hcast : ((2 ^ e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
          rw [← ZMod.natCast_mod, hmod]
        simpa [u] using hcast
      rw [← hord_eq]
      exact orderOf_dvd_of_pow_eq_one hu_e
    · intro ⟨t, ht⟩
      have hu_e : u ^ e = 1 := by rw [ht, pow_mul, hu_pow, one_pow]
      have hcast : ((2 ^ e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa [u] using hu_e
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
      exact hv
  unfold OMA.S_oeis_a306833.next
  rw [dif_pos hodd]
  rw [Nat.find_eq_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hdiv := Nat.lt_mul_div_succ (m - 1) (by omega : 0 < d)
    omega
  · rw [Nat.add_sub_cancel, hiff]
    exact dvd_mul_right d _
  · intro j hj ⟨hmj, hmod⟩
    rw [hiff] at hmod
    obtain ⟨t, ht⟩ := hmod
    have hq_lt : (m - 1) / d < t := by
      have h1 : d * ((m - 1) / d) ≤ m - 1 := Nat.mul_div_le (m - 1) d
      have h2 : m - 1 < d * t := by omega
      by_contra hle; push_neg at hle
      have := Nat.mul_le_mul_left d hle
      omega
    have hge : (m - 1) / d + 1 ≤ t := by omega
    have := Nat.mul_le_mul_left d hge
    omega

def checkTree : BST → Bool
  | .leaf => true
  | .node m d l r => certNode m d && checkTree l && checkTree r

theorem lookup_cert : ∀ t : BST, checkTree t = true →
    ∀ m d, t.lookup m = some d → certNode m d = true := by
  intro t
  induction t with
  | leaf => intro _ m d h; simp [BST.lookup] at h
  | node m0 d0 l r ihl ihr =>
    intro hc m d h
    simp only [checkTree, Bool.and_eq_true] at hc
    unfold BST.lookup at h
    split_ifs at h with h1 h2
    · have hm : m = m0 := beq_iff_eq.mp h1
      simp only [Option.some.injEq] at h
      subst hm; subst h; exact hc.1.1
    · exact ihl hc.1.2 m d h
    · exact ihr hc.2 m d h

def TREE : BST := (.node 1313 300 (.node 657 18 (.node 329 69 (.node 165 20 (.node 83 82 (.node 43 14 (.node 23 11 (.node 13 12 (.node 7 3 (.node 5 4 (.node 3 2 BST.leaf BST.leaf) BST.leaf) (.node 11 10 (.node 9 6 BST.leaf BST.leaf) BST.leaf)) (.node 19 18 (.node 17 8 (.node 15 4 BST.leaf BST.leaf) BST.leaf) (.node 21 6 BST.leaf BST.leaf))) (.node 33 10 (.node 29 28 (.node 27 18 (.node 25 20 BST.leaf BST.leaf) BST.leaf) (.node 31 5 BST.leaf BST.leaf)) (.node 39 12 (.node 37 36 (.node 35 12 BST.leaf BST.leaf) BST.leaf) (.node 41 20 BST.leaf BST.leaf)))) (.node 63 6 (.node 53 52 (.node 49 21 (.node 47 23 (.node 45 12 BST.leaf BST.leaf) BST.leaf) (.node 51 8 BST.leaf BST.leaf)) (.node 59 58 (.node 57 18 (.node 55 20 BST.leaf BST.leaf) BST.leaf) (.node 61 60 BST.leaf BST.leaf))) (.node 73 9 (.node 69 22 (.node 67 66 (.node 65 12 BST.leaf BST.leaf) BST.leaf) (.node 71 35 BST.leaf BST.leaf)) (.node 79 39 (.node 77 30 (.node 75 20 BST.leaf BST.leaf) BST.leaf) (.node 81 54 BST.leaf BST.leaf))))) (.node 125 100 (.node 105 12 (.node 95 36 (.node 89 11 (.node 87 28 (.node 85 8 BST.leaf BST.leaf) BST.leaf) (.node 93 10 (.node 91 12 BST.leaf BST.leaf) BST.leaf)) (.node 101 100 (.node 99 30 (.node 97 48 BST.leaf BST.leaf) BST.leaf) (.node 103 51 BST.leaf BST.leaf))) (.node 115 44 (.node 111 36 (.node 109 36 (.node 107 106 BST.leaf BST.leaf) BST.leaf) (.node 113 28 BST.leaf BST.leaf)) (.node 121 110 (.node 119 24 (.node 117 12 BST.leaf BST.leaf) BST.leaf) (.node 123 20 BST.leaf BST.leaf)))) (.node 145 28 (.node 135 36 (.node 131 130 (.node 129 14 (.node 127 7 BST.leaf BST.leaf) BST.leaf) (.node 133 18 BST.leaf BST.leaf)) (.node 141 46 (.node 139 138 (.node 137 68 BST.leaf BST.leaf) BST.leaf) (.node 143 60 BST.leaf BST.leaf))) (.node 155 20 (.node 151 15 (.node 149 148 (.node 147 42 BST.leaf BST.leaf) BST.leaf) (.node 153 24 BST.leaf BST.leaf)) (.node 161 33 (.node 159 52 (.node 157 52 BST.leaf BST.leaf) BST.leaf) (.node 163 162 BST.leaf BST.leaf)))))) (.node 247 36 (.node 207 66 (.node 187 40 (.node 177 58 (.node 171 18 (.node 169 156 (.node 167 83 BST.leaf BST.leaf) BST.leaf) (.node 175 60 (.node 173 172 BST.leaf BST.leaf) BST.leaf)) (.node 183 60 (.node 181 180 (.node 179 178 BST.leaf BST.leaf) BST.leaf) (.node 185 36 BST.leaf BST.leaf))) (.node 197 196 (.node 193 96 (.node 191 95 (.node 189 18 BST.leaf BST.leaf) BST.leaf) (.node 195 12 BST.leaf BST.leaf)) (.node 203 84 (.node 201 66 (.node 199 99 BST.leaf BST.leaf) BST.leaf) (.node 205 20 BST.leaf BST.leaf)))) (.node 227 226 (.node 217 15 (.node 213 70 (.node 211 210 (.node 209 90 BST.leaf BST.leaf) BST.leaf) (.node 215 28 BST.leaf BST.leaf)) (.node 223 37 (.node 221 24 (.node 219 18 BST.leaf BST.leaf) BST.leaf) (.node 225 60 BST.leaf BST.leaf))) (.node 237 78 (.node 233 29 (.node 231 30 (.node 229 76 BST.leaf BST.leaf) BST.leaf) (.node 235 92 BST.leaf BST.leaf)) (.node 243 162 (.node 241 24 (.node 239 119 BST.leaf BST.leaf) BST.leaf) (.node 245 84 BST.leaf BST.leaf))))) (.node 289 136 (.node 269 268 (.node 259 36 (.node 253 110 (.node 251 50 (.node 249 82 BST.leaf BST.leaf) BST.leaf) (.node 257 16 (.node 255 8 BST.leaf BST.leaf) BST.leaf)) (.node 265 52 (.node 263 131 (.node 261 84 BST.leaf BST.leaf) BST.leaf) (.node 267 22 BST.leaf BST.leaf))) (.node 279 30 (.node 275 20 (.node 273 12 (.node 271 135 BST.leaf BST.leaf) BST.leaf) (.node 277 92 BST.leaf BST.leaf)) (.node 285 36 (.node 283 94 (.node 281 70 BST.leaf BST.leaf) BST.leaf) (.node 287 60 BST.leaf BST.leaf)))) (.node 309 102 (.node 299 132 (.node 295 116 (.node 293 292 (.node 291 48 BST.leaf BST.leaf) BST.leaf) (.node 297 90 BST.leaf BST.leaf)) (.node 305 60 (.node 303 100 (.node 301 42 BST.leaf BST.leaf) BST.leaf) (.node 307 102 BST.leaf BST.leaf))) (.node 319 140 (.node 315 12 (.node 313 156 (.node 311 155 BST.leaf BST.leaf) BST.leaf) (.node 317 316 BST.leaf BST.leaf)) (.node 325 60 (.node 323 72 (.node 321 106 BST.leaf BST.leaf) BST.leaf) (.node 327 36 BST.leaf BST.leaf))))))) (.node 493 56 (.node 411 68 (.node 371 156 (.node 351 36 (.node 341 10 (.node 335 132 (.node 333 36 (.node 331 30 BST.leaf BST.leaf) BST.leaf) (.node 339 28 (.node 337 21 BST.leaf BST.leaf) BST.leaf)) (.node 347 346 (.node 345 44 (.node 343 147 BST.leaf BST.leaf) BST.leaf) (.node 349 348 BST.leaf BST.leaf))) (.node 361 342 (.node 357 24 (.node 355 140 (.node 353 88 BST.leaf BST.leaf) BST.leaf) (.node 359 179 BST.leaf BST.leaf)) (.node 367 183 (.node 365 36 (.node 363 110 BST.leaf BST.leaf) BST.leaf) (.node 369 60 BST.leaf BST.leaf)))) (.node 391 88 (.node 381 14 (.node 377 84 (.node 375 100 (.node 373 372 BST.leaf BST.leaf) BST.leaf) (.node 379 378 BST.leaf BST.leaf)) (.node 387 42 (.node 385 60 (.node 383 191 BST.leaf BST.leaf) BST.leaf) (.node 389 388 BST.leaf BST.leaf))) (.node 401 200 (.node 397 44 (.node 395 156 (.node 393 130 BST.leaf BST.leaf) BST.leaf) (.node 399 18 BST.leaf BST.leaf)) (.node 407 180 (.node 405 108 (.node 403 60 BST.leaf BST.leaf) BST.leaf) (.node 409 204 BST.leaf BST.leaf))))) (.node 453 30 (.node 433 72 (.node 423 138 (.node 417 138 (.node 415 164 (.node 413 174 BST.leaf BST.leaf) BST.leaf) (.node 421 420 (.node 419 418 BST.leaf BST.leaf) BST.leaf)) (.node 429 60 (.node 427 60 (.node 425 40 BST.leaf BST.leaf) BST.leaf) (.node 431 43 BST.leaf BST.leaf))) (.node 443 442 (.node 439 73 (.node 437 198 (.node 435 28 BST.leaf BST.leaf) BST.leaf) (.node 441 42 BST.leaf BST.leaf)) (.node 449 224 (.node 447 148 (.node 445 44 BST.leaf BST.leaf) BST.leaf) (.node 451 20 BST.leaf BST.leaf)))) (.node 473 70 (.node 463 231 (.node 459 72 (.node 457 76 (.node 455 12 BST.leaf BST.leaf) BST.leaf) (.node 461 460 BST.leaf BST.leaf)) (.node 469 66 (.node 467 466 (.node 465 20 BST.leaf BST.leaf) BST.leaf) (.node 471 52 BST.leaf BST.leaf))) (.node 483 66 (.node 479 239 (.node 477 156 (.node 475 180 BST.leaf BST.leaf) BST.leaf) (.node 481 36 BST.leaf BST.leaf)) (.node 489 162 (.node 487 243 (.node 485 48 BST.leaf BST.leaf) BST.leaf) (.node 491 490 BST.leaf BST.leaf)))))) (.node 575 220 (.node 535 212 (.node 515 204 (.node 505 100 (.node 499 166 (.node 497 105 (.node 495 60 BST.leaf BST.leaf) BST.leaf) (.node 503 251 (.node 501 166 BST.leaf BST.leaf) BST.leaf)) (.node 511 9 (.node 509 508 (.node 507 156 BST.leaf BST.leaf) BST.leaf) (.node 513 18 BST.leaf BST.leaf))) (.node 525 60 (.node 521 260 (.node 519 172 (.node 517 230 BST.leaf BST.leaf) BST.leaf) (.node 523 522 BST.leaf BST.leaf)) (.node 531 174 (.node 529 253 (.node 527 40 BST.leaf BST.leaf) BST.leaf) (.node 533 60 BST.leaf BST.leaf)))) (.node 555 36 (.node 545 36 (.node 541 540 (.node 539 210 (.node 537 178 BST.leaf BST.leaf) BST.leaf) (.node 543 180 BST.leaf BST.leaf)) (.node 551 252 (.node 549 60 (.node 547 546 BST.leaf BST.leaf) BST.leaf) (.node 553 39 BST.leaf BST.leaf))) (.node 565 28 (.node 561 40 (.node 559 84 (.node 557 556 BST.leaf BST.leaf) BST.leaf) (.node 563 562 BST.leaf BST.leaf)) (.node 571 114 (.node 569 284 (.node 567 54 BST.leaf BST.leaf) BST.leaf) (.node 573 190 BST.leaf BST.leaf))))) (.node 617 154 (.node 597 198 (.node 587 586 (.node 581 246 (.node 579 96 (.node 577 144 BST.leaf BST.leaf) BST.leaf) (.node 585 12 (.node 583 260 BST.leaf BST.leaf) BST.leaf)) (.node 593 148 (.node 591 196 (.node 589 90 BST.leaf BST.leaf) BST.leaf) (.node 595 24 BST.leaf BST.leaf))) (.node 607 303 (.node 603 66 (.node 601 25 (.node 599 299 BST.leaf BST.leaf) BST.leaf) (.node 605 220 BST.leaf BST.leaf)) (.node 613 612 (.node 611 276 (.node 609 84 BST.leaf BST.leaf) BST.leaf) (.node 615 20 BST.leaf BST.leaf)))) (.node 637 84 (.node 627 90 (.node 623 33 (.node 621 198 (.node 619 618 BST.leaf BST.leaf) BST.leaf) (.node 625 500 BST.leaf BST.leaf)) (.node 633 210 (.node 631 45 (.node 629 72 BST.leaf BST.leaf) BST.leaf) (.node 635 28 BST.leaf BST.leaf))) (.node 647 323 (.node 643 214 (.node 641 64 (.node 639 210 BST.leaf BST.leaf) BST.leaf) (.node 645 28 BST.leaf BST.leaf)) (.node 653 652 (.node 651 30 (.node 649 290 BST.leaf BST.leaf) BST.leaf) (.node 655 260 BST.leaf BST.leaf)))))))) (.node 985 196 (.node 821 820 (.node 739 246 (.node 699 58 (.node 679 48 (.node 669 74 (.node 663 24 (.node 661 660 (.node 659 658 BST.leaf BST.leaf) BST.leaf) (.node 667 308 (.node 665 36 BST.leaf BST.leaf) BST.leaf)) (.node 675 180 (.node 673 48 (.node 671 60 BST.leaf BST.leaf) BST.leaf) (.node 677 676 BST.leaf BST.leaf))) (.node 689 156 (.node 685 68 (.node 683 22 (.node 681 226 BST.leaf BST.leaf) BST.leaf) (.node 687 76 BST.leaf BST.leaf)) (.node 695 276 (.node 693 30 (.node 691 230 BST.leaf BST.leaf) BST.leaf) (.node 697 40 BST.leaf BST.leaf)))) (.node 719 359 (.node 709 708 (.node 705 92 (.node 703 36 (.node 701 700 BST.leaf BST.leaf) BST.leaf) (.node 707 300 BST.leaf BST.leaf)) (.node 715 60 (.node 713 55 (.node 711 78 BST.leaf BST.leaf) BST.leaf) (.node 717 238 BST.leaf BST.leaf))) (.node 729 486 (.node 725 140 (.node 723 24 (.node 721 51 BST.leaf BST.leaf) BST.leaf) (.node 727 121 BST.leaf BST.leaf)) (.node 735 84 (.node 733 244 (.node 731 56 BST.leaf BST.leaf) BST.leaf) (.node 737 330 BST.leaf BST.leaf))))) (.node 781 70 (.node 761 380 (.node 751 375 (.node 745 148 (.node 743 371 (.node 741 36 BST.leaf BST.leaf) BST.leaf) (.node 749 318 (.node 747 246 BST.leaf BST.leaf) BST.leaf)) (.node 757 756 (.node 755 60 (.node 753 50 BST.leaf BST.leaf) BST.leaf) (.node 759 110 BST.leaf BST.leaf))) (.node 771 16 (.node 767 348 (.node 765 24 (.node 763 36 BST.leaf BST.leaf) BST.leaf) (.node 769 384 BST.leaf BST.leaf)) (.node 777 36 (.node 775 20 (.node 773 772 BST.leaf BST.leaf) BST.leaf) (.node 779 180 BST.leaf BST.leaf)))) (.node 801 66 (.node 791 84 (.node 787 786 (.node 785 52 (.node 783 252 BST.leaf BST.leaf) BST.leaf) (.node 789 262 BST.leaf BST.leaf)) (.node 797 796 (.node 795 52 (.node 793 60 BST.leaf BST.leaf) BST.leaf) (.node 799 184 BST.leaf BST.leaf))) (.node 811 270 (.node 807 268 (.node 805 132 (.node 803 90 BST.leaf BST.leaf) BST.leaf) (.node 809 404 BST.leaf BST.leaf)) (.node 817 126 (.node 815 324 (.node 813 270 BST.leaf BST.leaf) BST.leaf) (.node 819 12 BST.leaf BST.leaf)))))) (.node 903 42 (.node 863 431 (.node 843 70 (.node 833 168 (.node 827 826 (.node 825 20 (.node 823 411 BST.leaf BST.leaf) BST.leaf) (.node 831 92 (.node 829 828 BST.leaf BST.leaf) BST.leaf)) (.node 839 419 (.node 837 90 (.node 835 332 BST.leaf BST.leaf) BST.leaf) (.node 841 812 BST.leaf BST.leaf))) (.node 853 852 (.node 849 94 (.node 847 330 (.node 845 156 BST.leaf BST.leaf) BST.leaf) (.node 851 396 BST.leaf BST.leaf)) (.node 859 858 (.node 857 428 (.node 855 36 BST.leaf BST.leaf) BST.leaf) (.node 861 60 BST.leaf BST.leaf)))) (.node 883 882 (.node 873 48 (.node 869 390 (.node 867 136 (.node 865 172 BST.leaf BST.leaf) BST.leaf) (.node 871 132 BST.leaf BST.leaf)) (.node 879 292 (.node 877 876 (.node 875 300 BST.leaf BST.leaf) BST.leaf) (.node 881 55 BST.leaf BST.leaf))) (.node 893 414 (.node 889 21 (.node 887 443 (.node 885 116 BST.leaf BST.leaf) BST.leaf) (.node 891 270 BST.leaf BST.leaf)) (.node 899 140 (.node 897 132 (.node 895 356 BST.leaf BST.leaf) BST.leaf) (.node 901 104 BST.leaf BST.leaf))))) (.node 945 36 (.node 925 180 (.node 915 60 (.node 909 300 (.node 907 906 (.node 905 180 BST.leaf BST.leaf) BST.leaf) (.node 913 410 (.node 911 91 BST.leaf BST.leaf) BST.leaf)) (.node 921 102 (.node 919 153 (.node 917 390 BST.leaf BST.leaf) BST.leaf) (.node 923 420 BST.leaf BST.leaf))) (.node 935 40 (.node 931 126 (.node 929 464 (.node 927 102 BST.leaf BST.leaf) BST.leaf) (.node 933 310 BST.leaf BST.leaf)) (.node 941 940 (.node 939 156 (.node 937 117 BST.leaf BST.leaf) BST.leaf) (.node 943 220 BST.leaf BST.leaf)))) (.node 965 96 (.node 955 380 (.node 951 316 (.node 949 36 (.node 947 946 BST.leaf BST.leaf) BST.leaf) (.node 953 68 BST.leaf BST.leaf)) (.node 961 155 (.node 959 204 (.node 957 140 BST.leaf BST.leaf) BST.leaf) (.node 963 318 BST.leaf BST.leaf))) (.node 975 60 (.node 971 194 (.node 969 72 (.node 967 483 BST.leaf BST.leaf) BST.leaf) (.node 973 138 BST.leaf BST.leaf)) (.node 981 36 (.node 979 110 (.node 977 488 BST.leaf BST.leaf) BST.leaf) (.node 983 491 BST.leaf BST.leaf))))))) (.node 1149 382 (.node 1067 240 (.node 1027 156 (.node 1007 468 (.node 997 332 (.node 991 495 (.node 989 154 (.node 987 138 BST.leaf BST.leaf) BST.leaf) (.node 995 396 (.node 993 30 BST.leaf BST.leaf) BST.leaf)) (.node 1003 232 (.node 1001 60 (.node 999 36 BST.leaf BST.leaf) BST.leaf) (.node 1005 132 BST.leaf BST.leaf))) (.node 1017 84 (.node 1013 92 (.node 1011 42 (.node 1009 504 BST.leaf BST.leaf) BST.leaf) (.node 1015 84 BST.leaf BST.leaf)) (.node 1023 10 (.node 1021 340 (.node 1019 1018 BST.leaf BST.leaf) BST.leaf) (.node 1025 20 BST.leaf BST.leaf)))) (.node 1047 348 (.node 1037 120 (.node 1033 258 (.node 1031 515 (.node 1029 294 BST.leaf BST.leaf) BST.leaf) (.node 1035 132 BST.leaf BST.leaf)) (.node 1043 444 (.node 1041 346 (.node 1039 519 BST.leaf BST.leaf) BST.leaf) (.node 1045 180 BST.leaf BST.leaf))) (.node 1057 15 (.node 1053 108 (.node 1051 350 (.node 1049 262 BST.leaf BST.leaf) BST.leaf) (.node 1055 420 BST.leaf BST.leaf)) (.node 1063 531 (.node 1061 1060 (.node 1059 88 BST.leaf BST.leaf) BST.leaf) (.node 1065 140 BST.leaf BST.leaf))))) (.node 1109 1108 (.node 1089 330 (.node 1079 492 (.node 1073 252 (.node 1071 24 (.node 1069 356 BST.leaf BST.leaf) BST.leaf) (.node 1077 358 (.node 1075 140 BST.leaf BST.leaf) BST.leaf)) (.node 1085 60 (.node 1083 342 (.node 1081 253 BST.leaf BST.leaf) BST.leaf) (.node 1087 543 BST.leaf BST.leaf))) (.node 1099 156 (.node 1095 36 (.node 1093 364 (.node 1091 1090 BST.leaf BST.leaf) BST.leaf) (.node 1097 274 BST.leaf BST.leaf)) (.node 1105 24 (.node 1103 29 (.node 1101 366 BST.leaf BST.leaf) BST.leaf) (.node 1107 180 BST.leaf BST.leaf)))) (.node 1129 564 (.node 1119 372 (.node 1115 148 (.node 1113 156 (.node 1111 100 BST.leaf BST.leaf) BST.leaf) (.node 1117 1116 BST.leaf BST.leaf)) (.node 1125 300 (.node 1123 1122 (.node 1121 522 BST.leaf BST.leaf) BST.leaf) (.node 1127 231 BST.leaf BST.leaf))) (.node 1139 264 (.node 1135 452 (.node 1133 510 (.node 1131 84 BST.leaf BST.leaf) BST.leaf) (.node 1137 378 BST.leaf BST.leaf)) (.node 1145 76 (.node 1143 42 (.node 1141 162 BST.leaf BST.leaf) BST.leaf) (.node 1147 180 BST.leaf BST.leaf)))))) (.node 1231 615 (.node 1191 44 (.node 1171 1170 (.node 1161 126 (.node 1155 60 (.node 1153 288 (.node 1151 575 BST.leaf BST.leaf) BST.leaf) (.node 1159 180 (.node 1157 132 BST.leaf BST.leaf) BST.leaf)) (.node 1167 388 (.node 1165 116 (.node 1163 166 BST.leaf BST.leaf) BST.leaf) (.node 1169 249 BST.leaf BST.leaf))) (.node 1181 236 (.node 1177 530 (.node 1175 460 (.node 1173 88 BST.leaf BST.leaf) BST.leaf) (.node 1179 390 BST.leaf BST.leaf)) (.node 1187 1186 (.node 1185 156 (.node 1183 156 BST.leaf BST.leaf) BST.leaf) (.node 1189 140 BST.leaf BST.leaf)))) (.node 1211 516 (.node 1201 300 (.node 1197 18 (.node 1195 476 (.node 1193 298 BST.leaf BST.leaf) BST.leaf) (.node 1199 180 BST.leaf BST.leaf)) (.node 1207 280 (.node 1205 24 (.node 1203 200 BST.leaf BST.leaf) BST.leaf) (.node 1209 60 BST.leaf BST.leaf))) (.node 1221 180 (.node 1217 152 (.node 1215 324 (.node 1213 1212 BST.leaf BST.leaf) BST.leaf) (.node 1219 572 BST.leaf BST.leaf)) (.node 1227 204 (.node 1225 420 (.node 1223 611 BST.leaf BST.leaf) BST.leaf) (.node 1229 1228 BST.leaf BST.leaf))))) (.node 1273 198 (.node 1253 534 (.node 1243 140 (.node 1237 1236 (.node 1235 36 (.node 1233 204 BST.leaf BST.leaf) BST.leaf) (.node 1241 72 (.node 1239 174 BST.leaf BST.leaf) BST.leaf)) (.node 1249 156 (.node 1247 28 (.node 1245 164 BST.leaf BST.leaf) BST.leaf) (.node 1251 138 BST.leaf BST.leaf))) (.node 1263 420 (.node 1259 1258 (.node 1257 418 (.node 1255 100 BST.leaf BST.leaf) BST.leaf) (.node 1261 48 BST.leaf BST.leaf)) (.node 1269 414 (.node 1267 180 (.node 1265 220 BST.leaf BST.leaf) BST.leaf) (.node 1271 20 BST.leaf BST.leaf)))) (.node 1293 86 (.node 1283 1282 (.node 1279 639 (.node 1277 1276 (.node 1275 40 BST.leaf BST.leaf) BST.leaf) (.node 1281 60 BST.leaf BST.leaf)) (.node 1289 161 (.node 1287 60 (.node 1285 16 BST.leaf BST.leaf) BST.leaf) (.node 1291 1290 BST.leaf BST.leaf))) (.node 1303 651 (.node 1299 72 (.node 1297 648 (.node 1295 36 BST.leaf BST.leaf) BST.leaf) (.node 1301 1300 BST.leaf BST.leaf)) (.node 1309 120 (.node 1307 1306 (.node 1305 84 BST.leaf BST.leaf) BST.leaf) (.node 1311 198 BST.leaf BST.leaf))))))))) (.node 1969 890 (.node 1641 546 (.node 1477 210 (.node 1395 60 (.node 1355 540 (.node 1335 44 (.node 1325 260 (.node 1319 659 (.node 1317 146 (.node 1315 524 BST.leaf BST.leaf) BST.leaf) (.node 1323 126 (.node 1321 60 BST.leaf BST.leaf) BST.leaf)) (.node 1331 1210 (.node 1329 442 (.node 1327 221 BST.leaf BST.leaf) BST.leaf) (.node 1333 70 BST.leaf BST.leaf))) (.node 1345 268 (.node 1341 444 (.node 1339 204 (.node 1337 285 BST.leaf BST.leaf) BST.leaf) (.node 1343 312 BST.leaf BST.leaf)) (.node 1351 96 (.node 1349 630 (.node 1347 224 BST.leaf BST.leaf) BST.leaf) (.node 1353 20 BST.leaf BST.leaf)))) (.node 1375 100 (.node 1365 12 (.node 1361 680 (.node 1359 30 (.node 1357 638 BST.leaf BST.leaf) BST.leaf) (.node 1363 644 BST.leaf BST.leaf)) (.node 1371 76 (.node 1369 1332 (.node 1367 683 BST.leaf BST.leaf) BST.leaf) (.node 1373 1372 BST.leaf BST.leaf))) (.node 1385 92 (.node 1381 1380 (.node 1379 588 (.node 1377 216 BST.leaf BST.leaf) BST.leaf) (.node 1383 460 BST.leaf BST.leaf)) (.node 1391 636 (.node 1389 462 (.node 1387 18 BST.leaf BST.leaf) BST.leaf) (.node 1393 99 BST.leaf BST.leaf))))) (.node 1437 478 (.node 1417 36 (.node 1407 66 (.node 1401 466 (.node 1399 233 (.node 1397 70 BST.leaf BST.leaf) BST.leaf) (.node 1405 140 (.node 1403 660 BST.leaf BST.leaf) BST.leaf)) (.node 1413 156 (.node 1411 328 (.node 1409 704 BST.leaf BST.leaf) BST.leaf) (.node 1415 188 BST.leaf BST.leaf))) (.node 1427 1426 (.node 1423 237 (.node 1421 84 (.node 1419 70 BST.leaf BST.leaf) BST.leaf) (.node 1425 180 BST.leaf BST.leaf)) (.node 1433 179 (.node 1431 468 (.node 1429 84 BST.leaf BST.leaf) BST.leaf) (.node 1435 60 BST.leaf BST.leaf)))) (.node 1457 115 (.node 1447 723 (.node 1443 36 (.node 1441 130 (.node 1439 719 BST.leaf BST.leaf) BST.leaf) (.node 1445 136 BST.leaf BST.leaf)) (.node 1453 1452 (.node 1451 1450 (.node 1449 66 BST.leaf BST.leaf) BST.leaf) (.node 1455 48 BST.leaf BST.leaf))) (.node 1467 162 (.node 1463 90 (.node 1461 486 (.node 1459 486 BST.leaf BST.leaf) BST.leaf) (.node 1465 292 BST.leaf BST.leaf)) (.node 1473 490 (.node 1471 245 (.node 1469 84 BST.leaf BST.leaf) BST.leaf) (.node 1475 580 BST.leaf BST.leaf)))))) (.node 1559 779 (.node 1519 105 (.node 1499 1498 (.node 1489 744 (.node 1483 1482 (.node 1481 370 (.node 1479 56 BST.leaf BST.leaf) BST.leaf) (.node 1487 743 (.node 1485 180 BST.leaf BST.leaf) BST.leaf)) (.node 1495 132 (.node 1493 1492 (.node 1491 210 BST.leaf BST.leaf) BST.leaf) (.node 1497 166 BST.leaf BST.leaf))) (.node 1509 502 (.node 1505 84 (.node 1503 498 (.node 1501 234 BST.leaf BST.leaf) BST.leaf) (.node 1507 340 BST.leaf BST.leaf)) (.node 1515 100 (.node 1513 88 (.node 1511 755 BST.leaf BST.leaf) BST.leaf) (.node 1517 180 BST.leaf BST.leaf)))) (.node 1539 54 (.node 1529 690 (.node 1525 60 (.node 1523 1522 (.node 1521 156 BST.leaf BST.leaf) BST.leaf) (.node 1527 508 BST.leaf BST.leaf)) (.node 1535 204 (.node 1533 18 (.node 1531 1530 BST.leaf BST.leaf) BST.leaf) (.node 1537 364 BST.leaf BST.leaf))) (.node 1549 1548 (.node 1545 204 (.node 1543 771 (.node 1541 66 BST.leaf BST.leaf) BST.leaf) (.node 1547 24 BST.leaf BST.leaf)) (.node 1555 620 (.node 1553 194 (.node 1551 230 BST.leaf BST.leaf) BST.leaf) (.node 1557 516 BST.leaf BST.leaf))))) (.node 1601 400 (.node 1581 40 (.node 1571 1570 (.node 1565 156 (.node 1563 260 (.node 1561 111 BST.leaf BST.leaf) BST.leaf) (.node 1569 522 (.node 1567 783 BST.leaf BST.leaf) BST.leaf)) (.node 1577 738 (.node 1575 60 (.node 1573 660 BST.leaf BST.leaf) BST.leaf) (.node 1579 526 BST.leaf BST.leaf))) (.node 1591 252 (.node 1587 506 (.node 1585 316 (.node 1583 791 BST.leaf BST.leaf) BST.leaf) (.node 1589 678 BST.leaf BST.leaf)) (.node 1597 532 (.node 1595 140 (.node 1593 522 BST.leaf BST.leaf) BST.leaf) (.node 1599 60 BST.leaf BST.leaf)))) (.node 1621 1620 (.node 1611 534 (.node 1607 803 (.node 1605 212 (.node 1603 228 BST.leaf BST.leaf) BST.leaf) (.node 1609 201 BST.leaf BST.leaf)) (.node 1617 210 (.node 1615 72 (.node 1613 52 BST.leaf BST.leaf) BST.leaf) (.node 1619 1618 BST.leaf BST.leaf))) (.node 1631 87 (.node 1627 542 (.node 1625 300 (.node 1623 540 BST.leaf BST.leaf) BST.leaf) (.node 1629 180 BST.leaf BST.leaf)) (.node 1637 1636 (.node 1635 36 (.node 1633 385 BST.leaf BST.leaf) BST.leaf) (.node 1639 740 BST.leaf BST.leaf))))))) (.node 1805 684 (.node 1723 574 (.node 1683 120 (.node 1663 831 (.node 1653 252 (.node 1647 180 (.node 1645 276 (.node 1643 260 BST.leaf BST.leaf) BST.leaf) (.node 1651 84 (.node 1649 48 BST.leaf BST.leaf) BST.leaf)) (.node 1659 78 (.node 1657 92 (.node 1655 60 BST.leaf BST.leaf) BST.leaf) (.node 1661 30 BST.leaf BST.leaf))) (.node 1673 357 (.node 1669 1668 (.node 1667 1666 (.node 1665 36 BST.leaf BST.leaf) BST.leaf) (.node 1671 556 BST.leaf BST.leaf)) (.node 1679 99 (.node 1677 84 (.node 1675 660 BST.leaf BST.leaf) BST.leaf) (.node 1681 820 BST.leaf BST.leaf)))) (.node 1703 780 (.node 1693 1692 (.node 1689 562 (.node 1687 24 (.node 1685 84 BST.leaf BST.leaf) BST.leaf) (.node 1691 198 BST.leaf BST.leaf)) (.node 1699 566 (.node 1697 848 (.node 1695 28 BST.leaf BST.leaf) BST.leaf) (.node 1701 162 BST.leaf BST.leaf))) (.node 1713 114 (.node 1709 244 (.node 1707 284 (.node 1705 20 BST.leaf BST.leaf) BST.leaf) (.node 1711 812 BST.leaf BST.leaf)) (.node 1719 570 (.node 1717 200 (.node 1715 588 BST.leaf BST.leaf) BST.leaf) (.node 1721 215 BST.leaf BST.leaf))))) (.node 1765 88 (.node 1745 348 (.node 1735 692 (.node 1729 36 (.node 1727 260 (.node 1725 220 BST.leaf BST.leaf) BST.leaf) (.node 1733 1732 (.node 1731 144 BST.leaf BST.leaf) BST.leaf)) (.node 1741 1740 (.node 1739 828 (.node 1737 96 BST.leaf BST.leaf) BST.leaf) (.node 1743 246 BST.leaf BST.leaf))) (.node 1755 36 (.node 1751 408 (.node 1749 260 (.node 1747 1746 BST.leaf BST.leaf) BST.leaf) (.node 1753 146 BST.leaf BST.leaf)) (.node 1761 586 (.node 1759 879 (.node 1757 150 BST.leaf BST.leaf) BST.leaf) (.node 1763 140 BST.leaf BST.leaf)))) (.node 1785 24 (.node 1775 140 (.node 1771 330 (.node 1769 420 (.node 1767 90 BST.leaf BST.leaf) BST.leaf) (.node 1773 588 BST.leaf BST.leaf)) (.node 1781 204 (.node 1779 148 (.node 1777 74 BST.leaf BST.leaf) BST.leaf) (.node 1783 891 BST.leaf BST.leaf))) (.node 1795 716 (.node 1791 198 (.node 1789 596 (.node 1787 1786 BST.leaf BST.leaf) BST.leaf) (.node 1793 810 BST.leaf BST.leaf)) (.node 1801 25 (.node 1799 48 (.node 1797 598 BST.leaf BST.leaf) BST.leaf) (.node 1803 50 BST.leaf BST.leaf)))))) (.node 1887 72 (.node 1847 923 (.node 1827 84 (.node 1817 429 (.node 1811 362 (.node 1809 198 (.node 1807 276 BST.leaf BST.leaf) BST.leaf) (.node 1815 220 (.node 1813 252 BST.leaf BST.leaf) BST.leaf)) (.node 1823 911 (.node 1821 606 (.node 1819 424 BST.leaf BST.leaf) BST.leaf) (.node 1825 180 BST.leaf BST.leaf))) (.node 1837 830 (.node 1833 276 (.node 1831 305 (.node 1829 290 BST.leaf BST.leaf) BST.leaf) (.node 1835 732 BST.leaf BST.leaf)) (.node 1843 144 (.node 1841 393 (.node 1839 612 BST.leaf BST.leaf) BST.leaf) (.node 1845 60 BST.leaf BST.leaf)))) (.node 1867 1866 (.node 1857 618 (.node 1853 72 (.node 1851 154 (.node 1849 602 BST.leaf BST.leaf) BST.leaf) (.node 1855 156 BST.leaf BST.leaf)) (.node 1863 594 (.node 1861 1860 (.node 1859 780 BST.leaf BST.leaf) BST.leaf) (.node 1865 372 BST.leaf BST.leaf))) (.node 1877 1876 (.node 1873 936 (.node 1871 935 (.node 1869 66 BST.leaf BST.leaf) BST.leaf) (.node 1875 500 BST.leaf BST.leaf)) (.node 1883 804 (.node 1881 90 (.node 1879 939 BST.leaf BST.leaf) BST.leaf) (.node 1885 84 BST.leaf BST.leaf))))) (.node 1929 214 (.node 1909 902 (.node 1899 210 (.node 1893 90 (.node 1891 60 (.node 1889 472 BST.leaf BST.leaf) BST.leaf) (.node 1897 135 (.node 1895 756 BST.leaf BST.leaf) BST.leaf)) (.node 1905 28 (.node 1903 860 (.node 1901 1900 BST.leaf BST.leaf) BST.leaf) (.node 1907 1906 BST.leaf BST.leaf))) (.node 1919 900 (.node 1915 764 (.node 1913 239 (.node 1911 84 BST.leaf BST.leaf) BST.leaf) (.node 1917 630 BST.leaf BST.leaf)) (.node 1925 60 (.node 1923 64 (.node 1921 56 BST.leaf BST.leaf) BST.leaf) (.node 1927 460 BST.leaf BST.leaf)))) (.node 1949 1948 (.node 1939 276 (.node 1935 84 (.node 1933 644 (.node 1931 1930 BST.leaf BST.leaf) BST.leaf) (.node 1937 444 BST.leaf BST.leaf)) (.node 1945 388 (.node 1943 924 (.node 1941 646 BST.leaf BST.leaf) BST.leaf) (.node 1947 290 BST.leaf BST.leaf))) (.node 1959 652 (.node 1955 88 (.node 1953 30 (.node 1951 975 BST.leaf BST.leaf) BST.leaf) (.node 1957 306 BST.leaf BST.leaf)) (.node 1965 260 (.node 1963 60 (.node 1961 468 BST.leaf BST.leaf) BST.leaf) (.node 1967 210 BST.leaf BST.leaf)))))))) (.node 3481 3422 (.node 2449 195 (.node 2157 718 (.node 2031 676 (.node 1991 180 (.node 1981 282 (.node 1975 780 (.node 1973 1972 (.node 1971 18 BST.leaf BST.leaf) BST.leaf) (.node 1979 1978 (.node 1977 658 BST.leaf BST.leaf) BST.leaf)) (.node 1987 1986 (.node 1985 44 (.node 1983 660 BST.leaf BST.leaf) BST.leaf) (.node 1989 24 BST.leaf BST.leaf))) (.node 2001 308 (.node 1997 1996 (.node 1995 36 (.node 1993 996 BST.leaf BST.leaf) BST.leaf) (.node 1999 333 BST.leaf BST.leaf)) (.node 2017 336 (.node 2009 420 (.node 2003 286 BST.leaf BST.leaf) BST.leaf) (.node 2025 540 BST.leaf BST.leaf)))) (.node 2089 29 (.node 2053 2052 (.node 2037 48 (.node 2035 180 (.node 2033 954 BST.leaf BST.leaf) BST.leaf) (.node 2041 156 BST.leaf BST.leaf)) (.node 2077 330 (.node 2071 36 (.node 2065 348 BST.leaf BST.leaf) BST.leaf) (.node 2081 1040 BST.leaf BST.leaf))) (.node 2129 532 (.node 2113 44 (.node 2105 420 (.node 2101 190 BST.leaf BST.leaf) BST.leaf) (.node 2121 300 BST.leaf BST.leaf)) (.node 2143 51 (.node 2141 2140 (.node 2137 1068 BST.leaf BST.leaf) BST.leaf) (.node 2149 102 BST.leaf BST.leaf))))) (.node 2297 1148 (.node 2225 220 (.node 2197 2028 (.node 2173 260 (.node 2169 24 (.node 2161 1080 BST.leaf BST.leaf) BST.leaf) (.node 2185 396 (.node 2181 242 BST.leaf BST.leaf) BST.leaf)) (.node 2217 246 (.node 2215 884 (.node 2209 1081 BST.leaf BST.leaf) BST.leaf) (.node 2221 2220 BST.leaf BST.leaf))) (.node 2265 60 (.node 2249 516 (.node 2245 224 (.node 2233 420 BST.leaf BST.leaf) BST.leaf) (.node 2257 180 BST.leaf BST.leaf)) (.node 2289 36 (.node 2281 190 (.node 2269 2268 BST.leaf BST.leaf) BST.leaf) (.node 2293 2292 BST.leaf BST.leaf)))) (.node 2377 1188 (.node 2341 780 (.node 2311 1155 (.node 2305 460 (.node 2301 348 BST.leaf BST.leaf) BST.leaf) (.node 2329 136 BST.leaf BST.leaf)) (.node 2361 786 (.node 2353 180 (.node 2345 132 BST.leaf BST.leaf) BST.leaf) (.node 2373 84 BST.leaf BST.leaf))) (.node 2413 126 (.node 2401 1029 (.node 2393 598 (.node 2385 156 BST.leaf BST.leaf) BST.leaf) (.node 2409 90 BST.leaf BST.leaf)) (.node 2431 120 (.node 2425 240 (.node 2421 804 BST.leaf BST.leaf) BST.leaf) (.node 2437 2436 BST.leaf BST.leaf)))))) (.node 2901 966 (.node 2633 1316 (.node 2545 508 (.node 2485 420 (.node 2465 56 (.node 2461 1166 (.node 2457 36 BST.leaf BST.leaf) BST.leaf) (.node 2473 618 (.node 2471 264 BST.leaf BST.leaf) BST.leaf)) (.node 2517 838 (.node 2497 1130 (.node 2491 1196 BST.leaf BST.leaf) BST.leaf) (.node 2521 1260 BST.leaf BST.leaf))) (.node 2585 460 (.node 2577 858 (.node 2565 36 (.node 2553 396 BST.leaf BST.leaf) BST.leaf) (.node 2581 308 BST.leaf BST.leaf)) (.node 2609 1304 (.node 2601 408 (.node 2593 81 BST.leaf BST.leaf) BST.leaf) (.node 2613 132 BST.leaf BST.leaf)))) (.node 2745 60 (.node 2671 445 (.node 2661 886 (.node 2653 378 (.node 2641 414 BST.leaf BST.leaf) BST.leaf) (.node 2665 60 BST.leaf BST.leaf)) (.node 2707 2706 (.node 2705 540 (.node 2701 36 BST.leaf BST.leaf) BST.leaf) (.node 2737 264 BST.leaf BST.leaf))) (.node 2853 948 (.node 2801 1400 (.node 2773 1334 (.node 2761 50 BST.leaf BST.leaf) BST.leaf) (.node 2809 2756 BST.leaf BST.leaf)) (.node 2873 312 (.node 2863 204 (.node 2857 102 BST.leaf BST.leaf) BST.leaf) (.node 2899 444 BST.leaf BST.leaf))))) (.node 3169 1584 (.node 3049 762 (.node 2989 420 (.node 2959 1340 (.node 2953 492 (.node 2905 492 BST.leaf BST.leaf) BST.leaf) (.node 2985 396 (.node 2965 148 BST.leaf BST.leaf) BST.leaf)) (.node 3025 220 (.node 2997 108 (.node 2991 332 BST.leaf BST.leaf) BST.leaf) (.node 3045 84 BST.leaf BST.leaf))) (.node 3109 444 (.node 3091 70 (.node 3081 156 (.node 3061 204 BST.leaf BST.leaf) BST.leaf) (.node 3097 162 BST.leaf BST.leaf)) (.node 3145 72 (.node 3141 348 (.node 3121 156 BST.leaf BST.leaf) BST.leaf) (.node 3151 748 BST.leaf BST.leaf)))) (.node 3333 100 (.node 3265 652 (.node 3237 492 (.node 3217 804 (.node 3205 64 BST.leaf BST.leaf) BST.leaf) (.node 3241 231 BST.leaf BST.leaf)) (.node 3305 660 (.node 3277 28 (.node 3273 1090 BST.leaf BST.leaf) BST.leaf) (.node 3321 540 BST.leaf BST.leaf))) (.node 3391 113 (.node 3361 168 (.node 3353 717 (.node 3337 805 BST.leaf BST.leaf) BST.leaf) (.node 3385 676 BST.leaf BST.leaf)) (.node 3445 156 (.node 3433 1716 (.node 3401 1602 BST.leaf BST.leaf) BST.leaf) (.node 3465 60 BST.leaf BST.leaf))))))) (.node 6631 1044 (.node 4281 1426 (.node 3861 180 (.node 3721 3660 (.node 3565 220 (.node 3529 882 (.node 3499 3498 (.node 3493 498 BST.leaf BST.leaf) BST.leaf) (.node 3553 360 (.node 3545 708 BST.leaf BST.leaf) BST.leaf)) (.node 3601 276 (.node 3589 144 (.node 3573 132 BST.leaf BST.leaf) BST.leaf) (.node 3697 1848 BST.leaf BST.leaf))) (.node 3793 1896 (.node 3753 414 (.node 3741 28 (.node 3733 3732 BST.leaf BST.leaf) BST.leaf) (.node 3781 198 BST.leaf BST.leaf)) (.node 3813 20 (.node 3811 612 (.node 3801 180 BST.leaf BST.leaf) BST.leaf) (.node 3821 764 BST.leaf BST.leaf)))) (.node 3993 1210 (.node 3949 1790 (.node 3913 84 (.node 3897 72 (.node 3865 772 BST.leaf BST.leaf) BST.leaf) (.node 3945 524 BST.leaf BST.leaf)) (.node 3973 476 (.node 3961 232 (.node 3957 1318 BST.leaf BST.leaf) BST.leaf) (.node 3985 796 BST.leaf BST.leaf))) (.node 4141 100 (.node 4057 169 (.node 4021 4020 (.node 4003 4002 BST.leaf BST.leaf) BST.leaf) (.node 4105 820 BST.leaf BST.leaf)) (.node 4201 525 (.node 4193 897 (.node 4177 87 BST.leaf BST.leaf) BST.leaf) (.node 4249 303 BST.leaf BST.leaf))))) (.node 4951 2475 (.node 4753 336 (.node 4585 780 (.node 4411 200 (.node 4361 231 (.node 4285 428 BST.leaf BST.leaf) BST.leaf) (.node 4537 348 (.node 4441 2220 BST.leaf BST.leaf) BST.leaf)) (.node 4681 15 (.node 4633 140 (.node 4601 742 BST.leaf BST.leaf) BST.leaf) (.node 4709 184 BST.leaf BST.leaf))) (.node 4841 1173 (.node 4785 140 (.node 4777 280 (.node 4761 1518 BST.leaf BST.leaf) BST.leaf) (.node 4807 990 BST.leaf BST.leaf)) (.node 4921 36 (.node 4901 1092 (.node 4873 2210 BST.leaf BST.leaf) BST.leaf) (.node 4933 4932 BST.leaf BST.leaf)))) (.node 5513 1332 (.node 5371 260 (.node 5195 2076 (.node 5149 270 (.node 5041 2485 BST.leaf BST.leaf) BST.leaf) (.node 5273 2636 BST.leaf BST.leaf)) (.node 5461 14 (.node 5413 1804 (.node 5401 490 BST.leaf BST.leaf) BST.leaf) (.node 5475 180 BST.leaf BST.leaf))) (.node 5833 306 (.node 5689 711 (.node 5581 124 (.node 5545 1108 BST.leaf BST.leaf) BST.leaf) (.node 5705 324 BST.leaf BST.leaf)) (.node 6121 1530 (.node 6073 3036 (.node 5881 1470 BST.leaf BST.leaf) BST.leaf) (.node 6229 6228 BST.leaf BST.leaf)))))) (.node 13945 2788 (.node 8737 4368 (.node 7909 3590 (.node 7309 1044 (.node 6845 1332 (.node 6661 2220 (.node 6649 180 BST.leaf BST.leaf) BST.leaf) (.node 7217 1545 (.node 6997 2332 BST.leaf BST.leaf) BST.leaf)) (.node 7465 1492 (.node 7351 525 (.node 7321 1220 BST.leaf BST.leaf) BST.leaf) (.node 7651 1092 BST.leaf BST.leaf))) (.node 8353 464 (.node 8041 280 (.node 8005 400 (.node 7993 999 BST.leaf BST.leaf) BST.leaf) (.node 8121 2706 BST.leaf BST.leaf)) (.node 8569 180 (.node 8541 36 (.node 8401 135 BST.leaf BST.leaf) BST.leaf) (.node 8641 4320 BST.leaf BST.leaf)))) (.node 11471 155 (.node 9329 4410 (.node 8953 639 (.node 8881 4346 (.node 8817 2938 BST.leaf BST.leaf) BST.leaf) (.node 9109 3036 BST.leaf BST.leaf)) (.node 10825 360 (.node 10771 3590 (.node 9865 1972 BST.leaf BST.leaf) BST.leaf) (.node 11161 310 BST.leaf BST.leaf))) (.node 12961 996 (.node 12145 2076 (.node 11833 5916 (.node 11753 99 BST.leaf BST.leaf) BST.leaf) (.node 12457 1557 BST.leaf BST.leaf)) (.node 13225 5060 (.node 13105 2620 (.node 13039 696 BST.leaf BST.leaf) BST.leaf) (.node 13231 1300 BST.leaf BST.leaf))))) (.node 37297 180 (.node 19145 1092 (.node 15721 1287 (.node 14917 2130 (.node 14361 4786 (.node 14301 678 BST.leaf BST.leaf) BST.leaf) (.node 15181 1656 BST.leaf BST.leaf)) (.node 17041 2840 (.node 16729 697 (.node 16561 2760 BST.leaf BST.leaf) BST.leaf) (.node 17749 17748 BST.leaf BST.leaf))) (.node 26791 549 (.node 19881 6486 (.node 19657 8930 (.node 19321 19182 BST.leaf BST.leaf) BST.leaf) (.node 25945 5188 BST.leaf BST.leaf)) (.node 35881 676 (.node 35497 1380 (.node 31129 2223 BST.leaf BST.leaf) BST.leaf) (.node 36505 3108 BST.leaf BST.leaf)))) (.node 93325 18660 (.node 57247 12870 (.node 38881 19082 (.node 38365 3836 (.node 37441 1440 BST.leaf BST.leaf) BST.leaf) (.node 42197 42196 BST.leaf BST.leaf)) (.node 84393 7032 (.node 66361 33180 (.node 64351 6636 BST.leaf BST.leaf) BST.leaf) (.node 91417 2828 BST.leaf BST.leaf))) (.node 201241 3796 (.node 111961 9231 (.node 100621 33540 (.node 99541 2340 BST.leaf BST.leaf) BST.leaf) (.node 134161 67080 BST.leaf BST.leaf)) (.node 223777 2052 (.node 223561 3108 (.node 204985 37260 BST.leaf BST.leaf) BST.leaf) (.node 225721 2565 BST.leaf BST.leaf))))))))))

theorem checkTree_ok : checkTree TREE = true := by decide +kernel

theorem next_one : OMA.S_oeis_a306833.next 1 = 2 := by
  unfold OMA.S_oeis_a306833.next
  rw [dif_pos (by decide : Odd 1), Nat.find_eq_iff]
  refine ⟨⟨by omega, by decide⟩, fun j hj ⟨h1, _⟩ => by omega⟩

def reachEven : ℕ → ℕ → Bool
  | 0, x => x % 2 == 0
  | fuel + 1, x =>
    if x % 2 == 0 then true
    else if x == 1 then true
    else
      match TREE.lookup x with
      | none => false
      | some d => reachEven fuel (d * ((x - 1) / d + 1) + 1)

theorem reachEven_sound : ∀ fuel x, reachEven fuel x = true →
    ∃ n : ℕ, Even (OMA.S_oeis_a306833.next^[n] x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    exact ⟨0, Nat.even_iff.mpr (beq_iff_eq.mp h)⟩
  | succ f ih =>
    intro x h
    unfold reachEven at h
    by_cases hev : x % 2 = 0
    · exact ⟨0, Nat.even_iff.mpr hev⟩
    · have hevb : (x % 2 == 0) = false := beq_false_of_ne hev
      rw [hevb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hx1 : x = 1
      · subst hx1
        exact ⟨1, by simp [next_one]⟩
      · have hx1b : (x == 1) = false := beq_false_of_ne hx1
        rw [hx1b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hlook : TREE.lookup x with
        | none => rw [hlook] at h; simp at h
        | some d =>
          rw [hlook] at h
          have hcert := lookup_cert TREE checkTree_ok x d hlook
          have hnx := next_eq_of_certNode x d hcert
          obtain ⟨n, hn⟩ := ih _ h
          exact ⟨n + 1, by rw [Function.iterate_succ_apply, hnx]; exact hn⟩

def checkAll : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, x => reachEven 26 x && checkAll c (x + 1)

theorem checkAll_ok : checkAll 2001 0 = true := by decide +kernel

theorem checkAll_sound : ∀ c x, checkAll c x = true →
    ∀ m, x ≤ m → m < x + c → ∃ n : ℕ, Even (OMA.S_oeis_a306833.next^[n] m) := by
  intro c
  induction c with
  | zero => intro x _ m h1 h2; omega
  | succ c ih =>
    intro x hc m h1 h2
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact reachEven_sound 26 x hc.1
    · exact ih (x + 1) hc.2 m (by omega) (by omega)

end OMA.A306833R2H1

theorem OMA.solution : OMA.R_oeis_a306833_R2.H1 := by
  intro c hc
  exact OMA.A306833R2H1.checkAll_sound 2001 0 OMA.A306833R2H1.checkAll_ok c (by omega) (by omega)
