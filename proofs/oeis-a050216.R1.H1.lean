import OMAReductions.R_oeis_a050216_R1

-- Credit: @para1lel
-- Source: https://oeis.org/A050216 (Brocard's conjecture)
-- The local counts establish the indices of consecutive primes. Four explicit
-- interval witnesses then certify each lower bound without counting all primes.

namespace BrocardCertificate

open OMA.S_oeis_a050216

private theorem extend_count (p gap : ℕ) {i : ℕ}
    (prev : Nat.count Nat.Prime p = i)
    (span : Nat.count (fun k => (p + k).Prime) gap = 1) :
    Nat.count Nat.Prime (p + gap) = i + 1 := by
  rw [Nat.count_add, prev, span]

private theorem indexedPrime (i p : ℕ) (hp : p.Prime)
    (count : Nat.count Nat.Prime p = i - 1) : pr i = p := by
  rw [pr, ← count, Nat.nth_count hp]

private theorem interval_lower_bound (i p q w x y z : ℕ) (hi : i ≠ 0)
    (hp : pr i = p) (hq : pr (i + 1) = q)
    (hw : w.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (ordered : p ^ 2 < w ∧ w < x ∧ x < y ∧ y < z ∧ z < q ^ 2) : 4 ≤ a i := by
  rw [a, if_neg hi, hp, hq]
  let s : Set ℕ := {b | b.Prime ∧ p ^ 2 < b ∧ b < q ^ 2}
  let witnesses : Finset ℕ := {w, x, y, z}
  have hcard : witnesses.card = 4 := by
    simp [witnesses, show w ≠ x by omega, show w ≠ y by omega, show w ≠ z by omega,
      show x ≠ y by omega, show x ≠ z by omega, show y ≠ z by omega]
  have hsub : (witnesses : Set ℕ) ⊆ s := by
    intro b hb
    simp [witnesses] at hb
    rcases hb with rfl | rfl | rfl | rfl
    all_goals exact ⟨by assumption, by omega, by omega⟩
  have hfin : s.Finite := (Set.finite_lt_nat (q ^ 2)).subset (fun _ hb => hb.2.2)
  calc
    4 = (witnesses : Set ℕ).ncard := by rw [Set.ncard_coe_finset, hcard]
    _ ≤ s.ncard := Set.ncard_le_ncard hsub hfin

private theorem count1 : Nat.count Nat.Prime 2 = 0 := by decide +kernel


private theorem count2 : Nat.count Nat.Prime 3 = 1 :=
  extend_count 2 1 count1 (by decide +kernel)

private theorem count3 : Nat.count Nat.Prime 5 = 2 :=
  extend_count 3 2 count2 (by decide +kernel)

private theorem count4 : Nat.count Nat.Prime 7 = 3 :=
  extend_count 5 2 count3 (by decide +kernel)

private theorem count5 : Nat.count Nat.Prime 11 = 4 :=
  extend_count 7 4 count4 (by decide +kernel)

private theorem count6 : Nat.count Nat.Prime 13 = 5 :=
  extend_count 11 2 count5 (by decide +kernel)

private theorem count7 : Nat.count Nat.Prime 17 = 6 :=
  extend_count 13 4 count6 (by decide +kernel)

private theorem count8 : Nat.count Nat.Prime 19 = 7 :=
  extend_count 17 2 count7 (by decide +kernel)

private theorem count9 : Nat.count Nat.Prime 23 = 8 :=
  extend_count 19 4 count8 (by decide +kernel)

private theorem count10 : Nat.count Nat.Prime 29 = 9 :=
  extend_count 23 6 count9 (by decide +kernel)

private theorem count11 : Nat.count Nat.Prime 31 = 10 :=
  extend_count 29 2 count10 (by decide +kernel)

private theorem count12 : Nat.count Nat.Prime 37 = 11 :=
  extend_count 31 6 count11 (by decide +kernel)

private theorem count13 : Nat.count Nat.Prime 41 = 12 :=
  extend_count 37 4 count12 (by decide +kernel)

private theorem count14 : Nat.count Nat.Prime 43 = 13 :=
  extend_count 41 2 count13 (by decide +kernel)

private theorem count15 : Nat.count Nat.Prime 47 = 14 :=
  extend_count 43 4 count14 (by decide +kernel)

private theorem count16 : Nat.count Nat.Prime 53 = 15 :=
  extend_count 47 6 count15 (by decide +kernel)

private theorem count17 : Nat.count Nat.Prime 59 = 16 :=
  extend_count 53 6 count16 (by decide +kernel)

private theorem count18 : Nat.count Nat.Prime 61 = 17 :=
  extend_count 59 2 count17 (by decide +kernel)

private theorem count19 : Nat.count Nat.Prime 67 = 18 :=
  extend_count 61 6 count18 (by decide +kernel)

private theorem count20 : Nat.count Nat.Prime 71 = 19 :=
  extend_count 67 4 count19 (by decide +kernel)

private theorem count21 : Nat.count Nat.Prime 73 = 20 :=
  extend_count 71 2 count20 (by decide +kernel)

private theorem count22 : Nat.count Nat.Prime 79 = 21 :=
  extend_count 73 6 count21 (by decide +kernel)

private theorem count23 : Nat.count Nat.Prime 83 = 22 :=
  extend_count 79 4 count22 (by decide +kernel)

private theorem count24 : Nat.count Nat.Prime 89 = 23 :=
  extend_count 83 6 count23 (by decide +kernel)

private theorem count25 : Nat.count Nat.Prime 97 = 24 :=
  extend_count 89 8 count24 (by decide +kernel)

private theorem count26 : Nat.count Nat.Prime 101 = 25 :=
  extend_count 97 4 count25 (by decide +kernel)

private theorem count27 : Nat.count Nat.Prime 103 = 26 :=
  extend_count 101 2 count26 (by decide +kernel)

private theorem count28 : Nat.count Nat.Prime 107 = 27 :=
  extend_count 103 4 count27 (by decide +kernel)

private theorem count29 : Nat.count Nat.Prime 109 = 28 :=
  extend_count 107 2 count28 (by decide +kernel)

private theorem count30 : Nat.count Nat.Prime 113 = 29 :=
  extend_count 109 4 count29 (by decide +kernel)

private theorem count31 : Nat.count Nat.Prime 127 = 30 :=
  extend_count 113 14 count30 (by decide +kernel)

private theorem count32 : Nat.count Nat.Prime 131 = 31 :=
  extend_count 127 4 count31 (by decide +kernel)

private theorem count33 : Nat.count Nat.Prime 137 = 32 :=
  extend_count 131 6 count32 (by decide +kernel)

private theorem count34 : Nat.count Nat.Prime 139 = 33 :=
  extend_count 137 2 count33 (by decide +kernel)

private theorem count35 : Nat.count Nat.Prime 149 = 34 :=
  extend_count 139 10 count34 (by decide +kernel)

private theorem count36 : Nat.count Nat.Prime 151 = 35 :=
  extend_count 149 2 count35 (by decide +kernel)

private theorem count37 : Nat.count Nat.Prime 157 = 36 :=
  extend_count 151 6 count36 (by decide +kernel)

private theorem count38 : Nat.count Nat.Prime 163 = 37 :=
  extend_count 157 6 count37 (by decide +kernel)

private theorem count39 : Nat.count Nat.Prime 167 = 38 :=
  extend_count 163 4 count38 (by decide +kernel)

private theorem count40 : Nat.count Nat.Prime 173 = 39 :=
  extend_count 167 6 count39 (by decide +kernel)

private theorem count41 : Nat.count Nat.Prime 179 = 40 :=
  extend_count 173 6 count40 (by decide +kernel)

private theorem count42 : Nat.count Nat.Prime 181 = 41 :=
  extend_count 179 2 count41 (by decide +kernel)

private theorem count43 : Nat.count Nat.Prime 191 = 42 :=
  extend_count 181 10 count42 (by decide +kernel)

private theorem count44 : Nat.count Nat.Prime 193 = 43 :=
  extend_count 191 2 count43 (by decide +kernel)

private theorem count45 : Nat.count Nat.Prime 197 = 44 :=
  extend_count 193 4 count44 (by decide +kernel)

private theorem count46 : Nat.count Nat.Prime 199 = 45 :=
  extend_count 197 2 count45 (by decide +kernel)

private theorem count47 : Nat.count Nat.Prime 211 = 46 :=
  extend_count 199 12 count46 (by decide +kernel)

private theorem count48 : Nat.count Nat.Prime 223 = 47 :=
  extend_count 211 12 count47 (by decide +kernel)

private theorem count49 : Nat.count Nat.Prime 227 = 48 :=
  extend_count 223 4 count48 (by decide +kernel)

private theorem count50 : Nat.count Nat.Prime 229 = 49 :=
  extend_count 227 2 count49 (by decide +kernel)

private theorem count51 : Nat.count Nat.Prime 233 = 50 :=
  extend_count 229 4 count50 (by decide +kernel)

private theorem count52 : Nat.count Nat.Prime 239 = 51 :=
  extend_count 233 6 count51 (by decide +kernel)

private theorem count53 : Nat.count Nat.Prime 241 = 52 :=
  extend_count 239 2 count52 (by decide +kernel)

private theorem count54 : Nat.count Nat.Prime 251 = 53 :=
  extend_count 241 10 count53 (by decide +kernel)

private theorem count55 : Nat.count Nat.Prime 257 = 54 :=
  extend_count 251 6 count54 (by decide +kernel)

private theorem count56 : Nat.count Nat.Prime 263 = 55 :=
  extend_count 257 6 count55 (by decide +kernel)

private theorem count57 : Nat.count Nat.Prime 269 = 56 :=
  extend_count 263 6 count56 (by decide +kernel)

private theorem count58 : Nat.count Nat.Prime 271 = 57 :=
  extend_count 269 2 count57 (by decide +kernel)

private theorem count59 : Nat.count Nat.Prime 277 = 58 :=
  extend_count 271 6 count58 (by decide +kernel)

private theorem count60 : Nat.count Nat.Prime 281 = 59 :=
  extend_count 277 4 count59 (by decide +kernel)

private theorem count61 : Nat.count Nat.Prime 283 = 60 :=
  extend_count 281 2 count60 (by decide +kernel)

private theorem count62 : Nat.count Nat.Prime 293 = 61 :=
  extend_count 283 10 count61 (by decide +kernel)

private theorem count63 : Nat.count Nat.Prime 307 = 62 :=
  extend_count 293 14 count62 (by decide +kernel)

private theorem count64 : Nat.count Nat.Prime 311 = 63 :=
  extend_count 307 4 count63 (by decide +kernel)

private theorem count65 : Nat.count Nat.Prime 313 = 64 :=
  extend_count 311 2 count64 (by decide +kernel)

private theorem count66 : Nat.count Nat.Prime 317 = 65 :=
  extend_count 313 4 count65 (by decide +kernel)

private theorem count67 : Nat.count Nat.Prime 331 = 66 :=
  extend_count 317 14 count66 (by decide +kernel)

private theorem count68 : Nat.count Nat.Prime 337 = 67 :=
  extend_count 331 6 count67 (by decide +kernel)

private theorem count69 : Nat.count Nat.Prime 347 = 68 :=
  extend_count 337 10 count68 (by decide +kernel)

private theorem count70 : Nat.count Nat.Prime 349 = 69 :=
  extend_count 347 2 count69 (by decide +kernel)

private theorem count71 : Nat.count Nat.Prime 353 = 70 :=
  extend_count 349 4 count70 (by decide +kernel)

private theorem count72 : Nat.count Nat.Prime 359 = 71 :=
  extend_count 353 6 count71 (by decide +kernel)

private theorem count73 : Nat.count Nat.Prime 367 = 72 :=
  extend_count 359 8 count72 (by decide +kernel)

private theorem count74 : Nat.count Nat.Prime 373 = 73 :=
  extend_count 367 6 count73 (by decide +kernel)

private theorem count75 : Nat.count Nat.Prime 379 = 74 :=
  extend_count 373 6 count74 (by decide +kernel)

private theorem count76 : Nat.count Nat.Prime 383 = 75 :=
  extend_count 379 4 count75 (by decide +kernel)

private theorem count77 : Nat.count Nat.Prime 389 = 76 :=
  extend_count 383 6 count76 (by decide +kernel)

private theorem count78 : Nat.count Nat.Prime 397 = 77 :=
  extend_count 389 8 count77 (by decide +kernel)

private theorem count79 : Nat.count Nat.Prime 401 = 78 :=
  extend_count 397 4 count78 (by decide +kernel)

private theorem count80 : Nat.count Nat.Prime 409 = 79 :=
  extend_count 401 8 count79 (by decide +kernel)

private theorem count81 : Nat.count Nat.Prime 419 = 80 :=
  extend_count 409 10 count80 (by decide +kernel)

private theorem count82 : Nat.count Nat.Prime 421 = 81 :=
  extend_count 419 2 count81 (by decide +kernel)

private theorem count83 : Nat.count Nat.Prime 431 = 82 :=
  extend_count 421 10 count82 (by decide +kernel)

private theorem count84 : Nat.count Nat.Prime 433 = 83 :=
  extend_count 431 2 count83 (by decide +kernel)

private theorem count85 : Nat.count Nat.Prime 439 = 84 :=
  extend_count 433 6 count84 (by decide +kernel)

private theorem count86 : Nat.count Nat.Prime 443 = 85 :=
  extend_count 439 4 count85 (by decide +kernel)

private theorem count87 : Nat.count Nat.Prime 449 = 86 :=
  extend_count 443 6 count86 (by decide +kernel)

private theorem count88 : Nat.count Nat.Prime 457 = 87 :=
  extend_count 449 8 count87 (by decide +kernel)

private theorem count89 : Nat.count Nat.Prime 461 = 88 :=
  extend_count 457 4 count88 (by decide +kernel)

private theorem count90 : Nat.count Nat.Prime 463 = 89 :=
  extend_count 461 2 count89 (by decide +kernel)

private theorem count91 : Nat.count Nat.Prime 467 = 90 :=
  extend_count 463 4 count90 (by decide +kernel)

private theorem count92 : Nat.count Nat.Prime 479 = 91 :=
  extend_count 467 12 count91 (by decide +kernel)

private theorem count93 : Nat.count Nat.Prime 487 = 92 :=
  extend_count 479 8 count92 (by decide +kernel)

private theorem count94 : Nat.count Nat.Prime 491 = 93 :=
  extend_count 487 4 count93 (by decide +kernel)

private theorem count95 : Nat.count Nat.Prime 499 = 94 :=
  extend_count 491 8 count94 (by decide +kernel)

private theorem count96 : Nat.count Nat.Prime 503 = 95 :=
  extend_count 499 4 count95 (by decide +kernel)

private theorem count97 : Nat.count Nat.Prime 509 = 96 :=
  extend_count 503 6 count96 (by decide +kernel)

private theorem count98 : Nat.count Nat.Prime 521 = 97 :=
  extend_count 509 12 count97 (by decide +kernel)

private theorem count99 : Nat.count Nat.Prime 523 = 98 :=
  extend_count 521 2 count98 (by decide +kernel)

private theorem count100 : Nat.count Nat.Prime 541 = 99 :=
  extend_count 523 18 count99 (by decide +kernel)

private theorem count101 : Nat.count Nat.Prime 547 = 100 :=
  extend_count 541 6 count100 (by decide +kernel)

private theorem count102 : Nat.count Nat.Prime 557 = 101 :=
  extend_count 547 10 count101 (by decide +kernel)

private theorem count103 : Nat.count Nat.Prime 563 = 102 :=
  extend_count 557 6 count102 (by decide +kernel)

private theorem count104 : Nat.count Nat.Prime 569 = 103 :=
  extend_count 563 6 count103 (by decide +kernel)

private theorem count105 : Nat.count Nat.Prime 571 = 104 :=
  extend_count 569 2 count104 (by decide +kernel)

private theorem count106 : Nat.count Nat.Prime 577 = 105 :=
  extend_count 571 6 count105 (by decide +kernel)

private theorem count107 : Nat.count Nat.Prime 587 = 106 :=
  extend_count 577 10 count106 (by decide +kernel)

private theorem count108 : Nat.count Nat.Prime 593 = 107 :=
  extend_count 587 6 count107 (by decide +kernel)

private theorem count109 : Nat.count Nat.Prime 599 = 108 :=
  extend_count 593 6 count108 (by decide +kernel)

private theorem count110 : Nat.count Nat.Prime 601 = 109 :=
  extend_count 599 2 count109 (by decide +kernel)

private theorem count111 : Nat.count Nat.Prime 607 = 110 :=
  extend_count 601 6 count110 (by decide +kernel)

private theorem count112 : Nat.count Nat.Prime 613 = 111 :=
  extend_count 607 6 count111 (by decide +kernel)

private theorem count113 : Nat.count Nat.Prime 617 = 112 :=
  extend_count 613 4 count112 (by decide +kernel)

private theorem count114 : Nat.count Nat.Prime 619 = 113 :=
  extend_count 617 2 count113 (by decide +kernel)

private theorem count115 : Nat.count Nat.Prime 631 = 114 :=
  extend_count 619 12 count114 (by decide +kernel)

private theorem count116 : Nat.count Nat.Prime 641 = 115 :=
  extend_count 631 10 count115 (by decide +kernel)

private theorem count117 : Nat.count Nat.Prime 643 = 116 :=
  extend_count 641 2 count116 (by decide +kernel)

private theorem count118 : Nat.count Nat.Prime 647 = 117 :=
  extend_count 643 4 count117 (by decide +kernel)

private theorem count119 : Nat.count Nat.Prime 653 = 118 :=
  extend_count 647 6 count118 (by decide +kernel)

private theorem count120 : Nat.count Nat.Prime 659 = 119 :=
  extend_count 653 6 count119 (by decide +kernel)

private theorem count121 : Nat.count Nat.Prime 661 = 120 :=
  extend_count 659 2 count120 (by decide +kernel)

private theorem count122 : Nat.count Nat.Prime 673 = 121 :=
  extend_count 661 12 count121 (by decide +kernel)

private theorem count123 : Nat.count Nat.Prime 677 = 122 :=
  extend_count 673 4 count122 (by decide +kernel)

private theorem count124 : Nat.count Nat.Prime 683 = 123 :=
  extend_count 677 6 count123 (by decide +kernel)

private theorem count125 : Nat.count Nat.Prime 691 = 124 :=
  extend_count 683 8 count124 (by decide +kernel)

private theorem count126 : Nat.count Nat.Prime 701 = 125 :=
  extend_count 691 10 count125 (by decide +kernel)

private theorem count127 : Nat.count Nat.Prime 709 = 126 :=
  extend_count 701 8 count126 (by decide +kernel)

private theorem count128 : Nat.count Nat.Prime 719 = 127 :=
  extend_count 709 10 count127 (by decide +kernel)

private theorem count129 : Nat.count Nat.Prime 727 = 128 :=
  extend_count 719 8 count128 (by decide +kernel)

private theorem count130 : Nat.count Nat.Prime 733 = 129 :=
  extend_count 727 6 count129 (by decide +kernel)

private theorem count131 : Nat.count Nat.Prime 739 = 130 :=
  extend_count 733 6 count130 (by decide +kernel)

private theorem count132 : Nat.count Nat.Prime 743 = 131 :=
  extend_count 739 4 count131 (by decide +kernel)

private theorem count133 : Nat.count Nat.Prime 751 = 132 :=
  extend_count 743 8 count132 (by decide +kernel)

private theorem count134 : Nat.count Nat.Prime 757 = 133 :=
  extend_count 751 6 count133 (by decide +kernel)

private theorem count135 : Nat.count Nat.Prime 761 = 134 :=
  extend_count 757 4 count134 (by decide +kernel)

private theorem count136 : Nat.count Nat.Prime 769 = 135 :=
  extend_count 761 8 count135 (by decide +kernel)

private theorem count137 : Nat.count Nat.Prime 773 = 136 :=
  extend_count 769 4 count136 (by decide +kernel)

private theorem count138 : Nat.count Nat.Prime 787 = 137 :=
  extend_count 773 14 count137 (by decide +kernel)

private theorem count139 : Nat.count Nat.Prime 797 = 138 :=
  extend_count 787 10 count138 (by decide +kernel)

private theorem count140 : Nat.count Nat.Prime 809 = 139 :=
  extend_count 797 12 count139 (by decide +kernel)

private theorem count141 : Nat.count Nat.Prime 811 = 140 :=
  extend_count 809 2 count140 (by decide +kernel)

private theorem count142 : Nat.count Nat.Prime 821 = 141 :=
  extend_count 811 10 count141 (by decide +kernel)

private theorem count143 : Nat.count Nat.Prime 823 = 142 :=
  extend_count 821 2 count142 (by decide +kernel)

private theorem count144 : Nat.count Nat.Prime 827 = 143 :=
  extend_count 823 4 count143 (by decide +kernel)

private theorem count145 : Nat.count Nat.Prime 829 = 144 :=
  extend_count 827 2 count144 (by decide +kernel)

private theorem count146 : Nat.count Nat.Prime 839 = 145 :=
  extend_count 829 10 count145 (by decide +kernel)

private theorem count147 : Nat.count Nat.Prime 853 = 146 :=
  extend_count 839 14 count146 (by decide +kernel)

private theorem count148 : Nat.count Nat.Prime 857 = 147 :=
  extend_count 853 4 count147 (by decide +kernel)

private theorem count149 : Nat.count Nat.Prime 859 = 148 :=
  extend_count 857 2 count148 (by decide +kernel)

private theorem count150 : Nat.count Nat.Prime 863 = 149 :=
  extend_count 859 4 count149 (by decide +kernel)

private theorem count151 : Nat.count Nat.Prime 877 = 150 :=
  extend_count 863 14 count150 (by decide +kernel)

private theorem count152 : Nat.count Nat.Prime 881 = 151 :=
  extend_count 877 4 count151 (by decide +kernel)

private theorem count153 : Nat.count Nat.Prime 883 = 152 :=
  extend_count 881 2 count152 (by decide +kernel)

private theorem count154 : Nat.count Nat.Prime 887 = 153 :=
  extend_count 883 4 count153 (by decide +kernel)

private theorem count155 : Nat.count Nat.Prime 907 = 154 :=
  extend_count 887 20 count154 (by decide +kernel)

private theorem count156 : Nat.count Nat.Prime 911 = 155 :=
  extend_count 907 4 count155 (by decide +kernel)

private theorem count157 : Nat.count Nat.Prime 919 = 156 :=
  extend_count 911 8 count156 (by decide +kernel)

private theorem count158 : Nat.count Nat.Prime 929 = 157 :=
  extend_count 919 10 count157 (by decide +kernel)

private theorem count159 : Nat.count Nat.Prime 937 = 158 :=
  extend_count 929 8 count158 (by decide +kernel)

private theorem count160 : Nat.count Nat.Prime 941 = 159 :=
  extend_count 937 4 count159 (by decide +kernel)

private theorem count161 : Nat.count Nat.Prime 947 = 160 :=
  extend_count 941 6 count160 (by decide +kernel)

private theorem count162 : Nat.count Nat.Prime 953 = 161 :=
  extend_count 947 6 count161 (by decide +kernel)

private theorem count163 : Nat.count Nat.Prime 967 = 162 :=
  extend_count 953 14 count162 (by decide +kernel)

private theorem count164 : Nat.count Nat.Prime 971 = 163 :=
  extend_count 967 4 count163 (by decide +kernel)

private theorem count165 : Nat.count Nat.Prime 977 = 164 :=
  extend_count 971 6 count164 (by decide +kernel)

private theorem count166 : Nat.count Nat.Prime 983 = 165 :=
  extend_count 977 6 count165 (by decide +kernel)

private theorem count167 : Nat.count Nat.Prime 991 = 166 :=
  extend_count 983 8 count166 (by decide +kernel)

private theorem count168 : Nat.count Nat.Prime 997 = 167 :=
  extend_count 991 6 count167 (by decide +kernel)

private theorem count169 : Nat.count Nat.Prime 1009 = 168 :=
  extend_count 997 12 count168 (by decide +kernel)

private theorem count170 : Nat.count Nat.Prime 1013 = 169 :=
  extend_count 1009 4 count169 (by decide +kernel)

private theorem count171 : Nat.count Nat.Prime 1019 = 170 :=
  extend_count 1013 6 count170 (by decide +kernel)

private theorem count172 : Nat.count Nat.Prime 1021 = 171 :=
  extend_count 1019 2 count171 (by decide +kernel)

private theorem count173 : Nat.count Nat.Prime 1031 = 172 :=
  extend_count 1021 10 count172 (by decide +kernel)

private theorem count174 : Nat.count Nat.Prime 1033 = 173 :=
  extend_count 1031 2 count173 (by decide +kernel)

private theorem count175 : Nat.count Nat.Prime 1039 = 174 :=
  extend_count 1033 6 count174 (by decide +kernel)

private theorem count176 : Nat.count Nat.Prime 1049 = 175 :=
  extend_count 1039 10 count175 (by decide +kernel)

private theorem count177 : Nat.count Nat.Prime 1051 = 176 :=
  extend_count 1049 2 count176 (by decide +kernel)

private theorem count178 : Nat.count Nat.Prime 1061 = 177 :=
  extend_count 1051 10 count177 (by decide +kernel)

private theorem count179 : Nat.count Nat.Prime 1063 = 178 :=
  extend_count 1061 2 count178 (by decide +kernel)

private theorem count180 : Nat.count Nat.Prime 1069 = 179 :=
  extend_count 1063 6 count179 (by decide +kernel)

private theorem count181 : Nat.count Nat.Prime 1087 = 180 :=
  extend_count 1069 18 count180 (by decide +kernel)

private theorem count182 : Nat.count Nat.Prime 1091 = 181 :=
  extend_count 1087 4 count181 (by decide +kernel)

private theorem count183 : Nat.count Nat.Prime 1093 = 182 :=
  extend_count 1091 2 count182 (by decide +kernel)

private theorem count184 : Nat.count Nat.Prime 1097 = 183 :=
  extend_count 1093 4 count183 (by decide +kernel)

private theorem count185 : Nat.count Nat.Prime 1103 = 184 :=
  extend_count 1097 6 count184 (by decide +kernel)

private theorem count186 : Nat.count Nat.Prime 1109 = 185 :=
  extend_count 1103 6 count185 (by decide +kernel)

private theorem count187 : Nat.count Nat.Prime 1117 = 186 :=
  extend_count 1109 8 count186 (by decide +kernel)

private theorem count188 : Nat.count Nat.Prime 1123 = 187 :=
  extend_count 1117 6 count187 (by decide +kernel)

private theorem count189 : Nat.count Nat.Prime 1129 = 188 :=
  extend_count 1123 6 count188 (by decide +kernel)

private theorem count190 : Nat.count Nat.Prime 1151 = 189 :=
  extend_count 1129 22 count189 (by decide +kernel)

private theorem count191 : Nat.count Nat.Prime 1153 = 190 :=
  extend_count 1151 2 count190 (by decide +kernel)

private theorem count192 : Nat.count Nat.Prime 1163 = 191 :=
  extend_count 1153 10 count191 (by decide +kernel)

private theorem count193 : Nat.count Nat.Prime 1171 = 192 :=
  extend_count 1163 8 count192 (by decide +kernel)

private theorem count194 : Nat.count Nat.Prime 1181 = 193 :=
  extend_count 1171 10 count193 (by decide +kernel)

private theorem count195 : Nat.count Nat.Prime 1187 = 194 :=
  extend_count 1181 6 count194 (by decide +kernel)

private theorem count196 : Nat.count Nat.Prime 1193 = 195 :=
  extend_count 1187 6 count195 (by decide +kernel)

private theorem count197 : Nat.count Nat.Prime 1201 = 196 :=
  extend_count 1193 8 count196 (by decide +kernel)

private theorem count198 : Nat.count Nat.Prime 1213 = 197 :=
  extend_count 1201 12 count197 (by decide +kernel)

private theorem count199 : Nat.count Nat.Prime 1217 = 198 :=
  extend_count 1213 4 count198 (by decide +kernel)

private theorem count200 : Nat.count Nat.Prime 1223 = 199 :=
  extend_count 1217 6 count199 (by decide +kernel)

private theorem count201 : Nat.count Nat.Prime 1229 = 200 :=
  extend_count 1223 6 count200 (by decide +kernel)

private theorem index2 : pr 2 = 3 :=
  indexedPrime 2 3 (by norm_num) count2

private theorem index3 : pr 3 = 5 :=
  indexedPrime 3 5 (by norm_num) count3

private theorem index4 : pr 4 = 7 :=
  indexedPrime 4 7 (by norm_num) count4

private theorem index5 : pr 5 = 11 :=
  indexedPrime 5 11 (by norm_num) count5

private theorem index6 : pr 6 = 13 :=
  indexedPrime 6 13 (by norm_num) count6

private theorem index7 : pr 7 = 17 :=
  indexedPrime 7 17 (by norm_num) count7

private theorem index8 : pr 8 = 19 :=
  indexedPrime 8 19 (by norm_num) count8

private theorem index9 : pr 9 = 23 :=
  indexedPrime 9 23 (by norm_num) count9

private theorem index10 : pr 10 = 29 :=
  indexedPrime 10 29 (by norm_num) count10

private theorem index11 : pr 11 = 31 :=
  indexedPrime 11 31 (by norm_num) count11

private theorem index12 : pr 12 = 37 :=
  indexedPrime 12 37 (by norm_num) count12

private theorem index13 : pr 13 = 41 :=
  indexedPrime 13 41 (by norm_num) count13

private theorem index14 : pr 14 = 43 :=
  indexedPrime 14 43 (by norm_num) count14

private theorem index15 : pr 15 = 47 :=
  indexedPrime 15 47 (by norm_num) count15

private theorem index16 : pr 16 = 53 :=
  indexedPrime 16 53 (by norm_num) count16

private theorem index17 : pr 17 = 59 :=
  indexedPrime 17 59 (by norm_num) count17

private theorem index18 : pr 18 = 61 :=
  indexedPrime 18 61 (by norm_num) count18

private theorem index19 : pr 19 = 67 :=
  indexedPrime 19 67 (by norm_num) count19

private theorem index20 : pr 20 = 71 :=
  indexedPrime 20 71 (by norm_num) count20

private theorem index21 : pr 21 = 73 :=
  indexedPrime 21 73 (by norm_num) count21

private theorem index22 : pr 22 = 79 :=
  indexedPrime 22 79 (by norm_num) count22

private theorem index23 : pr 23 = 83 :=
  indexedPrime 23 83 (by norm_num) count23

private theorem index24 : pr 24 = 89 :=
  indexedPrime 24 89 (by norm_num) count24

private theorem index25 : pr 25 = 97 :=
  indexedPrime 25 97 (by norm_num) count25

private theorem index26 : pr 26 = 101 :=
  indexedPrime 26 101 (by norm_num) count26

private theorem index27 : pr 27 = 103 :=
  indexedPrime 27 103 (by norm_num) count27

private theorem index28 : pr 28 = 107 :=
  indexedPrime 28 107 (by norm_num) count28

private theorem index29 : pr 29 = 109 :=
  indexedPrime 29 109 (by norm_num) count29

private theorem index30 : pr 30 = 113 :=
  indexedPrime 30 113 (by norm_num) count30

private theorem index31 : pr 31 = 127 :=
  indexedPrime 31 127 (by norm_num) count31

private theorem index32 : pr 32 = 131 :=
  indexedPrime 32 131 (by norm_num) count32

private theorem index33 : pr 33 = 137 :=
  indexedPrime 33 137 (by norm_num) count33

private theorem index34 : pr 34 = 139 :=
  indexedPrime 34 139 (by norm_num) count34

private theorem index35 : pr 35 = 149 :=
  indexedPrime 35 149 (by norm_num) count35

private theorem index36 : pr 36 = 151 :=
  indexedPrime 36 151 (by norm_num) count36

private theorem index37 : pr 37 = 157 :=
  indexedPrime 37 157 (by norm_num) count37

private theorem index38 : pr 38 = 163 :=
  indexedPrime 38 163 (by norm_num) count38

private theorem index39 : pr 39 = 167 :=
  indexedPrime 39 167 (by norm_num) count39

private theorem index40 : pr 40 = 173 :=
  indexedPrime 40 173 (by norm_num) count40

private theorem index41 : pr 41 = 179 :=
  indexedPrime 41 179 (by norm_num) count41

private theorem index42 : pr 42 = 181 :=
  indexedPrime 42 181 (by norm_num) count42

private theorem index43 : pr 43 = 191 :=
  indexedPrime 43 191 (by norm_num) count43

private theorem index44 : pr 44 = 193 :=
  indexedPrime 44 193 (by norm_num) count44

private theorem index45 : pr 45 = 197 :=
  indexedPrime 45 197 (by norm_num) count45

private theorem index46 : pr 46 = 199 :=
  indexedPrime 46 199 (by norm_num) count46

private theorem index47 : pr 47 = 211 :=
  indexedPrime 47 211 (by norm_num) count47

private theorem index48 : pr 48 = 223 :=
  indexedPrime 48 223 (by norm_num) count48

private theorem index49 : pr 49 = 227 :=
  indexedPrime 49 227 (by norm_num) count49

private theorem index50 : pr 50 = 229 :=
  indexedPrime 50 229 (by norm_num) count50

private theorem index51 : pr 51 = 233 :=
  indexedPrime 51 233 (by norm_num) count51

private theorem index52 : pr 52 = 239 :=
  indexedPrime 52 239 (by norm_num) count52

private theorem index53 : pr 53 = 241 :=
  indexedPrime 53 241 (by norm_num) count53

private theorem index54 : pr 54 = 251 :=
  indexedPrime 54 251 (by norm_num) count54

private theorem index55 : pr 55 = 257 :=
  indexedPrime 55 257 (by norm_num) count55

private theorem index56 : pr 56 = 263 :=
  indexedPrime 56 263 (by norm_num) count56

private theorem index57 : pr 57 = 269 :=
  indexedPrime 57 269 (by norm_num) count57

private theorem index58 : pr 58 = 271 :=
  indexedPrime 58 271 (by norm_num) count58

private theorem index59 : pr 59 = 277 :=
  indexedPrime 59 277 (by norm_num) count59

private theorem index60 : pr 60 = 281 :=
  indexedPrime 60 281 (by norm_num) count60

private theorem index61 : pr 61 = 283 :=
  indexedPrime 61 283 (by norm_num) count61

private theorem index62 : pr 62 = 293 :=
  indexedPrime 62 293 (by norm_num) count62

private theorem index63 : pr 63 = 307 :=
  indexedPrime 63 307 (by norm_num) count63

private theorem index64 : pr 64 = 311 :=
  indexedPrime 64 311 (by norm_num) count64

private theorem index65 : pr 65 = 313 :=
  indexedPrime 65 313 (by norm_num) count65

private theorem index66 : pr 66 = 317 :=
  indexedPrime 66 317 (by norm_num) count66

private theorem index67 : pr 67 = 331 :=
  indexedPrime 67 331 (by norm_num) count67

private theorem index68 : pr 68 = 337 :=
  indexedPrime 68 337 (by norm_num) count68

private theorem index69 : pr 69 = 347 :=
  indexedPrime 69 347 (by norm_num) count69

private theorem index70 : pr 70 = 349 :=
  indexedPrime 70 349 (by norm_num) count70

private theorem index71 : pr 71 = 353 :=
  indexedPrime 71 353 (by norm_num) count71

private theorem index72 : pr 72 = 359 :=
  indexedPrime 72 359 (by norm_num) count72

private theorem index73 : pr 73 = 367 :=
  indexedPrime 73 367 (by norm_num) count73

private theorem index74 : pr 74 = 373 :=
  indexedPrime 74 373 (by norm_num) count74

private theorem index75 : pr 75 = 379 :=
  indexedPrime 75 379 (by norm_num) count75

private theorem index76 : pr 76 = 383 :=
  indexedPrime 76 383 (by norm_num) count76

private theorem index77 : pr 77 = 389 :=
  indexedPrime 77 389 (by norm_num) count77

private theorem index78 : pr 78 = 397 :=
  indexedPrime 78 397 (by norm_num) count78

private theorem index79 : pr 79 = 401 :=
  indexedPrime 79 401 (by norm_num) count79

private theorem index80 : pr 80 = 409 :=
  indexedPrime 80 409 (by norm_num) count80

private theorem index81 : pr 81 = 419 :=
  indexedPrime 81 419 (by norm_num) count81

private theorem index82 : pr 82 = 421 :=
  indexedPrime 82 421 (by norm_num) count82

private theorem index83 : pr 83 = 431 :=
  indexedPrime 83 431 (by norm_num) count83

private theorem index84 : pr 84 = 433 :=
  indexedPrime 84 433 (by norm_num) count84

private theorem index85 : pr 85 = 439 :=
  indexedPrime 85 439 (by norm_num) count85

private theorem index86 : pr 86 = 443 :=
  indexedPrime 86 443 (by norm_num) count86

private theorem index87 : pr 87 = 449 :=
  indexedPrime 87 449 (by norm_num) count87

private theorem index88 : pr 88 = 457 :=
  indexedPrime 88 457 (by norm_num) count88

private theorem index89 : pr 89 = 461 :=
  indexedPrime 89 461 (by norm_num) count89

private theorem index90 : pr 90 = 463 :=
  indexedPrime 90 463 (by norm_num) count90

private theorem index91 : pr 91 = 467 :=
  indexedPrime 91 467 (by norm_num) count91

private theorem index92 : pr 92 = 479 :=
  indexedPrime 92 479 (by norm_num) count92

private theorem index93 : pr 93 = 487 :=
  indexedPrime 93 487 (by norm_num) count93

private theorem index94 : pr 94 = 491 :=
  indexedPrime 94 491 (by norm_num) count94

private theorem index95 : pr 95 = 499 :=
  indexedPrime 95 499 (by norm_num) count95

private theorem index96 : pr 96 = 503 :=
  indexedPrime 96 503 (by norm_num) count96

private theorem index97 : pr 97 = 509 :=
  indexedPrime 97 509 (by norm_num) count97

private theorem index98 : pr 98 = 521 :=
  indexedPrime 98 521 (by norm_num) count98

private theorem index99 : pr 99 = 523 :=
  indexedPrime 99 523 (by norm_num) count99

private theorem index100 : pr 100 = 541 :=
  indexedPrime 100 541 (by norm_num) count100

private theorem index101 : pr 101 = 547 :=
  indexedPrime 101 547 (by norm_num) count101

private theorem index102 : pr 102 = 557 :=
  indexedPrime 102 557 (by norm_num) count102

private theorem index103 : pr 103 = 563 :=
  indexedPrime 103 563 (by norm_num) count103

private theorem index104 : pr 104 = 569 :=
  indexedPrime 104 569 (by norm_num) count104

private theorem index105 : pr 105 = 571 :=
  indexedPrime 105 571 (by norm_num) count105

private theorem index106 : pr 106 = 577 :=
  indexedPrime 106 577 (by norm_num) count106

private theorem index107 : pr 107 = 587 :=
  indexedPrime 107 587 (by norm_num) count107

private theorem index108 : pr 108 = 593 :=
  indexedPrime 108 593 (by norm_num) count108

private theorem index109 : pr 109 = 599 :=
  indexedPrime 109 599 (by norm_num) count109

private theorem index110 : pr 110 = 601 :=
  indexedPrime 110 601 (by norm_num) count110

private theorem index111 : pr 111 = 607 :=
  indexedPrime 111 607 (by norm_num) count111

private theorem index112 : pr 112 = 613 :=
  indexedPrime 112 613 (by norm_num) count112

private theorem index113 : pr 113 = 617 :=
  indexedPrime 113 617 (by norm_num) count113

private theorem index114 : pr 114 = 619 :=
  indexedPrime 114 619 (by norm_num) count114

private theorem index115 : pr 115 = 631 :=
  indexedPrime 115 631 (by norm_num) count115

private theorem index116 : pr 116 = 641 :=
  indexedPrime 116 641 (by norm_num) count116

private theorem index117 : pr 117 = 643 :=
  indexedPrime 117 643 (by norm_num) count117

private theorem index118 : pr 118 = 647 :=
  indexedPrime 118 647 (by norm_num) count118

private theorem index119 : pr 119 = 653 :=
  indexedPrime 119 653 (by norm_num) count119

private theorem index120 : pr 120 = 659 :=
  indexedPrime 120 659 (by norm_num) count120

private theorem index121 : pr 121 = 661 :=
  indexedPrime 121 661 (by norm_num) count121

private theorem index122 : pr 122 = 673 :=
  indexedPrime 122 673 (by norm_num) count122

private theorem index123 : pr 123 = 677 :=
  indexedPrime 123 677 (by norm_num) count123

private theorem index124 : pr 124 = 683 :=
  indexedPrime 124 683 (by norm_num) count124

private theorem index125 : pr 125 = 691 :=
  indexedPrime 125 691 (by norm_num) count125

private theorem index126 : pr 126 = 701 :=
  indexedPrime 126 701 (by norm_num) count126

private theorem index127 : pr 127 = 709 :=
  indexedPrime 127 709 (by norm_num) count127

private theorem index128 : pr 128 = 719 :=
  indexedPrime 128 719 (by norm_num) count128

private theorem index129 : pr 129 = 727 :=
  indexedPrime 129 727 (by norm_num) count129

private theorem index130 : pr 130 = 733 :=
  indexedPrime 130 733 (by norm_num) count130

private theorem index131 : pr 131 = 739 :=
  indexedPrime 131 739 (by norm_num) count131

private theorem index132 : pr 132 = 743 :=
  indexedPrime 132 743 (by norm_num) count132

private theorem index133 : pr 133 = 751 :=
  indexedPrime 133 751 (by norm_num) count133

private theorem index134 : pr 134 = 757 :=
  indexedPrime 134 757 (by norm_num) count134

private theorem index135 : pr 135 = 761 :=
  indexedPrime 135 761 (by norm_num) count135

private theorem index136 : pr 136 = 769 :=
  indexedPrime 136 769 (by norm_num) count136

private theorem index137 : pr 137 = 773 :=
  indexedPrime 137 773 (by norm_num) count137

private theorem index138 : pr 138 = 787 :=
  indexedPrime 138 787 (by norm_num) count138

private theorem index139 : pr 139 = 797 :=
  indexedPrime 139 797 (by norm_num) count139

private theorem index140 : pr 140 = 809 :=
  indexedPrime 140 809 (by norm_num) count140

private theorem index141 : pr 141 = 811 :=
  indexedPrime 141 811 (by norm_num) count141

private theorem index142 : pr 142 = 821 :=
  indexedPrime 142 821 (by norm_num) count142

private theorem index143 : pr 143 = 823 :=
  indexedPrime 143 823 (by norm_num) count143

private theorem index144 : pr 144 = 827 :=
  indexedPrime 144 827 (by norm_num) count144

private theorem index145 : pr 145 = 829 :=
  indexedPrime 145 829 (by norm_num) count145

private theorem index146 : pr 146 = 839 :=
  indexedPrime 146 839 (by norm_num) count146

private theorem index147 : pr 147 = 853 :=
  indexedPrime 147 853 (by norm_num) count147

private theorem index148 : pr 148 = 857 :=
  indexedPrime 148 857 (by norm_num) count148

private theorem index149 : pr 149 = 859 :=
  indexedPrime 149 859 (by norm_num) count149

private theorem index150 : pr 150 = 863 :=
  indexedPrime 150 863 (by norm_num) count150

private theorem index151 : pr 151 = 877 :=
  indexedPrime 151 877 (by norm_num) count151

private theorem index152 : pr 152 = 881 :=
  indexedPrime 152 881 (by norm_num) count152

private theorem index153 : pr 153 = 883 :=
  indexedPrime 153 883 (by norm_num) count153

private theorem index154 : pr 154 = 887 :=
  indexedPrime 154 887 (by norm_num) count154

private theorem index155 : pr 155 = 907 :=
  indexedPrime 155 907 (by norm_num) count155

private theorem index156 : pr 156 = 911 :=
  indexedPrime 156 911 (by norm_num) count156

private theorem index157 : pr 157 = 919 :=
  indexedPrime 157 919 (by norm_num) count157

private theorem index158 : pr 158 = 929 :=
  indexedPrime 158 929 (by norm_num) count158

private theorem index159 : pr 159 = 937 :=
  indexedPrime 159 937 (by norm_num) count159

private theorem index160 : pr 160 = 941 :=
  indexedPrime 160 941 (by norm_num) count160

private theorem index161 : pr 161 = 947 :=
  indexedPrime 161 947 (by norm_num) count161

private theorem index162 : pr 162 = 953 :=
  indexedPrime 162 953 (by norm_num) count162

private theorem index163 : pr 163 = 967 :=
  indexedPrime 163 967 (by norm_num) count163

private theorem index164 : pr 164 = 971 :=
  indexedPrime 164 971 (by norm_num) count164

private theorem index165 : pr 165 = 977 :=
  indexedPrime 165 977 (by norm_num) count165

private theorem index166 : pr 166 = 983 :=
  indexedPrime 166 983 (by norm_num) count166

private theorem index167 : pr 167 = 991 :=
  indexedPrime 167 991 (by norm_num) count167

private theorem index168 : pr 168 = 997 :=
  indexedPrime 168 997 (by norm_num) count168

private theorem index169 : pr 169 = 1009 :=
  indexedPrime 169 1009 (by norm_num) count169

private theorem index170 : pr 170 = 1013 :=
  indexedPrime 170 1013 (by norm_num) count170

private theorem index171 : pr 171 = 1019 :=
  indexedPrime 171 1019 (by norm_num) count171

private theorem index172 : pr 172 = 1021 :=
  indexedPrime 172 1021 (by norm_num) count172

private theorem index173 : pr 173 = 1031 :=
  indexedPrime 173 1031 (by norm_num) count173

private theorem index174 : pr 174 = 1033 :=
  indexedPrime 174 1033 (by norm_num) count174

private theorem index175 : pr 175 = 1039 :=
  indexedPrime 175 1039 (by norm_num) count175

private theorem index176 : pr 176 = 1049 :=
  indexedPrime 176 1049 (by norm_num) count176

private theorem index177 : pr 177 = 1051 :=
  indexedPrime 177 1051 (by norm_num) count177

private theorem index178 : pr 178 = 1061 :=
  indexedPrime 178 1061 (by norm_num) count178

private theorem index179 : pr 179 = 1063 :=
  indexedPrime 179 1063 (by norm_num) count179

private theorem index180 : pr 180 = 1069 :=
  indexedPrime 180 1069 (by norm_num) count180

private theorem index181 : pr 181 = 1087 :=
  indexedPrime 181 1087 (by norm_num) count181

private theorem index182 : pr 182 = 1091 :=
  indexedPrime 182 1091 (by norm_num) count182

private theorem index183 : pr 183 = 1093 :=
  indexedPrime 183 1093 (by norm_num) count183

private theorem index184 : pr 184 = 1097 :=
  indexedPrime 184 1097 (by norm_num) count184

private theorem index185 : pr 185 = 1103 :=
  indexedPrime 185 1103 (by norm_num) count185

private theorem index186 : pr 186 = 1109 :=
  indexedPrime 186 1109 (by norm_num) count186

private theorem index187 : pr 187 = 1117 :=
  indexedPrime 187 1117 (by norm_num) count187

private theorem index188 : pr 188 = 1123 :=
  indexedPrime 188 1123 (by norm_num) count188

private theorem index189 : pr 189 = 1129 :=
  indexedPrime 189 1129 (by norm_num) count189

private theorem index190 : pr 190 = 1151 :=
  indexedPrime 190 1151 (by norm_num) count190

private theorem index191 : pr 191 = 1153 :=
  indexedPrime 191 1153 (by norm_num) count191

private theorem index192 : pr 192 = 1163 :=
  indexedPrime 192 1163 (by norm_num) count192

private theorem index193 : pr 193 = 1171 :=
  indexedPrime 193 1171 (by norm_num) count193

private theorem index194 : pr 194 = 1181 :=
  indexedPrime 194 1181 (by norm_num) count194

private theorem index195 : pr 195 = 1187 :=
  indexedPrime 195 1187 (by norm_num) count195

private theorem index196 : pr 196 = 1193 :=
  indexedPrime 196 1193 (by norm_num) count196

private theorem index197 : pr 197 = 1201 :=
  indexedPrime 197 1201 (by norm_num) count197

private theorem index198 : pr 198 = 1213 :=
  indexedPrime 198 1213 (by norm_num) count198

private theorem index199 : pr 199 = 1217 :=
  indexedPrime 199 1217 (by norm_num) count199

private theorem index200 : pr 200 = 1223 :=
  indexedPrime 200 1223 (by norm_num) count200

private theorem index201 : pr 201 = 1229 :=
  indexedPrime 201 1229 (by norm_num) count201

private theorem witness2 : 4 ≤ a 2 :=
  interval_lower_bound 2 3 5 11 13 17 19 (by decide) index2 index3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness3 : 4 ≤ a 3 :=
  interval_lower_bound 3 5 7 29 31 37 41 (by decide) index3 index4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness4 : 4 ≤ a 4 :=
  interval_lower_bound 4 7 11 53 59 61 67 (by decide) index4 index5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness5 : 4 ≤ a 5 :=
  interval_lower_bound 5 11 13 127 131 137 139 (by decide) index5 index6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness6 : 4 ≤ a 6 :=
  interval_lower_bound 6 13 17 173 179 181 191 (by decide) index6 index7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness7 : 4 ≤ a 7 :=
  interval_lower_bound 7 17 19 293 307 311 313 (by decide) index7 index8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness8 : 4 ≤ a 8 :=
  interval_lower_bound 8 19 23 367 373 379 383 (by decide) index8 index9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness9 : 4 ≤ a 9 :=
  interval_lower_bound 9 23 29 541 547 557 563 (by decide) index9 index10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness10 : 4 ≤ a 10 :=
  interval_lower_bound 10 29 31 853 857 859 863 (by decide) index10 index11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness11 : 4 ≤ a 11 :=
  interval_lower_bound 11 31 37 967 971 977 983 (by decide) index11 index12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness12 : 4 ≤ a 12 :=
  interval_lower_bound 12 37 41 1373 1381 1399 1409 (by decide) index12 index13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness13 : 4 ≤ a 13 :=
  interval_lower_bound 13 41 43 1693 1697 1699 1709 (by decide) index13 index14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness14 : 4 ≤ a 14 :=
  interval_lower_bound 14 43 47 1861 1867 1871 1873 (by decide) index14 index15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness15 : 4 ≤ a 15 :=
  interval_lower_bound 15 47 53 2213 2221 2237 2239 (by decide) index15 index16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness16 : 4 ≤ a 16 :=
  interval_lower_bound 16 53 59 2819 2833 2837 2843 (by decide) index16 index17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness17 : 4 ≤ a 17 :=
  interval_lower_bound 17 59 61 3491 3499 3511 3517 (by decide) index17 index18
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness18 : 4 ≤ a 18 :=
  interval_lower_bound 18 61 67 3727 3733 3739 3761 (by decide) index18 index19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness19 : 4 ≤ a 19 :=
  interval_lower_bound 19 67 71 4493 4507 4513 4517 (by decide) index19 index20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness20 : 4 ≤ a 20 :=
  interval_lower_bound 20 71 73 5051 5059 5077 5081 (by decide) index20 index21
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness21 : 4 ≤ a 21 :=
  interval_lower_bound 21 73 79 5333 5347 5351 5381 (by decide) index21 index22
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness22 : 4 ≤ a 22 :=
  interval_lower_bound 22 79 83 6247 6257 6263 6269 (by decide) index22 index23
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness23 : 4 ≤ a 23 :=
  interval_lower_bound 23 83 89 6899 6907 6911 6917 (by decide) index23 index24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness24 : 4 ≤ a 24 :=
  interval_lower_bound 24 89 97 7927 7933 7937 7949 (by decide) index24 index25
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness25 : 4 ≤ a 25 :=
  interval_lower_bound 25 97 101 9413 9419 9421 9431 (by decide) index25 index26
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness26 : 4 ≤ a 26 :=
  interval_lower_bound 26 101 103 10211 10223 10243 10247 (by decide) index26 index27
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness27 : 4 ≤ a 27 :=
  interval_lower_bound 27 103 107 10613 10627 10631 10639 (by decide) index27 index28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness28 : 4 ≤ a 28 :=
  interval_lower_bound 28 107 109 11467 11471 11483 11489 (by decide) index28 index29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness29 : 4 ≤ a 29 :=
  interval_lower_bound 29 109 113 11887 11897 11903 11909 (by decide) index29 index30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness30 : 4 ≤ a 30 :=
  interval_lower_bound 30 113 127 12781 12791 12799 12809 (by decide) index30 index31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness31 : 4 ≤ a 31 :=
  interval_lower_bound 31 127 131 16139 16141 16183 16187 (by decide) index31 index32
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness32 : 4 ≤ a 32 :=
  interval_lower_bound 32 131 137 17167 17183 17189 17191 (by decide) index32 index33
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness33 : 4 ≤ a 33 :=
  interval_lower_bound 33 137 139 18773 18787 18793 18797 (by decide) index33 index34
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness34 : 4 ≤ a 34 :=
  interval_lower_bound 34 139 149 19333 19373 19379 19381 (by decide) index34 index35
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness35 : 4 ≤ a 35 :=
  interval_lower_bound 35 149 151 22229 22247 22259 22271 (by decide) index35 index36
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness36 : 4 ≤ a 36 :=
  interval_lower_bound 36 151 157 22807 22811 22817 22853 (by decide) index36 index37
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness37 : 4 ≤ a 37 :=
  interval_lower_bound 37 157 163 24659 24671 24677 24683 (by decide) index37 index38
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness38 : 4 ≤ a 38 :=
  interval_lower_bound 38 163 167 26573 26591 26597 26627 (by decide) index38 index39
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness39 : 4 ≤ a 39 :=
  interval_lower_bound 39 167 173 27893 27901 27917 27919 (by decide) index39 index40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness40 : 4 ≤ a 40 :=
  interval_lower_bound 40 173 179 29947 29959 29983 29989 (by decide) index40 index41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness41 : 4 ≤ a 41 :=
  interval_lower_bound 41 179 181 32051 32057 32059 32063 (by decide) index41 index42
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness42 : 4 ≤ a 42 :=
  interval_lower_bound 42 181 191 32771 32779 32783 32789 (by decide) index42 index43
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness43 : 4 ≤ a 43 :=
  interval_lower_bound 43 191 193 36493 36497 36523 36527 (by decide) index43 index44
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness44 : 4 ≤ a 44 :=
  interval_lower_bound 44 193 197 37253 37273 37277 37307 (by decide) index44 index45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness45 : 4 ≤ a 45 :=
  interval_lower_bound 45 197 199 38821 38833 38839 38851 (by decide) index45 index46
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness46 : 4 ≤ a 46 :=
  interval_lower_bound 46 199 211 39607 39619 39623 39631 (by decide) index46 index47
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness47 : 4 ≤ a 47 :=
  interval_lower_bound 47 211 223 44531 44533 44537 44543 (by decide) index47 index48
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness48 : 4 ≤ a 48 :=
  interval_lower_bound 48 223 227 49739 49741 49747 49757 (by decide) index48 index49
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness49 : 4 ≤ a 49 :=
  interval_lower_bound 49 227 229 51539 51551 51563 51577 (by decide) index49 index50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness50 : 4 ≤ a 50 :=
  interval_lower_bound 50 229 233 52453 52457 52489 52501 (by decide) index50 index51
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness51 : 4 ≤ a 51 :=
  interval_lower_bound 51 233 239 54293 54311 54319 54323 (by decide) index51 index52
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness52 : 4 ≤ a 52 :=
  interval_lower_bound 52 239 241 57131 57139 57143 57149 (by decide) index52 index53
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness53 : 4 ≤ a 53 :=
  interval_lower_bound 53 241 251 58099 58109 58111 58129 (by decide) index53 index54
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness54 : 4 ≤ a 54 :=
  interval_lower_bound 54 251 257 63029 63031 63059 63067 (by decide) index54 index55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness55 : 4 ≤ a 55 :=
  interval_lower_bound 55 257 263 66067 66071 66083 66089 (by decide) index55 index56
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness56 : 4 ≤ a 56 :=
  interval_lower_bound 56 263 269 69191 69193 69197 69203 (by decide) index56 index57
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness57 : 4 ≤ a 57 :=
  interval_lower_bound 57 269 271 72367 72379 72383 72421 (by decide) index57 index58
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness58 : 4 ≤ a 58 :=
  interval_lower_bound 58 271 277 73453 73459 73471 73477 (by decide) index58 index59
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness59 : 4 ≤ a 59 :=
  interval_lower_bound 59 277 281 76733 76753 76757 76771 (by decide) index59 index60
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness60 : 4 ≤ a 60 :=
  interval_lower_bound 60 281 283 78977 78979 78989 79031 (by decide) index60 index61
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness61 : 4 ≤ a 61 :=
  interval_lower_bound 61 283 293 80107 80111 80141 80147 (by decide) index61 index62
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness62 : 4 ≤ a 62 :=
  interval_lower_bound 62 293 307 85853 85889 85903 85909 (by decide) index62 index63
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness63 : 4 ≤ a 63 :=
  interval_lower_bound 63 307 311 94253 94261 94273 94291 (by decide) index63 index64
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness64 : 4 ≤ a 64 :=
  interval_lower_bound 64 311 313 96731 96737 96739 96749 (by decide) index64 index65
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness65 : 4 ≤ a 65 :=
  interval_lower_bound 65 313 317 97973 97987 98009 98011 (by decide) index65 index66
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness66 : 4 ≤ a 66 :=
  interval_lower_bound 66 317 331 100493 100501 100511 100517 (by decide) index66 index67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness67 : 4 ≤ a 67 :=
  interval_lower_bound 67 331 337 109567 109579 109583 109589 (by decide) index67 index68
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness68 : 4 ≤ a 68 :=
  interval_lower_bound 68 337 347 113591 113621 113623 113647 (by decide) index68 index69
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness69 : 4 ≤ a 69 :=
  interval_lower_bound 69 347 349 120413 120427 120431 120473 (by decide) index69 index70
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness70 : 4 ≤ a 70 :=
  interval_lower_bound 70 349 353 121843 121853 121867 121883 (by decide) index70 index71
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness71 : 4 ≤ a 71 :=
  interval_lower_bound 71 353 359 124633 124643 124669 124673 (by decide) index71 index72
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness72 : 4 ≤ a 72 :=
  interval_lower_bound 72 359 367 128903 128923 128939 128941 (by decide) index72 index73
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness73 : 4 ≤ a 73 :=
  interval_lower_bound 73 367 373 134699 134707 134731 134741 (by decide) index73 index74
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness74 : 4 ≤ a 74 :=
  interval_lower_bound 74 373 379 139133 139169 139177 139187 (by decide) index74 index75
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness75 : 4 ≤ a 75 :=
  interval_lower_bound 75 379 383 143651 143653 143669 143677 (by decide) index75 index76
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness76 : 4 ≤ a 76 :=
  interval_lower_bound 76 383 389 146701 146719 146743 146749 (by decide) index76 index77
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness77 : 4 ≤ a 77 :=
  interval_lower_bound 77 389 397 151337 151339 151343 151357 (by decide) index77 index78
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness78 : 4 ≤ a 78 :=
  interval_lower_bound 78 397 401 157627 157637 157639 157649 (by decide) index78 index79
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness79 : 4 ≤ a 79 :=
  interval_lower_bound 79 401 409 160807 160813 160817 160829 (by decide) index79 index80
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness80 : 4 ≤ a 80 :=
  interval_lower_bound 80 409 419 167309 167311 167317 167329 (by decide) index80 index81
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness81 : 4 ≤ a 81 :=
  interval_lower_bound 81 419 421 175573 175601 175621 175631 (by decide) index81 index82
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness82 : 4 ≤ a 82 :=
  interval_lower_bound 82 421 431 177257 177269 177283 177301 (by decide) index82 index83
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness83 : 4 ≤ a 83 :=
  interval_lower_bound 83 431 433 185767 185789 185797 185813 (by decide) index83 index84
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness84 : 4 ≤ a 84 :=
  interval_lower_bound 84 433 439 187507 187513 187531 187547 (by decide) index84 index85
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness85 : 4 ≤ a 85 :=
  interval_lower_bound 85 439 443 192737 192743 192749 192757 (by decide) index85 index86
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness86 : 4 ≤ a 86 :=
  interval_lower_bound 86 443 449 196271 196277 196279 196291 (by decide) index86 index87
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness87 : 4 ≤ a 87 :=
  interval_lower_bound 87 449 457 201611 201623 201629 201653 (by decide) index87 index88
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness88 : 4 ≤ a 88 :=
  interval_lower_bound 88 457 461 208877 208889 208891 208907 (by decide) index88 index89
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness89 : 4 ≤ a 89 :=
  interval_lower_bound 89 461 463 212557 212561 212573 212579 (by decide) index89 index90
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness90 : 4 ≤ a 90 :=
  interval_lower_bound 90 463 467 214373 214381 214391 214399 (by decide) index90 index91
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness91 : 4 ≤ a 91 :=
  interval_lower_bound 91 467 479 218107 218111 218117 218131 (by decide) index91 index92
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness92 : 4 ≤ a 92 :=
  interval_lower_bound 92 479 487 229459 229469 229487 229499 (by decide) index92 index93
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness93 : 4 ≤ a 93 :=
  interval_lower_bound 93 487 491 237173 237179 237203 237217 (by decide) index93 index94
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness94 : 4 ≤ a 94 :=
  interval_lower_bound 94 491 499 241093 241117 241127 241141 (by decide) index94 index95
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness95 : 4 ≤ a 95 :=
  interval_lower_bound 95 499 503 249017 249037 249059 249079 (by decide) index95 index96
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness96 : 4 ≤ a 96 :=
  interval_lower_bound 96 503 509 253013 253049 253063 253081 (by decide) index96 index97
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness97 : 4 ≤ a 97 :=
  interval_lower_bound 97 509 521 259099 259121 259123 259151 (by decide) index97 index98
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness98 : 4 ≤ a 98 :=
  interval_lower_bound 98 521 523 271451 271463 271471 271483 (by decide) index98 index99
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness99 : 4 ≤ a 99 :=
  interval_lower_bound 99 523 541 273551 273569 273601 273613 (by decide) index99 index100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness100 : 4 ≤ a 100 :=
  interval_lower_bound 100 541 547 292693 292703 292709 292711 (by decide) index100 index101
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness101 : 4 ≤ a 101 :=
  interval_lower_bound 101 547 557 299213 299239 299261 299281 (by decide) index101 index102
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness102 : 4 ≤ a 102 :=
  interval_lower_bound 102 557 563 310273 310283 310291 310313 (by decide) index102 index103
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness103 : 4 ≤ a 103 :=
  interval_lower_bound 103 563 569 316991 317003 317011 317021 (by decide) index103 index104
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness104 : 4 ≤ a 104 :=
  interval_lower_bound 104 569 571 323767 323789 323797 323801 (by decide) index104 index105
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness105 : 4 ≤ a 105 :=
  interval_lower_bound 105 571 577 326057 326063 326083 326087 (by decide) index105 index106
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness106 : 4 ≤ a 106 :=
  interval_lower_bound 106 577 587 332933 332947 332951 332987 (by decide) index106 index107
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness107 : 4 ≤ a 107 :=
  interval_lower_bound 107 587 593 344587 344599 344611 344621 (by decide) index107 index108
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness108 : 4 ≤ a 108 :=
  interval_lower_bound 108 593 599 351653 351661 351667 351691 (by decide) index108 index109
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness109 : 4 ≤ a 109 :=
  interval_lower_bound 109 599 601 358811 358829 358847 358859 (by decide) index109 index110
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness110 : 4 ≤ a 110 :=
  interval_lower_bound 110 601 607 361211 361213 361217 361219 (by decide) index110 index111
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness111 : 4 ≤ a 111 :=
  interval_lower_bound 111 607 613 368453 368471 368491 368507 (by decide) index111 index112
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness112 : 4 ≤ a 112 :=
  interval_lower_bound 112 613 617 375773 375779 375787 375799 (by decide) index112 index113
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness113 : 4 ≤ a 113 :=
  interval_lower_bound 113 617 619 380707 380713 380729 380753 (by decide) index113 index114
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness114 : 4 ≤ a 114 :=
  interval_lower_bound 114 619 631 383171 383179 383219 383221 (by decide) index114 index115
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness115 : 4 ≤ a 115 :=
  interval_lower_bound 115 631 641 398171 398207 398213 398219 (by decide) index115 index116
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness116 : 4 ≤ a 116 :=
  interval_lower_bound 116 641 643 410899 410903 410929 410953 (by decide) index116 index117
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness117 : 4 ≤ a 117 :=
  interval_lower_bound 117 643 647 413461 413477 413521 413527 (by decide) index117 index118
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness118 : 4 ≤ a 118 :=
  interval_lower_bound 118 647 653 418631 418633 418637 418657 (by decide) index118 index119
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness119 : 4 ≤ a 119 :=
  interval_lower_bound 119 653 659 426421 426427 426469 426487 (by decide) index119 index120
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness120 : 4 ≤ a 120 :=
  interval_lower_bound 120 659 661 434293 434297 434303 434311 (by decide) index120 index121
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness121 : 4 ≤ a 121 :=
  interval_lower_bound 121 661 673 436957 436963 436967 436973 (by decide) index121 index122
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness122 : 4 ≤ a 122 :=
  interval_lower_bound 122 673 677 452953 452957 452983 452989 (by decide) index122 index123
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness123 : 4 ≤ a 123 :=
  interval_lower_bound 123 677 683 458333 458357 458363 458377 (by decide) index123 index124
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness124 : 4 ≤ a 124 :=
  interval_lower_bound 124 683 691 466517 466537 466547 466553 (by decide) index124 index125
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness125 : 4 ≤ a 125 :=
  interval_lower_bound 125 691 701 477497 477511 477517 477523 (by decide) index125 index126
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness126 : 4 ≤ a 126 :=
  interval_lower_bound 126 701 709 491417 491423 491429 491461 (by decide) index126 index127
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness127 : 4 ≤ a 127 :=
  interval_lower_bound 127 709 719 502687 502699 502703 502717 (by decide) index127 index128
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness128 : 4 ≤ a 128 :=
  interval_lower_bound 128 719 727 516973 516977 516979 516991 (by decide) index128 index129
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness129 : 4 ≤ a 129 :=
  interval_lower_bound 129 727 733 528559 528611 528623 528629 (by decide) index129 index130
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness130 : 4 ≤ a 130 :=
  interval_lower_bound 130 733 739 537307 537331 537343 537347 (by decide) index130 index131
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness131 : 4 ≤ a 131 :=
  interval_lower_bound 131 739 743 546137 546149 546151 546173 (by decide) index131 index132
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness132 : 4 ≤ a 132 :=
  interval_lower_bound 132 743 751 552053 552059 552089 552091 (by decide) index132 index133
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness133 : 4 ≤ a 133 :=
  interval_lower_bound 133 751 757 564013 564017 564041 564049 (by decide) index133 index134
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness134 : 4 ≤ a 134 :=
  interval_lower_bound 134 757 761 573101 573107 573109 573119 (by decide) index134 index135
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness135 : 4 ≤ a 135 :=
  interval_lower_bound 135 761 769 579133 579179 579197 579199 (by decide) index135 index136
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness136 : 4 ≤ a 136 :=
  interval_lower_bound 136 769 773 591377 591391 591403 591407 (by decide) index136 index137
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness137 : 4 ≤ a 137 :=
  interval_lower_bound 137 773 787 597539 597551 597559 597577 (by decide) index137 index138
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness138 : 4 ≤ a 138 :=
  interval_lower_bound 138 787 797 619373 619391 619397 619471 (by decide) index138 index139
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness139 : 4 ≤ a 139 :=
  interval_lower_bound 139 797 809 635249 635251 635263 635267 (by decide) index139 index140
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness140 : 4 ≤ a 140 :=
  interval_lower_bound 140 809 811 654491 654499 654509 654527 (by decide) index140 index141
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness141 : 4 ≤ a 141 :=
  interval_lower_bound 141 811 821 657743 657779 657793 657809 (by decide) index141 index142
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness142 : 4 ≤ a 142 :=
  interval_lower_bound 142 821 823 674057 674059 674071 674083 (by decide) index142 index143
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness143 : 4 ≤ a 143 :=
  interval_lower_bound 143 823 827 677333 677357 677371 677387 (by decide) index143 index144
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness144 : 4 ≤ a 144 :=
  interval_lower_bound 144 827 829 683933 683939 683957 683983 (by decide) index144 index145
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness145 : 4 ≤ a 145 :=
  interval_lower_bound 145 829 839 687277 687289 687299 687307 (by decide) index145 index146
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness146 : 4 ≤ a 146 :=
  interval_lower_bound 146 839 853 703943 703949 703957 703981 (by decide) index146 index147
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness147 : 4 ≤ a 147 :=
  interval_lower_bound 147 853 857 727613 727621 727633 727667 (by decide) index147 index148
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness148 : 4 ≤ a 148 :=
  interval_lower_bound 148 857 859 734471 734473 734477 734479 (by decide) index148 index149
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness149 : 4 ≤ a 149 :=
  interval_lower_bound 149 859 863 737887 737897 737921 737927 (by decide) index149 index150
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness150 : 4 ≤ a 150 :=
  interval_lower_bound 150 863 877 744791 744811 744817 744823 (by decide) index150 index151
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness151 : 4 ≤ a 151 :=
  interval_lower_bound 151 877 881 769147 769151 769159 769169 (by decide) index151 index152
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness152 : 4 ≤ a 152 :=
  interval_lower_bound 152 881 883 776173 776177 776179 776183 (by decide) index152 index153
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness153 : 4 ≤ a 153 :=
  interval_lower_bound 153 883 887 779693 779699 779707 779731 (by decide) index153 index154
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness154 : 4 ≤ a 154 :=
  interval_lower_bound 154 887 907 786803 786823 786829 786833 (by decide) index154 index155
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness155 : 4 ≤ a 155 :=
  interval_lower_bound 155 907 911 822667 822671 822673 822683 (by decide) index155 index156
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness156 : 4 ≤ a 156 :=
  interval_lower_bound 156 911 919 829949 829967 829979 829987 (by decide) index156 index157
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness157 : 4 ≤ a 157 :=
  interval_lower_bound 157 919 929 844601 844603 844609 844619 (by decide) index157 index158
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness158 : 4 ≤ a 158 :=
  interval_lower_bound 158 929 937 863047 863081 863087 863119 (by decide) index158 index159
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness159 : 4 ≤ a 159 :=
  interval_lower_bound 159 937 941 877997 878011 878021 878023 (by decide) index159 index160
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness160 : 4 ≤ a 160 :=
  interval_lower_bound 160 941 947 885487 885497 885503 885509 (by decide) index160 index161
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness161 : 4 ≤ a 161 :=
  interval_lower_bound 161 947 953 896837 896867 896879 896897 (by decide) index161 index162
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness162 : 4 ≤ a 162 :=
  interval_lower_bound 162 953 967 908213 908221 908233 908249 (by decide) index162 index163
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness163 : 4 ≤ a 163 :=
  interval_lower_bound 163 967 971 935093 935107 935113 935147 (by decide) index163 index164
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness164 : 4 ≤ a 164 :=
  interval_lower_bound 164 971 977 942847 942853 942857 942859 (by decide) index164 index165
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness165 : 4 ≤ a 165 :=
  interval_lower_bound 165 977 983 954539 954571 954599 954619 (by decide) index165 index166
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness166 : 4 ≤ a 166 :=
  interval_lower_bound 166 983 991 966293 966307 966313 966319 (by decide) index166 index167
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness167 : 4 ≤ a 167 :=
  interval_lower_bound 167 991 997 982087 982097 982099 982103 (by decide) index167 index168
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness168 : 4 ≤ a 168 :=
  interval_lower_bound 168 997 1009 994013 994027 994039 994051 (by decide) index168 index169
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness169 : 4 ≤ a 169 :=
  interval_lower_bound 169 1009 1013 1018091 1018097 1018109 1018123 (by decide) index169 index170
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness170 : 4 ≤ a 170 :=
  interval_lower_bound 170 1013 1019 1026197 1026199 1026217 1026227 (by decide) index170 index171
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness171 : 4 ≤ a 171 :=
  interval_lower_bound 171 1019 1021 1038383 1038391 1038409 1038421 (by decide) index171 index172
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness172 : 4 ≤ a 172 :=
  interval_lower_bound 172 1021 1031 1042451 1042469 1042487 1042519 (by decide) index172 index173
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness173 : 4 ≤ a 173 :=
  interval_lower_bound 173 1031 1033 1062977 1062979 1062989 1063001 (by decide) index173 index174
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness174 : 4 ≤ a 174 :=
  interval_lower_bound 174 1033 1039 1067137 1067147 1067159 1067167 (by decide) index174 index175
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness175 : 4 ≤ a 175 :=
  interval_lower_bound 175 1039 1049 1079527 1079531 1079539 1079569 (by decide) index175 index176
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness176 : 4 ≤ a 176 :=
  interval_lower_bound 176 1049 1051 1100419 1100441 1100443 1100447 (by decide) index176 index177
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness177 : 4 ≤ a 177 :=
  interval_lower_bound 177 1051 1061 1104613 1104619 1104659 1104661 (by decide) index177 index178
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness178 : 4 ≤ a 178 :=
  interval_lower_bound 178 1061 1063 1125739 1125763 1125767 1125793 (by decide) index178 index179
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness179 : 4 ≤ a 179 :=
  interval_lower_bound 179 1063 1069 1129991 1130011 1130023 1130039 (by decide) index179 index180
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness180 : 4 ≤ a 180 :=
  interval_lower_bound 180 1069 1087 1142773 1142777 1142783 1142789 (by decide) index180 index181
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness181 : 4 ≤ a 181 :=
  interval_lower_bound 181 1087 1091 1181573 1181581 1181611 1181617 (by decide) index181 index182
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness182 : 4 ≤ a 182 :=
  interval_lower_bound 182 1091 1093 1190291 1190311 1190347 1190359 (by decide) index182 index183
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness183 : 4 ≤ a 183 :=
  interval_lower_bound 183 1093 1097 1194659 1194667 1194671 1194679 (by decide) index183 index184
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness184 : 4 ≤ a 184 :=
  interval_lower_bound 184 1097 1103 1203421 1203437 1203443 1203457 (by decide) index184 index185
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness185 : 4 ≤ a 185 :=
  interval_lower_bound 185 1103 1109 1216619 1216681 1216693 1216711 (by decide) index185 index186
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness186 : 4 ≤ a 186 :=
  interval_lower_bound 186 1109 1117 1229897 1229903 1229911 1229939 (by decide) index186 index187
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness187 : 4 ≤ a 187 :=
  interval_lower_bound 187 1117 1123 1247693 1247699 1247737 1247759 (by decide) index187 index188
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness188 : 4 ≤ a 188 :=
  interval_lower_bound 188 1123 1129 1261133 1261157 1261171 1261177 (by decide) index188 index189
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness189 : 4 ≤ a 189 :=
  interval_lower_bound 189 1129 1151 1274671 1274701 1274719 1274723 (by decide) index189 index190
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness190 : 4 ≤ a 190 :=
  interval_lower_bound 190 1151 1153 1324819 1324831 1324837 1324849 (by decide) index190 index191
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness191 : 4 ≤ a 191 :=
  interval_lower_bound 191 1153 1163 1329437 1329439 1329457 1329479 (by decide) index191 index192
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness192 : 4 ≤ a 192 :=
  interval_lower_bound 192 1163 1171 1352597 1352599 1352627 1352641 (by decide) index192 index193
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness193 : 4 ≤ a 193 :=
  interval_lower_bound 193 1171 1181 1371259 1371263 1371301 1371343 (by decide) index193 index194
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness194 : 4 ≤ a 194 :=
  interval_lower_bound 194 1181 1187 1394777 1394821 1394831 1394849 (by decide) index194 index195
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness195 : 4 ≤ a 195 :=
  interval_lower_bound 195 1187 1193 1408987 1408991 1408993 1408999 (by decide) index195 index196
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness196 : 4 ≤ a 196 :=
  interval_lower_bound 196 1193 1201 1423259 1423273 1423277 1423283 (by decide) index196 index197
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness197 : 4 ≤ a 197 :=
  interval_lower_bound 197 1201 1213 1442411 1442429 1442437 1442453 (by decide) index197 index198
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness198 : 4 ≤ a 198 :=
  interval_lower_bound 198 1213 1217 1471397 1471403 1471409 1471411 (by decide) index198 index199
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness199 : 4 ≤ a 199 :=
  interval_lower_bound 199 1217 1223 1481099 1481113 1481143 1481153 (by decide) index199 index200
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem witness200 : 4 ≤ a 200 :=
  interval_lower_bound 200 1223 1229 1495751 1495771 1495777 1495783 (by decide) index200 index201
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

end BrocardCertificate
open BrocardCertificate in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a050216_R1.H1 := by
  intro n lo hi
  interval_cases n
  · exact witness2
  · exact witness3
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
  · exact witness16
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness22
  · exact witness23
  · exact witness24
  · exact witness25
  · exact witness26
  · exact witness27
  · exact witness28
  · exact witness29
  · exact witness30
  · exact witness31
  · exact witness32
  · exact witness33
  · exact witness34
  · exact witness35
  · exact witness36
  · exact witness37
  · exact witness38
  · exact witness39
  · exact witness40
  · exact witness41
  · exact witness42
  · exact witness43
  · exact witness44
  · exact witness45
  · exact witness46
  · exact witness47
  · exact witness48
  · exact witness49
  · exact witness50
  · exact witness51
  · exact witness52
  · exact witness53
  · exact witness54
  · exact witness55
  · exact witness56
  · exact witness57
  · exact witness58
  · exact witness59
  · exact witness60
  · exact witness61
  · exact witness62
  · exact witness63
  · exact witness64
  · exact witness65
  · exact witness66
  · exact witness67
  · exact witness68
  · exact witness69
  · exact witness70
  · exact witness71
  · exact witness72
  · exact witness73
  · exact witness74
  · exact witness75
  · exact witness76
  · exact witness77
  · exact witness78
  · exact witness79
  · exact witness80
  · exact witness81
  · exact witness82
  · exact witness83
  · exact witness84
  · exact witness85
  · exact witness86
  · exact witness87
  · exact witness88
  · exact witness89
  · exact witness90
  · exact witness91
  · exact witness92
  · exact witness93
  · exact witness94
  · exact witness95
  · exact witness96
  · exact witness97
  · exact witness98
  · exact witness99
  · exact witness100
  · exact witness101
  · exact witness102
  · exact witness103
  · exact witness104
  · exact witness105
  · exact witness106
  · exact witness107
  · exact witness108
  · exact witness109
  · exact witness110
  · exact witness111
  · exact witness112
  · exact witness113
  · exact witness114
  · exact witness115
  · exact witness116
  · exact witness117
  · exact witness118
  · exact witness119
  · exact witness120
  · exact witness121
  · exact witness122
  · exact witness123
  · exact witness124
  · exact witness125
  · exact witness126
  · exact witness127
  · exact witness128
  · exact witness129
  · exact witness130
  · exact witness131
  · exact witness132
  · exact witness133
  · exact witness134
  · exact witness135
  · exact witness136
  · exact witness137
  · exact witness138
  · exact witness139
  · exact witness140
  · exact witness141
  · exact witness142
  · exact witness143
  · exact witness144
  · exact witness145
  · exact witness146
  · exact witness147
  · exact witness148
  · exact witness149
  · exact witness150
  · exact witness151
  · exact witness152
  · exact witness153
  · exact witness154
  · exact witness155
  · exact witness156
  · exact witness157
  · exact witness158
  · exact witness159
  · exact witness160
  · exact witness161
  · exact witness162
  · exact witness163
  · exact witness164
  · exact witness165
  · exact witness166
  · exact witness167
  · exact witness168
  · exact witness169
  · exact witness170
  · exact witness171
  · exact witness172
  · exact witness173
  · exact witness174
  · exact witness175
  · exact witness176
  · exact witness177
  · exact witness178
  · exact witness179
  · exact witness180
  · exact witness181
  · exact witness182
  · exact witness183
  · exact witness184
  · exact witness185
  · exact witness186
  · exact witness187
  · exact witness188
  · exact witness189
  · exact witness190
  · exact witness191
  · exact witness192
  · exact witness193
  · exact witness194
  · exact witness195
  · exact witness196
  · exact witness197
  · exact witness198
  · exact witness199
  · exact witness200
