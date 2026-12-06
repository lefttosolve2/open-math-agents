import OMAReductions.R_oeis_a398603_R1_H1_R1

namespace OMA.R_oeis_a398603_R1_H1_R1_H2_R1

open OMA.S_oeis_a398603

/-- Lower bounds on endpoints for the nine shortest lengths in this range. -/
def H1 : Prop :=
  ∀ n m d : ℕ, 13 ≤ n → n ≤ 21 → 0 < d → d * (n - 1) ≤ m → (∀ i < n, P1 (m - d * i)) →
  (match n with
    | 13 => 2225 | 14 => 2309 | 15 => 2393 | 16 => 2477 | 17 => 2561
    | 18 => 2645 | 19 => 2729 | 20 => 2813 | 21 => 2897 | 22 => 71633
    | 23 => 479581 | 24 => 664445 | 25 => 685697 | 26 => 1141625 | 27 => 1184129
    | 28 => 4281133 | 29 => 4344889 | 30 => 4408645 | 31 => 25371361 | 32 => 26143825
    | 33 => 33344305 | 34 => 852688273 | 35 => 1138267241 | 36 => 3106000349 | 37 => 3131438993
    | _ => 0) ≤ m

/-- Lower bounds on endpoints for the remaining lengths. -/
def H2 : Prop :=
  ∀ n m d : ℕ, 22 ≤ n → n ≤ 37 → 0 < d → d * (n - 1) ≤ m → (∀ i < n, P1 (m - d * i)) →
  (match n with
    | 13 => 2225 | 14 => 2309 | 15 => 2393 | 16 => 2477 | 17 => 2561
    | 18 => 2645 | 19 => 2729 | 20 => 2813 | 21 => 2897 | 22 => 71633
    | 23 => 479581 | 24 => 664445 | 25 => 685697 | 26 => 1141625 | 27 => 1184129
    | 28 => 4281133 | 29 => 4344889 | 30 => 4408645 | 31 => 25371361 | 32 => 26143825
    | 33 => 33344305 | 34 => 852688273 | 35 => 1138267241 | 36 => 3106000349 | 37 => 3131438993
    | _ => 0) ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a398603_R1_H1_R1.H2 := by
  intro small large n m d hn h37 hd hb hp
  rcases le_or_gt n 21 with h21 | h22
  · exact small n m d hn h21 hd hb hp
  · exact large n m d h22 h37 hd hb hp

end OMA.R_oeis_a398603_R1_H1_R1_H2_R1
