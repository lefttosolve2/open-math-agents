import OMAReductions.R_oeis_a336585_R1

/-- Proof of oeis-a336585.R1.H1: 1353559 is a term of A336585.  The minimal d
for which 1353559 - d and 1353559 + d are both prime is d = 1722, giving
1351837 and 1355281 (both prime, certified by norm_num).  Since
1722 * 1722 = 2965284 > 2707117 = 2 * 1353559 - 1, we have
(m - d) * (m + d) < (m - 1) ^ 2.  Minimality of 1722 is witnessed by an explicit
proper prime factor of 1353559 - d or of 1353559 + d for every d below 1722;
the witness factorizations were computed and double-checked in Python
(sympy).  The finite case split is organized as a binary search tree on the
bound variable, avoiding large nat_decide computations. -/

theorem OMA.solution : OMA.R_oeis_a336585_R1.H1 := by
  have aux : ∀ n F : ℕ, Nat.Prime n → F ∣ n → 2 ≤ F ∧ F < n → False := by
    intro n F hp hd h
    rcases Nat.Prime.eq_one_or_self_of_dvd hp F hd with he | he
    · subst he; norm_num at h
    · subst he; exact Nat.lt_irrefl _ h.2
  have key : ∀ x : ℕ, x < 1722 → ¬((1353559 - x).Prime ∧ (1353559 + x).Prime) := by
    intro x hx
    rcases Nat.lt_or_ge x 861 with u0 | g0
    · rcases Nat.lt_or_ge x 430 with u1 | g1
      · rcases Nat.lt_or_ge x 215 with u2 | g2
        · rcases Nat.lt_or_ge x 107 with u3 | g3
          · rcases Nat.lt_or_ge x 53 with u4 | g4
            · rcases Nat.lt_or_ge x 26 with u5 | g5
              · rcases Nat.lt_or_ge x 13 with u6 | g6
                · rcases Nat.lt_or_ge x 6 with u7 | g7
                  · rcases Nat.lt_or_ge x 3 with u8 | g8
                    · rcases Nat.lt_or_ge x 1 with u9 | g9
                      · rcases Nat.le_zero.mp (Nat.lt_succ_iff.mp u9) with rfl
                        exact fun h => aux _ 811 h.1 (⟨1669, rfl⟩ : 811 ∣ 1353559) (by norm_num)
                      · rcases Nat.lt_or_ge x 2 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676779, rfl⟩ : 2 ∣ 1353558) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451187, rfl⟩ : 3 ∣ 1353561) (by norm_num)
                    · rcases Nat.lt_or_ge x 4 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676778, rfl⟩ : 2 ∣ 1353556) (by norm_num)
                      · rcases Nat.lt_or_ge x 5 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451185, rfl⟩ : 3 ∣ 1353555) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676777, rfl⟩ : 2 ∣ 1353554) (by norm_num)
                  · rcases Nat.lt_or_ge x 9 with u8 | g8
                    · rcases Nat.lt_or_ge x 7 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270713, rfl⟩ : 5 ∣ 1353565) (by norm_num)
                      · rcases Nat.lt_or_ge x 8 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676776, rfl⟩ : 2 ∣ 1353552) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451189, rfl⟩ : 3 ∣ 1353567) (by norm_num)
                    · rcases Nat.lt_or_ge x 11 with u9 | g9
                      · rcases Nat.lt_or_ge x 10 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676775, rfl⟩ : 2 ∣ 1353550) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451183, rfl⟩ : 3 ∣ 1353549) (by norm_num)
                      · rcases Nat.lt_or_ge x 12 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676774, rfl⟩ : 2 ∣ 1353548) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 13 h.1 (⟨104119, rfl⟩ : 13 ∣ 1353547) (by norm_num)
                · rcases Nat.lt_or_ge x 19 with u7 | g7
                  · rcases Nat.lt_or_ge x 16 with u8 | g8
                    · rcases Nat.lt_or_ge x 14 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676773, rfl⟩ : 2 ∣ 1353546) (by norm_num)
                      · rcases Nat.lt_or_ge x 15 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451191, rfl⟩ : 3 ∣ 1353573) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676772, rfl⟩ : 2 ∣ 1353544) (by norm_num)
                    · rcases Nat.lt_or_ge x 17 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451181, rfl⟩ : 3 ∣ 1353543) (by norm_num)
                      · rcases Nat.lt_or_ge x 18 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676771, rfl⟩ : 2 ∣ 1353542) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193363, rfl⟩ : 7 ∣ 1353541) (by norm_num)
                  · rcases Nat.lt_or_ge x 22 with u8 | g8
                    · rcases Nat.lt_or_ge x 20 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676770, rfl⟩ : 2 ∣ 1353540) (by norm_num)
                      · rcases Nat.lt_or_ge x 21 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451193, rfl⟩ : 3 ∣ 1353579) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676769, rfl⟩ : 2 ∣ 1353538) (by norm_num)
                    · rcases Nat.lt_or_ge x 24 with u9 | g9
                      · rcases Nat.lt_or_ge x 23 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451179, rfl⟩ : 3 ∣ 1353537) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676768, rfl⟩ : 2 ∣ 1353536) (by norm_num)
                      · rcases Nat.lt_or_ge x 25 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270707, rfl⟩ : 5 ∣ 1353535) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676767, rfl⟩ : 2 ∣ 1353534) (by norm_num)
              · rcases Nat.lt_or_ge x 39 with u6 | g6
                · rcases Nat.lt_or_ge x 32 with u7 | g7
                  · rcases Nat.lt_or_ge x 29 with u8 | g8
                    · rcases Nat.lt_or_ge x 27 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451195, rfl⟩ : 3 ∣ 1353585) (by norm_num)
                      · rcases Nat.lt_or_ge x 28 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676766, rfl⟩ : 2 ∣ 1353532) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451177, rfl⟩ : 3 ∣ 1353531) (by norm_num)
                    · rcases Nat.lt_or_ge x 30 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676765, rfl⟩ : 2 ∣ 1353530) (by norm_num)
                      · rcases Nat.lt_or_ge x 31 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 61 h.1 (⟨22189, rfl⟩ : 61 ∣ 1353529) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676764, rfl⟩ : 2 ∣ 1353528) (by norm_num)
                  · rcases Nat.lt_or_ge x 35 with u8 | g8
                    · rcases Nat.lt_or_ge x 33 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451197, rfl⟩ : 3 ∣ 1353591) (by norm_num)
                      · rcases Nat.lt_or_ge x 34 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676763, rfl⟩ : 2 ∣ 1353526) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451175, rfl⟩ : 3 ∣ 1353525) (by norm_num)
                    · rcases Nat.lt_or_ge x 37 with u9 | g9
                      · rcases Nat.lt_or_ge x 36 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676762, rfl⟩ : 2 ∣ 1353524) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270719, rfl⟩ : 5 ∣ 1353595) (by norm_num)
                      · rcases Nat.lt_or_ge x 38 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676761, rfl⟩ : 2 ∣ 1353522) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451199, rfl⟩ : 3 ∣ 1353597) (by norm_num)
                · rcases Nat.lt_or_ge x 46 with u7 | g7
                  · rcases Nat.lt_or_ge x 42 with u8 | g8
                    · rcases Nat.lt_or_ge x 40 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676760, rfl⟩ : 2 ∣ 1353520) (by norm_num)
                      · rcases Nat.lt_or_ge x 41 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451173, rfl⟩ : 3 ∣ 1353519) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676759, rfl⟩ : 2 ∣ 1353518) (by norm_num)
                    · rcases Nat.lt_or_ge x 44 with u9 | g9
                      · rcases Nat.lt_or_ge x 43 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 11 h.1 (⟨123047, rfl⟩ : 11 ∣ 1353517) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676758, rfl⟩ : 2 ∣ 1353516) (by norm_num)
                      · rcases Nat.lt_or_ge x 45 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451201, rfl⟩ : 3 ∣ 1353603) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676757, rfl⟩ : 2 ∣ 1353514) (by norm_num)
                  · rcases Nat.lt_or_ge x 49 with u8 | g8
                    · rcases Nat.lt_or_ge x 47 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451171, rfl⟩ : 3 ∣ 1353513) (by norm_num)
                      · rcases Nat.lt_or_ge x 48 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676756, rfl⟩ : 2 ∣ 1353512) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 43 h.1 (⟨31477, rfl⟩ : 43 ∣ 1353511) (by norm_num)
                    · rcases Nat.lt_or_ge x 51 with u9 | g9
                      · rcases Nat.lt_or_ge x 50 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676755, rfl⟩ : 2 ∣ 1353510) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451203, rfl⟩ : 3 ∣ 1353609) (by norm_num)
                      · rcases Nat.lt_or_ge x 52 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676754, rfl⟩ : 2 ∣ 1353508) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451169, rfl⟩ : 3 ∣ 1353507) (by norm_num)
            · rcases Nat.lt_or_ge x 80 with u5 | g5
              · rcases Nat.lt_or_ge x 66 with u6 | g6
                · rcases Nat.lt_or_ge x 59 with u7 | g7
                  · rcases Nat.lt_or_ge x 56 with u8 | g8
                    · rcases Nat.lt_or_ge x 54 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676753, rfl⟩ : 2 ∣ 1353506) (by norm_num)
                      · rcases Nat.lt_or_ge x 55 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270701, rfl⟩ : 5 ∣ 1353505) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676752, rfl⟩ : 2 ∣ 1353504) (by norm_num)
                    · rcases Nat.lt_or_ge x 57 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451205, rfl⟩ : 3 ∣ 1353615) (by norm_num)
                      · rcases Nat.lt_or_ge x 58 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676751, rfl⟩ : 2 ∣ 1353502) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451167, rfl⟩ : 3 ∣ 1353501) (by norm_num)
                  · rcases Nat.lt_or_ge x 62 with u8 | g8
                    · rcases Nat.lt_or_ge x 60 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676750, rfl⟩ : 2 ∣ 1353500) (by norm_num)
                      · rcases Nat.lt_or_ge x 61 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193357, rfl⟩ : 7 ∣ 1353499) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676749, rfl⟩ : 2 ∣ 1353498) (by norm_num)
                    · rcases Nat.lt_or_ge x 64 with u9 | g9
                      · rcases Nat.lt_or_ge x 63 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451207, rfl⟩ : 3 ∣ 1353621) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676748, rfl⟩ : 2 ∣ 1353496) (by norm_num)
                      · rcases Nat.lt_or_ge x 65 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451165, rfl⟩ : 3 ∣ 1353495) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676747, rfl⟩ : 2 ∣ 1353494) (by norm_num)
                · rcases Nat.lt_or_ge x 73 with u7 | g7
                  · rcases Nat.lt_or_ge x 69 with u8 | g8
                    · rcases Nat.lt_or_ge x 67 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270725, rfl⟩ : 5 ∣ 1353625) (by norm_num)
                      · rcases Nat.lt_or_ge x 68 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676746, rfl⟩ : 2 ∣ 1353492) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451209, rfl⟩ : 3 ∣ 1353627) (by norm_num)
                    · rcases Nat.lt_or_ge x 71 with u9 | g9
                      · rcases Nat.lt_or_ge x 70 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676745, rfl⟩ : 2 ∣ 1353490) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451163, rfl⟩ : 3 ∣ 1353489) (by norm_num)
                      · rcases Nat.lt_or_ge x 72 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676744, rfl⟩ : 2 ∣ 1353488) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 701 h.2 (⟨1931, rfl⟩ : 701 ∣ 1353631) (by norm_num)
                  · rcases Nat.lt_or_ge x 76 with u8 | g8
                    · rcases Nat.lt_or_ge x 74 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676743, rfl⟩ : 2 ∣ 1353486) (by norm_num)
                      · rcases Nat.lt_or_ge x 75 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451211, rfl⟩ : 3 ∣ 1353633) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676742, rfl⟩ : 2 ∣ 1353484) (by norm_num)
                    · rcases Nat.lt_or_ge x 78 with u9 | g9
                      · rcases Nat.lt_or_ge x 77 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451161, rfl⟩ : 3 ∣ 1353483) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676741, rfl⟩ : 2 ∣ 1353482) (by norm_num)
                      · rcases Nat.lt_or_ge x 79 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 23 h.1 (⟨58847, rfl⟩ : 23 ∣ 1353481) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676740, rfl⟩ : 2 ∣ 1353480) (by norm_num)
              · rcases Nat.lt_or_ge x 93 with u6 | g6
                · rcases Nat.lt_or_ge x 86 with u7 | g7
                  · rcases Nat.lt_or_ge x 83 with u8 | g8
                    · rcases Nat.lt_or_ge x 81 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451213, rfl⟩ : 3 ∣ 1353639) (by norm_num)
                      · rcases Nat.lt_or_ge x 82 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676739, rfl⟩ : 2 ∣ 1353478) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451159, rfl⟩ : 3 ∣ 1353477) (by norm_num)
                    · rcases Nat.lt_or_ge x 84 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676738, rfl⟩ : 2 ∣ 1353476) (by norm_num)
                      · rcases Nat.lt_or_ge x 85 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270695, rfl⟩ : 5 ∣ 1353475) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676737, rfl⟩ : 2 ∣ 1353474) (by norm_num)
                  · rcases Nat.lt_or_ge x 89 with u8 | g8
                    · rcases Nat.lt_or_ge x 87 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451215, rfl⟩ : 3 ∣ 1353645) (by norm_num)
                      · rcases Nat.lt_or_ge x 88 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676736, rfl⟩ : 2 ∣ 1353472) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451157, rfl⟩ : 3 ∣ 1353471) (by norm_num)
                    · rcases Nat.lt_or_ge x 91 with u9 | g9
                      · rcases Nat.lt_or_ge x 90 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676735, rfl⟩ : 2 ∣ 1353470) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123059, rfl⟩ : 11 ∣ 1353649) (by norm_num)
                      · rcases Nat.lt_or_ge x 92 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676734, rfl⟩ : 2 ∣ 1353468) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451217, rfl⟩ : 3 ∣ 1353651) (by norm_num)
                · rcases Nat.lt_or_ge x 100 with u7 | g7
                  · rcases Nat.lt_or_ge x 96 with u8 | g8
                    · rcases Nat.lt_or_ge x 94 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676733, rfl⟩ : 2 ∣ 1353466) (by norm_num)
                      · rcases Nat.lt_or_ge x 95 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451155, rfl⟩ : 3 ∣ 1353465) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676732, rfl⟩ : 2 ∣ 1353464) (by norm_num)
                    · rcases Nat.lt_or_ge x 98 with u9 | g9
                      · rcases Nat.lt_or_ge x 97 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270731, rfl⟩ : 5 ∣ 1353655) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676731, rfl⟩ : 2 ∣ 1353462) (by norm_num)
                      · rcases Nat.lt_or_ge x 99 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451219, rfl⟩ : 3 ∣ 1353657) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676730, rfl⟩ : 2 ∣ 1353460) (by norm_num)
                  · rcases Nat.lt_or_ge x 103 with u8 | g8
                    · rcases Nat.lt_or_ge x 101 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451153, rfl⟩ : 3 ∣ 1353459) (by norm_num)
                      · rcases Nat.lt_or_ge x 102 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676729, rfl⟩ : 2 ∣ 1353458) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193351, rfl⟩ : 7 ∣ 1353457) (by norm_num)
                    · rcases Nat.lt_or_ge x 105 with u9 | g9
                      · rcases Nat.lt_or_ge x 104 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676728, rfl⟩ : 2 ∣ 1353456) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451221, rfl⟩ : 3 ∣ 1353663) (by norm_num)
                      · rcases Nat.lt_or_ge x 106 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676727, rfl⟩ : 2 ∣ 1353454) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u3) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451151, rfl⟩ : 3 ∣ 1353453) (by norm_num)
          · rcases Nat.lt_or_ge x 161 with u4 | g4
            · rcases Nat.lt_or_ge x 134 with u5 | g5
              · rcases Nat.lt_or_ge x 120 with u6 | g6
                · rcases Nat.lt_or_ge x 113 with u7 | g7
                  · rcases Nat.lt_or_ge x 110 with u8 | g8
                    · rcases Nat.lt_or_ge x 108 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g3 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676726, rfl⟩ : 2 ∣ 1353452) (by norm_num)
                      · rcases Nat.lt_or_ge x 109 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193381, rfl⟩ : 7 ∣ 1353667) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676725, rfl⟩ : 2 ∣ 1353450) (by norm_num)
                    · rcases Nat.lt_or_ge x 111 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451223, rfl⟩ : 3 ∣ 1353669) (by norm_num)
                      · rcases Nat.lt_or_ge x 112 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676724, rfl⟩ : 2 ∣ 1353448) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451149, rfl⟩ : 3 ∣ 1353447) (by norm_num)
                  · rcases Nat.lt_or_ge x 116 with u8 | g8
                    · rcases Nat.lt_or_ge x 114 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676723, rfl⟩ : 2 ∣ 1353446) (by norm_num)
                      · rcases Nat.lt_or_ge x 115 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270689, rfl⟩ : 5 ∣ 1353445) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676722, rfl⟩ : 2 ∣ 1353444) (by norm_num)
                    · rcases Nat.lt_or_ge x 118 with u9 | g9
                      · rcases Nat.lt_or_ge x 117 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451225, rfl⟩ : 3 ∣ 1353675) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676721, rfl⟩ : 2 ∣ 1353442) (by norm_num)
                      · rcases Nat.lt_or_ge x 119 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451147, rfl⟩ : 3 ∣ 1353441) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676720, rfl⟩ : 2 ∣ 1353440) (by norm_num)
                · rcases Nat.lt_or_ge x 127 with u7 | g7
                  · rcases Nat.lt_or_ge x 123 with u8 | g8
                    · rcases Nat.lt_or_ge x 121 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 127 h.1 (⟨10657, rfl⟩ : 127 ∣ 1353439) (by norm_num)
                      · rcases Nat.lt_or_ge x 122 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676719, rfl⟩ : 2 ∣ 1353438) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451227, rfl⟩ : 3 ∣ 1353681) (by norm_num)
                    · rcases Nat.lt_or_ge x 125 with u9 | g9
                      · rcases Nat.lt_or_ge x 124 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676718, rfl⟩ : 2 ∣ 1353436) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451145, rfl⟩ : 3 ∣ 1353435) (by norm_num)
                      · rcases Nat.lt_or_ge x 126 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676717, rfl⟩ : 2 ∣ 1353434) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270737, rfl⟩ : 5 ∣ 1353685) (by norm_num)
                  · rcases Nat.lt_or_ge x 130 with u8 | g8
                    · rcases Nat.lt_or_ge x 128 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676716, rfl⟩ : 2 ∣ 1353432) (by norm_num)
                      · rcases Nat.lt_or_ge x 129 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451229, rfl⟩ : 3 ∣ 1353687) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676715, rfl⟩ : 2 ∣ 1353430) (by norm_num)
                    · rcases Nat.lt_or_ge x 132 with u9 | g9
                      · rcases Nat.lt_or_ge x 131 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451143, rfl⟩ : 3 ∣ 1353429) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676714, rfl⟩ : 2 ∣ 1353428) (by norm_num)
                      · rcases Nat.lt_or_ge x 133 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 19 h.1 (⟨71233, rfl⟩ : 19 ∣ 1353427) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676713, rfl⟩ : 2 ∣ 1353426) (by norm_num)
              · rcases Nat.lt_or_ge x 147 with u6 | g6
                · rcases Nat.lt_or_ge x 140 with u7 | g7
                  · rcases Nat.lt_or_ge x 137 with u8 | g8
                    · rcases Nat.lt_or_ge x 135 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451231, rfl⟩ : 3 ∣ 1353693) (by norm_num)
                      · rcases Nat.lt_or_ge x 136 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676712, rfl⟩ : 2 ∣ 1353424) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451141, rfl⟩ : 3 ∣ 1353423) (by norm_num)
                    · rcases Nat.lt_or_ge x 138 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676711, rfl⟩ : 2 ∣ 1353422) (by norm_num)
                      · rcases Nat.lt_or_ge x 139 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 17 h.1 (⟨79613, rfl⟩ : 17 ∣ 1353421) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676710, rfl⟩ : 2 ∣ 1353420) (by norm_num)
                  · rcases Nat.lt_or_ge x 143 with u8 | g8
                    · rcases Nat.lt_or_ge x 141 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451233, rfl⟩ : 3 ∣ 1353699) (by norm_num)
                      · rcases Nat.lt_or_ge x 142 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676709, rfl⟩ : 2 ∣ 1353418) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451139, rfl⟩ : 3 ∣ 1353417) (by norm_num)
                    · rcases Nat.lt_or_ge x 145 with u9 | g9
                      · rcases Nat.lt_or_ge x 144 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676708, rfl⟩ : 2 ∣ 1353416) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270683, rfl⟩ : 5 ∣ 1353415) (by norm_num)
                      · rcases Nat.lt_or_ge x 146 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676707, rfl⟩ : 2 ∣ 1353414) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451235, rfl⟩ : 3 ∣ 1353705) (by norm_num)
                · rcases Nat.lt_or_ge x 154 with u7 | g7
                  · rcases Nat.lt_or_ge x 150 with u8 | g8
                    · rcases Nat.lt_or_ge x 148 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676706, rfl⟩ : 2 ∣ 1353412) (by norm_num)
                      · rcases Nat.lt_or_ge x 149 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451137, rfl⟩ : 3 ∣ 1353411) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676705, rfl⟩ : 2 ∣ 1353410) (by norm_num)
                    · rcases Nat.lt_or_ge x 152 with u9 | g9
                      · rcases Nat.lt_or_ge x 151 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193387, rfl⟩ : 7 ∣ 1353709) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676704, rfl⟩ : 2 ∣ 1353408) (by norm_num)
                      · rcases Nat.lt_or_ge x 153 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451237, rfl⟩ : 3 ∣ 1353711) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676703, rfl⟩ : 2 ∣ 1353406) (by norm_num)
                  · rcases Nat.lt_or_ge x 157 with u8 | g8
                    · rcases Nat.lt_or_ge x 155 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451135, rfl⟩ : 3 ∣ 1353405) (by norm_num)
                      · rcases Nat.lt_or_ge x 156 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676702, rfl⟩ : 2 ∣ 1353404) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270743, rfl⟩ : 5 ∣ 1353715) (by norm_num)
                    · rcases Nat.lt_or_ge x 159 with u9 | g9
                      · rcases Nat.lt_or_ge x 158 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676701, rfl⟩ : 2 ∣ 1353402) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451239, rfl⟩ : 3 ∣ 1353717) (by norm_num)
                      · rcases Nat.lt_or_ge x 160 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676700, rfl⟩ : 2 ∣ 1353400) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451133, rfl⟩ : 3 ∣ 1353399) (by norm_num)
            · rcases Nat.lt_or_ge x 188 with u5 | g5
              · rcases Nat.lt_or_ge x 174 with u6 | g6
                · rcases Nat.lt_or_ge x 167 with u7 | g7
                  · rcases Nat.lt_or_ge x 164 with u8 | g8
                    · rcases Nat.lt_or_ge x 162 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676699, rfl⟩ : 2 ∣ 1353398) (by norm_num)
                      · rcases Nat.lt_or_ge x 163 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 139 h.2 (⟨9739, rfl⟩ : 139 ∣ 1353721) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676698, rfl⟩ : 2 ∣ 1353396) (by norm_num)
                    · rcases Nat.lt_or_ge x 165 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451241, rfl⟩ : 3 ∣ 1353723) (by norm_num)
                      · rcases Nat.lt_or_ge x 166 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676697, rfl⟩ : 2 ∣ 1353394) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451131, rfl⟩ : 3 ∣ 1353393) (by norm_num)
                  · rcases Nat.lt_or_ge x 170 with u8 | g8
                    · rcases Nat.lt_or_ge x 168 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676696, rfl⟩ : 2 ∣ 1353392) (by norm_num)
                      · rcases Nat.lt_or_ge x 169 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 13 h.1 (⟨104107, rfl⟩ : 13 ∣ 1353391) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676695, rfl⟩ : 2 ∣ 1353390) (by norm_num)
                    · rcases Nat.lt_or_ge x 172 with u9 | g9
                      · rcases Nat.lt_or_ge x 171 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451243, rfl⟩ : 3 ∣ 1353729) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676694, rfl⟩ : 2 ∣ 1353388) (by norm_num)
                      · rcases Nat.lt_or_ge x 173 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451129, rfl⟩ : 3 ∣ 1353387) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676693, rfl⟩ : 2 ∣ 1353386) (by norm_num)
                · rcases Nat.lt_or_ge x 181 with u7 | g7
                  · rcases Nat.lt_or_ge x 177 with u8 | g8
                    · rcases Nat.lt_or_ge x 175 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270677, rfl⟩ : 5 ∣ 1353385) (by norm_num)
                      · rcases Nat.lt_or_ge x 176 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676692, rfl⟩ : 2 ∣ 1353384) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451245, rfl⟩ : 3 ∣ 1353735) (by norm_num)
                    · rcases Nat.lt_or_ge x 179 with u9 | g9
                      · rcases Nat.lt_or_ge x 178 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676691, rfl⟩ : 2 ∣ 1353382) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451127, rfl⟩ : 3 ∣ 1353381) (by norm_num)
                      · rcases Nat.lt_or_ge x 180 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676690, rfl⟩ : 2 ∣ 1353380) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 31 h.2 (⟨43669, rfl⟩ : 31 ∣ 1353739) (by norm_num)
                  · rcases Nat.lt_or_ge x 184 with u8 | g8
                    · rcases Nat.lt_or_ge x 182 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676689, rfl⟩ : 2 ∣ 1353378) (by norm_num)
                      · rcases Nat.lt_or_ge x 183 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451247, rfl⟩ : 3 ∣ 1353741) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676688, rfl⟩ : 2 ∣ 1353376) (by norm_num)
                    · rcases Nat.lt_or_ge x 186 with u9 | g9
                      · rcases Nat.lt_or_ge x 185 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451125, rfl⟩ : 3 ∣ 1353375) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676687, rfl⟩ : 2 ∣ 1353374) (by norm_num)
                      · rcases Nat.lt_or_ge x 187 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270749, rfl⟩ : 5 ∣ 1353745) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676686, rfl⟩ : 2 ∣ 1353372) (by norm_num)
              · rcases Nat.lt_or_ge x 201 with u6 | g6
                · rcases Nat.lt_or_ge x 194 with u7 | g7
                  · rcases Nat.lt_or_ge x 191 with u8 | g8
                    · rcases Nat.lt_or_ge x 189 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451249, rfl⟩ : 3 ∣ 1353747) (by norm_num)
                      · rcases Nat.lt_or_ge x 190 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676685, rfl⟩ : 2 ∣ 1353370) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451123, rfl⟩ : 3 ∣ 1353369) (by norm_num)
                    · rcases Nat.lt_or_ge x 192 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676684, rfl⟩ : 2 ∣ 1353368) (by norm_num)
                      · rcases Nat.lt_or_ge x 193 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193393, rfl⟩ : 7 ∣ 1353751) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676683, rfl⟩ : 2 ∣ 1353366) (by norm_num)
                  · rcases Nat.lt_or_ge x 197 with u8 | g8
                    · rcases Nat.lt_or_ge x 195 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451251, rfl⟩ : 3 ∣ 1353753) (by norm_num)
                      · rcases Nat.lt_or_ge x 196 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676682, rfl⟩ : 2 ∣ 1353364) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451121, rfl⟩ : 3 ∣ 1353363) (by norm_num)
                    · rcases Nat.lt_or_ge x 199 with u9 | g9
                      · rcases Nat.lt_or_ge x 198 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676681, rfl⟩ : 2 ∣ 1353362) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 23 h.2 (⟨58859, rfl⟩ : 23 ∣ 1353757) (by norm_num)
                      · rcases Nat.lt_or_ge x 200 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676680, rfl⟩ : 2 ∣ 1353360) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451253, rfl⟩ : 3 ∣ 1353759) (by norm_num)
                · rcases Nat.lt_or_ge x 208 with u7 | g7
                  · rcases Nat.lt_or_ge x 204 with u8 | g8
                    · rcases Nat.lt_or_ge x 202 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676679, rfl⟩ : 2 ∣ 1353358) (by norm_num)
                      · rcases Nat.lt_or_ge x 203 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451119, rfl⟩ : 3 ∣ 1353357) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676678, rfl⟩ : 2 ∣ 1353356) (by norm_num)
                    · rcases Nat.lt_or_ge x 206 with u9 | g9
                      · rcases Nat.lt_or_ge x 205 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270671, rfl⟩ : 5 ∣ 1353355) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676677, rfl⟩ : 2 ∣ 1353354) (by norm_num)
                      · rcases Nat.lt_or_ge x 207 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451255, rfl⟩ : 3 ∣ 1353765) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676676, rfl⟩ : 2 ∣ 1353352) (by norm_num)
                  · rcases Nat.lt_or_ge x 211 with u8 | g8
                    · rcases Nat.lt_or_ge x 209 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451117, rfl⟩ : 3 ∣ 1353351) (by norm_num)
                      · rcases Nat.lt_or_ge x 210 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676675, rfl⟩ : 2 ∣ 1353350) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 19 h.2 (⟨71251, rfl⟩ : 19 ∣ 1353769) (by norm_num)
                    · rcases Nat.lt_or_ge x 213 with u9 | g9
                      · rcases Nat.lt_or_ge x 212 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676674, rfl⟩ : 2 ∣ 1353348) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451257, rfl⟩ : 3 ∣ 1353771) (by norm_num)
                      · rcases Nat.lt_or_ge x 214 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676673, rfl⟩ : 2 ∣ 1353346) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u2) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451115, rfl⟩ : 3 ∣ 1353345) (by norm_num)
        · rcases Nat.lt_or_ge x 322 with u3 | g3
          · rcases Nat.lt_or_ge x 268 with u4 | g4
            · rcases Nat.lt_or_ge x 241 with u5 | g5
              · rcases Nat.lt_or_ge x 228 with u6 | g6
                · rcases Nat.lt_or_ge x 221 with u7 | g7
                  · rcases Nat.lt_or_ge x 218 with u8 | g8
                    · rcases Nat.lt_or_ge x 216 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g2 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676672, rfl⟩ : 2 ∣ 1353344) (by norm_num)
                      · rcases Nat.lt_or_ge x 217 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270755, rfl⟩ : 5 ∣ 1353775) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676671, rfl⟩ : 2 ∣ 1353342) (by norm_num)
                    · rcases Nat.lt_or_ge x 219 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451259, rfl⟩ : 3 ∣ 1353777) (by norm_num)
                      · rcases Nat.lt_or_ge x 220 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676670, rfl⟩ : 2 ∣ 1353340) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451113, rfl⟩ : 3 ∣ 1353339) (by norm_num)
                  · rcases Nat.lt_or_ge x 224 with u8 | g8
                    · rcases Nat.lt_or_ge x 222 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676669, rfl⟩ : 2 ∣ 1353338) (by norm_num)
                      · rcases Nat.lt_or_ge x 223 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123071, rfl⟩ : 11 ∣ 1353781) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676668, rfl⟩ : 2 ∣ 1353336) (by norm_num)
                    · rcases Nat.lt_or_ge x 226 with u9 | g9
                      · rcases Nat.lt_or_ge x 225 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451261, rfl⟩ : 3 ∣ 1353783) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676667, rfl⟩ : 2 ∣ 1353334) (by norm_num)
                      · rcases Nat.lt_or_ge x 227 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451111, rfl⟩ : 3 ∣ 1353333) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676666, rfl⟩ : 2 ∣ 1353332) (by norm_num)
                · rcases Nat.lt_or_ge x 234 with u7 | g7
                  · rcases Nat.lt_or_ge x 231 with u8 | g8
                    · rcases Nat.lt_or_ge x 229 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 7 h.1 (⟨193333, rfl⟩ : 7 ∣ 1353331) (by norm_num)
                      · rcases Nat.lt_or_ge x 230 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676665, rfl⟩ : 2 ∣ 1353330) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451263, rfl⟩ : 3 ∣ 1353789) (by norm_num)
                    · rcases Nat.lt_or_ge x 232 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676664, rfl⟩ : 2 ∣ 1353328) (by norm_num)
                      · rcases Nat.lt_or_ge x 233 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451109, rfl⟩ : 3 ∣ 1353327) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676663, rfl⟩ : 2 ∣ 1353326) (by norm_num)
                  · rcases Nat.lt_or_ge x 237 with u8 | g8
                    · rcases Nat.lt_or_ge x 235 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270665, rfl⟩ : 5 ∣ 1353325) (by norm_num)
                      · rcases Nat.lt_or_ge x 236 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676662, rfl⟩ : 2 ∣ 1353324) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451265, rfl⟩ : 3 ∣ 1353795) (by norm_num)
                    · rcases Nat.lt_or_ge x 239 with u9 | g9
                      · rcases Nat.lt_or_ge x 238 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676661, rfl⟩ : 2 ∣ 1353322) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451107, rfl⟩ : 3 ∣ 1353321) (by norm_num)
                      · rcases Nat.lt_or_ge x 240 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676660, rfl⟩ : 2 ∣ 1353320) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 11 h.1 (⟨123029, rfl⟩ : 11 ∣ 1353319) (by norm_num)
              · rcases Nat.lt_or_ge x 254 with u6 | g6
                · rcases Nat.lt_or_ge x 247 with u7 | g7
                  · rcases Nat.lt_or_ge x 244 with u8 | g8
                    · rcases Nat.lt_or_ge x 242 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676659, rfl⟩ : 2 ∣ 1353318) (by norm_num)
                      · rcases Nat.lt_or_ge x 243 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451267, rfl⟩ : 3 ∣ 1353801) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676658, rfl⟩ : 2 ∣ 1353316) (by norm_num)
                    · rcases Nat.lt_or_ge x 245 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451105, rfl⟩ : 3 ∣ 1353315) (by norm_num)
                      · rcases Nat.lt_or_ge x 246 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676657, rfl⟩ : 2 ∣ 1353314) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270761, rfl⟩ : 5 ∣ 1353805) (by norm_num)
                  · rcases Nat.lt_or_ge x 250 with u8 | g8
                    · rcases Nat.lt_or_ge x 248 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676656, rfl⟩ : 2 ∣ 1353312) (by norm_num)
                      · rcases Nat.lt_or_ge x 249 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451269, rfl⟩ : 3 ∣ 1353807) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676655, rfl⟩ : 2 ∣ 1353310) (by norm_num)
                    · rcases Nat.lt_or_ge x 252 with u9 | g9
                      · rcases Nat.lt_or_ge x 251 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451103, rfl⟩ : 3 ∣ 1353309) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676654, rfl⟩ : 2 ∣ 1353308) (by norm_num)
                      · rcases Nat.lt_or_ge x 253 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 157 h.2 (⟨8623, rfl⟩ : 157 ∣ 1353811) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676653, rfl⟩ : 2 ∣ 1353306) (by norm_num)
                · rcases Nat.lt_or_ge x 261 with u7 | g7
                  · rcases Nat.lt_or_ge x 257 with u8 | g8
                    · rcases Nat.lt_or_ge x 255 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451271, rfl⟩ : 3 ∣ 1353813) (by norm_num)
                      · rcases Nat.lt_or_ge x 256 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676652, rfl⟩ : 2 ∣ 1353304) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451101, rfl⟩ : 3 ∣ 1353303) (by norm_num)
                    · rcases Nat.lt_or_ge x 259 with u9 | g9
                      · rcases Nat.lt_or_ge x 258 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676651, rfl⟩ : 2 ∣ 1353302) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 1039 h.2 (⟨1303, rfl⟩ : 1039 ∣ 1353817) (by norm_num)
                      · rcases Nat.lt_or_ge x 260 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676650, rfl⟩ : 2 ∣ 1353300) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451273, rfl⟩ : 3 ∣ 1353819) (by norm_num)
                  · rcases Nat.lt_or_ge x 264 with u8 | g8
                    · rcases Nat.lt_or_ge x 262 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676649, rfl⟩ : 2 ∣ 1353298) (by norm_num)
                      · rcases Nat.lt_or_ge x 263 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451099, rfl⟩ : 3 ∣ 1353297) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676648, rfl⟩ : 2 ∣ 1353296) (by norm_num)
                    · rcases Nat.lt_or_ge x 266 with u9 | g9
                      · rcases Nat.lt_or_ge x 265 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270659, rfl⟩ : 5 ∣ 1353295) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676647, rfl⟩ : 2 ∣ 1353294) (by norm_num)
                      · rcases Nat.lt_or_ge x 267 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451275, rfl⟩ : 3 ∣ 1353825) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676646, rfl⟩ : 2 ∣ 1353292) (by norm_num)
            · rcases Nat.lt_or_ge x 295 with u5 | g5
              · rcases Nat.lt_or_ge x 281 with u6 | g6
                · rcases Nat.lt_or_ge x 274 with u7 | g7
                  · rcases Nat.lt_or_ge x 271 with u8 | g8
                    · rcases Nat.lt_or_ge x 269 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451097, rfl⟩ : 3 ∣ 1353291) (by norm_num)
                      · rcases Nat.lt_or_ge x 270 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676645, rfl⟩ : 2 ∣ 1353290) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193327, rfl⟩ : 7 ∣ 1353289) (by norm_num)
                    · rcases Nat.lt_or_ge x 272 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676644, rfl⟩ : 2 ∣ 1353288) (by norm_num)
                      · rcases Nat.lt_or_ge x 273 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451277, rfl⟩ : 3 ∣ 1353831) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676643, rfl⟩ : 2 ∣ 1353286) (by norm_num)
                  · rcases Nat.lt_or_ge x 277 with u8 | g8
                    · rcases Nat.lt_or_ge x 275 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451095, rfl⟩ : 3 ∣ 1353285) (by norm_num)
                      · rcases Nat.lt_or_ge x 276 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676642, rfl⟩ : 2 ∣ 1353284) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270767, rfl⟩ : 5 ∣ 1353835) (by norm_num)
                    · rcases Nat.lt_or_ge x 279 with u9 | g9
                      · rcases Nat.lt_or_ge x 278 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676641, rfl⟩ : 2 ∣ 1353282) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451279, rfl⟩ : 3 ∣ 1353837) (by norm_num)
                      · rcases Nat.lt_or_ge x 280 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676640, rfl⟩ : 2 ∣ 1353280) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451093, rfl⟩ : 3 ∣ 1353279) (by norm_num)
                · rcases Nat.lt_or_ge x 288 with u7 | g7
                  · rcases Nat.lt_or_ge x 284 with u8 | g8
                    · rcases Nat.lt_or_ge x 282 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676639, rfl⟩ : 2 ∣ 1353278) (by norm_num)
                      · rcases Nat.lt_or_ge x 283 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 571 h.2 (⟨2371, rfl⟩ : 571 ∣ 1353841) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676638, rfl⟩ : 2 ∣ 1353276) (by norm_num)
                    · rcases Nat.lt_or_ge x 286 with u9 | g9
                      · rcases Nat.lt_or_ge x 285 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451281, rfl⟩ : 3 ∣ 1353843) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676637, rfl⟩ : 2 ∣ 1353274) (by norm_num)
                      · rcases Nat.lt_or_ge x 287 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451091, rfl⟩ : 3 ∣ 1353273) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676636, rfl⟩ : 2 ∣ 1353272) (by norm_num)
                  · rcases Nat.lt_or_ge x 291 with u8 | g8
                    · rcases Nat.lt_or_ge x 289 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 11 h.2 (⟨123077, rfl⟩ : 11 ∣ 1353847) (by norm_num)
                      · rcases Nat.lt_or_ge x 290 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676635, rfl⟩ : 2 ∣ 1353270) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451283, rfl⟩ : 3 ∣ 1353849) (by norm_num)
                    · rcases Nat.lt_or_ge x 293 with u9 | g9
                      · rcases Nat.lt_or_ge x 292 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676634, rfl⟩ : 2 ∣ 1353268) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451089, rfl⟩ : 3 ∣ 1353267) (by norm_num)
                      · rcases Nat.lt_or_ge x 294 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676633, rfl⟩ : 2 ∣ 1353266) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270653, rfl⟩ : 5 ∣ 1353265) (by norm_num)
              · rcases Nat.lt_or_ge x 308 with u6 | g6
                · rcases Nat.lt_or_ge x 301 with u7 | g7
                  · rcases Nat.lt_or_ge x 298 with u8 | g8
                    · rcases Nat.lt_or_ge x 296 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676632, rfl⟩ : 2 ∣ 1353264) (by norm_num)
                      · rcases Nat.lt_or_ge x 297 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451285, rfl⟩ : 3 ∣ 1353855) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676631, rfl⟩ : 2 ∣ 1353262) (by norm_num)
                    · rcases Nat.lt_or_ge x 299 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451087, rfl⟩ : 3 ∣ 1353261) (by norm_num)
                      · rcases Nat.lt_or_ge x 300 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676630, rfl⟩ : 2 ∣ 1353260) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 13 h.2 (⟨104143, rfl⟩ : 13 ∣ 1353859) (by norm_num)
                  · rcases Nat.lt_or_ge x 304 with u8 | g8
                    · rcases Nat.lt_or_ge x 302 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676629, rfl⟩ : 2 ∣ 1353258) (by norm_num)
                      · rcases Nat.lt_or_ge x 303 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451287, rfl⟩ : 3 ∣ 1353861) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676628, rfl⟩ : 2 ∣ 1353256) (by norm_num)
                    · rcases Nat.lt_or_ge x 306 with u9 | g9
                      · rcases Nat.lt_or_ge x 305 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451085, rfl⟩ : 3 ∣ 1353255) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676627, rfl⟩ : 2 ∣ 1353254) (by norm_num)
                      · rcases Nat.lt_or_ge x 307 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270773, rfl⟩ : 5 ∣ 1353865) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676626, rfl⟩ : 2 ∣ 1353252) (by norm_num)
                · rcases Nat.lt_or_ge x 315 with u7 | g7
                  · rcases Nat.lt_or_ge x 311 with u8 | g8
                    · rcases Nat.lt_or_ge x 309 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451289, rfl⟩ : 3 ∣ 1353867) (by norm_num)
                      · rcases Nat.lt_or_ge x 310 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676625, rfl⟩ : 2 ∣ 1353250) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451083, rfl⟩ : 3 ∣ 1353249) (by norm_num)
                    · rcases Nat.lt_or_ge x 313 with u9 | g9
                      · rcases Nat.lt_or_ge x 312 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676624, rfl⟩ : 2 ∣ 1353248) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193321, rfl⟩ : 7 ∣ 1353247) (by norm_num)
                      · rcases Nat.lt_or_ge x 314 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676623, rfl⟩ : 2 ∣ 1353246) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451291, rfl⟩ : 3 ∣ 1353873) (by norm_num)
                  · rcases Nat.lt_or_ge x 318 with u8 | g8
                    · rcases Nat.lt_or_ge x 316 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676622, rfl⟩ : 2 ∣ 1353244) (by norm_num)
                      · rcases Nat.lt_or_ge x 317 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451081, rfl⟩ : 3 ∣ 1353243) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676621, rfl⟩ : 2 ∣ 1353242) (by norm_num)
                    · rcases Nat.lt_or_ge x 320 with u9 | g9
                      · rcases Nat.lt_or_ge x 319 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193411, rfl⟩ : 7 ∣ 1353877) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676620, rfl⟩ : 2 ∣ 1353240) (by norm_num)
                      · rcases Nat.lt_or_ge x 321 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451293, rfl⟩ : 3 ∣ 1353879) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u3) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676619, rfl⟩ : 2 ∣ 1353238) (by norm_num)
          · rcases Nat.lt_or_ge x 376 with u4 | g4
            · rcases Nat.lt_or_ge x 349 with u5 | g5
              · rcases Nat.lt_or_ge x 335 with u6 | g6
                · rcases Nat.lt_or_ge x 328 with u7 | g7
                  · rcases Nat.lt_or_ge x 325 with u8 | g8
                    · rcases Nat.lt_or_ge x 323 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g3 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451079, rfl⟩ : 3 ∣ 1353237) (by norm_num)
                      · rcases Nat.lt_or_ge x 324 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676618, rfl⟩ : 2 ∣ 1353236) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270647, rfl⟩ : 5 ∣ 1353235) (by norm_num)
                    · rcases Nat.lt_or_ge x 326 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676617, rfl⟩ : 2 ∣ 1353234) (by norm_num)
                      · rcases Nat.lt_or_ge x 327 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451295, rfl⟩ : 3 ∣ 1353885) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676616, rfl⟩ : 2 ∣ 1353232) (by norm_num)
                  · rcases Nat.lt_or_ge x 331 with u8 | g8
                    · rcases Nat.lt_or_ge x 329 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451077, rfl⟩ : 3 ∣ 1353231) (by norm_num)
                      · rcases Nat.lt_or_ge x 330 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676615, rfl⟩ : 2 ∣ 1353230) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 107 h.1 (⟨12647, rfl⟩ : 107 ∣ 1353229) (by norm_num)
                    · rcases Nat.lt_or_ge x 333 with u9 | g9
                      · rcases Nat.lt_or_ge x 332 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676614, rfl⟩ : 2 ∣ 1353228) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451297, rfl⟩ : 3 ∣ 1353891) (by norm_num)
                      · rcases Nat.lt_or_ge x 334 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676613, rfl⟩ : 2 ∣ 1353226) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451075, rfl⟩ : 3 ∣ 1353225) (by norm_num)
                · rcases Nat.lt_or_ge x 342 with u7 | g7
                  · rcases Nat.lt_or_ge x 338 with u8 | g8
                    · rcases Nat.lt_or_ge x 336 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676612, rfl⟩ : 2 ∣ 1353224) (by norm_num)
                      · rcases Nat.lt_or_ge x 337 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270779, rfl⟩ : 5 ∣ 1353895) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676611, rfl⟩ : 2 ∣ 1353222) (by norm_num)
                    · rcases Nat.lt_or_ge x 340 with u9 | g9
                      · rcases Nat.lt_or_ge x 339 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451299, rfl⟩ : 3 ∣ 1353897) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676610, rfl⟩ : 2 ∣ 1353220) (by norm_num)
                      · rcases Nat.lt_or_ge x 341 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451073, rfl⟩ : 3 ∣ 1353219) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676609, rfl⟩ : 2 ∣ 1353218) (by norm_num)
                  · rcases Nat.lt_or_ge x 345 with u8 | g8
                    · rcases Nat.lt_or_ge x 343 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 17 h.1 (⟨79601, rfl⟩ : 17 ∣ 1353217) (by norm_num)
                      · rcases Nat.lt_or_ge x 344 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676608, rfl⟩ : 2 ∣ 1353216) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451301, rfl⟩ : 3 ∣ 1353903) (by norm_num)
                    · rcases Nat.lt_or_ge x 347 with u9 | g9
                      · rcases Nat.lt_or_ge x 346 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676607, rfl⟩ : 2 ∣ 1353214) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451071, rfl⟩ : 3 ∣ 1353213) (by norm_num)
                      · rcases Nat.lt_or_ge x 348 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676606, rfl⟩ : 2 ∣ 1353212) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 317 h.2 (⟨4271, rfl⟩ : 317 ∣ 1353907) (by norm_num)
              · rcases Nat.lt_or_ge x 362 with u6 | g6
                · rcases Nat.lt_or_ge x 355 with u7 | g7
                  · rcases Nat.lt_or_ge x 352 with u8 | g8
                    · rcases Nat.lt_or_ge x 350 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676605, rfl⟩ : 2 ∣ 1353210) (by norm_num)
                      · rcases Nat.lt_or_ge x 351 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451303, rfl⟩ : 3 ∣ 1353909) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676604, rfl⟩ : 2 ∣ 1353208) (by norm_num)
                    · rcases Nat.lt_or_ge x 353 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451069, rfl⟩ : 3 ∣ 1353207) (by norm_num)
                      · rcases Nat.lt_or_ge x 354 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676603, rfl⟩ : 2 ∣ 1353206) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270641, rfl⟩ : 5 ∣ 1353205) (by norm_num)
                  · rcases Nat.lt_or_ge x 358 with u8 | g8
                    · rcases Nat.lt_or_ge x 356 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676602, rfl⟩ : 2 ∣ 1353204) (by norm_num)
                      · rcases Nat.lt_or_ge x 357 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451305, rfl⟩ : 3 ∣ 1353915) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676601, rfl⟩ : 2 ∣ 1353202) (by norm_num)
                    · rcases Nat.lt_or_ge x 360 with u9 | g9
                      · rcases Nat.lt_or_ge x 359 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451067, rfl⟩ : 3 ∣ 1353201) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676600, rfl⟩ : 2 ∣ 1353200) (by norm_num)
                      · rcases Nat.lt_or_ge x 361 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193417, rfl⟩ : 7 ∣ 1353919) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676599, rfl⟩ : 2 ∣ 1353198) (by norm_num)
                · rcases Nat.lt_or_ge x 369 with u7 | g7
                  · rcases Nat.lt_or_ge x 365 with u8 | g8
                    · rcases Nat.lt_or_ge x 363 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451307, rfl⟩ : 3 ∣ 1353921) (by norm_num)
                      · rcases Nat.lt_or_ge x 364 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676598, rfl⟩ : 2 ∣ 1353196) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451065, rfl⟩ : 3 ∣ 1353195) (by norm_num)
                    · rcases Nat.lt_or_ge x 367 with u9 | g9
                      · rcases Nat.lt_or_ge x 366 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676597, rfl⟩ : 2 ∣ 1353194) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270785, rfl⟩ : 5 ∣ 1353925) (by norm_num)
                      · rcases Nat.lt_or_ge x 368 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676596, rfl⟩ : 2 ∣ 1353192) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451309, rfl⟩ : 3 ∣ 1353927) (by norm_num)
                  · rcases Nat.lt_or_ge x 372 with u8 | g8
                    · rcases Nat.lt_or_ge x 370 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676595, rfl⟩ : 2 ∣ 1353190) (by norm_num)
                      · rcases Nat.lt_or_ge x 371 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451063, rfl⟩ : 3 ∣ 1353189) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676594, rfl⟩ : 2 ∣ 1353188) (by norm_num)
                    · rcases Nat.lt_or_ge x 374 with u9 | g9
                      · rcases Nat.lt_or_ge x 373 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 11 h.1 (⟨123017, rfl⟩ : 11 ∣ 1353187) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676593, rfl⟩ : 2 ∣ 1353186) (by norm_num)
                      · rcases Nat.lt_or_ge x 375 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451311, rfl⟩ : 3 ∣ 1353933) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676592, rfl⟩ : 2 ∣ 1353184) (by norm_num)
            · rcases Nat.lt_or_ge x 403 with u5 | g5
              · rcases Nat.lt_or_ge x 389 with u6 | g6
                · rcases Nat.lt_or_ge x 382 with u7 | g7
                  · rcases Nat.lt_or_ge x 379 with u8 | g8
                    · rcases Nat.lt_or_ge x 377 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451061, rfl⟩ : 3 ∣ 1353183) (by norm_num)
                      · rcases Nat.lt_or_ge x 378 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676591, rfl⟩ : 2 ∣ 1353182) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 13 h.2 (⟨104149, rfl⟩ : 13 ∣ 1353937) (by norm_num)
                    · rcases Nat.lt_or_ge x 380 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676590, rfl⟩ : 2 ∣ 1353180) (by norm_num)
                      · rcases Nat.lt_or_ge x 381 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451313, rfl⟩ : 3 ∣ 1353939) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676589, rfl⟩ : 2 ∣ 1353178) (by norm_num)
                  · rcases Nat.lt_or_ge x 385 with u8 | g8
                    · rcases Nat.lt_or_ge x 383 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451059, rfl⟩ : 3 ∣ 1353177) (by norm_num)
                      · rcases Nat.lt_or_ge x 384 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676588, rfl⟩ : 2 ∣ 1353176) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270635, rfl⟩ : 5 ∣ 1353175) (by norm_num)
                    · rcases Nat.lt_or_ge x 387 with u9 | g9
                      · rcases Nat.lt_or_ge x 386 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676587, rfl⟩ : 2 ∣ 1353174) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451315, rfl⟩ : 3 ∣ 1353945) (by norm_num)
                      · rcases Nat.lt_or_ge x 388 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676586, rfl⟩ : 2 ∣ 1353172) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451057, rfl⟩ : 3 ∣ 1353171) (by norm_num)
                · rcases Nat.lt_or_ge x 396 with u7 | g7
                  · rcases Nat.lt_or_ge x 392 with u8 | g8
                    · rcases Nat.lt_or_ge x 390 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676585, rfl⟩ : 2 ∣ 1353170) (by norm_num)
                      · rcases Nat.lt_or_ge x 391 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 29 h.1 (⟨46661, rfl⟩ : 29 ∣ 1353169) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676584, rfl⟩ : 2 ∣ 1353168) (by norm_num)
                    · rcases Nat.lt_or_ge x 394 with u9 | g9
                      · rcases Nat.lt_or_ge x 393 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451317, rfl⟩ : 3 ∣ 1353951) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676583, rfl⟩ : 2 ∣ 1353166) (by norm_num)
                      · rcases Nat.lt_or_ge x 395 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451055, rfl⟩ : 3 ∣ 1353165) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676582, rfl⟩ : 2 ∣ 1353164) (by norm_num)
                  · rcases Nat.lt_or_ge x 399 with u8 | g8
                    · rcases Nat.lt_or_ge x 397 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270791, rfl⟩ : 5 ∣ 1353955) (by norm_num)
                      · rcases Nat.lt_or_ge x 398 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676581, rfl⟩ : 2 ∣ 1353162) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451319, rfl⟩ : 3 ∣ 1353957) (by norm_num)
                    · rcases Nat.lt_or_ge x 401 with u9 | g9
                      · rcases Nat.lt_or_ge x 400 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676580, rfl⟩ : 2 ∣ 1353160) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451053, rfl⟩ : 3 ∣ 1353159) (by norm_num)
                      · rcases Nat.lt_or_ge x 402 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676579, rfl⟩ : 2 ∣ 1353158) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193423, rfl⟩ : 7 ∣ 1353961) (by norm_num)
              · rcases Nat.lt_or_ge x 416 with u6 | g6
                · rcases Nat.lt_or_ge x 409 with u7 | g7
                  · rcases Nat.lt_or_ge x 406 with u8 | g8
                    · rcases Nat.lt_or_ge x 404 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676578, rfl⟩ : 2 ∣ 1353156) (by norm_num)
                      · rcases Nat.lt_or_ge x 405 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451321, rfl⟩ : 3 ∣ 1353963) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676577, rfl⟩ : 2 ∣ 1353154) (by norm_num)
                    · rcases Nat.lt_or_ge x 407 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451051, rfl⟩ : 3 ∣ 1353153) (by norm_num)
                      · rcases Nat.lt_or_ge x 408 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676576, rfl⟩ : 2 ∣ 1353152) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 641 h.1 (⟨2111, rfl⟩ : 641 ∣ 1353151) (by norm_num)
                  · rcases Nat.lt_or_ge x 412 with u8 | g8
                    · rcases Nat.lt_or_ge x 410 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676575, rfl⟩ : 2 ∣ 1353150) (by norm_num)
                      · rcases Nat.lt_or_ge x 411 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451323, rfl⟩ : 3 ∣ 1353969) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676574, rfl⟩ : 2 ∣ 1353148) (by norm_num)
                    · rcases Nat.lt_or_ge x 414 with u9 | g9
                      · rcases Nat.lt_or_ge x 413 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451049, rfl⟩ : 3 ∣ 1353147) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676573, rfl⟩ : 2 ∣ 1353146) (by norm_num)
                      · rcases Nat.lt_or_ge x 415 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270629, rfl⟩ : 5 ∣ 1353145) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676572, rfl⟩ : 2 ∣ 1353144) (by norm_num)
                · rcases Nat.lt_or_ge x 423 with u7 | g7
                  · rcases Nat.lt_or_ge x 419 with u8 | g8
                    · rcases Nat.lt_or_ge x 417 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451325, rfl⟩ : 3 ∣ 1353975) (by norm_num)
                      · rcases Nat.lt_or_ge x 418 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676571, rfl⟩ : 2 ∣ 1353142) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451047, rfl⟩ : 3 ∣ 1353141) (by norm_num)
                    · rcases Nat.lt_or_ge x 421 with u9 | g9
                      · rcases Nat.lt_or_ge x 420 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676570, rfl⟩ : 2 ∣ 1353140) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123089, rfl⟩ : 11 ∣ 1353979) (by norm_num)
                      · rcases Nat.lt_or_ge x 422 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676569, rfl⟩ : 2 ∣ 1353138) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451327, rfl⟩ : 3 ∣ 1353981) (by norm_num)
                  · rcases Nat.lt_or_ge x 426 with u8 | g8
                    · rcases Nat.lt_or_ge x 424 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676568, rfl⟩ : 2 ∣ 1353136) (by norm_num)
                      · rcases Nat.lt_or_ge x 425 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451045, rfl⟩ : 3 ∣ 1353135) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676567, rfl⟩ : 2 ∣ 1353134) (by norm_num)
                    · rcases Nat.lt_or_ge x 428 with u9 | g9
                      · rcases Nat.lt_or_ge x 427 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270797, rfl⟩ : 5 ∣ 1353985) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676566, rfl⟩ : 2 ∣ 1353132) (by norm_num)
                      · rcases Nat.lt_or_ge x 429 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451329, rfl⟩ : 3 ∣ 1353987) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u1) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676565, rfl⟩ : 2 ∣ 1353130) (by norm_num)
      · rcases Nat.lt_or_ge x 645 with u2 | g2
        · rcases Nat.lt_or_ge x 537 with u3 | g3
          · rcases Nat.lt_or_ge x 483 with u4 | g4
            · rcases Nat.lt_or_ge x 456 with u5 | g5
              · rcases Nat.lt_or_ge x 443 with u6 | g6
                · rcases Nat.lt_or_ge x 436 with u7 | g7
                  · rcases Nat.lt_or_ge x 433 with u8 | g8
                    · rcases Nat.lt_or_ge x 431 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g1 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451043, rfl⟩ : 3 ∣ 1353129) (by norm_num)
                      · rcases Nat.lt_or_ge x 432 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676564, rfl⟩ : 2 ∣ 1353128) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 37 h.1 (⟨36571, rfl⟩ : 37 ∣ 1353127) (by norm_num)
                    · rcases Nat.lt_or_ge x 434 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676563, rfl⟩ : 2 ∣ 1353126) (by norm_num)
                      · rcases Nat.lt_or_ge x 435 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451331, rfl⟩ : 3 ∣ 1353993) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676562, rfl⟩ : 2 ∣ 1353124) (by norm_num)
                  · rcases Nat.lt_or_ge x 439 with u8 | g8
                    · rcases Nat.lt_or_ge x 437 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451041, rfl⟩ : 3 ∣ 1353123) (by norm_num)
                      · rcases Nat.lt_or_ge x 438 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676561, rfl⟩ : 2 ∣ 1353122) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193303, rfl⟩ : 7 ∣ 1353121) (by norm_num)
                    · rcases Nat.lt_or_ge x 441 with u9 | g9
                      · rcases Nat.lt_or_ge x 440 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676560, rfl⟩ : 2 ∣ 1353120) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451333, rfl⟩ : 3 ∣ 1353999) (by norm_num)
                      · rcases Nat.lt_or_ge x 442 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676559, rfl⟩ : 2 ∣ 1353118) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451039, rfl⟩ : 3 ∣ 1353117) (by norm_num)
                · rcases Nat.lt_or_ge x 449 with u7 | g7
                  · rcases Nat.lt_or_ge x 446 with u8 | g8
                    · rcases Nat.lt_or_ge x 444 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676558, rfl⟩ : 2 ∣ 1353116) (by norm_num)
                      · rcases Nat.lt_or_ge x 445 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270623, rfl⟩ : 5 ∣ 1353115) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676557, rfl⟩ : 2 ∣ 1353114) (by norm_num)
                    · rcases Nat.lt_or_ge x 447 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451335, rfl⟩ : 3 ∣ 1354005) (by norm_num)
                      · rcases Nat.lt_or_ge x 448 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676556, rfl⟩ : 2 ∣ 1353112) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451037, rfl⟩ : 3 ∣ 1353111) (by norm_num)
                  · rcases Nat.lt_or_ge x 452 with u8 | g8
                    · rcases Nat.lt_or_ge x 450 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676555, rfl⟩ : 2 ∣ 1353110) (by norm_num)
                      · rcases Nat.lt_or_ge x 451 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 739 h.1 (⟨1831, rfl⟩ : 739 ∣ 1353109) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676554, rfl⟩ : 2 ∣ 1353108) (by norm_num)
                    · rcases Nat.lt_or_ge x 454 with u9 | g9
                      · rcases Nat.lt_or_ge x 453 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451337, rfl⟩ : 3 ∣ 1354011) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676553, rfl⟩ : 2 ∣ 1353106) (by norm_num)
                      · rcases Nat.lt_or_ge x 455 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451035, rfl⟩ : 3 ∣ 1353105) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676552, rfl⟩ : 2 ∣ 1353104) (by norm_num)
              · rcases Nat.lt_or_ge x 469 with u6 | g6
                · rcases Nat.lt_or_ge x 462 with u7 | g7
                  · rcases Nat.lt_or_ge x 459 with u8 | g8
                    · rcases Nat.lt_or_ge x 457 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270803, rfl⟩ : 5 ∣ 1354015) (by norm_num)
                      · rcases Nat.lt_or_ge x 458 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676551, rfl⟩ : 2 ∣ 1353102) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451339, rfl⟩ : 3 ∣ 1354017) (by norm_num)
                    · rcases Nat.lt_or_ge x 460 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676550, rfl⟩ : 2 ∣ 1353100) (by norm_num)
                      · rcases Nat.lt_or_ge x 461 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451033, rfl⟩ : 3 ∣ 1353099) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676549, rfl⟩ : 2 ∣ 1353098) (by norm_num)
                  · rcases Nat.lt_or_ge x 465 with u8 | g8
                    · rcases Nat.lt_or_ge x 463 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 101 h.1 (⟨13397, rfl⟩ : 101 ∣ 1353097) (by norm_num)
                      · rcases Nat.lt_or_ge x 464 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676548, rfl⟩ : 2 ∣ 1353096) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451341, rfl⟩ : 3 ∣ 1354023) (by norm_num)
                    · rcases Nat.lt_or_ge x 467 with u9 | g9
                      · rcases Nat.lt_or_ge x 466 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676547, rfl⟩ : 2 ∣ 1353094) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451031, rfl⟩ : 3 ∣ 1353093) (by norm_num)
                      · rcases Nat.lt_or_ge x 468 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676546, rfl⟩ : 2 ∣ 1353092) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 43 h.2 (⟨31489, rfl⟩ : 43 ∣ 1354027) (by norm_num)
                · rcases Nat.lt_or_ge x 476 with u7 | g7
                  · rcases Nat.lt_or_ge x 472 with u8 | g8
                    · rcases Nat.lt_or_ge x 470 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676545, rfl⟩ : 2 ∣ 1353090) (by norm_num)
                      · rcases Nat.lt_or_ge x 471 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451343, rfl⟩ : 3 ∣ 1354029) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676544, rfl⟩ : 2 ∣ 1353088) (by norm_num)
                    · rcases Nat.lt_or_ge x 474 with u9 | g9
                      · rcases Nat.lt_or_ge x 473 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451029, rfl⟩ : 3 ∣ 1353087) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676543, rfl⟩ : 2 ∣ 1353086) (by norm_num)
                      · rcases Nat.lt_or_ge x 475 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270617, rfl⟩ : 5 ∣ 1353085) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676542, rfl⟩ : 2 ∣ 1353084) (by norm_num)
                  · rcases Nat.lt_or_ge x 479 with u8 | g8
                    · rcases Nat.lt_or_ge x 477 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451345, rfl⟩ : 3 ∣ 1354035) (by norm_num)
                      · rcases Nat.lt_or_ge x 478 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676541, rfl⟩ : 2 ∣ 1353082) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451027, rfl⟩ : 3 ∣ 1353081) (by norm_num)
                    · rcases Nat.lt_or_ge x 481 with u9 | g9
                      · rcases Nat.lt_or_ge x 480 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676540, rfl⟩ : 2 ∣ 1353080) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193297, rfl⟩ : 7 ∣ 1353079) (by norm_num)
                      · rcases Nat.lt_or_ge x 482 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676539, rfl⟩ : 2 ∣ 1353078) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451347, rfl⟩ : 3 ∣ 1354041) (by norm_num)
            · rcases Nat.lt_or_ge x 510 with u5 | g5
              · rcases Nat.lt_or_ge x 496 with u6 | g6
                · rcases Nat.lt_or_ge x 489 with u7 | g7
                  · rcases Nat.lt_or_ge x 486 with u8 | g8
                    · rcases Nat.lt_or_ge x 484 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676538, rfl⟩ : 2 ∣ 1353076) (by norm_num)
                      · rcases Nat.lt_or_ge x 485 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451025, rfl⟩ : 3 ∣ 1353075) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676537, rfl⟩ : 2 ∣ 1353074) (by norm_num)
                    · rcases Nat.lt_or_ge x 487 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270809, rfl⟩ : 5 ∣ 1354045) (by norm_num)
                      · rcases Nat.lt_or_ge x 488 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676536, rfl⟩ : 2 ∣ 1353072) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451349, rfl⟩ : 3 ∣ 1354047) (by norm_num)
                  · rcases Nat.lt_or_ge x 492 with u8 | g8
                    · rcases Nat.lt_or_ge x 490 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676535, rfl⟩ : 2 ∣ 1353070) (by norm_num)
                      · rcases Nat.lt_or_ge x 491 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451023, rfl⟩ : 3 ∣ 1353069) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676534, rfl⟩ : 2 ∣ 1353068) (by norm_num)
                    · rcases Nat.lt_or_ge x 494 with u9 | g9
                      · rcases Nat.lt_or_ge x 493 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 23 h.1 (⟨58829, rfl⟩ : 23 ∣ 1353067) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676533, rfl⟩ : 2 ∣ 1353066) (by norm_num)
                      · rcases Nat.lt_or_ge x 495 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451351, rfl⟩ : 3 ∣ 1354053) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676532, rfl⟩ : 2 ∣ 1353064) (by norm_num)
                · rcases Nat.lt_or_ge x 503 with u7 | g7
                  · rcases Nat.lt_or_ge x 499 with u8 | g8
                    · rcases Nat.lt_or_ge x 497 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451021, rfl⟩ : 3 ∣ 1353063) (by norm_num)
                      · rcases Nat.lt_or_ge x 498 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676531, rfl⟩ : 2 ∣ 1353062) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 179 h.1 (⟨7559, rfl⟩ : 179 ∣ 1353061) (by norm_num)
                    · rcases Nat.lt_or_ge x 501 with u9 | g9
                      · rcases Nat.lt_or_ge x 500 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676530, rfl⟩ : 2 ∣ 1353060) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451353, rfl⟩ : 3 ∣ 1354059) (by norm_num)
                      · rcases Nat.lt_or_ge x 502 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676529, rfl⟩ : 2 ∣ 1353058) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451019, rfl⟩ : 3 ∣ 1353057) (by norm_num)
                  · rcases Nat.lt_or_ge x 506 with u8 | g8
                    · rcases Nat.lt_or_ge x 504 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676528, rfl⟩ : 2 ∣ 1353056) (by norm_num)
                      · rcases Nat.lt_or_ge x 505 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270611, rfl⟩ : 5 ∣ 1353055) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676527, rfl⟩ : 2 ∣ 1353054) (by norm_num)
                    · rcases Nat.lt_or_ge x 508 with u9 | g9
                      · rcases Nat.lt_or_ge x 507 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451355, rfl⟩ : 3 ∣ 1354065) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676526, rfl⟩ : 2 ∣ 1353052) (by norm_num)
                      · rcases Nat.lt_or_ge x 509 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451017, rfl⟩ : 3 ∣ 1353051) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676525, rfl⟩ : 2 ∣ 1353050) (by norm_num)
              · rcases Nat.lt_or_ge x 523 with u6 | g6
                · rcases Nat.lt_or_ge x 516 with u7 | g7
                  · rcases Nat.lt_or_ge x 513 with u8 | g8
                    · rcases Nat.lt_or_ge x 511 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 353 h.1 (⟨3833, rfl⟩ : 353 ∣ 1353049) (by norm_num)
                      · rcases Nat.lt_or_ge x 512 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676524, rfl⟩ : 2 ∣ 1353048) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451357, rfl⟩ : 3 ∣ 1354071) (by norm_num)
                    · rcases Nat.lt_or_ge x 514 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676523, rfl⟩ : 2 ∣ 1353046) (by norm_num)
                      · rcases Nat.lt_or_ge x 515 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451015, rfl⟩ : 3 ∣ 1353045) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676522, rfl⟩ : 2 ∣ 1353044) (by norm_num)
                  · rcases Nat.lt_or_ge x 519 with u8 | g8
                    · rcases Nat.lt_or_ge x 517 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270815, rfl⟩ : 5 ∣ 1354075) (by norm_num)
                      · rcases Nat.lt_or_ge x 518 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676521, rfl⟩ : 2 ∣ 1353042) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451359, rfl⟩ : 3 ∣ 1354077) (by norm_num)
                    · rcases Nat.lt_or_ge x 521 with u9 | g9
                      · rcases Nat.lt_or_ge x 520 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676520, rfl⟩ : 2 ∣ 1353040) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451013, rfl⟩ : 3 ∣ 1353039) (by norm_num)
                      · rcases Nat.lt_or_ge x 522 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676519, rfl⟩ : 2 ∣ 1353038) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193291, rfl⟩ : 7 ∣ 1353037) (by norm_num)
                · rcases Nat.lt_or_ge x 530 with u7 | g7
                  · rcases Nat.lt_or_ge x 526 with u8 | g8
                    · rcases Nat.lt_or_ge x 524 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676518, rfl⟩ : 2 ∣ 1353036) (by norm_num)
                      · rcases Nat.lt_or_ge x 525 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451361, rfl⟩ : 3 ∣ 1354083) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676517, rfl⟩ : 2 ∣ 1353034) (by norm_num)
                    · rcases Nat.lt_or_ge x 528 with u9 | g9
                      · rcases Nat.lt_or_ge x 527 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451011, rfl⟩ : 3 ∣ 1353033) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676516, rfl⟩ : 2 ∣ 1353032) (by norm_num)
                      · rcases Nat.lt_or_ge x 529 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193441, rfl⟩ : 7 ∣ 1354087) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676515, rfl⟩ : 2 ∣ 1353030) (by norm_num)
                  · rcases Nat.lt_or_ge x 533 with u8 | g8
                    · rcases Nat.lt_or_ge x 531 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451363, rfl⟩ : 3 ∣ 1354089) (by norm_num)
                      · rcases Nat.lt_or_ge x 532 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676514, rfl⟩ : 2 ∣ 1353028) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451009, rfl⟩ : 3 ∣ 1353027) (by norm_num)
                    · rcases Nat.lt_or_ge x 535 with u9 | g9
                      · rcases Nat.lt_or_ge x 534 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676513, rfl⟩ : 2 ∣ 1353026) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270605, rfl⟩ : 5 ∣ 1353025) (by norm_num)
                      · rcases Nat.lt_or_ge x 536 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676512, rfl⟩ : 2 ∣ 1353024) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u3) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451365, rfl⟩ : 3 ∣ 1354095) (by norm_num)
          · rcases Nat.lt_or_ge x 591 with u4 | g4
            · rcases Nat.lt_or_ge x 564 with u5 | g5
              · rcases Nat.lt_or_ge x 550 with u6 | g6
                · rcases Nat.lt_or_ge x 543 with u7 | g7
                  · rcases Nat.lt_or_ge x 540 with u8 | g8
                    · rcases Nat.lt_or_ge x 538 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g3 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676511, rfl⟩ : 2 ∣ 1353022) (by norm_num)
                      · rcases Nat.lt_or_ge x 539 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451007, rfl⟩ : 3 ∣ 1353021) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676510, rfl⟩ : 2 ∣ 1353020) (by norm_num)
                    · rcases Nat.lt_or_ge x 541 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 941 h.2 (⟨1439, rfl⟩ : 941 ∣ 1354099) (by norm_num)
                      · rcases Nat.lt_or_ge x 542 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676509, rfl⟩ : 2 ∣ 1353018) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451367, rfl⟩ : 3 ∣ 1354101) (by norm_num)
                  · rcases Nat.lt_or_ge x 546 with u8 | g8
                    · rcases Nat.lt_or_ge x 544 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676508, rfl⟩ : 2 ∣ 1353016) (by norm_num)
                      · rcases Nat.lt_or_ge x 545 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451005, rfl⟩ : 3 ∣ 1353015) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676507, rfl⟩ : 2 ∣ 1353014) (by norm_num)
                    · rcases Nat.lt_or_ge x 548 with u9 | g9
                      · rcases Nat.lt_or_ge x 547 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270821, rfl⟩ : 5 ∣ 1354105) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676506, rfl⟩ : 2 ∣ 1353012) (by norm_num)
                      · rcases Nat.lt_or_ge x 549 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451369, rfl⟩ : 3 ∣ 1354107) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676505, rfl⟩ : 2 ∣ 1353010) (by norm_num)
                · rcases Nat.lt_or_ge x 557 with u7 | g7
                  · rcases Nat.lt_or_ge x 553 with u8 | g8
                    · rcases Nat.lt_or_ge x 551 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨451003, rfl⟩ : 3 ∣ 1353009) (by norm_num)
                      · rcases Nat.lt_or_ge x 552 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676504, rfl⟩ : 2 ∣ 1353008) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123101, rfl⟩ : 11 ∣ 1354111) (by norm_num)
                    · rcases Nat.lt_or_ge x 555 with u9 | g9
                      · rcases Nat.lt_or_ge x 554 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676503, rfl⟩ : 2 ∣ 1353006) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451371, rfl⟩ : 3 ∣ 1354113) (by norm_num)
                      · rcases Nat.lt_or_ge x 556 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676502, rfl⟩ : 2 ∣ 1353004) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨451001, rfl⟩ : 3 ∣ 1353003) (by norm_num)
                  · rcases Nat.lt_or_ge x 560 with u8 | g8
                    · rcases Nat.lt_or_ge x 558 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676501, rfl⟩ : 2 ∣ 1353002) (by norm_num)
                      · rcases Nat.lt_or_ge x 559 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 13 h.1 (⟨104077, rfl⟩ : 13 ∣ 1353001) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676500, rfl⟩ : 2 ∣ 1353000) (by norm_num)
                    · rcases Nat.lt_or_ge x 562 with u9 | g9
                      · rcases Nat.lt_or_ge x 561 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451373, rfl⟩ : 3 ∣ 1354119) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676499, rfl⟩ : 2 ∣ 1352998) (by norm_num)
                      · rcases Nat.lt_or_ge x 563 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450999, rfl⟩ : 3 ∣ 1352997) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676498, rfl⟩ : 2 ∣ 1352996) (by norm_num)
              · rcases Nat.lt_or_ge x 577 with u6 | g6
                · rcases Nat.lt_or_ge x 570 with u7 | g7
                  · rcases Nat.lt_or_ge x 567 with u8 | g8
                    · rcases Nat.lt_or_ge x 565 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270599, rfl⟩ : 5 ∣ 1352995) (by norm_num)
                      · rcases Nat.lt_or_ge x 566 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676497, rfl⟩ : 2 ∣ 1352994) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451375, rfl⟩ : 3 ∣ 1354125) (by norm_num)
                    · rcases Nat.lt_or_ge x 568 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676496, rfl⟩ : 2 ∣ 1352992) (by norm_num)
                      · rcases Nat.lt_or_ge x 569 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450997, rfl⟩ : 3 ∣ 1352991) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676495, rfl⟩ : 2 ∣ 1352990) (by norm_num)
                  · rcases Nat.lt_or_ge x 573 with u8 | g8
                    · rcases Nat.lt_or_ge x 571 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 7 h.2 (⟨193447, rfl⟩ : 7 ∣ 1354129) (by norm_num)
                      · rcases Nat.lt_or_ge x 572 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676494, rfl⟩ : 2 ∣ 1352988) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451377, rfl⟩ : 3 ∣ 1354131) (by norm_num)
                    · rcases Nat.lt_or_ge x 575 with u9 | g9
                      · rcases Nat.lt_or_ge x 574 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676493, rfl⟩ : 2 ∣ 1352986) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450995, rfl⟩ : 3 ∣ 1352985) (by norm_num)
                      · rcases Nat.lt_or_ge x 576 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676492, rfl⟩ : 2 ∣ 1352984) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270827, rfl⟩ : 5 ∣ 1354135) (by norm_num)
                · rcases Nat.lt_or_ge x 584 with u7 | g7
                  · rcases Nat.lt_or_ge x 580 with u8 | g8
                    · rcases Nat.lt_or_ge x 578 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676491, rfl⟩ : 2 ∣ 1352982) (by norm_num)
                      · rcases Nat.lt_or_ge x 579 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451379, rfl⟩ : 3 ∣ 1354137) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676490, rfl⟩ : 2 ∣ 1352980) (by norm_num)
                    · rcases Nat.lt_or_ge x 582 with u9 | g9
                      · rcases Nat.lt_or_ge x 581 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450993, rfl⟩ : 3 ∣ 1352979) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676489, rfl⟩ : 2 ∣ 1352978) (by norm_num)
                      · rcases Nat.lt_or_ge x 583 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 103 h.2 (⟨13147, rfl⟩ : 103 ∣ 1354141) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676488, rfl⟩ : 2 ∣ 1352976) (by norm_num)
                  · rcases Nat.lt_or_ge x 587 with u8 | g8
                    · rcases Nat.lt_or_ge x 585 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451381, rfl⟩ : 3 ∣ 1354143) (by norm_num)
                      · rcases Nat.lt_or_ge x 586 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676487, rfl⟩ : 2 ∣ 1352974) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450991, rfl⟩ : 3 ∣ 1352973) (by norm_num)
                    · rcases Nat.lt_or_ge x 589 with u9 | g9
                      · rcases Nat.lt_or_ge x 588 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676486, rfl⟩ : 2 ∣ 1352972) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 19 h.1 (⟨71209, rfl⟩ : 19 ∣ 1352971) (by norm_num)
                      · rcases Nat.lt_or_ge x 590 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676485, rfl⟩ : 2 ∣ 1352970) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451383, rfl⟩ : 3 ∣ 1354149) (by norm_num)
            · rcases Nat.lt_or_ge x 618 with u5 | g5
              · rcases Nat.lt_or_ge x 604 with u6 | g6
                · rcases Nat.lt_or_ge x 597 with u7 | g7
                  · rcases Nat.lt_or_ge x 594 with u8 | g8
                    · rcases Nat.lt_or_ge x 592 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676484, rfl⟩ : 2 ∣ 1352968) (by norm_num)
                      · rcases Nat.lt_or_ge x 593 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450989, rfl⟩ : 3 ∣ 1352967) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676483, rfl⟩ : 2 ∣ 1352966) (by norm_num)
                    · rcases Nat.lt_or_ge x 595 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270593, rfl⟩ : 5 ∣ 1352965) (by norm_num)
                      · rcases Nat.lt_or_ge x 596 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676482, rfl⟩ : 2 ∣ 1352964) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451385, rfl⟩ : 3 ∣ 1354155) (by norm_num)
                  · rcases Nat.lt_or_ge x 600 with u8 | g8
                    · rcases Nat.lt_or_ge x 598 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676481, rfl⟩ : 2 ∣ 1352962) (by norm_num)
                      · rcases Nat.lt_or_ge x 599 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450987, rfl⟩ : 3 ∣ 1352961) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676480, rfl⟩ : 2 ∣ 1352960) (by norm_num)
                    · rcases Nat.lt_or_ge x 602 with u9 | g9
                      · rcases Nat.lt_or_ge x 601 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 41 h.1 (⟨32999, rfl⟩ : 41 ∣ 1352959) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676479, rfl⟩ : 2 ∣ 1352958) (by norm_num)
                      · rcases Nat.lt_or_ge x 603 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451387, rfl⟩ : 3 ∣ 1354161) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676478, rfl⟩ : 2 ∣ 1352956) (by norm_num)
                · rcases Nat.lt_or_ge x 611 with u7 | g7
                  · rcases Nat.lt_or_ge x 607 with u8 | g8
                    · rcases Nat.lt_or_ge x 605 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450985, rfl⟩ : 3 ∣ 1352955) (by norm_num)
                      · rcases Nat.lt_or_ge x 606 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676477, rfl⟩ : 2 ∣ 1352954) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270833, rfl⟩ : 5 ∣ 1354165) (by norm_num)
                    · rcases Nat.lt_or_ge x 609 with u9 | g9
                      · rcases Nat.lt_or_ge x 608 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676476, rfl⟩ : 2 ∣ 1352952) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451389, rfl⟩ : 3 ∣ 1354167) (by norm_num)
                      · rcases Nat.lt_or_ge x 610 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676475, rfl⟩ : 2 ∣ 1352950) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450983, rfl⟩ : 3 ∣ 1352949) (by norm_num)
                  · rcases Nat.lt_or_ge x 614 with u8 | g8
                    · rcases Nat.lt_or_ge x 612 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676474, rfl⟩ : 2 ∣ 1352948) (by norm_num)
                      · rcases Nat.lt_or_ge x 613 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193453, rfl⟩ : 7 ∣ 1354171) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676473, rfl⟩ : 2 ∣ 1352946) (by norm_num)
                    · rcases Nat.lt_or_ge x 616 with u9 | g9
                      · rcases Nat.lt_or_ge x 615 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451391, rfl⟩ : 3 ∣ 1354173) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676472, rfl⟩ : 2 ∣ 1352944) (by norm_num)
                      · rcases Nat.lt_or_ge x 617 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450981, rfl⟩ : 3 ∣ 1352943) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676471, rfl⟩ : 2 ∣ 1352942) (by norm_num)
              · rcases Nat.lt_or_ge x 631 with u6 | g6
                · rcases Nat.lt_or_ge x 624 with u7 | g7
                  · rcases Nat.lt_or_ge x 621 with u8 | g8
                    · rcases Nat.lt_or_ge x 619 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 11 h.2 (⟨123107, rfl⟩ : 11 ∣ 1354177) (by norm_num)
                      · rcases Nat.lt_or_ge x 620 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676470, rfl⟩ : 2 ∣ 1352940) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451393, rfl⟩ : 3 ∣ 1354179) (by norm_num)
                    · rcases Nat.lt_or_ge x 622 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676469, rfl⟩ : 2 ∣ 1352938) (by norm_num)
                      · rcases Nat.lt_or_ge x 623 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450979, rfl⟩ : 3 ∣ 1352937) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676468, rfl⟩ : 2 ∣ 1352936) (by norm_num)
                  · rcases Nat.lt_or_ge x 627 with u8 | g8
                    · rcases Nat.lt_or_ge x 625 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270587, rfl⟩ : 5 ∣ 1352935) (by norm_num)
                      · rcases Nat.lt_or_ge x 626 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676467, rfl⟩ : 2 ∣ 1352934) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451395, rfl⟩ : 3 ∣ 1354185) (by norm_num)
                    · rcases Nat.lt_or_ge x 629 with u9 | g9
                      · rcases Nat.lt_or_ge x 628 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676466, rfl⟩ : 2 ∣ 1352932) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450977, rfl⟩ : 3 ∣ 1352931) (by norm_num)
                      · rcases Nat.lt_or_ge x 630 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676465, rfl⟩ : 2 ∣ 1352930) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 23 h.1 (⟨58823, rfl⟩ : 23 ∣ 1352929) (by norm_num)
                · rcases Nat.lt_or_ge x 638 with u7 | g7
                  · rcases Nat.lt_or_ge x 634 with u8 | g8
                    · rcases Nat.lt_or_ge x 632 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676464, rfl⟩ : 2 ∣ 1352928) (by norm_num)
                      · rcases Nat.lt_or_ge x 633 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451397, rfl⟩ : 3 ∣ 1354191) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676463, rfl⟩ : 2 ∣ 1352926) (by norm_num)
                    · rcases Nat.lt_or_ge x 636 with u9 | g9
                      · rcases Nat.lt_or_ge x 635 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450975, rfl⟩ : 3 ∣ 1352925) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676462, rfl⟩ : 2 ∣ 1352924) (by norm_num)
                      · rcases Nat.lt_or_ge x 637 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270839, rfl⟩ : 5 ∣ 1354195) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676461, rfl⟩ : 2 ∣ 1352922) (by norm_num)
                  · rcases Nat.lt_or_ge x 641 with u8 | g8
                    · rcases Nat.lt_or_ge x 639 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451399, rfl⟩ : 3 ∣ 1354197) (by norm_num)
                      · rcases Nat.lt_or_ge x 640 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676460, rfl⟩ : 2 ∣ 1352920) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450973, rfl⟩ : 3 ∣ 1352919) (by norm_num)
                    · rcases Nat.lt_or_ge x 643 with u9 | g9
                      · rcases Nat.lt_or_ge x 642 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676459, rfl⟩ : 2 ∣ 1352918) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 127 h.2 (⟨10663, rfl⟩ : 127 ∣ 1354201) (by norm_num)
                      · rcases Nat.lt_or_ge x 644 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676458, rfl⟩ : 2 ∣ 1352916) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u2) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451401, rfl⟩ : 3 ∣ 1354203) (by norm_num)
        · rcases Nat.lt_or_ge x 753 with u3 | g3
          · rcases Nat.lt_or_ge x 699 with u4 | g4
            · rcases Nat.lt_or_ge x 672 with u5 | g5
              · rcases Nat.lt_or_ge x 658 with u6 | g6
                · rcases Nat.lt_or_ge x 651 with u7 | g7
                  · rcases Nat.lt_or_ge x 648 with u8 | g8
                    · rcases Nat.lt_or_ge x 646 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g2 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676457, rfl⟩ : 2 ∣ 1352914) (by norm_num)
                      · rcases Nat.lt_or_ge x 647 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450971, rfl⟩ : 3 ∣ 1352913) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676456, rfl⟩ : 2 ∣ 1352912) (by norm_num)
                    · rcases Nat.lt_or_ge x 649 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 7 h.1 (⟨193273, rfl⟩ : 7 ∣ 1352911) (by norm_num)
                      · rcases Nat.lt_or_ge x 650 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676455, rfl⟩ : 2 ∣ 1352910) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451403, rfl⟩ : 3 ∣ 1354209) (by norm_num)
                  · rcases Nat.lt_or_ge x 654 with u8 | g8
                    · rcases Nat.lt_or_ge x 652 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676454, rfl⟩ : 2 ∣ 1352908) (by norm_num)
                      · rcases Nat.lt_or_ge x 653 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450969, rfl⟩ : 3 ∣ 1352907) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676453, rfl⟩ : 2 ∣ 1352906) (by norm_num)
                    · rcases Nat.lt_or_ge x 656 with u9 | g9
                      · rcases Nat.lt_or_ge x 655 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270581, rfl⟩ : 5 ∣ 1352905) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676452, rfl⟩ : 2 ∣ 1352904) (by norm_num)
                      · rcases Nat.lt_or_ge x 657 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451405, rfl⟩ : 3 ∣ 1354215) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676451, rfl⟩ : 2 ∣ 1352902) (by norm_num)
                · rcases Nat.lt_or_ge x 665 with u7 | g7
                  · rcases Nat.lt_or_ge x 661 with u8 | g8
                    · rcases Nat.lt_or_ge x 659 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450967, rfl⟩ : 3 ∣ 1352901) (by norm_num)
                      · rcases Nat.lt_or_ge x 660 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676450, rfl⟩ : 2 ∣ 1352900) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 467 h.1 (⟨2897, rfl⟩ : 467 ∣ 1352899) (by norm_num)
                    · rcases Nat.lt_or_ge x 663 with u9 | g9
                      · rcases Nat.lt_or_ge x 662 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676449, rfl⟩ : 2 ∣ 1352898) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451407, rfl⟩ : 3 ∣ 1354221) (by norm_num)
                      · rcases Nat.lt_or_ge x 664 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676448, rfl⟩ : 2 ∣ 1352896) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450965, rfl⟩ : 3 ∣ 1352895) (by norm_num)
                  · rcases Nat.lt_or_ge x 668 with u8 | g8
                    · rcases Nat.lt_or_ge x 666 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676447, rfl⟩ : 2 ∣ 1352894) (by norm_num)
                      · rcases Nat.lt_or_ge x 667 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270845, rfl⟩ : 5 ∣ 1354225) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676446, rfl⟩ : 2 ∣ 1352892) (by norm_num)
                    · rcases Nat.lt_or_ge x 670 with u9 | g9
                      · rcases Nat.lt_or_ge x 669 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451409, rfl⟩ : 3 ∣ 1354227) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676445, rfl⟩ : 2 ∣ 1352890) (by norm_num)
                      · rcases Nat.lt_or_ge x 671 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450963, rfl⟩ : 3 ∣ 1352889) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676444, rfl⟩ : 2 ∣ 1352888) (by norm_num)
              · rcases Nat.lt_or_ge x 685 with u6 | g6
                · rcases Nat.lt_or_ge x 678 with u7 | g7
                  · rcases Nat.lt_or_ge x 675 with u8 | g8
                    · rcases Nat.lt_or_ge x 673 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 139 h.1 (⟨9733, rfl⟩ : 139 ∣ 1352887) (by norm_num)
                      · rcases Nat.lt_or_ge x 674 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676443, rfl⟩ : 2 ∣ 1352886) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451411, rfl⟩ : 3 ∣ 1354233) (by norm_num)
                    · rcases Nat.lt_or_ge x 676 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676442, rfl⟩ : 2 ∣ 1352884) (by norm_num)
                      · rcases Nat.lt_or_ge x 677 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450961, rfl⟩ : 3 ∣ 1352883) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676441, rfl⟩ : 2 ∣ 1352882) (by norm_num)
                  · rcases Nat.lt_or_ge x 681 with u8 | g8
                    · rcases Nat.lt_or_ge x 679 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 17 h.2 (⟨79661, rfl⟩ : 17 ∣ 1354237) (by norm_num)
                      · rcases Nat.lt_or_ge x 680 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676440, rfl⟩ : 2 ∣ 1352880) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451413, rfl⟩ : 3 ∣ 1354239) (by norm_num)
                    · rcases Nat.lt_or_ge x 683 with u9 | g9
                      · rcases Nat.lt_or_ge x 682 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676439, rfl⟩ : 2 ∣ 1352878) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450959, rfl⟩ : 3 ∣ 1352877) (by norm_num)
                      · rcases Nat.lt_or_ge x 684 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676438, rfl⟩ : 2 ∣ 1352876) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270575, rfl⟩ : 5 ∣ 1352875) (by norm_num)
                · rcases Nat.lt_or_ge x 692 with u7 | g7
                  · rcases Nat.lt_or_ge x 688 with u8 | g8
                    · rcases Nat.lt_or_ge x 686 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676437, rfl⟩ : 2 ∣ 1352874) (by norm_num)
                      · rcases Nat.lt_or_ge x 687 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451415, rfl⟩ : 3 ∣ 1354245) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676436, rfl⟩ : 2 ∣ 1352872) (by norm_num)
                    · rcases Nat.lt_or_ge x 690 with u9 | g9
                      · rcases Nat.lt_or_ge x 689 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450957, rfl⟩ : 3 ∣ 1352871) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676435, rfl⟩ : 2 ∣ 1352870) (by norm_num)
                      · rcases Nat.lt_or_ge x 691 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193267, rfl⟩ : 7 ∣ 1352869) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676434, rfl⟩ : 2 ∣ 1352868) (by norm_num)
                  · rcases Nat.lt_or_ge x 695 with u8 | g8
                    · rcases Nat.lt_or_ge x 693 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451417, rfl⟩ : 3 ∣ 1354251) (by norm_num)
                      · rcases Nat.lt_or_ge x 694 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676433, rfl⟩ : 2 ∣ 1352866) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450955, rfl⟩ : 3 ∣ 1352865) (by norm_num)
                    · rcases Nat.lt_or_ge x 697 with u9 | g9
                      · rcases Nat.lt_or_ge x 696 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676432, rfl⟩ : 2 ∣ 1352864) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270851, rfl⟩ : 5 ∣ 1354255) (by norm_num)
                      · rcases Nat.lt_or_ge x 698 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676431, rfl⟩ : 2 ∣ 1352862) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451419, rfl⟩ : 3 ∣ 1354257) (by norm_num)
            · rcases Nat.lt_or_ge x 726 with u5 | g5
              · rcases Nat.lt_or_ge x 712 with u6 | g6
                · rcases Nat.lt_or_ge x 705 with u7 | g7
                  · rcases Nat.lt_or_ge x 702 with u8 | g8
                    · rcases Nat.lt_or_ge x 700 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676430, rfl⟩ : 2 ∣ 1352860) (by norm_num)
                      · rcases Nat.lt_or_ge x 701 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450953, rfl⟩ : 3 ∣ 1352859) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676429, rfl⟩ : 2 ∣ 1352858) (by norm_num)
                    · rcases Nat.lt_or_ge x 703 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 11 h.1 (⟨122987, rfl⟩ : 11 ∣ 1352857) (by norm_num)
                      · rcases Nat.lt_or_ge x 704 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676428, rfl⟩ : 2 ∣ 1352856) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451421, rfl⟩ : 3 ∣ 1354263) (by norm_num)
                  · rcases Nat.lt_or_ge x 708 with u8 | g8
                    · rcases Nat.lt_or_ge x 706 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676427, rfl⟩ : 2 ∣ 1352854) (by norm_num)
                      · rcases Nat.lt_or_ge x 707 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450951, rfl⟩ : 3 ∣ 1352853) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676426, rfl⟩ : 2 ∣ 1352852) (by norm_num)
                    · rcases Nat.lt_or_ge x 710 with u9 | g9
                      · rcases Nat.lt_or_ge x 709 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 601 h.1 (⟨2251, rfl⟩ : 601 ∣ 1352851) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676425, rfl⟩ : 2 ∣ 1352850) (by norm_num)
                      · rcases Nat.lt_or_ge x 711 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451423, rfl⟩ : 3 ∣ 1354269) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676424, rfl⟩ : 2 ∣ 1352848) (by norm_num)
                · rcases Nat.lt_or_ge x 719 with u7 | g7
                  · rcases Nat.lt_or_ge x 715 with u8 | g8
                    · rcases Nat.lt_or_ge x 713 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450949, rfl⟩ : 3 ∣ 1352847) (by norm_num)
                      · rcases Nat.lt_or_ge x 714 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676423, rfl⟩ : 2 ∣ 1352846) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270569, rfl⟩ : 5 ∣ 1352845) (by norm_num)
                    · rcases Nat.lt_or_ge x 717 with u9 | g9
                      · rcases Nat.lt_or_ge x 716 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676422, rfl⟩ : 2 ∣ 1352844) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451425, rfl⟩ : 3 ∣ 1354275) (by norm_num)
                      · rcases Nat.lt_or_ge x 718 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676421, rfl⟩ : 2 ∣ 1352842) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450947, rfl⟩ : 3 ∣ 1352841) (by norm_num)
                  · rcases Nat.lt_or_ge x 722 with u8 | g8
                    · rcases Nat.lt_or_ge x 720 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676420, rfl⟩ : 2 ∣ 1352840) (by norm_num)
                      · rcases Nat.lt_or_ge x 721 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 223 h.2 (⟨6073, rfl⟩ : 223 ∣ 1354279) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676419, rfl⟩ : 2 ∣ 1352838) (by norm_num)
                    · rcases Nat.lt_or_ge x 724 with u9 | g9
                      · rcases Nat.lt_or_ge x 723 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451427, rfl⟩ : 3 ∣ 1354281) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676418, rfl⟩ : 2 ∣ 1352836) (by norm_num)
                      · rcases Nat.lt_or_ge x 725 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450945, rfl⟩ : 3 ∣ 1352835) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676417, rfl⟩ : 2 ∣ 1352834) (by norm_num)
              · rcases Nat.lt_or_ge x 739 with u6 | g6
                · rcases Nat.lt_or_ge x 732 with u7 | g7
                  · rcases Nat.lt_or_ge x 729 with u8 | g8
                    · rcases Nat.lt_or_ge x 727 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270857, rfl⟩ : 5 ∣ 1354285) (by norm_num)
                      · rcases Nat.lt_or_ge x 728 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676416, rfl⟩ : 2 ∣ 1352832) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451429, rfl⟩ : 3 ∣ 1354287) (by norm_num)
                    · rcases Nat.lt_or_ge x 730 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676415, rfl⟩ : 2 ∣ 1352830) (by norm_num)
                      · rcases Nat.lt_or_ge x 731 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450943, rfl⟩ : 3 ∣ 1352829) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676414, rfl⟩ : 2 ∣ 1352828) (by norm_num)
                  · rcases Nat.lt_or_ge x 735 with u8 | g8
                    · rcases Nat.lt_or_ge x 733 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 7 h.1 (⟨193261, rfl⟩ : 7 ∣ 1352827) (by norm_num)
                      · rcases Nat.lt_or_ge x 734 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676413, rfl⟩ : 2 ∣ 1352826) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451431, rfl⟩ : 3 ∣ 1354293) (by norm_num)
                    · rcases Nat.lt_or_ge x 737 with u9 | g9
                      · rcases Nat.lt_or_ge x 736 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676412, rfl⟩ : 2 ∣ 1352824) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450941, rfl⟩ : 3 ∣ 1352823) (by norm_num)
                      · rcases Nat.lt_or_ge x 738 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676411, rfl⟩ : 2 ∣ 1352822) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193471, rfl⟩ : 7 ∣ 1354297) (by norm_num)
                · rcases Nat.lt_or_ge x 746 with u7 | g7
                  · rcases Nat.lt_or_ge x 742 with u8 | g8
                    · rcases Nat.lt_or_ge x 740 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676410, rfl⟩ : 2 ∣ 1352820) (by norm_num)
                      · rcases Nat.lt_or_ge x 741 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451433, rfl⟩ : 3 ∣ 1354299) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676409, rfl⟩ : 2 ∣ 1352818) (by norm_num)
                    · rcases Nat.lt_or_ge x 744 with u9 | g9
                      · rcases Nat.lt_or_ge x 743 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450939, rfl⟩ : 3 ∣ 1352817) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676408, rfl⟩ : 2 ∣ 1352816) (by norm_num)
                      · rcases Nat.lt_or_ge x 745 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270563, rfl⟩ : 5 ∣ 1352815) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676407, rfl⟩ : 2 ∣ 1352814) (by norm_num)
                  · rcases Nat.lt_or_ge x 749 with u8 | g8
                    · rcases Nat.lt_or_ge x 747 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451435, rfl⟩ : 3 ∣ 1354305) (by norm_num)
                      · rcases Nat.lt_or_ge x 748 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676406, rfl⟩ : 2 ∣ 1352812) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450937, rfl⟩ : 3 ∣ 1352811) (by norm_num)
                    · rcases Nat.lt_or_ge x 751 with u9 | g9
                      · rcases Nat.lt_or_ge x 750 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676405, rfl⟩ : 2 ∣ 1352810) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123119, rfl⟩ : 11 ∣ 1354309) (by norm_num)
                      · rcases Nat.lt_or_ge x 752 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676404, rfl⟩ : 2 ∣ 1352808) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u3) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451437, rfl⟩ : 3 ∣ 1354311) (by norm_num)
          · rcases Nat.lt_or_ge x 807 with u4 | g4
            · rcases Nat.lt_or_ge x 780 with u5 | g5
              · rcases Nat.lt_or_ge x 766 with u6 | g6
                · rcases Nat.lt_or_ge x 759 with u7 | g7
                  · rcases Nat.lt_or_ge x 756 with u8 | g8
                    · rcases Nat.lt_or_ge x 754 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g3 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676403, rfl⟩ : 2 ∣ 1352806) (by norm_num)
                      · rcases Nat.lt_or_ge x 755 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450935, rfl⟩ : 3 ∣ 1352805) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676402, rfl⟩ : 2 ∣ 1352804) (by norm_num)
                    · rcases Nat.lt_or_ge x 757 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270863, rfl⟩ : 5 ∣ 1354315) (by norm_num)
                      · rcases Nat.lt_or_ge x 758 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676401, rfl⟩ : 2 ∣ 1352802) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451439, rfl⟩ : 3 ∣ 1354317) (by norm_num)
                  · rcases Nat.lt_or_ge x 762 with u8 | g8
                    · rcases Nat.lt_or_ge x 760 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676400, rfl⟩ : 2 ∣ 1352800) (by norm_num)
                      · rcases Nat.lt_or_ge x 761 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450933, rfl⟩ : 3 ∣ 1352799) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676399, rfl⟩ : 2 ∣ 1352798) (by norm_num)
                    · rcases Nat.lt_or_ge x 764 with u9 | g9
                      · rcases Nat.lt_or_ge x 763 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 61 h.1 (⟨22177, rfl⟩ : 61 ∣ 1352797) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676398, rfl⟩ : 2 ∣ 1352796) (by norm_num)
                      · rcases Nat.lt_or_ge x 765 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451441, rfl⟩ : 3 ∣ 1354323) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676397, rfl⟩ : 2 ∣ 1352794) (by norm_num)
                · rcases Nat.lt_or_ge x 773 with u7 | g7
                  · rcases Nat.lt_or_ge x 769 with u8 | g8
                    · rcases Nat.lt_or_ge x 767 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450931, rfl⟩ : 3 ∣ 1352793) (by norm_num)
                      · rcases Nat.lt_or_ge x 768 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676396, rfl⟩ : 2 ∣ 1352792) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 11 h.1 (⟨122981, rfl⟩ : 11 ∣ 1352791) (by norm_num)
                    · rcases Nat.lt_or_ge x 771 with u9 | g9
                      · rcases Nat.lt_or_ge x 770 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676395, rfl⟩ : 2 ∣ 1352790) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451443, rfl⟩ : 3 ∣ 1354329) (by norm_num)
                      · rcases Nat.lt_or_ge x 772 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676394, rfl⟩ : 2 ∣ 1352788) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450929, rfl⟩ : 3 ∣ 1352787) (by norm_num)
                  · rcases Nat.lt_or_ge x 776 with u8 | g8
                    · rcases Nat.lt_or_ge x 774 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676393, rfl⟩ : 2 ∣ 1352786) (by norm_num)
                      · rcases Nat.lt_or_ge x 775 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270557, rfl⟩ : 5 ∣ 1352785) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676392, rfl⟩ : 2 ∣ 1352784) (by norm_num)
                    · rcases Nat.lt_or_ge x 778 with u9 | g9
                      · rcases Nat.lt_or_ge x 777 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451445, rfl⟩ : 3 ∣ 1354335) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676391, rfl⟩ : 2 ∣ 1352782) (by norm_num)
                      · rcases Nat.lt_or_ge x 779 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450927, rfl⟩ : 3 ∣ 1352781) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676390, rfl⟩ : 2 ∣ 1352780) (by norm_num)
              · rcases Nat.lt_or_ge x 793 with u6 | g6
                · rcases Nat.lt_or_ge x 786 with u7 | g7
                  · rcases Nat.lt_or_ge x 783 with u8 | g8
                    · rcases Nat.lt_or_ge x 781 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 7 h.2 (⟨193477, rfl⟩ : 7 ∣ 1354339) (by norm_num)
                      · rcases Nat.lt_or_ge x 782 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676389, rfl⟩ : 2 ∣ 1352778) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451447, rfl⟩ : 3 ∣ 1354341) (by norm_num)
                    · rcases Nat.lt_or_ge x 784 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676388, rfl⟩ : 2 ∣ 1352776) (by norm_num)
                      · rcases Nat.lt_or_ge x 785 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450925, rfl⟩ : 3 ∣ 1352775) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676387, rfl⟩ : 2 ∣ 1352774) (by norm_num)
                  · rcases Nat.lt_or_ge x 789 with u8 | g8
                    · rcases Nat.lt_or_ge x 787 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270869, rfl⟩ : 5 ∣ 1354345) (by norm_num)
                      · rcases Nat.lt_or_ge x 788 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676386, rfl⟩ : 2 ∣ 1352772) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451449, rfl⟩ : 3 ∣ 1354347) (by norm_num)
                    · rcases Nat.lt_or_ge x 791 with u9 | g9
                      · rcases Nat.lt_or_ge x 790 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676385, rfl⟩ : 2 ∣ 1352770) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450923, rfl⟩ : 3 ∣ 1352769) (by norm_num)
                      · rcases Nat.lt_or_ge x 792 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676384, rfl⟩ : 2 ∣ 1352768) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 13 h.1 (⟨104059, rfl⟩ : 13 ∣ 1352767) (by norm_num)
                · rcases Nat.lt_or_ge x 800 with u7 | g7
                  · rcases Nat.lt_or_ge x 796 with u8 | g8
                    · rcases Nat.lt_or_ge x 794 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676383, rfl⟩ : 2 ∣ 1352766) (by norm_num)
                      · rcases Nat.lt_or_ge x 795 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451451, rfl⟩ : 3 ∣ 1354353) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676382, rfl⟩ : 2 ∣ 1352764) (by norm_num)
                    · rcases Nat.lt_or_ge x 798 with u9 | g9
                      · rcases Nat.lt_or_ge x 797 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450921, rfl⟩ : 3 ∣ 1352763) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676381, rfl⟩ : 2 ∣ 1352762) (by norm_num)
                      · rcases Nat.lt_or_ge x 799 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 421 h.2 (⟨3217, rfl⟩ : 421 ∣ 1354357) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676380, rfl⟩ : 2 ∣ 1352760) (by norm_num)
                  · rcases Nat.lt_or_ge x 803 with u8 | g8
                    · rcases Nat.lt_or_ge x 801 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451453, rfl⟩ : 3 ∣ 1354359) (by norm_num)
                      · rcases Nat.lt_or_ge x 802 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676379, rfl⟩ : 2 ∣ 1352758) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450919, rfl⟩ : 3 ∣ 1352757) (by norm_num)
                    · rcases Nat.lt_or_ge x 805 with u9 | g9
                      · rcases Nat.lt_or_ge x 804 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676378, rfl⟩ : 2 ∣ 1352756) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270551, rfl⟩ : 5 ∣ 1352755) (by norm_num)
                      · rcases Nat.lt_or_ge x 806 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676377, rfl⟩ : 2 ∣ 1352754) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451455, rfl⟩ : 3 ∣ 1354365) (by norm_num)
            · rcases Nat.lt_or_ge x 834 with u5 | g5
              · rcases Nat.lt_or_ge x 820 with u6 | g6
                · rcases Nat.lt_or_ge x 813 with u7 | g7
                  · rcases Nat.lt_or_ge x 810 with u8 | g8
                    · rcases Nat.lt_or_ge x 808 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676376, rfl⟩ : 2 ∣ 1352752) (by norm_num)
                      · rcases Nat.lt_or_ge x 809 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450917, rfl⟩ : 3 ∣ 1352751) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676375, rfl⟩ : 2 ∣ 1352750) (by norm_num)
                    · rcases Nat.lt_or_ge x 811 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 73 h.2 (⟨18553, rfl⟩ : 73 ∣ 1354369) (by norm_num)
                      · rcases Nat.lt_or_ge x 812 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676374, rfl⟩ : 2 ∣ 1352748) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451457, rfl⟩ : 3 ∣ 1354371) (by norm_num)
                  · rcases Nat.lt_or_ge x 816 with u8 | g8
                    · rcases Nat.lt_or_ge x 814 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676373, rfl⟩ : 2 ∣ 1352746) (by norm_num)
                      · rcases Nat.lt_or_ge x 815 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450915, rfl⟩ : 3 ∣ 1352745) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676372, rfl⟩ : 2 ∣ 1352744) (by norm_num)
                    · rcases Nat.lt_or_ge x 818 with u9 | g9
                      · rcases Nat.lt_or_ge x 817 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270875, rfl⟩ : 5 ∣ 1354375) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676371, rfl⟩ : 2 ∣ 1352742) (by norm_num)
                      · rcases Nat.lt_or_ge x 819 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451459, rfl⟩ : 3 ∣ 1354377) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676370, rfl⟩ : 2 ∣ 1352740) (by norm_num)
                · rcases Nat.lt_or_ge x 827 with u7 | g7
                  · rcases Nat.lt_or_ge x 823 with u8 | g8
                    · rcases Nat.lt_or_ge x 821 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450913, rfl⟩ : 3 ∣ 1352739) (by norm_num)
                      · rcases Nat.lt_or_ge x 822 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676369, rfl⟩ : 2 ∣ 1352738) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193483, rfl⟩ : 7 ∣ 1354381) (by norm_num)
                    · rcases Nat.lt_or_ge x 825 with u9 | g9
                      · rcases Nat.lt_or_ge x 824 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676368, rfl⟩ : 2 ∣ 1352736) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451461, rfl⟩ : 3 ∣ 1354383) (by norm_num)
                      · rcases Nat.lt_or_ge x 826 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676367, rfl⟩ : 2 ∣ 1352734) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450911, rfl⟩ : 3 ∣ 1352733) (by norm_num)
                  · rcases Nat.lt_or_ge x 830 with u8 | g8
                    · rcases Nat.lt_or_ge x 828 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676366, rfl⟩ : 2 ∣ 1352732) (by norm_num)
                      · rcases Nat.lt_or_ge x 829 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 29 h.2 (⟨46703, rfl⟩ : 29 ∣ 1354387) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676365, rfl⟩ : 2 ∣ 1352730) (by norm_num)
                    · rcases Nat.lt_or_ge x 832 with u9 | g9
                      · rcases Nat.lt_or_ge x 831 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451463, rfl⟩ : 3 ∣ 1354389) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676364, rfl⟩ : 2 ∣ 1352728) (by norm_num)
                      · rcases Nat.lt_or_ge x 833 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450909, rfl⟩ : 3 ∣ 1352727) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676363, rfl⟩ : 2 ∣ 1352726) (by norm_num)
              · rcases Nat.lt_or_ge x 847 with u6 | g6
                · rcases Nat.lt_or_ge x 840 with u7 | g7
                  · rcases Nat.lt_or_ge x 837 with u8 | g8
                    · rcases Nat.lt_or_ge x 835 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270545, rfl⟩ : 5 ∣ 1352725) (by norm_num)
                      · rcases Nat.lt_or_ge x 836 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676362, rfl⟩ : 2 ∣ 1352724) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451465, rfl⟩ : 3 ∣ 1354395) (by norm_num)
                    · rcases Nat.lt_or_ge x 838 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676361, rfl⟩ : 2 ∣ 1352722) (by norm_num)
                      · rcases Nat.lt_or_ge x 839 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450907, rfl⟩ : 3 ∣ 1352721) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676360, rfl⟩ : 2 ∣ 1352720) (by norm_num)
                  · rcases Nat.lt_or_ge x 843 with u8 | g8
                    · rcases Nat.lt_or_ge x 841 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 47 h.2 (⟨28817, rfl⟩ : 47 ∣ 1354399) (by norm_num)
                      · rcases Nat.lt_or_ge x 842 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676359, rfl⟩ : 2 ∣ 1352718) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451467, rfl⟩ : 3 ∣ 1354401) (by norm_num)
                    · rcases Nat.lt_or_ge x 845 with u9 | g9
                      · rcases Nat.lt_or_ge x 844 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676358, rfl⟩ : 2 ∣ 1352716) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450905, rfl⟩ : 3 ∣ 1352715) (by norm_num)
                      · rcases Nat.lt_or_ge x 846 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676357, rfl⟩ : 2 ∣ 1352714) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270881, rfl⟩ : 5 ∣ 1354405) (by norm_num)
                · rcases Nat.lt_or_ge x 854 with u7 | g7
                  · rcases Nat.lt_or_ge x 850 with u8 | g8
                    · rcases Nat.lt_or_ge x 848 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676356, rfl⟩ : 2 ∣ 1352712) (by norm_num)
                      · rcases Nat.lt_or_ge x 849 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451469, rfl⟩ : 3 ∣ 1354407) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676355, rfl⟩ : 2 ∣ 1352710) (by norm_num)
                    · rcases Nat.lt_or_ge x 852 with u9 | g9
                      · rcases Nat.lt_or_ge x 851 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450903, rfl⟩ : 3 ∣ 1352709) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676354, rfl⟩ : 2 ∣ 1352708) (by norm_num)
                      · rcases Nat.lt_or_ge x 853 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 17 h.1 (⟨79571, rfl⟩ : 17 ∣ 1352707) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676353, rfl⟩ : 2 ∣ 1352706) (by norm_num)
                  · rcases Nat.lt_or_ge x 857 with u8 | g8
                    · rcases Nat.lt_or_ge x 855 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451471, rfl⟩ : 3 ∣ 1354413) (by norm_num)
                      · rcases Nat.lt_or_ge x 856 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676352, rfl⟩ : 2 ∣ 1352704) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450901, rfl⟩ : 3 ∣ 1352703) (by norm_num)
                    · rcases Nat.lt_or_ge x 859 with u9 | g9
                      · rcases Nat.lt_or_ge x 858 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676351, rfl⟩ : 2 ∣ 1352702) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193243, rfl⟩ : 7 ∣ 1352701) (by norm_num)
                      · rcases Nat.lt_or_ge x 860 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676350, rfl⟩ : 2 ∣ 1352700) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u0) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451473, rfl⟩ : 3 ∣ 1354419) (by norm_num)
    · rcases Nat.lt_or_ge x 1291 with u1 | g1
      · rcases Nat.lt_or_ge x 1076 with u2 | g2
        · rcases Nat.lt_or_ge x 968 with u3 | g3
          · rcases Nat.lt_or_ge x 914 with u4 | g4
            · rcases Nat.lt_or_ge x 887 with u5 | g5
              · rcases Nat.lt_or_ge x 874 with u6 | g6
                · rcases Nat.lt_or_ge x 867 with u7 | g7
                  · rcases Nat.lt_or_ge x 864 with u8 | g8
                    · rcases Nat.lt_or_ge x 862 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g0 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676349, rfl⟩ : 2 ∣ 1352698) (by norm_num)
                      · rcases Nat.lt_or_ge x 863 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450899, rfl⟩ : 3 ∣ 1352697) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676348, rfl⟩ : 2 ∣ 1352696) (by norm_num)
                    · rcases Nat.lt_or_ge x 865 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270539, rfl⟩ : 5 ∣ 1352695) (by norm_num)
                      · rcases Nat.lt_or_ge x 866 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676347, rfl⟩ : 2 ∣ 1352694) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451475, rfl⟩ : 3 ∣ 1354425) (by norm_num)
                  · rcases Nat.lt_or_ge x 870 with u8 | g8
                    · rcases Nat.lt_or_ge x 868 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676346, rfl⟩ : 2 ∣ 1352692) (by norm_num)
                      · rcases Nat.lt_or_ge x 869 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450897, rfl⟩ : 3 ∣ 1352691) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676345, rfl⟩ : 2 ∣ 1352690) (by norm_num)
                    · rcases Nat.lt_or_ge x 872 with u9 | g9
                      · rcases Nat.lt_or_ge x 871 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 13 h.1 (⟨104053, rfl⟩ : 13 ∣ 1352689) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676344, rfl⟩ : 2 ∣ 1352688) (by norm_num)
                      · rcases Nat.lt_or_ge x 873 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451477, rfl⟩ : 3 ∣ 1354431) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676343, rfl⟩ : 2 ∣ 1352686) (by norm_num)
                · rcases Nat.lt_or_ge x 880 with u7 | g7
                  · rcases Nat.lt_or_ge x 877 with u8 | g8
                    · rcases Nat.lt_or_ge x 875 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450895, rfl⟩ : 3 ∣ 1352685) (by norm_num)
                      · rcases Nat.lt_or_ge x 876 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676342, rfl⟩ : 2 ∣ 1352684) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270887, rfl⟩ : 5 ∣ 1354435) (by norm_num)
                    · rcases Nat.lt_or_ge x 878 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676341, rfl⟩ : 2 ∣ 1352682) (by norm_num)
                      · rcases Nat.lt_or_ge x 879 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451479, rfl⟩ : 3 ∣ 1354437) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676340, rfl⟩ : 2 ∣ 1352680) (by norm_num)
                  · rcases Nat.lt_or_ge x 883 with u8 | g8
                    · rcases Nat.lt_or_ge x 881 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450893, rfl⟩ : 3 ∣ 1352679) (by norm_num)
                      · rcases Nat.lt_or_ge x 882 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676339, rfl⟩ : 2 ∣ 1352678) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123131, rfl⟩ : 11 ∣ 1354441) (by norm_num)
                    · rcases Nat.lt_or_ge x 885 with u9 | g9
                      · rcases Nat.lt_or_ge x 884 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676338, rfl⟩ : 2 ∣ 1352676) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451481, rfl⟩ : 3 ∣ 1354443) (by norm_num)
                      · rcases Nat.lt_or_ge x 886 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676337, rfl⟩ : 2 ∣ 1352674) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450891, rfl⟩ : 3 ∣ 1352673) (by norm_num)
              · rcases Nat.lt_or_ge x 900 with u6 | g6
                · rcases Nat.lt_or_ge x 893 with u7 | g7
                  · rcases Nat.lt_or_ge x 890 with u8 | g8
                    · rcases Nat.lt_or_ge x 888 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676336, rfl⟩ : 2 ∣ 1352672) (by norm_num)
                      · rcases Nat.lt_or_ge x 889 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 23 h.2 (⟨58889, rfl⟩ : 23 ∣ 1354447) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676335, rfl⟩ : 2 ∣ 1352670) (by norm_num)
                    · rcases Nat.lt_or_ge x 891 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451483, rfl⟩ : 3 ∣ 1354449) (by norm_num)
                      · rcases Nat.lt_or_ge x 892 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676334, rfl⟩ : 2 ∣ 1352668) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450889, rfl⟩ : 3 ∣ 1352667) (by norm_num)
                  · rcases Nat.lt_or_ge x 896 with u8 | g8
                    · rcases Nat.lt_or_ge x 894 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676333, rfl⟩ : 2 ∣ 1352666) (by norm_num)
                      · rcases Nat.lt_or_ge x 895 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270533, rfl⟩ : 5 ∣ 1352665) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676332, rfl⟩ : 2 ∣ 1352664) (by norm_num)
                    · rcases Nat.lt_or_ge x 898 with u9 | g9
                      · rcases Nat.lt_or_ge x 897 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451485, rfl⟩ : 3 ∣ 1354455) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676331, rfl⟩ : 2 ∣ 1352662) (by norm_num)
                      · rcases Nat.lt_or_ge x 899 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450887, rfl⟩ : 3 ∣ 1352661) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676330, rfl⟩ : 2 ∣ 1352660) (by norm_num)
                · rcases Nat.lt_or_ge x 907 with u7 | g7
                  · rcases Nat.lt_or_ge x 903 with u8 | g8
                    · rcases Nat.lt_or_ge x 901 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 7 h.1 (⟨193237, rfl⟩ : 7 ∣ 1352659) (by norm_num)
                      · rcases Nat.lt_or_ge x 902 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676329, rfl⟩ : 2 ∣ 1352658) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451487, rfl⟩ : 3 ∣ 1354461) (by norm_num)
                    · rcases Nat.lt_or_ge x 905 with u9 | g9
                      · rcases Nat.lt_or_ge x 904 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676328, rfl⟩ : 2 ∣ 1352656) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450885, rfl⟩ : 3 ∣ 1352655) (by norm_num)
                      · rcases Nat.lt_or_ge x 906 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676327, rfl⟩ : 2 ∣ 1352654) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270893, rfl⟩ : 5 ∣ 1354465) (by norm_num)
                  · rcases Nat.lt_or_ge x 910 with u8 | g8
                    · rcases Nat.lt_or_ge x 908 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676326, rfl⟩ : 2 ∣ 1352652) (by norm_num)
                      · rcases Nat.lt_or_ge x 909 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451489, rfl⟩ : 3 ∣ 1354467) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676325, rfl⟩ : 2 ∣ 1352650) (by norm_num)
                    · rcases Nat.lt_or_ge x 912 with u9 | g9
                      · rcases Nat.lt_or_ge x 911 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450883, rfl⟩ : 3 ∣ 1352649) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676324, rfl⟩ : 2 ∣ 1352648) (by norm_num)
                      · rcases Nat.lt_or_ge x 913 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 29 h.1 (⟨46643, rfl⟩ : 29 ∣ 1352647) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676323, rfl⟩ : 2 ∣ 1352646) (by norm_num)
            · rcases Nat.lt_or_ge x 941 with u5 | g5
              · rcases Nat.lt_or_ge x 927 with u6 | g6
                · rcases Nat.lt_or_ge x 920 with u7 | g7
                  · rcases Nat.lt_or_ge x 917 with u8 | g8
                    · rcases Nat.lt_or_ge x 915 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451491, rfl⟩ : 3 ∣ 1354473) (by norm_num)
                      · rcases Nat.lt_or_ge x 916 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676322, rfl⟩ : 2 ∣ 1352644) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450881, rfl⟩ : 3 ∣ 1352643) (by norm_num)
                    · rcases Nat.lt_or_ge x 918 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676321, rfl⟩ : 2 ∣ 1352642) (by norm_num)
                      · rcases Nat.lt_or_ge x 919 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 83 h.2 (⟨16319, rfl⟩ : 83 ∣ 1354477) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676320, rfl⟩ : 2 ∣ 1352640) (by norm_num)
                  · rcases Nat.lt_or_ge x 923 with u8 | g8
                    · rcases Nat.lt_or_ge x 921 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451493, rfl⟩ : 3 ∣ 1354479) (by norm_num)
                      · rcases Nat.lt_or_ge x 922 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676319, rfl⟩ : 2 ∣ 1352638) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450879, rfl⟩ : 3 ∣ 1352637) (by norm_num)
                    · rcases Nat.lt_or_ge x 925 with u9 | g9
                      · rcases Nat.lt_or_ge x 924 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676318, rfl⟩ : 2 ∣ 1352636) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270527, rfl⟩ : 5 ∣ 1352635) (by norm_num)
                      · rcases Nat.lt_or_ge x 926 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676317, rfl⟩ : 2 ∣ 1352634) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451495, rfl⟩ : 3 ∣ 1354485) (by norm_num)
                · rcases Nat.lt_or_ge x 934 with u7 | g7
                  · rcases Nat.lt_or_ge x 930 with u8 | g8
                    · rcases Nat.lt_or_ge x 928 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676316, rfl⟩ : 2 ∣ 1352632) (by norm_num)
                      · rcases Nat.lt_or_ge x 929 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450877, rfl⟩ : 3 ∣ 1352631) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676315, rfl⟩ : 2 ∣ 1352630) (by norm_num)
                    · rcases Nat.lt_or_ge x 932 with u9 | g9
                      · rcases Nat.lt_or_ge x 931 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 19 h.1 (⟨71191, rfl⟩ : 19 ∣ 1352629) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676314, rfl⟩ : 2 ∣ 1352628) (by norm_num)
                      · rcases Nat.lt_or_ge x 933 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451497, rfl⟩ : 3 ∣ 1354491) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676313, rfl⟩ : 2 ∣ 1352626) (by norm_num)
                  · rcases Nat.lt_or_ge x 937 with u8 | g8
                    · rcases Nat.lt_or_ge x 935 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450875, rfl⟩ : 3 ∣ 1352625) (by norm_num)
                      · rcases Nat.lt_or_ge x 936 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676312, rfl⟩ : 2 ∣ 1352624) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270899, rfl⟩ : 5 ∣ 1354495) (by norm_num)
                    · rcases Nat.lt_or_ge x 939 with u9 | g9
                      · rcases Nat.lt_or_ge x 938 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676311, rfl⟩ : 2 ∣ 1352622) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451499, rfl⟩ : 3 ∣ 1354497) (by norm_num)
                      · rcases Nat.lt_or_ge x 940 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676310, rfl⟩ : 2 ∣ 1352620) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450873, rfl⟩ : 3 ∣ 1352619) (by norm_num)
              · rcases Nat.lt_or_ge x 954 with u6 | g6
                · rcases Nat.lt_or_ge x 947 with u7 | g7
                  · rcases Nat.lt_or_ge x 944 with u8 | g8
                    · rcases Nat.lt_or_ge x 942 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676309, rfl⟩ : 2 ∣ 1352618) (by norm_num)
                      · rcases Nat.lt_or_ge x 943 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193231, rfl⟩ : 7 ∣ 1352617) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676308, rfl⟩ : 2 ∣ 1352616) (by norm_num)
                    · rcases Nat.lt_or_ge x 945 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451501, rfl⟩ : 3 ∣ 1354503) (by norm_num)
                      · rcases Nat.lt_or_ge x 946 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676307, rfl⟩ : 2 ∣ 1352614) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450871, rfl⟩ : 3 ∣ 1352613) (by norm_num)
                  · rcases Nat.lt_or_ge x 950 with u8 | g8
                    · rcases Nat.lt_or_ge x 948 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676306, rfl⟩ : 2 ∣ 1352612) (by norm_num)
                      · rcases Nat.lt_or_ge x 949 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193501, rfl⟩ : 7 ∣ 1354507) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676305, rfl⟩ : 2 ∣ 1352610) (by norm_num)
                    · rcases Nat.lt_or_ge x 952 with u9 | g9
                      · rcases Nat.lt_or_ge x 951 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451503, rfl⟩ : 3 ∣ 1354509) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676304, rfl⟩ : 2 ∣ 1352608) (by norm_num)
                      · rcases Nat.lt_or_ge x 953 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450869, rfl⟩ : 3 ∣ 1352607) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676303, rfl⟩ : 2 ∣ 1352606) (by norm_num)
                · rcases Nat.lt_or_ge x 961 with u7 | g7
                  · rcases Nat.lt_or_ge x 957 with u8 | g8
                    · rcases Nat.lt_or_ge x 955 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270521, rfl⟩ : 5 ∣ 1352605) (by norm_num)
                      · rcases Nat.lt_or_ge x 956 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676302, rfl⟩ : 2 ∣ 1352604) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451505, rfl⟩ : 3 ∣ 1354515) (by norm_num)
                    · rcases Nat.lt_or_ge x 959 with u9 | g9
                      · rcases Nat.lt_or_ge x 958 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676301, rfl⟩ : 2 ∣ 1352602) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450867, rfl⟩ : 3 ∣ 1352601) (by norm_num)
                      · rcases Nat.lt_or_ge x 960 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676300, rfl⟩ : 2 ∣ 1352600) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 137 h.2 (⟨9887, rfl⟩ : 137 ∣ 1354519) (by norm_num)
                  · rcases Nat.lt_or_ge x 964 with u8 | g8
                    · rcases Nat.lt_or_ge x 962 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676299, rfl⟩ : 2 ∣ 1352598) (by norm_num)
                      · rcases Nat.lt_or_ge x 963 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451507, rfl⟩ : 3 ∣ 1354521) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676298, rfl⟩ : 2 ∣ 1352596) (by norm_num)
                    · rcases Nat.lt_or_ge x 966 with u9 | g9
                      · rcases Nat.lt_or_ge x 965 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450865, rfl⟩ : 3 ∣ 1352595) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676297, rfl⟩ : 2 ∣ 1352594) (by norm_num)
                      · rcases Nat.lt_or_ge x 967 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270905, rfl⟩ : 5 ∣ 1354525) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u3) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676296, rfl⟩ : 2 ∣ 1352592) (by norm_num)
          · rcases Nat.lt_or_ge x 1022 with u4 | g4
            · rcases Nat.lt_or_ge x 995 with u5 | g5
              · rcases Nat.lt_or_ge x 981 with u6 | g6
                · rcases Nat.lt_or_ge x 974 with u7 | g7
                  · rcases Nat.lt_or_ge x 971 with u8 | g8
                    · rcases Nat.lt_or_ge x 969 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g3 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451509, rfl⟩ : 3 ∣ 1354527) (by norm_num)
                      · rcases Nat.lt_or_ge x 970 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676295, rfl⟩ : 2 ∣ 1352590) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450863, rfl⟩ : 3 ∣ 1352589) (by norm_num)
                    · rcases Nat.lt_or_ge x 972 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676294, rfl⟩ : 2 ∣ 1352588) (by norm_num)
                      · rcases Nat.lt_or_ge x 973 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 107 h.1 (⟨12641, rfl⟩ : 107 ∣ 1352587) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676293, rfl⟩ : 2 ∣ 1352586) (by norm_num)
                  · rcases Nat.lt_or_ge x 977 with u8 | g8
                    · rcases Nat.lt_or_ge x 975 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451511, rfl⟩ : 3 ∣ 1354533) (by norm_num)
                      · rcases Nat.lt_or_ge x 976 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676292, rfl⟩ : 2 ∣ 1352584) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450861, rfl⟩ : 3 ∣ 1352583) (by norm_num)
                    · rcases Nat.lt_or_ge x 979 with u9 | g9
                      · rcases Nat.lt_or_ge x 978 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676291, rfl⟩ : 2 ∣ 1352582) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 109 h.1 (⟨12409, rfl⟩ : 109 ∣ 1352581) (by norm_num)
                      · rcases Nat.lt_or_ge x 980 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676290, rfl⟩ : 2 ∣ 1352580) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451513, rfl⟩ : 3 ∣ 1354539) (by norm_num)
                · rcases Nat.lt_or_ge x 988 with u7 | g7
                  · rcases Nat.lt_or_ge x 984 with u8 | g8
                    · rcases Nat.lt_or_ge x 982 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676289, rfl⟩ : 2 ∣ 1352578) (by norm_num)
                      · rcases Nat.lt_or_ge x 983 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450859, rfl⟩ : 3 ∣ 1352577) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676288, rfl⟩ : 2 ∣ 1352576) (by norm_num)
                    · rcases Nat.lt_or_ge x 986 with u9 | g9
                      · rcases Nat.lt_or_ge x 985 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270515, rfl⟩ : 5 ∣ 1352575) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676287, rfl⟩ : 2 ∣ 1352574) (by norm_num)
                      · rcases Nat.lt_or_ge x 987 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451515, rfl⟩ : 3 ∣ 1354545) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676286, rfl⟩ : 2 ∣ 1352572) (by norm_num)
                  · rcases Nat.lt_or_ge x 991 with u8 | g8
                    · rcases Nat.lt_or_ge x 989 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450857, rfl⟩ : 3 ∣ 1352571) (by norm_num)
                      · rcases Nat.lt_or_ge x 990 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676285, rfl⟩ : 2 ∣ 1352570) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193507, rfl⟩ : 7 ∣ 1354549) (by norm_num)
                    · rcases Nat.lt_or_ge x 993 with u9 | g9
                      · rcases Nat.lt_or_ge x 992 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676284, rfl⟩ : 2 ∣ 1352568) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451517, rfl⟩ : 3 ∣ 1354551) (by norm_num)
                      · rcases Nat.lt_or_ge x 994 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676283, rfl⟩ : 2 ∣ 1352566) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450855, rfl⟩ : 3 ∣ 1352565) (by norm_num)
              · rcases Nat.lt_or_ge x 1008 with u6 | g6
                · rcases Nat.lt_or_ge x 1001 with u7 | g7
                  · rcases Nat.lt_or_ge x 998 with u8 | g8
                    · rcases Nat.lt_or_ge x 996 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676282, rfl⟩ : 2 ∣ 1352564) (by norm_num)
                      · rcases Nat.lt_or_ge x 997 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270911, rfl⟩ : 5 ∣ 1354555) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676281, rfl⟩ : 2 ∣ 1352562) (by norm_num)
                    · rcases Nat.lt_or_ge x 999 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451519, rfl⟩ : 3 ∣ 1354557) (by norm_num)
                      · rcases Nat.lt_or_ge x 1000 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676280, rfl⟩ : 2 ∣ 1352560) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450853, rfl⟩ : 3 ∣ 1352559) (by norm_num)
                  · rcases Nat.lt_or_ge x 1004 with u8 | g8
                    · rcases Nat.lt_or_ge x 1002 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676279, rfl⟩ : 2 ∣ 1352558) (by norm_num)
                      · rcases Nat.lt_or_ge x 1003 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 13 h.2 (⟨104197, rfl⟩ : 13 ∣ 1354561) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676278, rfl⟩ : 2 ∣ 1352556) (by norm_num)
                    · rcases Nat.lt_or_ge x 1006 with u9 | g9
                      · rcases Nat.lt_or_ge x 1005 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451521, rfl⟩ : 3 ∣ 1354563) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676277, rfl⟩ : 2 ∣ 1352554) (by norm_num)
                      · rcases Nat.lt_or_ge x 1007 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450851, rfl⟩ : 3 ∣ 1352553) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676276, rfl⟩ : 2 ∣ 1352552) (by norm_num)
                · rcases Nat.lt_or_ge x 1015 with u7 | g7
                  · rcases Nat.lt_or_ge x 1011 with u8 | g8
                    · rcases Nat.lt_or_ge x 1009 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 19 h.2 (⟨71293, rfl⟩ : 19 ∣ 1354567) (by norm_num)
                      · rcases Nat.lt_or_ge x 1010 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676275, rfl⟩ : 2 ∣ 1352550) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451523, rfl⟩ : 3 ∣ 1354569) (by norm_num)
                    · rcases Nat.lt_or_ge x 1013 with u9 | g9
                      · rcases Nat.lt_or_ge x 1012 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676274, rfl⟩ : 2 ∣ 1352548) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450849, rfl⟩ : 3 ∣ 1352547) (by norm_num)
                      · rcases Nat.lt_or_ge x 1014 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676273, rfl⟩ : 2 ∣ 1352546) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270509, rfl⟩ : 5 ∣ 1352545) (by norm_num)
                  · rcases Nat.lt_or_ge x 1018 with u8 | g8
                    · rcases Nat.lt_or_ge x 1016 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676272, rfl⟩ : 2 ∣ 1352544) (by norm_num)
                      · rcases Nat.lt_or_ge x 1017 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451525, rfl⟩ : 3 ∣ 1354575) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676271, rfl⟩ : 2 ∣ 1352542) (by norm_num)
                    · rcases Nat.lt_or_ge x 1020 with u9 | g9
                      · rcases Nat.lt_or_ge x 1019 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450847, rfl⟩ : 3 ∣ 1352541) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676270, rfl⟩ : 2 ∣ 1352540) (by norm_num)
                      · rcases Nat.lt_or_ge x 1021 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 311 h.1 (⟨4349, rfl⟩ : 311 ∣ 1352539) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676269, rfl⟩ : 2 ∣ 1352538) (by norm_num)
            · rcases Nat.lt_or_ge x 1049 with u5 | g5
              · rcases Nat.lt_or_ge x 1035 with u6 | g6
                · rcases Nat.lt_or_ge x 1028 with u7 | g7
                  · rcases Nat.lt_or_ge x 1025 with u8 | g8
                    · rcases Nat.lt_or_ge x 1023 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451527, rfl⟩ : 3 ∣ 1354581) (by norm_num)
                      · rcases Nat.lt_or_ge x 1024 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676268, rfl⟩ : 2 ∣ 1352536) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450845, rfl⟩ : 3 ∣ 1352535) (by norm_num)
                    · rcases Nat.lt_or_ge x 1026 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676267, rfl⟩ : 2 ∣ 1352534) (by norm_num)
                      · rcases Nat.lt_or_ge x 1027 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270917, rfl⟩ : 5 ∣ 1354585) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676266, rfl⟩ : 2 ∣ 1352532) (by norm_num)
                  · rcases Nat.lt_or_ge x 1031 with u8 | g8
                    · rcases Nat.lt_or_ge x 1029 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451529, rfl⟩ : 3 ∣ 1354587) (by norm_num)
                      · rcases Nat.lt_or_ge x 1030 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676265, rfl⟩ : 2 ∣ 1352530) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450843, rfl⟩ : 3 ∣ 1352529) (by norm_num)
                    · rcases Nat.lt_or_ge x 1033 with u9 | g9
                      · rcases Nat.lt_or_ge x 1032 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676264, rfl⟩ : 2 ∣ 1352528) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193513, rfl⟩ : 7 ∣ 1354591) (by norm_num)
                      · rcases Nat.lt_or_ge x 1034 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676263, rfl⟩ : 2 ∣ 1352526) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451531, rfl⟩ : 3 ∣ 1354593) (by norm_num)
                · rcases Nat.lt_or_ge x 1042 with u7 | g7
                  · rcases Nat.lt_or_ge x 1038 with u8 | g8
                    · rcases Nat.lt_or_ge x 1036 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676262, rfl⟩ : 2 ∣ 1352524) (by norm_num)
                      · rcases Nat.lt_or_ge x 1037 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450841, rfl⟩ : 3 ∣ 1352523) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676261, rfl⟩ : 2 ∣ 1352522) (by norm_num)
                    · rcases Nat.lt_or_ge x 1040 with u9 | g9
                      · rcases Nat.lt_or_ge x 1039 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 367 h.2 (⟨3691, rfl⟩ : 367 ∣ 1354597) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676260, rfl⟩ : 2 ∣ 1352520) (by norm_num)
                      · rcases Nat.lt_or_ge x 1041 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451533, rfl⟩ : 3 ∣ 1354599) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676259, rfl⟩ : 2 ∣ 1352518) (by norm_num)
                  · rcases Nat.lt_or_ge x 1045 with u8 | g8
                    · rcases Nat.lt_or_ge x 1043 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450839, rfl⟩ : 3 ∣ 1352517) (by norm_num)
                      · rcases Nat.lt_or_ge x 1044 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676258, rfl⟩ : 2 ∣ 1352516) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270503, rfl⟩ : 5 ∣ 1352515) (by norm_num)
                    · rcases Nat.lt_or_ge x 1047 with u9 | g9
                      · rcases Nat.lt_or_ge x 1046 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676257, rfl⟩ : 2 ∣ 1352514) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451535, rfl⟩ : 3 ∣ 1354605) (by norm_num)
                      · rcases Nat.lt_or_ge x 1048 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676256, rfl⟩ : 2 ∣ 1352512) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450837, rfl⟩ : 3 ∣ 1352511) (by norm_num)
              · rcases Nat.lt_or_ge x 1062 with u6 | g6
                · rcases Nat.lt_or_ge x 1055 with u7 | g7
                  · rcases Nat.lt_or_ge x 1052 with u8 | g8
                    · rcases Nat.lt_or_ge x 1050 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676255, rfl⟩ : 2 ∣ 1352510) (by norm_num)
                      · rcases Nat.lt_or_ge x 1051 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 71 h.2 (⟨19079, rfl⟩ : 71 ∣ 1354609) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676254, rfl⟩ : 2 ∣ 1352508) (by norm_num)
                    · rcases Nat.lt_or_ge x 1053 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451537, rfl⟩ : 3 ∣ 1354611) (by norm_num)
                      · rcases Nat.lt_or_ge x 1054 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676253, rfl⟩ : 2 ∣ 1352506) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450835, rfl⟩ : 3 ∣ 1352505) (by norm_num)
                  · rcases Nat.lt_or_ge x 1058 with u8 | g8
                    · rcases Nat.lt_or_ge x 1056 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676252, rfl⟩ : 2 ∣ 1352504) (by norm_num)
                      · rcases Nat.lt_or_ge x 1057 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270923, rfl⟩ : 5 ∣ 1354615) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676251, rfl⟩ : 2 ∣ 1352502) (by norm_num)
                    · rcases Nat.lt_or_ge x 1060 with u9 | g9
                      · rcases Nat.lt_or_ge x 1059 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451539, rfl⟩ : 3 ∣ 1354617) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676250, rfl⟩ : 2 ∣ 1352500) (by norm_num)
                      · rcases Nat.lt_or_ge x 1061 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450833, rfl⟩ : 3 ∣ 1352499) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676249, rfl⟩ : 2 ∣ 1352498) (by norm_num)
                · rcases Nat.lt_or_ge x 1069 with u7 | g7
                  · rcases Nat.lt_or_ge x 1065 with u8 | g8
                    · rcases Nat.lt_or_ge x 1063 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 113 h.1 (⟨11969, rfl⟩ : 113 ∣ 1352497) (by norm_num)
                      · rcases Nat.lt_or_ge x 1064 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676248, rfl⟩ : 2 ∣ 1352496) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451541, rfl⟩ : 3 ∣ 1354623) (by norm_num)
                    · rcases Nat.lt_or_ge x 1067 with u9 | g9
                      · rcases Nat.lt_or_ge x 1066 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676247, rfl⟩ : 2 ∣ 1352494) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450831, rfl⟩ : 3 ∣ 1352493) (by norm_num)
                      · rcases Nat.lt_or_ge x 1068 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676246, rfl⟩ : 2 ∣ 1352492) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193213, rfl⟩ : 7 ∣ 1352491) (by norm_num)
                  · rcases Nat.lt_or_ge x 1072 with u8 | g8
                    · rcases Nat.lt_or_ge x 1070 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676245, rfl⟩ : 2 ∣ 1352490) (by norm_num)
                      · rcases Nat.lt_or_ge x 1071 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451543, rfl⟩ : 3 ∣ 1354629) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676244, rfl⟩ : 2 ∣ 1352488) (by norm_num)
                    · rcases Nat.lt_or_ge x 1074 with u9 | g9
                      · rcases Nat.lt_or_ge x 1073 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450829, rfl⟩ : 3 ∣ 1352487) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676243, rfl⟩ : 2 ∣ 1352486) (by norm_num)
                      · rcases Nat.lt_or_ge x 1075 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270497, rfl⟩ : 5 ∣ 1352485) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u2) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676242, rfl⟩ : 2 ∣ 1352484) (by norm_num)
        · rcases Nat.lt_or_ge x 1183 with u3 | g3
          · rcases Nat.lt_or_ge x 1129 with u4 | g4
            · rcases Nat.lt_or_ge x 1102 with u5 | g5
              · rcases Nat.lt_or_ge x 1089 with u6 | g6
                · rcases Nat.lt_or_ge x 1082 with u7 | g7
                  · rcases Nat.lt_or_ge x 1079 with u8 | g8
                    · rcases Nat.lt_or_ge x 1077 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g2 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451545, rfl⟩ : 3 ∣ 1354635) (by norm_num)
                      · rcases Nat.lt_or_ge x 1078 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676241, rfl⟩ : 2 ∣ 1352482) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450827, rfl⟩ : 3 ∣ 1352481) (by norm_num)
                    · rcases Nat.lt_or_ge x 1080 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676240, rfl⟩ : 2 ∣ 1352480) (by norm_num)
                      · rcases Nat.lt_or_ge x 1081 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123149, rfl⟩ : 11 ∣ 1354639) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676239, rfl⟩ : 2 ∣ 1352478) (by norm_num)
                  · rcases Nat.lt_or_ge x 1085 with u8 | g8
                    · rcases Nat.lt_or_ge x 1083 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451547, rfl⟩ : 3 ∣ 1354641) (by norm_num)
                      · rcases Nat.lt_or_ge x 1084 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676238, rfl⟩ : 2 ∣ 1352476) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450825, rfl⟩ : 3 ∣ 1352475) (by norm_num)
                    · rcases Nat.lt_or_ge x 1087 with u9 | g9
                      · rcases Nat.lt_or_ge x 1086 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676237, rfl⟩ : 2 ∣ 1352474) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270929, rfl⟩ : 5 ∣ 1354645) (by norm_num)
                      · rcases Nat.lt_or_ge x 1088 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676236, rfl⟩ : 2 ∣ 1352472) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451549, rfl⟩ : 3 ∣ 1354647) (by norm_num)
                · rcases Nat.lt_or_ge x 1095 with u7 | g7
                  · rcases Nat.lt_or_ge x 1092 with u8 | g8
                    · rcases Nat.lt_or_ge x 1090 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676235, rfl⟩ : 2 ∣ 1352470) (by norm_num)
                      · rcases Nat.lt_or_ge x 1091 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450823, rfl⟩ : 3 ∣ 1352469) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676234, rfl⟩ : 2 ∣ 1352468) (by norm_num)
                    · rcases Nat.lt_or_ge x 1093 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 41 h.1 (⟨32987, rfl⟩ : 41 ∣ 1352467) (by norm_num)
                      · rcases Nat.lt_or_ge x 1094 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676233, rfl⟩ : 2 ∣ 1352466) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451551, rfl⟩ : 3 ∣ 1354653) (by norm_num)
                  · rcases Nat.lt_or_ge x 1098 with u8 | g8
                    · rcases Nat.lt_or_ge x 1096 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676232, rfl⟩ : 2 ∣ 1352464) (by norm_num)
                      · rcases Nat.lt_or_ge x 1097 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450821, rfl⟩ : 3 ∣ 1352463) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676231, rfl⟩ : 2 ∣ 1352462) (by norm_num)
                    · rcases Nat.lt_or_ge x 1100 with u9 | g9
                      · rcases Nat.lt_or_ge x 1099 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 11 h.1 (⟨122951, rfl⟩ : 11 ∣ 1352461) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676230, rfl⟩ : 2 ∣ 1352460) (by norm_num)
                      · rcases Nat.lt_or_ge x 1101 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451553, rfl⟩ : 3 ∣ 1354659) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676229, rfl⟩ : 2 ∣ 1352458) (by norm_num)
              · rcases Nat.lt_or_ge x 1115 with u6 | g6
                · rcases Nat.lt_or_ge x 1108 with u7 | g7
                  · rcases Nat.lt_or_ge x 1105 with u8 | g8
                    · rcases Nat.lt_or_ge x 1103 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450819, rfl⟩ : 3 ∣ 1352457) (by norm_num)
                      · rcases Nat.lt_or_ge x 1104 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676228, rfl⟩ : 2 ∣ 1352456) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270491, rfl⟩ : 5 ∣ 1352455) (by norm_num)
                    · rcases Nat.lt_or_ge x 1106 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676227, rfl⟩ : 2 ∣ 1352454) (by norm_num)
                      · rcases Nat.lt_or_ge x 1107 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451555, rfl⟩ : 3 ∣ 1354665) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676226, rfl⟩ : 2 ∣ 1352452) (by norm_num)
                  · rcases Nat.lt_or_ge x 1111 with u8 | g8
                    · rcases Nat.lt_or_ge x 1109 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450817, rfl⟩ : 3 ∣ 1352451) (by norm_num)
                      · rcases Nat.lt_or_ge x 1110 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676225, rfl⟩ : 2 ∣ 1352450) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193207, rfl⟩ : 7 ∣ 1352449) (by norm_num)
                    · rcases Nat.lt_or_ge x 1113 with u9 | g9
                      · rcases Nat.lt_or_ge x 1112 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676224, rfl⟩ : 2 ∣ 1352448) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451557, rfl⟩ : 3 ∣ 1354671) (by norm_num)
                      · rcases Nat.lt_or_ge x 1114 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676223, rfl⟩ : 2 ∣ 1352446) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450815, rfl⟩ : 3 ∣ 1352445) (by norm_num)
                · rcases Nat.lt_or_ge x 1122 with u7 | g7
                  · rcases Nat.lt_or_ge x 1118 with u8 | g8
                    · rcases Nat.lt_or_ge x 1116 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676222, rfl⟩ : 2 ∣ 1352444) (by norm_num)
                      · rcases Nat.lt_or_ge x 1117 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270935, rfl⟩ : 5 ∣ 1354675) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676221, rfl⟩ : 2 ∣ 1352442) (by norm_num)
                    · rcases Nat.lt_or_ge x 1120 with u9 | g9
                      · rcases Nat.lt_or_ge x 1119 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451559, rfl⟩ : 3 ∣ 1354677) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676220, rfl⟩ : 2 ∣ 1352440) (by norm_num)
                      · rcases Nat.lt_or_ge x 1121 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450813, rfl⟩ : 3 ∣ 1352439) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676219, rfl⟩ : 2 ∣ 1352438) (by norm_num)
                  · rcases Nat.lt_or_ge x 1125 with u8 | g8
                    · rcases Nat.lt_or_ge x 1123 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 19 h.2 (⟨71299, rfl⟩ : 19 ∣ 1354681) (by norm_num)
                      · rcases Nat.lt_or_ge x 1124 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676218, rfl⟩ : 2 ∣ 1352436) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451561, rfl⟩ : 3 ∣ 1354683) (by norm_num)
                    · rcases Nat.lt_or_ge x 1127 with u9 | g9
                      · rcases Nat.lt_or_ge x 1126 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676217, rfl⟩ : 2 ∣ 1352434) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450811, rfl⟩ : 3 ∣ 1352433) (by norm_num)
                      · rcases Nat.lt_or_ge x 1128 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676216, rfl⟩ : 2 ∣ 1352432) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 61 h.1 (⟨22171, rfl⟩ : 61 ∣ 1352431) (by norm_num)
            · rcases Nat.lt_or_ge x 1156 with u5 | g5
              · rcases Nat.lt_or_ge x 1142 with u6 | g6
                · rcases Nat.lt_or_ge x 1135 with u7 | g7
                  · rcases Nat.lt_or_ge x 1132 with u8 | g8
                    · rcases Nat.lt_or_ge x 1130 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676215, rfl⟩ : 2 ∣ 1352430) (by norm_num)
                      · rcases Nat.lt_or_ge x 1131 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451563, rfl⟩ : 3 ∣ 1354689) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676214, rfl⟩ : 2 ∣ 1352428) (by norm_num)
                    · rcases Nat.lt_or_ge x 1133 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450809, rfl⟩ : 3 ∣ 1352427) (by norm_num)
                      · rcases Nat.lt_or_ge x 1134 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676213, rfl⟩ : 2 ∣ 1352426) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270485, rfl⟩ : 5 ∣ 1352425) (by norm_num)
                  · rcases Nat.lt_or_ge x 1138 with u8 | g8
                    · rcases Nat.lt_or_ge x 1136 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676212, rfl⟩ : 2 ∣ 1352424) (by norm_num)
                      · rcases Nat.lt_or_ge x 1137 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451565, rfl⟩ : 3 ∣ 1354695) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676211, rfl⟩ : 2 ∣ 1352422) (by norm_num)
                    · rcases Nat.lt_or_ge x 1140 with u9 | g9
                      · rcases Nat.lt_or_ge x 1139 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450807, rfl⟩ : 3 ∣ 1352421) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676210, rfl⟩ : 2 ∣ 1352420) (by norm_num)
                      · rcases Nat.lt_or_ge x 1141 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 59 h.2 (⟨22961, rfl⟩ : 59 ∣ 1354699) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676209, rfl⟩ : 2 ∣ 1352418) (by norm_num)
                · rcases Nat.lt_or_ge x 1149 with u7 | g7
                  · rcases Nat.lt_or_ge x 1145 with u8 | g8
                    · rcases Nat.lt_or_ge x 1143 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451567, rfl⟩ : 3 ∣ 1354701) (by norm_num)
                      · rcases Nat.lt_or_ge x 1144 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676208, rfl⟩ : 2 ∣ 1352416) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450805, rfl⟩ : 3 ∣ 1352415) (by norm_num)
                    · rcases Nat.lt_or_ge x 1147 with u9 | g9
                      · rcases Nat.lt_or_ge x 1146 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676207, rfl⟩ : 2 ∣ 1352414) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270941, rfl⟩ : 5 ∣ 1354705) (by norm_num)
                      · rcases Nat.lt_or_ge x 1148 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676206, rfl⟩ : 2 ∣ 1352412) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451569, rfl⟩ : 3 ∣ 1354707) (by norm_num)
                  · rcases Nat.lt_or_ge x 1152 with u8 | g8
                    · rcases Nat.lt_or_ge x 1150 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676205, rfl⟩ : 2 ∣ 1352410) (by norm_num)
                      · rcases Nat.lt_or_ge x 1151 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450803, rfl⟩ : 3 ∣ 1352409) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676204, rfl⟩ : 2 ∣ 1352408) (by norm_num)
                    · rcases Nat.lt_or_ge x 1154 with u9 | g9
                      · rcases Nat.lt_or_ge x 1153 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193201, rfl⟩ : 7 ∣ 1352407) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676203, rfl⟩ : 2 ∣ 1352406) (by norm_num)
                      · rcases Nat.lt_or_ge x 1155 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451571, rfl⟩ : 3 ∣ 1354713) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676202, rfl⟩ : 2 ∣ 1352404) (by norm_num)
              · rcases Nat.lt_or_ge x 1169 with u6 | g6
                · rcases Nat.lt_or_ge x 1162 with u7 | g7
                  · rcases Nat.lt_or_ge x 1159 with u8 | g8
                    · rcases Nat.lt_or_ge x 1157 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450801, rfl⟩ : 3 ∣ 1352403) (by norm_num)
                      · rcases Nat.lt_or_ge x 1158 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676201, rfl⟩ : 2 ∣ 1352402) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193531, rfl⟩ : 7 ∣ 1354717) (by norm_num)
                    · rcases Nat.lt_or_ge x 1160 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676200, rfl⟩ : 2 ∣ 1352400) (by norm_num)
                      · rcases Nat.lt_or_ge x 1161 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451573, rfl⟩ : 3 ∣ 1354719) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676199, rfl⟩ : 2 ∣ 1352398) (by norm_num)
                  · rcases Nat.lt_or_ge x 1165 with u8 | g8
                    · rcases Nat.lt_or_ge x 1163 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450799, rfl⟩ : 3 ∣ 1352397) (by norm_num)
                      · rcases Nat.lt_or_ge x 1164 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676198, rfl⟩ : 2 ∣ 1352396) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270479, rfl⟩ : 5 ∣ 1352395) (by norm_num)
                    · rcases Nat.lt_or_ge x 1167 with u9 | g9
                      · rcases Nat.lt_or_ge x 1166 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676197, rfl⟩ : 2 ∣ 1352394) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451575, rfl⟩ : 3 ∣ 1354725) (by norm_num)
                      · rcases Nat.lt_or_ge x 1168 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676196, rfl⟩ : 2 ∣ 1352392) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450797, rfl⟩ : 3 ∣ 1352391) (by norm_num)
                · rcases Nat.lt_or_ge x 1176 with u7 | g7
                  · rcases Nat.lt_or_ge x 1172 with u8 | g8
                    · rcases Nat.lt_or_ge x 1170 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676195, rfl⟩ : 2 ∣ 1352390) (by norm_num)
                      · rcases Nat.lt_or_ge x 1171 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 271 h.2 (⟨4999, rfl⟩ : 271 ∣ 1354729) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676194, rfl⟩ : 2 ∣ 1352388) (by norm_num)
                    · rcases Nat.lt_or_ge x 1174 with u9 | g9
                      · rcases Nat.lt_or_ge x 1173 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451577, rfl⟩ : 3 ∣ 1354731) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676193, rfl⟩ : 2 ∣ 1352386) (by norm_num)
                      · rcases Nat.lt_or_ge x 1175 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450795, rfl⟩ : 3 ∣ 1352385) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676192, rfl⟩ : 2 ∣ 1352384) (by norm_num)
                  · rcases Nat.lt_or_ge x 1179 with u8 | g8
                    · rcases Nat.lt_or_ge x 1177 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.2 (⟨270947, rfl⟩ : 5 ∣ 1354735) (by norm_num)
                      · rcases Nat.lt_or_ge x 1178 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676191, rfl⟩ : 2 ∣ 1352382) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451579, rfl⟩ : 3 ∣ 1354737) (by norm_num)
                    · rcases Nat.lt_or_ge x 1181 with u9 | g9
                      · rcases Nat.lt_or_ge x 1180 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676190, rfl⟩ : 2 ∣ 1352380) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450793, rfl⟩ : 3 ∣ 1352379) (by norm_num)
                      · rcases Nat.lt_or_ge x 1182 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676189, rfl⟩ : 2 ∣ 1352378) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u3) g10 with rfl
                          exact fun h => aux _ 13 h.1 (⟨104029, rfl⟩ : 13 ∣ 1352377) (by norm_num)
          · rcases Nat.lt_or_ge x 1237 with u4 | g4
            · rcases Nat.lt_or_ge x 1210 with u5 | g5
              · rcases Nat.lt_or_ge x 1196 with u6 | g6
                · rcases Nat.lt_or_ge x 1189 with u7 | g7
                  · rcases Nat.lt_or_ge x 1186 with u8 | g8
                    · rcases Nat.lt_or_ge x 1184 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g3 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676188, rfl⟩ : 2 ∣ 1352376) (by norm_num)
                      · rcases Nat.lt_or_ge x 1185 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451581, rfl⟩ : 3 ∣ 1354743) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676187, rfl⟩ : 2 ∣ 1352374) (by norm_num)
                    · rcases Nat.lt_or_ge x 1187 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450791, rfl⟩ : 3 ∣ 1352373) (by norm_num)
                      · rcases Nat.lt_or_ge x 1188 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676186, rfl⟩ : 2 ∣ 1352372) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 17 h.2 (⟨79691, rfl⟩ : 17 ∣ 1354747) (by norm_num)
                  · rcases Nat.lt_or_ge x 1192 with u8 | g8
                    · rcases Nat.lt_or_ge x 1190 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676185, rfl⟩ : 2 ∣ 1352370) (by norm_num)
                      · rcases Nat.lt_or_ge x 1191 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451583, rfl⟩ : 3 ∣ 1354749) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676184, rfl⟩ : 2 ∣ 1352368) (by norm_num)
                    · rcases Nat.lt_or_ge x 1194 with u9 | g9
                      · rcases Nat.lt_or_ge x 1193 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450789, rfl⟩ : 3 ∣ 1352367) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676183, rfl⟩ : 2 ∣ 1352366) (by norm_num)
                      · rcases Nat.lt_or_ge x 1195 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270473, rfl⟩ : 5 ∣ 1352365) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676182, rfl⟩ : 2 ∣ 1352364) (by norm_num)
                · rcases Nat.lt_or_ge x 1203 with u7 | g7
                  · rcases Nat.lt_or_ge x 1199 with u8 | g8
                    · rcases Nat.lt_or_ge x 1197 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451585, rfl⟩ : 3 ∣ 1354755) (by norm_num)
                      · rcases Nat.lt_or_ge x 1198 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676181, rfl⟩ : 2 ∣ 1352362) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450787, rfl⟩ : 3 ∣ 1352361) (by norm_num)
                    · rcases Nat.lt_or_ge x 1201 with u9 | g9
                      · rcases Nat.lt_or_ge x 1200 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676180, rfl⟩ : 2 ∣ 1352360) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193537, rfl⟩ : 7 ∣ 1354759) (by norm_num)
                      · rcases Nat.lt_or_ge x 1202 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676179, rfl⟩ : 2 ∣ 1352358) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451587, rfl⟩ : 3 ∣ 1354761) (by norm_num)
                  · rcases Nat.lt_or_ge x 1206 with u8 | g8
                    · rcases Nat.lt_or_ge x 1204 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676178, rfl⟩ : 2 ∣ 1352356) (by norm_num)
                      · rcases Nat.lt_or_ge x 1205 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450785, rfl⟩ : 3 ∣ 1352355) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676177, rfl⟩ : 2 ∣ 1352354) (by norm_num)
                    · rcases Nat.lt_or_ge x 1208 with u9 | g9
                      · rcases Nat.lt_or_ge x 1207 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270953, rfl⟩ : 5 ∣ 1354765) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676176, rfl⟩ : 2 ∣ 1352352) (by norm_num)
                      · rcases Nat.lt_or_ge x 1209 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451589, rfl⟩ : 3 ∣ 1354767) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676175, rfl⟩ : 2 ∣ 1352350) (by norm_num)
              · rcases Nat.lt_or_ge x 1223 with u6 | g6
                · rcases Nat.lt_or_ge x 1216 with u7 | g7
                  · rcases Nat.lt_or_ge x 1213 with u8 | g8
                    · rcases Nat.lt_or_ge x 1211 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450783, rfl⟩ : 3 ∣ 1352349) (by norm_num)
                      · rcases Nat.lt_or_ge x 1212 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676174, rfl⟩ : 2 ∣ 1352348) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123161, rfl⟩ : 11 ∣ 1354771) (by norm_num)
                    · rcases Nat.lt_or_ge x 1214 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676173, rfl⟩ : 2 ∣ 1352346) (by norm_num)
                      · rcases Nat.lt_or_ge x 1215 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451591, rfl⟩ : 3 ∣ 1354773) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676172, rfl⟩ : 2 ∣ 1352344) (by norm_num)
                  · rcases Nat.lt_or_ge x 1219 with u8 | g8
                    · rcases Nat.lt_or_ge x 1217 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450781, rfl⟩ : 3 ∣ 1352343) (by norm_num)
                      · rcases Nat.lt_or_ge x 1218 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676171, rfl⟩ : 2 ∣ 1352342) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 173 h.1 (⟨7817, rfl⟩ : 173 ∣ 1352341) (by norm_num)
                    · rcases Nat.lt_or_ge x 1221 with u9 | g9
                      · rcases Nat.lt_or_ge x 1220 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676170, rfl⟩ : 2 ∣ 1352340) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451593, rfl⟩ : 3 ∣ 1354779) (by norm_num)
                      · rcases Nat.lt_or_ge x 1222 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676169, rfl⟩ : 2 ∣ 1352338) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450779, rfl⟩ : 3 ∣ 1352337) (by norm_num)
                · rcases Nat.lt_or_ge x 1230 with u7 | g7
                  · rcases Nat.lt_or_ge x 1226 with u8 | g8
                    · rcases Nat.lt_or_ge x 1224 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676168, rfl⟩ : 2 ∣ 1352336) (by norm_num)
                      · rcases Nat.lt_or_ge x 1225 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270467, rfl⟩ : 5 ∣ 1352335) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676167, rfl⟩ : 2 ∣ 1352334) (by norm_num)
                    · rcases Nat.lt_or_ge x 1228 with u9 | g9
                      · rcases Nat.lt_or_ge x 1227 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451595, rfl⟩ : 3 ∣ 1354785) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676166, rfl⟩ : 2 ∣ 1352332) (by norm_num)
                      · rcases Nat.lt_or_ge x 1229 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450777, rfl⟩ : 3 ∣ 1352331) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676165, rfl⟩ : 2 ∣ 1352330) (by norm_num)
                  · rcases Nat.lt_or_ge x 1233 with u8 | g8
                    · rcases Nat.lt_or_ge x 1231 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 11 h.1 (⟨122939, rfl⟩ : 11 ∣ 1352329) (by norm_num)
                      · rcases Nat.lt_or_ge x 1232 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676164, rfl⟩ : 2 ∣ 1352328) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451597, rfl⟩ : 3 ∣ 1354791) (by norm_num)
                    · rcases Nat.lt_or_ge x 1235 with u9 | g9
                      · rcases Nat.lt_or_ge x 1234 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676163, rfl⟩ : 2 ∣ 1352326) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450775, rfl⟩ : 3 ∣ 1352325) (by norm_num)
                      · rcases Nat.lt_or_ge x 1236 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676162, rfl⟩ : 2 ∣ 1352324) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270959, rfl⟩ : 5 ∣ 1354795) (by norm_num)
            · rcases Nat.lt_or_ge x 1264 with u5 | g5
              · rcases Nat.lt_or_ge x 1250 with u6 | g6
                · rcases Nat.lt_or_ge x 1243 with u7 | g7
                  · rcases Nat.lt_or_ge x 1240 with u8 | g8
                    · rcases Nat.lt_or_ge x 1238 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676161, rfl⟩ : 2 ∣ 1352322) (by norm_num)
                      · rcases Nat.lt_or_ge x 1239 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451599, rfl⟩ : 3 ∣ 1354797) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676160, rfl⟩ : 2 ∣ 1352320) (by norm_num)
                    · rcases Nat.lt_or_ge x 1241 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450773, rfl⟩ : 3 ∣ 1352319) (by norm_num)
                      · rcases Nat.lt_or_ge x 1242 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676159, rfl⟩ : 2 ∣ 1352318) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193543, rfl⟩ : 7 ∣ 1354801) (by norm_num)
                  · rcases Nat.lt_or_ge x 1246 with u8 | g8
                    · rcases Nat.lt_or_ge x 1244 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676158, rfl⟩ : 2 ∣ 1352316) (by norm_num)
                      · rcases Nat.lt_or_ge x 1245 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451601, rfl⟩ : 3 ∣ 1354803) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676157, rfl⟩ : 2 ∣ 1352314) (by norm_num)
                    · rcases Nat.lt_or_ge x 1248 with u9 | g9
                      · rcases Nat.lt_or_ge x 1247 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450771, rfl⟩ : 3 ∣ 1352313) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676156, rfl⟩ : 2 ∣ 1352312) (by norm_num)
                      · rcases Nat.lt_or_ge x 1249 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 67 h.2 (⟨20221, rfl⟩ : 67 ∣ 1354807) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676155, rfl⟩ : 2 ∣ 1352310) (by norm_num)
                · rcases Nat.lt_or_ge x 1257 with u7 | g7
                  · rcases Nat.lt_or_ge x 1253 with u8 | g8
                    · rcases Nat.lt_or_ge x 1251 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451603, rfl⟩ : 3 ∣ 1354809) (by norm_num)
                      · rcases Nat.lt_or_ge x 1252 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676154, rfl⟩ : 2 ∣ 1352308) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450769, rfl⟩ : 3 ∣ 1352307) (by norm_num)
                    · rcases Nat.lt_or_ge x 1255 with u9 | g9
                      · rcases Nat.lt_or_ge x 1254 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676153, rfl⟩ : 2 ∣ 1352306) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270461, rfl⟩ : 5 ∣ 1352305) (by norm_num)
                      · rcases Nat.lt_or_ge x 1256 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676152, rfl⟩ : 2 ∣ 1352304) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451605, rfl⟩ : 3 ∣ 1354815) (by norm_num)
                  · rcases Nat.lt_or_ge x 1260 with u8 | g8
                    · rcases Nat.lt_or_ge x 1258 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676151, rfl⟩ : 2 ∣ 1352302) (by norm_num)
                      · rcases Nat.lt_or_ge x 1259 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450767, rfl⟩ : 3 ∣ 1352301) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676150, rfl⟩ : 2 ∣ 1352300) (by norm_num)
                    · rcases Nat.lt_or_ge x 1262 with u9 | g9
                      · rcases Nat.lt_or_ge x 1261 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 13 h.1 (⟨104023, rfl⟩ : 13 ∣ 1352299) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676149, rfl⟩ : 2 ∣ 1352298) (by norm_num)
                      · rcases Nat.lt_or_ge x 1263 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451607, rfl⟩ : 3 ∣ 1354821) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676148, rfl⟩ : 2 ∣ 1352296) (by norm_num)
              · rcases Nat.lt_or_ge x 1277 with u6 | g6
                · rcases Nat.lt_or_ge x 1270 with u7 | g7
                  · rcases Nat.lt_or_ge x 1267 with u8 | g8
                    · rcases Nat.lt_or_ge x 1265 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450765, rfl⟩ : 3 ∣ 1352295) (by norm_num)
                      · rcases Nat.lt_or_ge x 1266 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676147, rfl⟩ : 2 ∣ 1352294) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270965, rfl⟩ : 5 ∣ 1354825) (by norm_num)
                    · rcases Nat.lt_or_ge x 1268 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676146, rfl⟩ : 2 ∣ 1352292) (by norm_num)
                      · rcases Nat.lt_or_ge x 1269 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451609, rfl⟩ : 3 ∣ 1354827) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676145, rfl⟩ : 2 ∣ 1352290) (by norm_num)
                  · rcases Nat.lt_or_ge x 1273 with u8 | g8
                    · rcases Nat.lt_or_ge x 1271 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450763, rfl⟩ : 3 ∣ 1352289) (by norm_num)
                      · rcases Nat.lt_or_ge x 1272 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676144, rfl⟩ : 2 ∣ 1352288) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 19 h.1 (⟨71173, rfl⟩ : 19 ∣ 1352287) (by norm_num)
                    · rcases Nat.lt_or_ge x 1275 with u9 | g9
                      · rcases Nat.lt_or_ge x 1274 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676143, rfl⟩ : 2 ∣ 1352286) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451611, rfl⟩ : 3 ∣ 1354833) (by norm_num)
                      · rcases Nat.lt_or_ge x 1276 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676142, rfl⟩ : 2 ∣ 1352284) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450761, rfl⟩ : 3 ∣ 1352283) (by norm_num)
                · rcases Nat.lt_or_ge x 1284 with u7 | g7
                  · rcases Nat.lt_or_ge x 1280 with u8 | g8
                    · rcases Nat.lt_or_ge x 1278 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676141, rfl⟩ : 2 ∣ 1352282) (by norm_num)
                      · rcases Nat.lt_or_ge x 1279 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193183, rfl⟩ : 7 ∣ 1352281) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676140, rfl⟩ : 2 ∣ 1352280) (by norm_num)
                    · rcases Nat.lt_or_ge x 1282 with u9 | g9
                      · rcases Nat.lt_or_ge x 1281 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451613, rfl⟩ : 3 ∣ 1354839) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676139, rfl⟩ : 2 ∣ 1352278) (by norm_num)
                      · rcases Nat.lt_or_ge x 1283 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450759, rfl⟩ : 3 ∣ 1352277) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676138, rfl⟩ : 2 ∣ 1352276) (by norm_num)
                  · rcases Nat.lt_or_ge x 1287 with u8 | g8
                    · rcases Nat.lt_or_ge x 1285 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270455, rfl⟩ : 5 ∣ 1352275) (by norm_num)
                      · rcases Nat.lt_or_ge x 1286 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676137, rfl⟩ : 2 ∣ 1352274) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451615, rfl⟩ : 3 ∣ 1354845) (by norm_num)
                    · rcases Nat.lt_or_ge x 1289 with u9 | g9
                      · rcases Nat.lt_or_ge x 1288 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676136, rfl⟩ : 2 ∣ 1352272) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450757, rfl⟩ : 3 ∣ 1352271) (by norm_num)
                      · rcases Nat.lt_or_ge x 1290 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676135, rfl⟩ : 2 ∣ 1352270) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u1) g10 with rfl
                          exact fun h => aux _ 17 h.2 (⟨79697, rfl⟩ : 17 ∣ 1354849) (by norm_num)
      · rcases Nat.lt_or_ge x 1506 with u2 | g2
        · rcases Nat.lt_or_ge x 1398 with u3 | g3
          · rcases Nat.lt_or_ge x 1344 with u4 | g4
            · rcases Nat.lt_or_ge x 1317 with u5 | g5
              · rcases Nat.lt_or_ge x 1304 with u6 | g6
                · rcases Nat.lt_or_ge x 1297 with u7 | g7
                  · rcases Nat.lt_or_ge x 1294 with u8 | g8
                    · rcases Nat.lt_or_ge x 1292 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g1 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676134, rfl⟩ : 2 ∣ 1352268) (by norm_num)
                      · rcases Nat.lt_or_ge x 1293 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451617, rfl⟩ : 3 ∣ 1354851) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676133, rfl⟩ : 2 ∣ 1352266) (by norm_num)
                    · rcases Nat.lt_or_ge x 1295 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450755, rfl⟩ : 3 ∣ 1352265) (by norm_num)
                      · rcases Nat.lt_or_ge x 1296 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676132, rfl⟩ : 2 ∣ 1352264) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270971, rfl⟩ : 5 ∣ 1354855) (by norm_num)
                  · rcases Nat.lt_or_ge x 1300 with u8 | g8
                    · rcases Nat.lt_or_ge x 1298 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676131, rfl⟩ : 2 ∣ 1352262) (by norm_num)
                      · rcases Nat.lt_or_ge x 1299 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451619, rfl⟩ : 3 ∣ 1354857) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676130, rfl⟩ : 2 ∣ 1352260) (by norm_num)
                    · rcases Nat.lt_or_ge x 1302 with u9 | g9
                      · rcases Nat.lt_or_ge x 1301 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450753, rfl⟩ : 3 ∣ 1352259) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676129, rfl⟩ : 2 ∣ 1352258) (by norm_num)
                      · rcases Nat.lt_or_ge x 1303 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 23 h.2 (⟨58907, rfl⟩ : 23 ∣ 1354861) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676128, rfl⟩ : 2 ∣ 1352256) (by norm_num)
                · rcases Nat.lt_or_ge x 1310 with u7 | g7
                  · rcases Nat.lt_or_ge x 1307 with u8 | g8
                    · rcases Nat.lt_or_ge x 1305 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451621, rfl⟩ : 3 ∣ 1354863) (by norm_num)
                      · rcases Nat.lt_or_ge x 1306 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676127, rfl⟩ : 2 ∣ 1352254) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450751, rfl⟩ : 3 ∣ 1352253) (by norm_num)
                    · rcases Nat.lt_or_ge x 1308 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676126, rfl⟩ : 2 ∣ 1352252) (by norm_num)
                      · rcases Nat.lt_or_ge x 1309 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 31 h.1 (⟨43621, rfl⟩ : 31 ∣ 1352251) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676125, rfl⟩ : 2 ∣ 1352250) (by norm_num)
                  · rcases Nat.lt_or_ge x 1313 with u8 | g8
                    · rcases Nat.lt_or_ge x 1311 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451623, rfl⟩ : 3 ∣ 1354869) (by norm_num)
                      · rcases Nat.lt_or_ge x 1312 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676124, rfl⟩ : 2 ∣ 1352248) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450749, rfl⟩ : 3 ∣ 1352247) (by norm_num)
                    · rcases Nat.lt_or_ge x 1315 with u9 | g9
                      · rcases Nat.lt_or_ge x 1314 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676123, rfl⟩ : 2 ∣ 1352246) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270449, rfl⟩ : 5 ∣ 1352245) (by norm_num)
                      · rcases Nat.lt_or_ge x 1316 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676122, rfl⟩ : 2 ∣ 1352244) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451625, rfl⟩ : 3 ∣ 1354875) (by norm_num)
              · rcases Nat.lt_or_ge x 1330 with u6 | g6
                · rcases Nat.lt_or_ge x 1323 with u7 | g7
                  · rcases Nat.lt_or_ge x 1320 with u8 | g8
                    · rcases Nat.lt_or_ge x 1318 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676121, rfl⟩ : 2 ∣ 1352242) (by norm_num)
                      · rcases Nat.lt_or_ge x 1319 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450747, rfl⟩ : 3 ∣ 1352241) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676120, rfl⟩ : 2 ∣ 1352240) (by norm_num)
                    · rcases Nat.lt_or_ge x 1321 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 7 h.1 (⟨193177, rfl⟩ : 7 ∣ 1352239) (by norm_num)
                      · rcases Nat.lt_or_ge x 1322 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676119, rfl⟩ : 2 ∣ 1352238) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451627, rfl⟩ : 3 ∣ 1354881) (by norm_num)
                  · rcases Nat.lt_or_ge x 1326 with u8 | g8
                    · rcases Nat.lt_or_ge x 1324 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676118, rfl⟩ : 2 ∣ 1352236) (by norm_num)
                      · rcases Nat.lt_or_ge x 1325 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450745, rfl⟩ : 3 ∣ 1352235) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676117, rfl⟩ : 2 ∣ 1352234) (by norm_num)
                    · rcases Nat.lt_or_ge x 1328 with u9 | g9
                      · rcases Nat.lt_or_ge x 1327 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270977, rfl⟩ : 5 ∣ 1354885) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676116, rfl⟩ : 2 ∣ 1352232) (by norm_num)
                      · rcases Nat.lt_or_ge x 1329 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451629, rfl⟩ : 3 ∣ 1354887) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676115, rfl⟩ : 2 ∣ 1352230) (by norm_num)
                · rcases Nat.lt_or_ge x 1337 with u7 | g7
                  · rcases Nat.lt_or_ge x 1333 with u8 | g8
                    · rcases Nat.lt_or_ge x 1331 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450743, rfl⟩ : 3 ∣ 1352229) (by norm_num)
                      · rcases Nat.lt_or_ge x 1332 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676114, rfl⟩ : 2 ∣ 1352228) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 239 h.2 (⟨5669, rfl⟩ : 239 ∣ 1354891) (by norm_num)
                    · rcases Nat.lt_or_ge x 1335 with u9 | g9
                      · rcases Nat.lt_or_ge x 1334 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676113, rfl⟩ : 2 ∣ 1352226) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451631, rfl⟩ : 3 ∣ 1354893) (by norm_num)
                      · rcases Nat.lt_or_ge x 1336 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676112, rfl⟩ : 2 ∣ 1352224) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450741, rfl⟩ : 3 ∣ 1352223) (by norm_num)
                  · rcases Nat.lt_or_ge x 1340 with u8 | g8
                    · rcases Nat.lt_or_ge x 1338 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676111, rfl⟩ : 2 ∣ 1352222) (by norm_num)
                      · rcases Nat.lt_or_ge x 1339 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 13 h.1 (⟨104017, rfl⟩ : 13 ∣ 1352221) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676110, rfl⟩ : 2 ∣ 1352220) (by norm_num)
                    · rcases Nat.lt_or_ge x 1342 with u9 | g9
                      · rcases Nat.lt_or_ge x 1341 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451633, rfl⟩ : 3 ∣ 1354899) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676109, rfl⟩ : 2 ∣ 1352218) (by norm_num)
                      · rcases Nat.lt_or_ge x 1343 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450739, rfl⟩ : 3 ∣ 1352217) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676108, rfl⟩ : 2 ∣ 1352216) (by norm_num)
            · rcases Nat.lt_or_ge x 1371 with u5 | g5
              · rcases Nat.lt_or_ge x 1357 with u6 | g6
                · rcases Nat.lt_or_ge x 1350 with u7 | g7
                  · rcases Nat.lt_or_ge x 1347 with u8 | g8
                    · rcases Nat.lt_or_ge x 1345 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270443, rfl⟩ : 5 ∣ 1352215) (by norm_num)
                      · rcases Nat.lt_or_ge x 1346 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676107, rfl⟩ : 2 ∣ 1352214) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451635, rfl⟩ : 3 ∣ 1354905) (by norm_num)
                    · rcases Nat.lt_or_ge x 1348 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676106, rfl⟩ : 2 ∣ 1352212) (by norm_num)
                      · rcases Nat.lt_or_ge x 1349 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450737, rfl⟩ : 3 ∣ 1352211) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676105, rfl⟩ : 2 ∣ 1352210) (by norm_num)
                  · rcases Nat.lt_or_ge x 1353 with u8 | g8
                    · rcases Nat.lt_or_ge x 1351 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 19 h.2 (⟨71311, rfl⟩ : 19 ∣ 1354909) (by norm_num)
                      · rcases Nat.lt_or_ge x 1352 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676104, rfl⟩ : 2 ∣ 1352208) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451637, rfl⟩ : 3 ∣ 1354911) (by norm_num)
                    · rcases Nat.lt_or_ge x 1355 with u9 | g9
                      · rcases Nat.lt_or_ge x 1354 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676103, rfl⟩ : 2 ∣ 1352206) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450735, rfl⟩ : 3 ∣ 1352205) (by norm_num)
                      · rcases Nat.lt_or_ge x 1356 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676102, rfl⟩ : 2 ∣ 1352204) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270983, rfl⟩ : 5 ∣ 1354915) (by norm_num)
                · rcases Nat.lt_or_ge x 1364 with u7 | g7
                  · rcases Nat.lt_or_ge x 1360 with u8 | g8
                    · rcases Nat.lt_or_ge x 1358 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676101, rfl⟩ : 2 ∣ 1352202) (by norm_num)
                      · rcases Nat.lt_or_ge x 1359 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451639, rfl⟩ : 3 ∣ 1354917) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676100, rfl⟩ : 2 ∣ 1352200) (by norm_num)
                    · rcases Nat.lt_or_ge x 1362 with u9 | g9
                      · rcases Nat.lt_or_ge x 1361 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450733, rfl⟩ : 3 ∣ 1352199) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676099, rfl⟩ : 2 ∣ 1352198) (by norm_num)
                      · rcases Nat.lt_or_ge x 1363 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193171, rfl⟩ : 7 ∣ 1352197) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676098, rfl⟩ : 2 ∣ 1352196) (by norm_num)
                  · rcases Nat.lt_or_ge x 1367 with u8 | g8
                    · rcases Nat.lt_or_ge x 1365 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451641, rfl⟩ : 3 ∣ 1354923) (by norm_num)
                      · rcases Nat.lt_or_ge x 1366 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676097, rfl⟩ : 2 ∣ 1352194) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450731, rfl⟩ : 3 ∣ 1352193) (by norm_num)
                    · rcases Nat.lt_or_ge x 1369 with u9 | g9
                      · rcases Nat.lt_or_ge x 1368 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676096, rfl⟩ : 2 ∣ 1352192) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193561, rfl⟩ : 7 ∣ 1354927) (by norm_num)
                      · rcases Nat.lt_or_ge x 1370 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676095, rfl⟩ : 2 ∣ 1352190) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451643, rfl⟩ : 3 ∣ 1354929) (by norm_num)
              · rcases Nat.lt_or_ge x 1384 with u6 | g6
                · rcases Nat.lt_or_ge x 1377 with u7 | g7
                  · rcases Nat.lt_or_ge x 1374 with u8 | g8
                    · rcases Nat.lt_or_ge x 1372 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676094, rfl⟩ : 2 ∣ 1352188) (by norm_num)
                      · rcases Nat.lt_or_ge x 1373 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450729, rfl⟩ : 3 ∣ 1352187) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676093, rfl⟩ : 2 ∣ 1352186) (by norm_num)
                    · rcases Nat.lt_or_ge x 1375 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270437, rfl⟩ : 5 ∣ 1352185) (by norm_num)
                      · rcases Nat.lt_or_ge x 1376 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676092, rfl⟩ : 2 ∣ 1352184) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451645, rfl⟩ : 3 ∣ 1354935) (by norm_num)
                  · rcases Nat.lt_or_ge x 1380 with u8 | g8
                    · rcases Nat.lt_or_ge x 1378 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676091, rfl⟩ : 2 ∣ 1352182) (by norm_num)
                      · rcases Nat.lt_or_ge x 1379 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450727, rfl⟩ : 3 ∣ 1352181) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676090, rfl⟩ : 2 ∣ 1352180) (by norm_num)
                    · rcases Nat.lt_or_ge x 1382 with u9 | g9
                      · rcases Nat.lt_or_ge x 1381 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 73 h.1 (⟨18523, rfl⟩ : 73 ∣ 1352179) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676089, rfl⟩ : 2 ∣ 1352178) (by norm_num)
                      · rcases Nat.lt_or_ge x 1383 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451647, rfl⟩ : 3 ∣ 1354941) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676088, rfl⟩ : 2 ∣ 1352176) (by norm_num)
                · rcases Nat.lt_or_ge x 1391 with u7 | g7
                  · rcases Nat.lt_or_ge x 1387 with u8 | g8
                    · rcases Nat.lt_or_ge x 1385 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450725, rfl⟩ : 3 ∣ 1352175) (by norm_num)
                      · rcases Nat.lt_or_ge x 1386 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676087, rfl⟩ : 2 ∣ 1352174) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270989, rfl⟩ : 5 ∣ 1354945) (by norm_num)
                    · rcases Nat.lt_or_ge x 1389 with u9 | g9
                      · rcases Nat.lt_or_ge x 1388 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676086, rfl⟩ : 2 ∣ 1352172) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451649, rfl⟩ : 3 ∣ 1354947) (by norm_num)
                      · rcases Nat.lt_or_ge x 1390 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676085, rfl⟩ : 2 ∣ 1352170) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450723, rfl⟩ : 3 ∣ 1352169) (by norm_num)
                  · rcases Nat.lt_or_ge x 1394 with u8 | g8
                    · rcases Nat.lt_or_ge x 1392 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676084, rfl⟩ : 2 ∣ 1352168) (by norm_num)
                      · rcases Nat.lt_or_ge x 1393 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 13 h.2 (⟨104227, rfl⟩ : 13 ∣ 1354951) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676083, rfl⟩ : 2 ∣ 1352166) (by norm_num)
                    · rcases Nat.lt_or_ge x 1396 with u9 | g9
                      · rcases Nat.lt_or_ge x 1395 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451651, rfl⟩ : 3 ∣ 1354953) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676082, rfl⟩ : 2 ∣ 1352164) (by norm_num)
                      · rcases Nat.lt_or_ge x 1397 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450721, rfl⟩ : 3 ∣ 1352163) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u3) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676081, rfl⟩ : 2 ∣ 1352162) (by norm_num)
          · rcases Nat.lt_or_ge x 1452 with u4 | g4
            · rcases Nat.lt_or_ge x 1425 with u5 | g5
              · rcases Nat.lt_or_ge x 1411 with u6 | g6
                · rcases Nat.lt_or_ge x 1404 with u7 | g7
                  · rcases Nat.lt_or_ge x 1401 with u8 | g8
                    · rcases Nat.lt_or_ge x 1399 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g3 with rfl
                        exact fun h => aux _ 1049 h.1 (⟨1289, rfl⟩ : 1049 ∣ 1352161) (by norm_num)
                      · rcases Nat.lt_or_ge x 1400 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676080, rfl⟩ : 2 ∣ 1352160) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451653, rfl⟩ : 3 ∣ 1354959) (by norm_num)
                    · rcases Nat.lt_or_ge x 1402 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676079, rfl⟩ : 2 ∣ 1352158) (by norm_num)
                      · rcases Nat.lt_or_ge x 1403 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450719, rfl⟩ : 3 ∣ 1352157) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676078, rfl⟩ : 2 ∣ 1352156) (by norm_num)
                  · rcases Nat.lt_or_ge x 1407 with u8 | g8
                    · rcases Nat.lt_or_ge x 1405 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270431, rfl⟩ : 5 ∣ 1352155) (by norm_num)
                      · rcases Nat.lt_or_ge x 1406 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676077, rfl⟩ : 2 ∣ 1352154) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451655, rfl⟩ : 3 ∣ 1354965) (by norm_num)
                    · rcases Nat.lt_or_ge x 1409 with u9 | g9
                      · rcases Nat.lt_or_ge x 1408 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676076, rfl⟩ : 2 ∣ 1352152) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450717, rfl⟩ : 3 ∣ 1352151) (by norm_num)
                      · rcases Nat.lt_or_ge x 1410 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676075, rfl⟩ : 2 ∣ 1352150) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193567, rfl⟩ : 7 ∣ 1354969) (by norm_num)
                · rcases Nat.lt_or_ge x 1418 with u7 | g7
                  · rcases Nat.lt_or_ge x 1414 with u8 | g8
                    · rcases Nat.lt_or_ge x 1412 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676074, rfl⟩ : 2 ∣ 1352148) (by norm_num)
                      · rcases Nat.lt_or_ge x 1413 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451657, rfl⟩ : 3 ∣ 1354971) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676073, rfl⟩ : 2 ∣ 1352146) (by norm_num)
                    · rcases Nat.lt_or_ge x 1416 with u9 | g9
                      · rcases Nat.lt_or_ge x 1415 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450715, rfl⟩ : 3 ∣ 1352145) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676072, rfl⟩ : 2 ∣ 1352144) (by norm_num)
                      · rcases Nat.lt_or_ge x 1417 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨270995, rfl⟩ : 5 ∣ 1354975) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676071, rfl⟩ : 2 ∣ 1352142) (by norm_num)
                  · rcases Nat.lt_or_ge x 1421 with u8 | g8
                    · rcases Nat.lt_or_ge x 1419 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451659, rfl⟩ : 3 ∣ 1354977) (by norm_num)
                      · rcases Nat.lt_or_ge x 1420 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676070, rfl⟩ : 2 ∣ 1352140) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450713, rfl⟩ : 3 ∣ 1352139) (by norm_num)
                    · rcases Nat.lt_or_ge x 1423 with u9 | g9
                      · rcases Nat.lt_or_ge x 1422 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676069, rfl⟩ : 2 ∣ 1352138) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 251 h.1 (⟨5387, rfl⟩ : 251 ∣ 1352137) (by norm_num)
                      · rcases Nat.lt_or_ge x 1424 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676068, rfl⟩ : 2 ∣ 1352136) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451661, rfl⟩ : 3 ∣ 1354983) (by norm_num)
              · rcases Nat.lt_or_ge x 1438 with u6 | g6
                · rcases Nat.lt_or_ge x 1431 with u7 | g7
                  · rcases Nat.lt_or_ge x 1428 with u8 | g8
                    · rcases Nat.lt_or_ge x 1426 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676067, rfl⟩ : 2 ∣ 1352134) (by norm_num)
                      · rcases Nat.lt_or_ge x 1427 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450711, rfl⟩ : 3 ∣ 1352133) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676066, rfl⟩ : 2 ∣ 1352132) (by norm_num)
                    · rcases Nat.lt_or_ge x 1429 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 11 h.1 (⟨122921, rfl⟩ : 11 ∣ 1352131) (by norm_num)
                      · rcases Nat.lt_or_ge x 1430 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676065, rfl⟩ : 2 ∣ 1352130) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451663, rfl⟩ : 3 ∣ 1354989) (by norm_num)
                  · rcases Nat.lt_or_ge x 1434 with u8 | g8
                    · rcases Nat.lt_or_ge x 1432 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676064, rfl⟩ : 2 ∣ 1352128) (by norm_num)
                      · rcases Nat.lt_or_ge x 1433 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450709, rfl⟩ : 3 ∣ 1352127) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676063, rfl⟩ : 2 ∣ 1352126) (by norm_num)
                    · rcases Nat.lt_or_ge x 1436 with u9 | g9
                      · rcases Nat.lt_or_ge x 1435 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270425, rfl⟩ : 5 ∣ 1352125) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676062, rfl⟩ : 2 ∣ 1352124) (by norm_num)
                      · rcases Nat.lt_or_ge x 1437 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451665, rfl⟩ : 3 ∣ 1354995) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676061, rfl⟩ : 2 ∣ 1352122) (by norm_num)
                · rcases Nat.lt_or_ge x 1445 with u7 | g7
                  · rcases Nat.lt_or_ge x 1441 with u8 | g8
                    · rcases Nat.lt_or_ge x 1439 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450707, rfl⟩ : 3 ∣ 1352121) (by norm_num)
                      · rcases Nat.lt_or_ge x 1440 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676060, rfl⟩ : 2 ∣ 1352120) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 23 h.2 (⟨58913, rfl⟩ : 23 ∣ 1354999) (by norm_num)
                    · rcases Nat.lt_or_ge x 1443 with u9 | g9
                      · rcases Nat.lt_or_ge x 1442 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676059, rfl⟩ : 2 ∣ 1352118) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451667, rfl⟩ : 3 ∣ 1355001) (by norm_num)
                      · rcases Nat.lt_or_ge x 1444 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676058, rfl⟩ : 2 ∣ 1352116) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450705, rfl⟩ : 3 ∣ 1352115) (by norm_num)
                  · rcases Nat.lt_or_ge x 1448 with u8 | g8
                    · rcases Nat.lt_or_ge x 1446 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676057, rfl⟩ : 2 ∣ 1352114) (by norm_num)
                      · rcases Nat.lt_or_ge x 1447 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨271001, rfl⟩ : 5 ∣ 1355005) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676056, rfl⟩ : 2 ∣ 1352112) (by norm_num)
                    · rcases Nat.lt_or_ge x 1450 with u9 | g9
                      · rcases Nat.lt_or_ge x 1449 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451669, rfl⟩ : 3 ∣ 1355007) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676055, rfl⟩ : 2 ∣ 1352110) (by norm_num)
                      · rcases Nat.lt_or_ge x 1451 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450703, rfl⟩ : 3 ∣ 1352109) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676054, rfl⟩ : 2 ∣ 1352108) (by norm_num)
            · rcases Nat.lt_or_ge x 1479 with u5 | g5
              · rcases Nat.lt_or_ge x 1465 with u6 | g6
                · rcases Nat.lt_or_ge x 1458 with u7 | g7
                  · rcases Nat.lt_or_ge x 1455 with u8 | g8
                    · rcases Nat.lt_or_ge x 1453 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 7 h.2 (⟨193573, rfl⟩ : 7 ∣ 1355011) (by norm_num)
                      · rcases Nat.lt_or_ge x 1454 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676053, rfl⟩ : 2 ∣ 1352106) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451671, rfl⟩ : 3 ∣ 1355013) (by norm_num)
                    · rcases Nat.lt_or_ge x 1456 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676052, rfl⟩ : 2 ∣ 1352104) (by norm_num)
                      · rcases Nat.lt_or_ge x 1457 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450701, rfl⟩ : 3 ∣ 1352103) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676051, rfl⟩ : 2 ∣ 1352102) (by norm_num)
                  · rcases Nat.lt_or_ge x 1461 with u8 | g8
                    · rcases Nat.lt_or_ge x 1459 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 23 h.1 (⟨58787, rfl⟩ : 23 ∣ 1352101) (by norm_num)
                      · rcases Nat.lt_or_ge x 1460 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676050, rfl⟩ : 2 ∣ 1352100) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451673, rfl⟩ : 3 ∣ 1355019) (by norm_num)
                    · rcases Nat.lt_or_ge x 1463 with u9 | g9
                      · rcases Nat.lt_or_ge x 1462 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676049, rfl⟩ : 2 ∣ 1352098) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450699, rfl⟩ : 3 ∣ 1352097) (by norm_num)
                      · rcases Nat.lt_or_ge x 1464 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676048, rfl⟩ : 2 ∣ 1352096) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270419, rfl⟩ : 5 ∣ 1352095) (by norm_num)
                · rcases Nat.lt_or_ge x 1472 with u7 | g7
                  · rcases Nat.lt_or_ge x 1468 with u8 | g8
                    · rcases Nat.lt_or_ge x 1466 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676047, rfl⟩ : 2 ∣ 1352094) (by norm_num)
                      · rcases Nat.lt_or_ge x 1467 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451675, rfl⟩ : 3 ∣ 1355025) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676046, rfl⟩ : 2 ∣ 1352092) (by norm_num)
                    · rcases Nat.lt_or_ge x 1470 with u9 | g9
                      · rcases Nat.lt_or_ge x 1469 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450697, rfl⟩ : 3 ∣ 1352091) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676045, rfl⟩ : 2 ∣ 1352090) (by norm_num)
                      · rcases Nat.lt_or_ge x 1471 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 13 h.2 (⟨104233, rfl⟩ : 13 ∣ 1355029) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676044, rfl⟩ : 2 ∣ 1352088) (by norm_num)
                  · rcases Nat.lt_or_ge x 1475 with u8 | g8
                    · rcases Nat.lt_or_ge x 1473 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451677, rfl⟩ : 3 ∣ 1355031) (by norm_num)
                      · rcases Nat.lt_or_ge x 1474 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676043, rfl⟩ : 2 ∣ 1352086) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450695, rfl⟩ : 3 ∣ 1352085) (by norm_num)
                    · rcases Nat.lt_or_ge x 1477 with u9 | g9
                      · rcases Nat.lt_or_ge x 1476 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676042, rfl⟩ : 2 ∣ 1352084) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨271007, rfl⟩ : 5 ∣ 1355035) (by norm_num)
                      · rcases Nat.lt_or_ge x 1478 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676041, rfl⟩ : 2 ∣ 1352082) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451679, rfl⟩ : 3 ∣ 1355037) (by norm_num)
              · rcases Nat.lt_or_ge x 1492 with u6 | g6
                · rcases Nat.lt_or_ge x 1485 with u7 | g7
                  · rcases Nat.lt_or_ge x 1482 with u8 | g8
                    · rcases Nat.lt_or_ge x 1480 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676040, rfl⟩ : 2 ∣ 1352080) (by norm_num)
                      · rcases Nat.lt_or_ge x 1481 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450693, rfl⟩ : 3 ∣ 1352079) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676039, rfl⟩ : 2 ∣ 1352078) (by norm_num)
                    · rcases Nat.lt_or_ge x 1483 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 31 h.2 (⟨43711, rfl⟩ : 31 ∣ 1355041) (by norm_num)
                      · rcases Nat.lt_or_ge x 1484 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676038, rfl⟩ : 2 ∣ 1352076) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451681, rfl⟩ : 3 ∣ 1355043) (by norm_num)
                  · rcases Nat.lt_or_ge x 1488 with u8 | g8
                    · rcases Nat.lt_or_ge x 1486 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676037, rfl⟩ : 2 ∣ 1352074) (by norm_num)
                      · rcases Nat.lt_or_ge x 1487 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450691, rfl⟩ : 3 ∣ 1352073) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676036, rfl⟩ : 2 ∣ 1352072) (by norm_num)
                    · rcases Nat.lt_or_ge x 1490 with u9 | g9
                      · rcases Nat.lt_or_ge x 1489 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193153, rfl⟩ : 7 ∣ 1352071) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676035, rfl⟩ : 2 ∣ 1352070) (by norm_num)
                      · rcases Nat.lt_or_ge x 1491 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451683, rfl⟩ : 3 ∣ 1355049) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676034, rfl⟩ : 2 ∣ 1352068) (by norm_num)
                · rcases Nat.lt_or_ge x 1499 with u7 | g7
                  · rcases Nat.lt_or_ge x 1495 with u8 | g8
                    · rcases Nat.lt_or_ge x 1493 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450689, rfl⟩ : 3 ∣ 1352067) (by norm_num)
                      · rcases Nat.lt_or_ge x 1494 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676033, rfl⟩ : 2 ∣ 1352066) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270413, rfl⟩ : 5 ∣ 1352065) (by norm_num)
                    · rcases Nat.lt_or_ge x 1497 with u9 | g9
                      · rcases Nat.lt_or_ge x 1496 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676032, rfl⟩ : 2 ∣ 1352064) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451685, rfl⟩ : 3 ∣ 1355055) (by norm_num)
                      · rcases Nat.lt_or_ge x 1498 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676031, rfl⟩ : 2 ∣ 1352062) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450687, rfl⟩ : 3 ∣ 1352061) (by norm_num)
                  · rcases Nat.lt_or_ge x 1502 with u8 | g8
                    · rcases Nat.lt_or_ge x 1500 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676030, rfl⟩ : 2 ∣ 1352060) (by norm_num)
                      · rcases Nat.lt_or_ge x 1501 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 19 h.1 (⟨71161, rfl⟩ : 19 ∣ 1352059) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676029, rfl⟩ : 2 ∣ 1352058) (by norm_num)
                    · rcases Nat.lt_or_ge x 1504 with u9 | g9
                      · rcases Nat.lt_or_ge x 1503 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451687, rfl⟩ : 3 ∣ 1355061) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676028, rfl⟩ : 2 ∣ 1352056) (by norm_num)
                      · rcases Nat.lt_or_ge x 1505 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450685, rfl⟩ : 3 ∣ 1352055) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u2) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676027, rfl⟩ : 2 ∣ 1352054) (by norm_num)
        · rcases Nat.lt_or_ge x 1614 with u3 | g3
          · rcases Nat.lt_or_ge x 1560 with u4 | g4
            · rcases Nat.lt_or_ge x 1533 with u5 | g5
              · rcases Nat.lt_or_ge x 1519 with u6 | g6
                · rcases Nat.lt_or_ge x 1512 with u7 | g7
                  · rcases Nat.lt_or_ge x 1509 with u8 | g8
                    · rcases Nat.lt_or_ge x 1507 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g2 with rfl
                        exact fun h => aux _ 5 h.2 (⟨271013, rfl⟩ : 5 ∣ 1355065) (by norm_num)
                      · rcases Nat.lt_or_ge x 1508 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676026, rfl⟩ : 2 ∣ 1352052) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451689, rfl⟩ : 3 ∣ 1355067) (by norm_num)
                    · rcases Nat.lt_or_ge x 1510 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676025, rfl⟩ : 2 ∣ 1352050) (by norm_num)
                      · rcases Nat.lt_or_ge x 1511 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450683, rfl⟩ : 3 ∣ 1352049) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676024, rfl⟩ : 2 ∣ 1352048) (by norm_num)
                  · rcases Nat.lt_or_ge x 1515 with u8 | g8
                    · rcases Nat.lt_or_ge x 1513 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 431 h.1 (⟨3137, rfl⟩ : 431 ∣ 1352047) (by norm_num)
                      · rcases Nat.lt_or_ge x 1514 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676023, rfl⟩ : 2 ∣ 1352046) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451691, rfl⟩ : 3 ∣ 1355073) (by norm_num)
                    · rcases Nat.lt_or_ge x 1517 with u9 | g9
                      · rcases Nat.lt_or_ge x 1516 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676022, rfl⟩ : 2 ∣ 1352044) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450681, rfl⟩ : 3 ∣ 1352043) (by norm_num)
                      · rcases Nat.lt_or_ge x 1518 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676021, rfl⟩ : 2 ∣ 1352042) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 337 h.2 (⟨4021, rfl⟩ : 337 ∣ 1355077) (by norm_num)
                · rcases Nat.lt_or_ge x 1526 with u7 | g7
                  · rcases Nat.lt_or_ge x 1522 with u8 | g8
                    · rcases Nat.lt_or_ge x 1520 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676020, rfl⟩ : 2 ∣ 1352040) (by norm_num)
                      · rcases Nat.lt_or_ge x 1521 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451693, rfl⟩ : 3 ∣ 1355079) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676019, rfl⟩ : 2 ∣ 1352038) (by norm_num)
                    · rcases Nat.lt_or_ge x 1524 with u9 | g9
                      · rcases Nat.lt_or_ge x 1523 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450679, rfl⟩ : 3 ∣ 1352037) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676018, rfl⟩ : 2 ∣ 1352036) (by norm_num)
                      · rcases Nat.lt_or_ge x 1525 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270407, rfl⟩ : 5 ∣ 1352035) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676017, rfl⟩ : 2 ∣ 1352034) (by norm_num)
                  · rcases Nat.lt_or_ge x 1529 with u8 | g8
                    · rcases Nat.lt_or_ge x 1527 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451695, rfl⟩ : 3 ∣ 1355085) (by norm_num)
                      · rcases Nat.lt_or_ge x 1528 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676016, rfl⟩ : 2 ∣ 1352032) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450677, rfl⟩ : 3 ∣ 1352031) (by norm_num)
                    · rcases Nat.lt_or_ge x 1531 with u9 | g9
                      · rcases Nat.lt_or_ge x 1530 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676015, rfl⟩ : 2 ∣ 1352030) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193147, rfl⟩ : 7 ∣ 1352029) (by norm_num)
                      · rcases Nat.lt_or_ge x 1532 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676014, rfl⟩ : 2 ∣ 1352028) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451697, rfl⟩ : 3 ∣ 1355091) (by norm_num)
              · rcases Nat.lt_or_ge x 1546 with u6 | g6
                · rcases Nat.lt_or_ge x 1539 with u7 | g7
                  · rcases Nat.lt_or_ge x 1536 with u8 | g8
                    · rcases Nat.lt_or_ge x 1534 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676013, rfl⟩ : 2 ∣ 1352026) (by norm_num)
                      · rcases Nat.lt_or_ge x 1535 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450675, rfl⟩ : 3 ∣ 1352025) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676012, rfl⟩ : 2 ∣ 1352024) (by norm_num)
                    · rcases Nat.lt_or_ge x 1537 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 5 h.2 (⟨271019, rfl⟩ : 5 ∣ 1355095) (by norm_num)
                      · rcases Nat.lt_or_ge x 1538 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676011, rfl⟩ : 2 ∣ 1352022) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451699, rfl⟩ : 3 ∣ 1355097) (by norm_num)
                  · rcases Nat.lt_or_ge x 1542 with u8 | g8
                    · rcases Nat.lt_or_ge x 1540 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676010, rfl⟩ : 2 ∣ 1352020) (by norm_num)
                      · rcases Nat.lt_or_ge x 1541 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450673, rfl⟩ : 3 ∣ 1352019) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676009, rfl⟩ : 2 ∣ 1352018) (by norm_num)
                    · rcases Nat.lt_or_ge x 1544 with u9 | g9
                      · rcases Nat.lt_or_ge x 1543 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123191, rfl⟩ : 11 ∣ 1355101) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676008, rfl⟩ : 2 ∣ 1352016) (by norm_num)
                      · rcases Nat.lt_or_ge x 1545 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451701, rfl⟩ : 3 ∣ 1355103) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676007, rfl⟩ : 2 ∣ 1352014) (by norm_num)
                · rcases Nat.lt_or_ge x 1553 with u7 | g7
                  · rcases Nat.lt_or_ge x 1549 with u8 | g8
                    · rcases Nat.lt_or_ge x 1547 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450671, rfl⟩ : 3 ∣ 1352013) (by norm_num)
                      · rcases Nat.lt_or_ge x 1548 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676006, rfl⟩ : 2 ∣ 1352012) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 13 h.2 (⟨104239, rfl⟩ : 13 ∣ 1355107) (by norm_num)
                    · rcases Nat.lt_or_ge x 1551 with u9 | g9
                      · rcases Nat.lt_or_ge x 1550 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676005, rfl⟩ : 2 ∣ 1352010) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451703, rfl⟩ : 3 ∣ 1355109) (by norm_num)
                      · rcases Nat.lt_or_ge x 1552 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676004, rfl⟩ : 2 ∣ 1352008) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450669, rfl⟩ : 3 ∣ 1352007) (by norm_num)
                  · rcases Nat.lt_or_ge x 1556 with u8 | g8
                    · rcases Nat.lt_or_ge x 1554 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨676003, rfl⟩ : 2 ∣ 1352006) (by norm_num)
                      · rcases Nat.lt_or_ge x 1555 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270401, rfl⟩ : 5 ∣ 1352005) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676002, rfl⟩ : 2 ∣ 1352004) (by norm_num)
                    · rcases Nat.lt_or_ge x 1558 with u9 | g9
                      · rcases Nat.lt_or_ge x 1557 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451705, rfl⟩ : 3 ∣ 1355115) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676001, rfl⟩ : 2 ∣ 1352002) (by norm_num)
                      · rcases Nat.lt_or_ge x 1559 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450667, rfl⟩ : 3 ∣ 1352001) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨676000, rfl⟩ : 2 ∣ 1352000) (by norm_num)
            · rcases Nat.lt_or_ge x 1587 with u5 | g5
              · rcases Nat.lt_or_ge x 1573 with u6 | g6
                · rcases Nat.lt_or_ge x 1566 with u7 | g7
                  · rcases Nat.lt_or_ge x 1563 with u8 | g8
                    · rcases Nat.lt_or_ge x 1561 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 11 h.1 (⟨122909, rfl⟩ : 11 ∣ 1351999) (by norm_num)
                      · rcases Nat.lt_or_ge x 1562 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675999, rfl⟩ : 2 ∣ 1351998) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451707, rfl⟩ : 3 ∣ 1355121) (by norm_num)
                    · rcases Nat.lt_or_ge x 1564 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675998, rfl⟩ : 2 ∣ 1351996) (by norm_num)
                      · rcases Nat.lt_or_ge x 1565 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450665, rfl⟩ : 3 ∣ 1351995) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675997, rfl⟩ : 2 ∣ 1351994) (by norm_num)
                  · rcases Nat.lt_or_ge x 1569 with u8 | g8
                    · rcases Nat.lt_or_ge x 1567 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.2 (⟨271025, rfl⟩ : 5 ∣ 1355125) (by norm_num)
                      · rcases Nat.lt_or_ge x 1568 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675996, rfl⟩ : 2 ∣ 1351992) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451709, rfl⟩ : 3 ∣ 1355127) (by norm_num)
                    · rcases Nat.lt_or_ge x 1571 with u9 | g9
                      · rcases Nat.lt_or_ge x 1570 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675995, rfl⟩ : 2 ∣ 1351990) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450663, rfl⟩ : 3 ∣ 1351989) (by norm_num)
                      · rcases Nat.lt_or_ge x 1572 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675994, rfl⟩ : 2 ∣ 1351988) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 7 h.1 (⟨193141, rfl⟩ : 7 ∣ 1351987) (by norm_num)
                · rcases Nat.lt_or_ge x 1580 with u7 | g7
                  · rcases Nat.lt_or_ge x 1576 with u8 | g8
                    · rcases Nat.lt_or_ge x 1574 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675993, rfl⟩ : 2 ∣ 1351986) (by norm_num)
                      · rcases Nat.lt_or_ge x 1575 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451711, rfl⟩ : 3 ∣ 1355133) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675992, rfl⟩ : 2 ∣ 1351984) (by norm_num)
                    · rcases Nat.lt_or_ge x 1578 with u9 | g9
                      · rcases Nat.lt_or_ge x 1577 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450661, rfl⟩ : 3 ∣ 1351983) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675991, rfl⟩ : 2 ∣ 1351982) (by norm_num)
                      · rcases Nat.lt_or_ge x 1579 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193591, rfl⟩ : 7 ∣ 1355137) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675990, rfl⟩ : 2 ∣ 1351980) (by norm_num)
                  · rcases Nat.lt_or_ge x 1583 with u8 | g8
                    · rcases Nat.lt_or_ge x 1581 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451713, rfl⟩ : 3 ∣ 1355139) (by norm_num)
                      · rcases Nat.lt_or_ge x 1582 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675989, rfl⟩ : 2 ∣ 1351978) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450659, rfl⟩ : 3 ∣ 1351977) (by norm_num)
                    · rcases Nat.lt_or_ge x 1585 with u9 | g9
                      · rcases Nat.lt_or_ge x 1584 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675988, rfl⟩ : 2 ∣ 1351976) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270395, rfl⟩ : 5 ∣ 1351975) (by norm_num)
                      · rcases Nat.lt_or_ge x 1586 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675987, rfl⟩ : 2 ∣ 1351974) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451715, rfl⟩ : 3 ∣ 1355145) (by norm_num)
              · rcases Nat.lt_or_ge x 1600 with u6 | g6
                · rcases Nat.lt_or_ge x 1593 with u7 | g7
                  · rcases Nat.lt_or_ge x 1590 with u8 | g8
                    · rcases Nat.lt_or_ge x 1588 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675986, rfl⟩ : 2 ∣ 1351972) (by norm_num)
                      · rcases Nat.lt_or_ge x 1589 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450657, rfl⟩ : 3 ∣ 1351971) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675985, rfl⟩ : 2 ∣ 1351970) (by norm_num)
                    · rcases Nat.lt_or_ge x 1591 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 251 h.2 (⟨5399, rfl⟩ : 251 ∣ 1355149) (by norm_num)
                      · rcases Nat.lt_or_ge x 1592 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675984, rfl⟩ : 2 ∣ 1351968) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451717, rfl⟩ : 3 ∣ 1355151) (by norm_num)
                  · rcases Nat.lt_or_ge x 1596 with u8 | g8
                    · rcases Nat.lt_or_ge x 1594 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675983, rfl⟩ : 2 ∣ 1351966) (by norm_num)
                      · rcases Nat.lt_or_ge x 1595 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450655, rfl⟩ : 3 ∣ 1351965) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675982, rfl⟩ : 2 ∣ 1351964) (by norm_num)
                    · rcases Nat.lt_or_ge x 1598 with u9 | g9
                      · rcases Nat.lt_or_ge x 1597 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.2 (⟨271031, rfl⟩ : 5 ∣ 1355155) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675981, rfl⟩ : 2 ∣ 1351962) (by norm_num)
                      · rcases Nat.lt_or_ge x 1599 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451719, rfl⟩ : 3 ∣ 1355157) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675980, rfl⟩ : 2 ∣ 1351960) (by norm_num)
                · rcases Nat.lt_or_ge x 1607 with u7 | g7
                  · rcases Nat.lt_or_ge x 1603 with u8 | g8
                    · rcases Nat.lt_or_ge x 1601 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450653, rfl⟩ : 3 ∣ 1351959) (by norm_num)
                      · rcases Nat.lt_or_ge x 1602 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675979, rfl⟩ : 2 ∣ 1351958) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 257 h.2 (⟨5273, rfl⟩ : 257 ∣ 1355161) (by norm_num)
                    · rcases Nat.lt_or_ge x 1605 with u9 | g9
                      · rcases Nat.lt_or_ge x 1604 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675978, rfl⟩ : 2 ∣ 1351956) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451721, rfl⟩ : 3 ∣ 1355163) (by norm_num)
                      · rcases Nat.lt_or_ge x 1606 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675977, rfl⟩ : 2 ∣ 1351954) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450651, rfl⟩ : 3 ∣ 1351953) (by norm_num)
                  · rcases Nat.lt_or_ge x 1610 with u8 | g8
                    · rcases Nat.lt_or_ge x 1608 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675976, rfl⟩ : 2 ∣ 1351952) (by norm_num)
                      · rcases Nat.lt_or_ge x 1609 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 11 h.2 (⟨123197, rfl⟩ : 11 ∣ 1355167) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675975, rfl⟩ : 2 ∣ 1351950) (by norm_num)
                    · rcases Nat.lt_or_ge x 1612 with u9 | g9
                      · rcases Nat.lt_or_ge x 1611 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451723, rfl⟩ : 3 ∣ 1355169) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675974, rfl⟩ : 2 ∣ 1351948) (by norm_num)
                      · rcases Nat.lt_or_ge x 1613 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450649, rfl⟩ : 3 ∣ 1351947) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u3) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675973, rfl⟩ : 2 ∣ 1351946) (by norm_num)
          · rcases Nat.lt_or_ge x 1668 with u4 | g4
            · rcases Nat.lt_or_ge x 1641 with u5 | g5
              · rcases Nat.lt_or_ge x 1627 with u6 | g6
                · rcases Nat.lt_or_ge x 1620 with u7 | g7
                  · rcases Nat.lt_or_ge x 1617 with u8 | g8
                    · rcases Nat.lt_or_ge x 1615 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g3 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270389, rfl⟩ : 5 ∣ 1351945) (by norm_num)
                      · rcases Nat.lt_or_ge x 1616 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675972, rfl⟩ : 2 ∣ 1351944) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451725, rfl⟩ : 3 ∣ 1355175) (by norm_num)
                    · rcases Nat.lt_or_ge x 1618 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675971, rfl⟩ : 2 ∣ 1351942) (by norm_num)
                      · rcases Nat.lt_or_ge x 1619 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450647, rfl⟩ : 3 ∣ 1351941) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675970, rfl⟩ : 2 ∣ 1351940) (by norm_num)
                  · rcases Nat.lt_or_ge x 1623 with u8 | g8
                    · rcases Nat.lt_or_ge x 1621 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 7 h.2 (⟨193597, rfl⟩ : 7 ∣ 1355179) (by norm_num)
                      · rcases Nat.lt_or_ge x 1622 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675969, rfl⟩ : 2 ∣ 1351938) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451727, rfl⟩ : 3 ∣ 1355181) (by norm_num)
                    · rcases Nat.lt_or_ge x 1625 with u9 | g9
                      · rcases Nat.lt_or_ge x 1624 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675968, rfl⟩ : 2 ∣ 1351936) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450645, rfl⟩ : 3 ∣ 1351935) (by norm_num)
                      · rcases Nat.lt_or_ge x 1626 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675967, rfl⟩ : 2 ∣ 1351934) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨271037, rfl⟩ : 5 ∣ 1355185) (by norm_num)
                · rcases Nat.lt_or_ge x 1634 with u7 | g7
                  · rcases Nat.lt_or_ge x 1630 with u8 | g8
                    · rcases Nat.lt_or_ge x 1628 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675966, rfl⟩ : 2 ∣ 1351932) (by norm_num)
                      · rcases Nat.lt_or_ge x 1629 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451729, rfl⟩ : 3 ∣ 1355187) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675965, rfl⟩ : 2 ∣ 1351930) (by norm_num)
                    · rcases Nat.lt_or_ge x 1632 with u9 | g9
                      · rcases Nat.lt_or_ge x 1631 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450643, rfl⟩ : 3 ∣ 1351929) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675964, rfl⟩ : 2 ∣ 1351928) (by norm_num)
                      · rcases Nat.lt_or_ge x 1633 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 79 h.1 (⟨17113, rfl⟩ : 79 ∣ 1351927) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675963, rfl⟩ : 2 ∣ 1351926) (by norm_num)
                  · rcases Nat.lt_or_ge x 1637 with u8 | g8
                    · rcases Nat.lt_or_ge x 1635 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451731, rfl⟩ : 3 ∣ 1355193) (by norm_num)
                      · rcases Nat.lt_or_ge x 1636 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675962, rfl⟩ : 2 ∣ 1351924) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450641, rfl⟩ : 3 ∣ 1351923) (by norm_num)
                    · rcases Nat.lt_or_ge x 1639 with u9 | g9
                      · rcases Nat.lt_or_ge x 1638 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675961, rfl⟩ : 2 ∣ 1351922) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 109 h.2 (⟨12433, rfl⟩ : 109 ∣ 1355197) (by norm_num)
                      · rcases Nat.lt_or_ge x 1640 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675960, rfl⟩ : 2 ∣ 1351920) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451733, rfl⟩ : 3 ∣ 1355199) (by norm_num)
              · rcases Nat.lt_or_ge x 1654 with u6 | g6
                · rcases Nat.lt_or_ge x 1647 with u7 | g7
                  · rcases Nat.lt_or_ge x 1644 with u8 | g8
                    · rcases Nat.lt_or_ge x 1642 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675959, rfl⟩ : 2 ∣ 1351918) (by norm_num)
                      · rcases Nat.lt_or_ge x 1643 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450639, rfl⟩ : 3 ∣ 1351917) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675958, rfl⟩ : 2 ∣ 1351916) (by norm_num)
                    · rcases Nat.lt_or_ge x 1645 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270383, rfl⟩ : 5 ∣ 1351915) (by norm_num)
                      · rcases Nat.lt_or_ge x 1646 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675957, rfl⟩ : 2 ∣ 1351914) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451735, rfl⟩ : 3 ∣ 1355205) (by norm_num)
                  · rcases Nat.lt_or_ge x 1650 with u8 | g8
                    · rcases Nat.lt_or_ge x 1648 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675956, rfl⟩ : 2 ∣ 1351912) (by norm_num)
                      · rcases Nat.lt_or_ge x 1649 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450637, rfl⟩ : 3 ∣ 1351911) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675955, rfl⟩ : 2 ∣ 1351910) (by norm_num)
                    · rcases Nat.lt_or_ge x 1652 with u9 | g9
                      · rcases Nat.lt_or_ge x 1651 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 13 h.1 (⟨103993, rfl⟩ : 13 ∣ 1351909) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675954, rfl⟩ : 2 ∣ 1351908) (by norm_num)
                      · rcases Nat.lt_or_ge x 1653 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451737, rfl⟩ : 3 ∣ 1355211) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675953, rfl⟩ : 2 ∣ 1351906) (by norm_num)
                · rcases Nat.lt_or_ge x 1661 with u7 | g7
                  · rcases Nat.lt_or_ge x 1657 with u8 | g8
                    · rcases Nat.lt_or_ge x 1655 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450635, rfl⟩ : 3 ∣ 1351905) (by norm_num)
                      · rcases Nat.lt_or_ge x 1656 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675952, rfl⟩ : 2 ∣ 1351904) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 5 h.2 (⟨271043, rfl⟩ : 5 ∣ 1355215) (by norm_num)
                    · rcases Nat.lt_or_ge x 1659 with u9 | g9
                      · rcases Nat.lt_or_ge x 1658 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675951, rfl⟩ : 2 ∣ 1351902) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451739, rfl⟩ : 3 ∣ 1355217) (by norm_num)
                      · rcases Nat.lt_or_ge x 1660 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675950, rfl⟩ : 2 ∣ 1351900) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450633, rfl⟩ : 3 ∣ 1351899) (by norm_num)
                  · rcases Nat.lt_or_ge x 1664 with u8 | g8
                    · rcases Nat.lt_or_ge x 1662 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675949, rfl⟩ : 2 ∣ 1351898) (by norm_num)
                      · rcases Nat.lt_or_ge x 1663 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 7 h.2 (⟨193603, rfl⟩ : 7 ∣ 1355221) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675948, rfl⟩ : 2 ∣ 1351896) (by norm_num)
                    · rcases Nat.lt_or_ge x 1666 with u9 | g9
                      · rcases Nat.lt_or_ge x 1665 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451741, rfl⟩ : 3 ∣ 1355223) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675947, rfl⟩ : 2 ∣ 1351894) (by norm_num)
                      · rcases Nat.lt_or_ge x 1667 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450631, rfl⟩ : 3 ∣ 1351893) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u4) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675946, rfl⟩ : 2 ∣ 1351892) (by norm_num)
            · rcases Nat.lt_or_ge x 1695 with u5 | g5
              · rcases Nat.lt_or_ge x 1681 with u6 | g6
                · rcases Nat.lt_or_ge x 1674 with u7 | g7
                  · rcases Nat.lt_or_ge x 1671 with u8 | g8
                    · rcases Nat.lt_or_ge x 1669 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g4 with rfl
                        exact fun h => aux _ 17 h.1 (⟨79523, rfl⟩ : 17 ∣ 1351891) (by norm_num)
                      · rcases Nat.lt_or_ge x 1670 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675945, rfl⟩ : 2 ∣ 1351890) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451743, rfl⟩ : 3 ∣ 1355229) (by norm_num)
                    · rcases Nat.lt_or_ge x 1672 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675944, rfl⟩ : 2 ∣ 1351888) (by norm_num)
                      · rcases Nat.lt_or_ge x 1673 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450629, rfl⟩ : 3 ∣ 1351887) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675943, rfl⟩ : 2 ∣ 1351886) (by norm_num)
                  · rcases Nat.lt_or_ge x 1677 with u8 | g8
                    · rcases Nat.lt_or_ge x 1675 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 5 h.1 (⟨270377, rfl⟩ : 5 ∣ 1351885) (by norm_num)
                      · rcases Nat.lt_or_ge x 1676 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675942, rfl⟩ : 2 ∣ 1351884) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451745, rfl⟩ : 3 ∣ 1355235) (by norm_num)
                    · rcases Nat.lt_or_ge x 1679 with u9 | g9
                      · rcases Nat.lt_or_ge x 1678 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675941, rfl⟩ : 2 ∣ 1351882) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450627, rfl⟩ : 3 ∣ 1351881) (by norm_num)
                      · rcases Nat.lt_or_ge x 1680 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675940, rfl⟩ : 2 ∣ 1351880) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 31 h.1 (⟨43609, rfl⟩ : 31 ∣ 1351879) (by norm_num)
                · rcases Nat.lt_or_ge x 1688 with u7 | g7
                  · rcases Nat.lt_or_ge x 1684 with u8 | g8
                    · rcases Nat.lt_or_ge x 1682 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675939, rfl⟩ : 2 ∣ 1351878) (by norm_num)
                      · rcases Nat.lt_or_ge x 1683 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451747, rfl⟩ : 3 ∣ 1355241) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675938, rfl⟩ : 2 ∣ 1351876) (by norm_num)
                    · rcases Nat.lt_or_ge x 1686 with u9 | g9
                      · rcases Nat.lt_or_ge x 1685 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450625, rfl⟩ : 3 ∣ 1351875) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675937, rfl⟩ : 2 ∣ 1351874) (by norm_num)
                      · rcases Nat.lt_or_ge x 1687 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨271049, rfl⟩ : 5 ∣ 1355245) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675936, rfl⟩ : 2 ∣ 1351872) (by norm_num)
                  · rcases Nat.lt_or_ge x 1691 with u8 | g8
                    · rcases Nat.lt_or_ge x 1689 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 3 h.2 (⟨451749, rfl⟩ : 3 ∣ 1355247) (by norm_num)
                      · rcases Nat.lt_or_ge x 1690 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675935, rfl⟩ : 2 ∣ 1351870) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450623, rfl⟩ : 3 ∣ 1351869) (by norm_num)
                    · rcases Nat.lt_or_ge x 1693 with u9 | g9
                      · rcases Nat.lt_or_ge x 1692 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675934, rfl⟩ : 2 ∣ 1351868) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 11 h.1 (⟨122897, rfl⟩ : 11 ∣ 1351867) (by norm_num)
                      · rcases Nat.lt_or_ge x 1694 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675933, rfl⟩ : 2 ∣ 1351866) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u5) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451751, rfl⟩ : 3 ∣ 1355253) (by norm_num)
              · rcases Nat.lt_or_ge x 1708 with u6 | g6
                · rcases Nat.lt_or_ge x 1701 with u7 | g7
                  · rcases Nat.lt_or_ge x 1698 with u8 | g8
                    · rcases Nat.lt_or_ge x 1696 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g5 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675932, rfl⟩ : 2 ∣ 1351864) (by norm_num)
                      · rcases Nat.lt_or_ge x 1697 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450621, rfl⟩ : 3 ∣ 1351863) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675931, rfl⟩ : 2 ∣ 1351862) (by norm_num)
                    · rcases Nat.lt_or_ge x 1699 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g8 with rfl
                        exact fun h => aux _ 7 h.1 (⟨193123, rfl⟩ : 7 ∣ 1351861) (by norm_num)
                      · rcases Nat.lt_or_ge x 1700 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675930, rfl⟩ : 2 ∣ 1351860) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451753, rfl⟩ : 3 ∣ 1355259) (by norm_num)
                  · rcases Nat.lt_or_ge x 1704 with u8 | g8
                    · rcases Nat.lt_or_ge x 1702 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675929, rfl⟩ : 2 ∣ 1351858) (by norm_num)
                      · rcases Nat.lt_or_ge x 1703 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450619, rfl⟩ : 3 ∣ 1351857) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675928, rfl⟩ : 2 ∣ 1351856) (by norm_num)
                    · rcases Nat.lt_or_ge x 1706 with u9 | g9
                      · rcases Nat.lt_or_ge x 1705 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 5 h.1 (⟨270371, rfl⟩ : 5 ∣ 1351855) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675927, rfl⟩ : 2 ∣ 1351854) (by norm_num)
                      · rcases Nat.lt_or_ge x 1707 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451755, rfl⟩ : 3 ∣ 1355265) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u6) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675926, rfl⟩ : 2 ∣ 1351852) (by norm_num)
                · rcases Nat.lt_or_ge x 1715 with u7 | g7
                  · rcases Nat.lt_or_ge x 1711 with u8 | g8
                    · rcases Nat.lt_or_ge x 1709 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g6 with rfl
                        exact fun h => aux _ 3 h.1 (⟨450617, rfl⟩ : 3 ∣ 1351851) (by norm_num)
                      · rcases Nat.lt_or_ge x 1710 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675925, rfl⟩ : 2 ∣ 1351850) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 919 h.1 (⟨1471, rfl⟩ : 919 ∣ 1351849) (by norm_num)
                    · rcases Nat.lt_or_ge x 1713 with u9 | g9
                      · rcases Nat.lt_or_ge x 1712 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675924, rfl⟩ : 2 ∣ 1351848) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451757, rfl⟩ : 3 ∣ 1355271) (by norm_num)
                      · rcases Nat.lt_or_ge x 1714 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675923, rfl⟩ : 2 ∣ 1351846) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u7) g10 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450615, rfl⟩ : 3 ∣ 1351845) (by norm_num)
                  · rcases Nat.lt_or_ge x 1718 with u8 | g8
                    · rcases Nat.lt_or_ge x 1716 with u9 | g9
                      · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g7 with rfl
                        exact fun h => aux _ 2 h.1 (⟨675922, rfl⟩ : 2 ∣ 1351844) (by norm_num)
                      · rcases Nat.lt_or_ge x 1717 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 5 h.2 (⟨271055, rfl⟩ : 5 ∣ 1355275) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u8) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675921, rfl⟩ : 2 ∣ 1351842) (by norm_num)
                    · rcases Nat.lt_or_ge x 1720 with u9 | g9
                      · rcases Nat.lt_or_ge x 1719 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g8 with rfl
                          exact fun h => aux _ 3 h.2 (⟨451759, rfl⟩ : 3 ∣ 1355277) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u9) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675920, rfl⟩ : 2 ∣ 1351840) (by norm_num)
                      · rcases Nat.lt_or_ge x 1721 with u10 | g10
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp u10) g9 with rfl
                          exact fun h => aux _ 3 h.1 (⟨450613, rfl⟩ : 3 ∣ 1351839) (by norm_num)
                        · rcases Nat.le_antisymm (Nat.lt_succ_iff.mp hx) g10 with rfl
                          exact fun h => aux _ 2 h.1 (⟨675919, rfl⟩ : 2 ∣ 1351838) (by norm_num)
  refine ⟨1722, ⟨⟨show Nat.Prime 1351837 by norm_num, show Nat.Prime 1355281 by norm_num⟩, ?_⟩, ?_⟩
  · intro b hb
    rw [Set.mem_ofPred_eq] at hb
    rcases Nat.lt_or_ge b 1722 with hlt | hge
    · exact absurd hb (key b hlt)
    · exact hge
  · norm_num
