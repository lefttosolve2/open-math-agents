import OMAReductions.R_oeis_a235682_R1

-- Step oeis-a235682.R1.H1: hypothesis H1 of reduction oeis-a235682.R1
-- Credit: @brennanmceachran
-- H1 := ∀ n : ℕ, 84 < n → n ≤ 1000 → 0 < a n

-- Finite range of Zhi-Wei Sun’s A235682, formalized by @JeremyDevs.
-- @goldjoshua81-dev identified and computationally checked this range.
namespace OMA.S_oeis_a235682

-- Finite witness certificates for 85 ≤ n ≤ 1000.
private def primeConditions (v : ℕ) : Prop :=
  v.Prime ∧ (pr v - v + 1).Prime ∧ (v * (v+1) - pr v).Prime

private theorem conditions_of_index {v q : ℕ} (hv : v.Prime) (hq : q.Prime)
    (hi : Nat.count Nat.Prime q = v-1) (hx : (q-v+1).Prime)
    (hy : (v*(v+1)-q).Prime) : primeConditions v := by
  have he : pr v = q := by
    unfold pr
    rw [← hi]
    exact Nat.nth_count hq
  unfold primeConditions
  rw [he]
  exact ⟨hv,hx,hy⟩

private theorem from_witness {n k m u v : ℕ} (h : k + m = n ∧ 0 < k ∧ 2 < m)
    (hu : k.totient = u) (hv : m.totient = v)
    (hp : primeConditions (u+v/2+1)) : 0 < a n := by
  classical
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
    intro t ht
    obtain ⟨i,j⟩ := t
    have hij : i+j=n := ht.1
    exact ⟨by change i ≤ n; omega, by change j ≤ n; omega⟩
  apply (Set.ncard_pos hf).mpr
  refine ⟨(k,m), h.1,h.2.1,h.2.2, ?_⟩
  change primeConditions (p k m)
  simpa only [p,hu,hv] using hp

private theorem phi_1 : Nat.totient 1 = 1 := Nat.totient_one
private theorem phi_2 : Nat.totient 2 = 1 := Nat.totient_prime (by norm_num : Nat.Prime 2)
private theorem phi_3 : Nat.totient 3 = 2 := Nat.totient_prime (by norm_num : Nat.Prime 3)
private theorem phi_4 : Nat.totient 4 = 2 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 1
private theorem phi_5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num : Nat.Prime 5)
private theorem phi_6 : Nat.totient 6 = 2 := by
  change Nat.totient (2 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 3), phi_2, phi_3]
private theorem phi_7 : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num : Nat.Prime 7)
private theorem phi_8 : Nat.totient 8 = 4 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 2
private theorem phi_9 : Nat.totient 9 = 6 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 1
private theorem phi_10 : Nat.totient 10 = 4 := by
  change Nat.totient (2 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 5), phi_2, phi_5]
private theorem phi_11 : Nat.totient 11 = 10 := Nat.totient_prime (by norm_num : Nat.Prime 11)
private theorem phi_12 : Nat.totient 12 = 4 := by
  change Nat.totient (4 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 3), phi_4, phi_3]
private theorem phi_13 : Nat.totient 13 = 12 := Nat.totient_prime (by norm_num : Nat.Prime 13)
private theorem phi_14 : Nat.totient 14 = 6 := by
  change Nat.totient (2 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 7), phi_2, phi_7]
private theorem phi_15 : Nat.totient 15 = 8 := by
  change Nat.totient (3 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 5), phi_3, phi_5]
private theorem phi_16 : Nat.totient 16 = 8 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 3
private theorem phi_17 : Nat.totient 17 = 16 := Nat.totient_prime (by norm_num : Nat.Prime 17)
private theorem phi_18 : Nat.totient 18 = 6 := by
  change Nat.totient (2 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 9), phi_2, phi_9]
private theorem phi_19 : Nat.totient 19 = 18 := Nat.totient_prime (by norm_num : Nat.Prime 19)
private theorem phi_20 : Nat.totient 20 = 8 := by
  change Nat.totient (4 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 5), phi_4, phi_5]
private theorem phi_21 : Nat.totient 21 = 12 := by
  change Nat.totient (3 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 7), phi_3, phi_7]
private theorem phi_22 : Nat.totient 22 = 10 := by
  change Nat.totient (2 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 11), phi_2, phi_11]
private theorem phi_23 : Nat.totient 23 = 22 := Nat.totient_prime (by norm_num : Nat.Prime 23)
private theorem phi_24 : Nat.totient 24 = 8 := by
  change Nat.totient (8 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 3), phi_8, phi_3]
private theorem phi_25 : Nat.totient 25 = 20 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 5) 1
private theorem phi_26 : Nat.totient 26 = 12 := by
  change Nat.totient (2 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 13), phi_2, phi_13]
private theorem phi_27 : Nat.totient 27 = 18 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 2
private theorem phi_28 : Nat.totient 28 = 12 := by
  change Nat.totient (4 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 7), phi_4, phi_7]
private theorem phi_29 : Nat.totient 29 = 28 := Nat.totient_prime (by norm_num : Nat.Prime 29)
private theorem phi_30 : Nat.totient 30 = 8 := by
  change Nat.totient (2 * 15) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 15), phi_2, phi_15]
private theorem phi_31 : Nat.totient 31 = 30 := Nat.totient_prime (by norm_num : Nat.Prime 31)
private theorem phi_32 : Nat.totient 32 = 16 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 4
private theorem phi_33 : Nat.totient 33 = 20 := by
  change Nat.totient (3 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 11), phi_3, phi_11]
private theorem phi_34 : Nat.totient 34 = 16 := by
  change Nat.totient (2 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 17), phi_2, phi_17]
private theorem phi_35 : Nat.totient 35 = 24 := by
  change Nat.totient (5 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 7), phi_5, phi_7]
private theorem phi_36 : Nat.totient 36 = 12 := by
  change Nat.totient (4 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 9), phi_4, phi_9]
private theorem phi_37 : Nat.totient 37 = 36 := Nat.totient_prime (by norm_num : Nat.Prime 37)
private theorem phi_38 : Nat.totient 38 = 18 := by
  change Nat.totient (2 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 19), phi_2, phi_19]
private theorem phi_39 : Nat.totient 39 = 24 := by
  change Nat.totient (3 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 13), phi_3, phi_13]
private theorem phi_40 : Nat.totient 40 = 16 := by
  change Nat.totient (8 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 5), phi_8, phi_5]
private theorem phi_41 : Nat.totient 41 = 40 := Nat.totient_prime (by norm_num : Nat.Prime 41)
private theorem phi_42 : Nat.totient 42 = 12 := by
  change Nat.totient (2 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 21), phi_2, phi_21]
private theorem phi_43 : Nat.totient 43 = 42 := Nat.totient_prime (by norm_num : Nat.Prime 43)
private theorem phi_44 : Nat.totient 44 = 20 := by
  change Nat.totient (4 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 11), phi_4, phi_11]
private theorem phi_45 : Nat.totient 45 = 24 := by
  change Nat.totient (9 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 5), phi_9, phi_5]
private theorem phi_46 : Nat.totient 46 = 22 := by
  change Nat.totient (2 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 23), phi_2, phi_23]
private theorem phi_47 : Nat.totient 47 = 46 := Nat.totient_prime (by norm_num : Nat.Prime 47)
private theorem phi_48 : Nat.totient 48 = 16 := by
  change Nat.totient (16 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 3), phi_16, phi_3]
private theorem phi_49 : Nat.totient 49 = 42 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 7) 1
private theorem phi_50 : Nat.totient 50 = 20 := by
  change Nat.totient (2 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 25), phi_2, phi_25]
private theorem phi_51 : Nat.totient 51 = 32 := by
  change Nat.totient (3 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 17), phi_3, phi_17]
private theorem phi_52 : Nat.totient 52 = 24 := by
  change Nat.totient (4 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 13), phi_4, phi_13]
private theorem phi_53 : Nat.totient 53 = 52 := Nat.totient_prime (by norm_num : Nat.Prime 53)
private theorem phi_54 : Nat.totient 54 = 18 := by
  change Nat.totient (2 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 27), phi_2, phi_27]
private theorem phi_55 : Nat.totient 55 = 40 := by
  change Nat.totient (5 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 11), phi_5, phi_11]
private theorem phi_56 : Nat.totient 56 = 24 := by
  change Nat.totient (8 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 7), phi_8, phi_7]
private theorem phi_57 : Nat.totient 57 = 36 := by
  change Nat.totient (3 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 19), phi_3, phi_19]
private theorem phi_58 : Nat.totient 58 = 28 := by
  change Nat.totient (2 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 29), phi_2, phi_29]
private theorem phi_59 : Nat.totient 59 = 58 := Nat.totient_prime (by norm_num : Nat.Prime 59)
private theorem phi_60 : Nat.totient 60 = 16 := by
  change Nat.totient (4 * 15) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 15), phi_4, phi_15]
private theorem phi_61 : Nat.totient 61 = 60 := Nat.totient_prime (by norm_num : Nat.Prime 61)
private theorem phi_62 : Nat.totient 62 = 30 := by
  change Nat.totient (2 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 31), phi_2, phi_31]
private theorem phi_63 : Nat.totient 63 = 36 := by
  change Nat.totient (9 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 7), phi_9, phi_7]
private theorem phi_64 : Nat.totient 64 = 32 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 5
private theorem phi_65 : Nat.totient 65 = 48 := by
  change Nat.totient (5 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 13), phi_5, phi_13]
private theorem phi_66 : Nat.totient 66 = 20 := by
  change Nat.totient (2 * 33) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 33), phi_2, phi_33]
private theorem phi_67 : Nat.totient 67 = 66 := Nat.totient_prime (by norm_num : Nat.Prime 67)
private theorem phi_68 : Nat.totient 68 = 32 := by
  change Nat.totient (4 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 17), phi_4, phi_17]
private theorem phi_69 : Nat.totient 69 = 44 := by
  change Nat.totient (3 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 23), phi_3, phi_23]
private theorem phi_70 : Nat.totient 70 = 24 := by
  change Nat.totient (2 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 35), phi_2, phi_35]
private theorem phi_71 : Nat.totient 71 = 70 := Nat.totient_prime (by norm_num : Nat.Prime 71)
private theorem phi_72 : Nat.totient 72 = 24 := by
  change Nat.totient (8 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 9), phi_8, phi_9]
private theorem phi_73 : Nat.totient 73 = 72 := Nat.totient_prime (by norm_num : Nat.Prime 73)
private theorem phi_74 : Nat.totient 74 = 36 := by
  change Nat.totient (2 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 37), phi_2, phi_37]
private theorem phi_75 : Nat.totient 75 = 40 := by
  change Nat.totient (3 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 25), phi_3, phi_25]
private theorem phi_76 : Nat.totient 76 = 36 := by
  change Nat.totient (4 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 19), phi_4, phi_19]
private theorem phi_77 : Nat.totient 77 = 60 := by
  change Nat.totient (7 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 11), phi_7, phi_11]
private theorem phi_78 : Nat.totient 78 = 24 := by
  change Nat.totient (2 * 39) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 39), phi_2, phi_39]
private theorem phi_79 : Nat.totient 79 = 78 := Nat.totient_prime (by norm_num : Nat.Prime 79)
private theorem phi_80 : Nat.totient 80 = 32 := by
  change Nat.totient (16 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 5), phi_16, phi_5]
private theorem phi_81 : Nat.totient 81 = 54 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 3
private theorem phi_82 : Nat.totient 82 = 40 := by
  change Nat.totient (2 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 41), phi_2, phi_41]
private theorem phi_83 : Nat.totient 83 = 82 := Nat.totient_prime (by norm_num : Nat.Prime 83)
private theorem phi_84 : Nat.totient 84 = 24 := by
  change Nat.totient (4 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 21), phi_4, phi_21]
private theorem phi_85 : Nat.totient 85 = 64 := by
  change Nat.totient (5 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 17), phi_5, phi_17]
private theorem phi_86 : Nat.totient 86 = 42 := by
  change Nat.totient (2 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 43), phi_2, phi_43]
private theorem phi_87 : Nat.totient 87 = 56 := by
  change Nat.totient (3 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 29), phi_3, phi_29]
private theorem phi_88 : Nat.totient 88 = 40 := by
  change Nat.totient (8 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 11), phi_8, phi_11]
private theorem phi_89 : Nat.totient 89 = 88 := Nat.totient_prime (by norm_num : Nat.Prime 89)
private theorem phi_90 : Nat.totient 90 = 24 := by
  change Nat.totient (2 * 45) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 45), phi_2, phi_45]
private theorem phi_91 : Nat.totient 91 = 72 := by
  change Nat.totient (7 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 13), phi_7, phi_13]
private theorem phi_92 : Nat.totient 92 = 44 := by
  change Nat.totient (4 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 23), phi_4, phi_23]
private theorem phi_93 : Nat.totient 93 = 60 := by
  change Nat.totient (3 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 31), phi_3, phi_31]
private theorem phi_94 : Nat.totient 94 = 46 := by
  change Nat.totient (2 * 47) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 47), phi_2, phi_47]
private theorem phi_95 : Nat.totient 95 = 72 := by
  change Nat.totient (5 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 19), phi_5, phi_19]
private theorem phi_96 : Nat.totient 96 = 32 := by
  change Nat.totient (32 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 3), phi_32, phi_3]
private theorem phi_97 : Nat.totient 97 = 96 := Nat.totient_prime (by norm_num : Nat.Prime 97)
private theorem phi_99 : Nat.totient 99 = 60 := by
  change Nat.totient (9 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 11), phi_9, phi_11]
private theorem phi_100 : Nat.totient 100 = 40 := by
  change Nat.totient (4 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 25), phi_4, phi_25]
private theorem phi_101 : Nat.totient 101 = 100 := Nat.totient_prime (by norm_num : Nat.Prime 101)
private theorem phi_102 : Nat.totient 102 = 32 := by
  change Nat.totient (2 * 51) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 51), phi_2, phi_51]
private theorem phi_103 : Nat.totient 103 = 102 := Nat.totient_prime (by norm_num : Nat.Prime 103)
private theorem phi_104 : Nat.totient 104 = 48 := by
  change Nat.totient (8 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 13), phi_8, phi_13]
private theorem phi_105 : Nat.totient 105 = 48 := by
  change Nat.totient (3 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 35), phi_3, phi_35]
private theorem phi_107 : Nat.totient 107 = 106 := Nat.totient_prime (by norm_num : Nat.Prime 107)
private theorem phi_108 : Nat.totient 108 = 36 := by
  change Nat.totient (4 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 27), phi_4, phi_27]
private theorem phi_109 : Nat.totient 109 = 108 := Nat.totient_prime (by norm_num : Nat.Prime 109)
private theorem phi_110 : Nat.totient 110 = 40 := by
  change Nat.totient (2 * 55) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 55), phi_2, phi_55]
private theorem phi_111 : Nat.totient 111 = 72 := by
  change Nat.totient (3 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 37), phi_3, phi_37]
private theorem phi_113 : Nat.totient 113 = 112 := Nat.totient_prime (by norm_num : Nat.Prime 113)
private theorem phi_114 : Nat.totient 114 = 36 := by
  change Nat.totient (2 * 57) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 57), phi_2, phi_57]
private theorem phi_115 : Nat.totient 115 = 88 := by
  change Nat.totient (5 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 23), phi_5, phi_23]
private theorem phi_116 : Nat.totient 116 = 56 := by
  change Nat.totient (4 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 29), phi_4, phi_29]
private theorem phi_117 : Nat.totient 117 = 72 := by
  change Nat.totient (9 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 13), phi_9, phi_13]
private theorem phi_118 : Nat.totient 118 = 58 := by
  change Nat.totient (2 * 59) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 59), phi_2, phi_59]
private theorem phi_119 : Nat.totient 119 = 96 := by
  change Nat.totient (7 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 17), phi_7, phi_17]
private theorem phi_120 : Nat.totient 120 = 32 := by
  change Nat.totient (8 * 15) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 15), phi_8, phi_15]
private theorem phi_121 : Nat.totient 121 = 110 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 11) 1
private theorem phi_122 : Nat.totient 122 = 60 := by
  change Nat.totient (2 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 61), phi_2, phi_61]
private theorem phi_123 : Nat.totient 123 = 80 := by
  change Nat.totient (3 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 41), phi_3, phi_41]
private theorem phi_124 : Nat.totient 124 = 60 := by
  change Nat.totient (4 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 31), phi_4, phi_31]
private theorem phi_125 : Nat.totient 125 = 100 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 5) 2
private theorem phi_126 : Nat.totient 126 = 36 := by
  change Nat.totient (2 * 63) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 63), phi_2, phi_63]
private theorem phi_127 : Nat.totient 127 = 126 := Nat.totient_prime (by norm_num : Nat.Prime 127)
private theorem phi_128 : Nat.totient 128 = 64 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 6
private theorem phi_129 : Nat.totient 129 = 84 := by
  change Nat.totient (3 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 43), phi_3, phi_43]
private theorem phi_130 : Nat.totient 130 = 48 := by
  change Nat.totient (2 * 65) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 65), phi_2, phi_65]
private theorem phi_131 : Nat.totient 131 = 130 := Nat.totient_prime (by norm_num : Nat.Prime 131)
private theorem phi_132 : Nat.totient 132 = 40 := by
  change Nat.totient (4 * 33) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 33), phi_4, phi_33]
private theorem phi_133 : Nat.totient 133 = 108 := by
  change Nat.totient (7 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 19), phi_7, phi_19]
private theorem phi_134 : Nat.totient 134 = 66 := by
  change Nat.totient (2 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 67), phi_2, phi_67]
private theorem phi_135 : Nat.totient 135 = 72 := by
  change Nat.totient (27 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 5), phi_27, phi_5]
private theorem phi_136 : Nat.totient 136 = 64 := by
  change Nat.totient (8 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 17), phi_8, phi_17]
private theorem phi_137 : Nat.totient 137 = 136 := Nat.totient_prime (by norm_num : Nat.Prime 137)
private theorem phi_139 : Nat.totient 139 = 138 := Nat.totient_prime (by norm_num : Nat.Prime 139)
private theorem phi_140 : Nat.totient 140 = 48 := by
  change Nat.totient (4 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 35), phi_4, phi_35]
private theorem phi_141 : Nat.totient 141 = 92 := by
  change Nat.totient (3 * 47) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 47), phi_3, phi_47]
private theorem phi_142 : Nat.totient 142 = 70 := by
  change Nat.totient (2 * 71) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 71), phi_2, phi_71]
private theorem phi_143 : Nat.totient 143 = 120 := by
  change Nat.totient (11 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 13), phi_11, phi_13]
private theorem phi_144 : Nat.totient 144 = 48 := by
  change Nat.totient (16 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 9), phi_16, phi_9]
private theorem phi_145 : Nat.totient 145 = 112 := by
  change Nat.totient (5 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 29), phi_5, phi_29]
private theorem phi_146 : Nat.totient 146 = 72 := by
  change Nat.totient (2 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 73), phi_2, phi_73]
private theorem phi_147 : Nat.totient 147 = 84 := by
  change Nat.totient (3 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 49), phi_3, phi_49]
private theorem phi_148 : Nat.totient 148 = 72 := by
  change Nat.totient (4 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 37), phi_4, phi_37]
private theorem phi_150 : Nat.totient 150 = 40 := by
  change Nat.totient (2 * 75) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 75), phi_2, phi_75]
private theorem phi_151 : Nat.totient 151 = 150 := Nat.totient_prime (by norm_num : Nat.Prime 151)
private theorem phi_152 : Nat.totient 152 = 72 := by
  change Nat.totient (8 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 19), phi_8, phi_19]
private theorem phi_153 : Nat.totient 153 = 96 := by
  change Nat.totient (9 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 17), phi_9, phi_17]
private theorem phi_154 : Nat.totient 154 = 60 := by
  change Nat.totient (2 * 77) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 77), phi_2, phi_77]
private theorem phi_155 : Nat.totient 155 = 120 := by
  change Nat.totient (5 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 31), phi_5, phi_31]
private theorem phi_156 : Nat.totient 156 = 48 := by
  change Nat.totient (4 * 39) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 39), phi_4, phi_39]
private theorem phi_157 : Nat.totient 157 = 156 := Nat.totient_prime (by norm_num : Nat.Prime 157)
private theorem phi_158 : Nat.totient 158 = 78 := by
  change Nat.totient (2 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 79), phi_2, phi_79]
private theorem phi_159 : Nat.totient 159 = 104 := by
  change Nat.totient (3 * 53) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 53), phi_3, phi_53]
private theorem phi_160 : Nat.totient 160 = 64 := by
  change Nat.totient (32 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 5), phi_32, phi_5]
private theorem phi_161 : Nat.totient 161 = 132 := by
  change Nat.totient (7 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 23), phi_7, phi_23]
private theorem phi_162 : Nat.totient 162 = 54 := by
  change Nat.totient (2 * 81) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 81), phi_2, phi_81]
private theorem phi_163 : Nat.totient 163 = 162 := Nat.totient_prime (by norm_num : Nat.Prime 163)
private theorem phi_164 : Nat.totient 164 = 80 := by
  change Nat.totient (4 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 41), phi_4, phi_41]
private theorem phi_165 : Nat.totient 165 = 80 := by
  change Nat.totient (3 * 55) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 55), phi_3, phi_55]
private theorem phi_167 : Nat.totient 167 = 166 := Nat.totient_prime (by norm_num : Nat.Prime 167)
private theorem phi_168 : Nat.totient 168 = 48 := by
  change Nat.totient (8 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 21), phi_8, phi_21]
private theorem phi_169 : Nat.totient 169 = 156 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 13) 1
private theorem phi_170 : Nat.totient 170 = 64 := by
  change Nat.totient (2 * 85) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 85), phi_2, phi_85]
private theorem phi_171 : Nat.totient 171 = 108 := by
  change Nat.totient (9 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 19), phi_9, phi_19]
private theorem phi_172 : Nat.totient 172 = 84 := by
  change Nat.totient (4 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 43), phi_4, phi_43]
private theorem phi_173 : Nat.totient 173 = 172 := Nat.totient_prime (by norm_num : Nat.Prime 173)
private theorem phi_174 : Nat.totient 174 = 56 := by
  change Nat.totient (2 * 87) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 87), phi_2, phi_87]
private theorem phi_175 : Nat.totient 175 = 120 := by
  change Nat.totient (25 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 25 7), phi_25, phi_7]
private theorem phi_176 : Nat.totient 176 = 80 := by
  change Nat.totient (16 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 11), phi_16, phi_11]
private theorem phi_177 : Nat.totient 177 = 116 := by
  change Nat.totient (3 * 59) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 59), phi_3, phi_59]
private theorem phi_179 : Nat.totient 179 = 178 := Nat.totient_prime (by norm_num : Nat.Prime 179)
private theorem phi_180 : Nat.totient 180 = 48 := by
  change Nat.totient (4 * 45) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 45), phi_4, phi_45]
private theorem phi_181 : Nat.totient 181 = 180 := Nat.totient_prime (by norm_num : Nat.Prime 181)
private theorem phi_182 : Nat.totient 182 = 72 := by
  change Nat.totient (2 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 91), phi_2, phi_91]
private theorem phi_183 : Nat.totient 183 = 120 := by
  change Nat.totient (3 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 61), phi_3, phi_61]
private theorem phi_184 : Nat.totient 184 = 88 := by
  change Nat.totient (8 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 23), phi_8, phi_23]
private theorem phi_185 : Nat.totient 185 = 144 := by
  change Nat.totient (5 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 37), phi_5, phi_37]
private theorem phi_186 : Nat.totient 186 = 60 := by
  change Nat.totient (2 * 93) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 93), phi_2, phi_93]
private theorem phi_187 : Nat.totient 187 = 160 := by
  change Nat.totient (11 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 17), phi_11, phi_17]
private theorem phi_188 : Nat.totient 188 = 92 := by
  change Nat.totient (4 * 47) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 47), phi_4, phi_47]
private theorem phi_189 : Nat.totient 189 = 108 := by
  change Nat.totient (27 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 7), phi_27, phi_7]
private theorem phi_190 : Nat.totient 190 = 72 := by
  change Nat.totient (2 * 95) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 95), phi_2, phi_95]
private theorem phi_191 : Nat.totient 191 = 190 := Nat.totient_prime (by norm_num : Nat.Prime 191)
private theorem phi_192 : Nat.totient 192 = 64 := by
  change Nat.totient (64 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 64 3), phi_64, phi_3]
private theorem phi_193 : Nat.totient 193 = 192 := Nat.totient_prime (by norm_num : Nat.Prime 193)
private theorem phi_194 : Nat.totient 194 = 96 := by
  change Nat.totient (2 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 97), phi_2, phi_97]
private theorem phi_195 : Nat.totient 195 = 96 := by
  change Nat.totient (3 * 65) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 65), phi_3, phi_65]
private theorem phi_196 : Nat.totient 196 = 84 := by
  change Nat.totient (4 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 49), phi_4, phi_49]
private theorem phi_197 : Nat.totient 197 = 196 := Nat.totient_prime (by norm_num : Nat.Prime 197)
private theorem phi_198 : Nat.totient 198 = 60 := by
  change Nat.totient (2 * 99) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 99), phi_2, phi_99]
private theorem phi_199 : Nat.totient 199 = 198 := Nat.totient_prime (by norm_num : Nat.Prime 199)
private theorem phi_201 : Nat.totient 201 = 132 := by
  change Nat.totient (3 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 67), phi_3, phi_67]
private theorem phi_202 : Nat.totient 202 = 100 := by
  change Nat.totient (2 * 101) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 101), phi_2, phi_101]
private theorem phi_203 : Nat.totient 203 = 168 := by
  change Nat.totient (7 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 29), phi_7, phi_29]
private theorem phi_204 : Nat.totient 204 = 64 := by
  change Nat.totient (4 * 51) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 51), phi_4, phi_51]
private theorem phi_205 : Nat.totient 205 = 160 := by
  change Nat.totient (5 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 41), phi_5, phi_41]
private theorem phi_206 : Nat.totient 206 = 102 := by
  change Nat.totient (2 * 103) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 103), phi_2, phi_103]
private theorem phi_207 : Nat.totient 207 = 132 := by
  change Nat.totient (9 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 23), phi_9, phi_23]
private theorem phi_208 : Nat.totient 208 = 96 := by
  change Nat.totient (16 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 13), phi_16, phi_13]
private theorem phi_209 : Nat.totient 209 = 180 := by
  change Nat.totient (11 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 19), phi_11, phi_19]
private theorem phi_210 : Nat.totient 210 = 48 := by
  change Nat.totient (2 * 105) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 105), phi_2, phi_105]
private theorem phi_211 : Nat.totient 211 = 210 := Nat.totient_prime (by norm_num : Nat.Prime 211)
private theorem phi_212 : Nat.totient 212 = 104 := by
  change Nat.totient (4 * 53) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 53), phi_4, phi_53]
private theorem phi_213 : Nat.totient 213 = 140 := by
  change Nat.totient (3 * 71) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 71), phi_3, phi_71]
private theorem phi_214 : Nat.totient 214 = 106 := by
  change Nat.totient (2 * 107) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 107), phi_2, phi_107]
private theorem phi_215 : Nat.totient 215 = 168 := by
  change Nat.totient (5 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 43), phi_5, phi_43]
private theorem phi_216 : Nat.totient 216 = 72 := by
  change Nat.totient (8 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 27), phi_8, phi_27]
private theorem phi_217 : Nat.totient 217 = 180 := by
  change Nat.totient (7 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 31), phi_7, phi_31]
private theorem phi_218 : Nat.totient 218 = 108 := by
  change Nat.totient (2 * 109) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 109), phi_2, phi_109]
private theorem phi_219 : Nat.totient 219 = 144 := by
  change Nat.totient (3 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 73), phi_3, phi_73]
private theorem phi_220 : Nat.totient 220 = 80 := by
  change Nat.totient (4 * 55) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 55), phi_4, phi_55]
private theorem phi_221 : Nat.totient 221 = 192 := by
  change Nat.totient (13 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 17), phi_13, phi_17]
private theorem phi_222 : Nat.totient 222 = 72 := by
  change Nat.totient (2 * 111) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 111), phi_2, phi_111]
private theorem phi_223 : Nat.totient 223 = 222 := Nat.totient_prime (by norm_num : Nat.Prime 223)
private theorem phi_224 : Nat.totient 224 = 96 := by
  change Nat.totient (32 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 7), phi_32, phi_7]
private theorem phi_225 : Nat.totient 225 = 120 := by
  change Nat.totient (9 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 25), phi_9, phi_25]
private theorem phi_226 : Nat.totient 226 = 112 := by
  change Nat.totient (2 * 113) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 113), phi_2, phi_113]
private theorem phi_227 : Nat.totient 227 = 226 := Nat.totient_prime (by norm_num : Nat.Prime 227)
private theorem phi_228 : Nat.totient 228 = 72 := by
  change Nat.totient (4 * 57) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 57), phi_4, phi_57]
private theorem phi_229 : Nat.totient 229 = 228 := Nat.totient_prime (by norm_num : Nat.Prime 229)
private theorem phi_230 : Nat.totient 230 = 88 := by
  change Nat.totient (2 * 115) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 115), phi_2, phi_115]
private theorem phi_231 : Nat.totient 231 = 120 := by
  change Nat.totient (3 * 77) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 77), phi_3, phi_77]
private theorem phi_232 : Nat.totient 232 = 112 := by
  change Nat.totient (8 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 29), phi_8, phi_29]
private theorem phi_233 : Nat.totient 233 = 232 := Nat.totient_prime (by norm_num : Nat.Prime 233)
private theorem phi_234 : Nat.totient 234 = 72 := by
  change Nat.totient (2 * 117) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 117), phi_2, phi_117]
private theorem phi_235 : Nat.totient 235 = 184 := by
  change Nat.totient (5 * 47) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 47), phi_5, phi_47]
private theorem phi_237 : Nat.totient 237 = 156 := by
  change Nat.totient (3 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 79), phi_3, phi_79]
private theorem phi_238 : Nat.totient 238 = 96 := by
  change Nat.totient (2 * 119) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 119), phi_2, phi_119]
private theorem phi_239 : Nat.totient 239 = 238 := Nat.totient_prime (by norm_num : Nat.Prime 239)
private theorem phi_240 : Nat.totient 240 = 64 := by
  change Nat.totient (16 * 15) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 15), phi_16, phi_15]
private theorem phi_241 : Nat.totient 241 = 240 := Nat.totient_prime (by norm_num : Nat.Prime 241)
private theorem phi_242 : Nat.totient 242 = 110 := by
  change Nat.totient (2 * 121) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 121), phi_2, phi_121]
private theorem phi_243 : Nat.totient 243 = 162 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 4
private theorem phi_244 : Nat.totient 244 = 120 := by
  change Nat.totient (4 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 61), phi_4, phi_61]
private theorem phi_245 : Nat.totient 245 = 168 := by
  change Nat.totient (5 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 49), phi_5, phi_49]
private theorem phi_246 : Nat.totient 246 = 80 := by
  change Nat.totient (2 * 123) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 123), phi_2, phi_123]
private theorem phi_247 : Nat.totient 247 = 216 := by
  change Nat.totient (13 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 19), phi_13, phi_19]
private theorem phi_248 : Nat.totient 248 = 120 := by
  change Nat.totient (8 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 31), phi_8, phi_31]
private theorem phi_249 : Nat.totient 249 = 164 := by
  change Nat.totient (3 * 83) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 83), phi_3, phi_83]
private theorem phi_250 : Nat.totient 250 = 100 := by
  change Nat.totient (2 * 125) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 125), phi_2, phi_125]
private theorem phi_251 : Nat.totient 251 = 250 := Nat.totient_prime (by norm_num : Nat.Prime 251)
private theorem phi_252 : Nat.totient 252 = 72 := by
  change Nat.totient (4 * 63) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 63), phi_4, phi_63]
private theorem phi_253 : Nat.totient 253 = 220 := by
  change Nat.totient (11 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 23), phi_11, phi_23]
private theorem phi_254 : Nat.totient 254 = 126 := by
  change Nat.totient (2 * 127) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 127), phi_2, phi_127]
private theorem phi_255 : Nat.totient 255 = 128 := by
  change Nat.totient (3 * 85) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 85), phi_3, phi_85]
private theorem phi_256 : Nat.totient 256 = 128 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 7
private theorem phi_257 : Nat.totient 257 = 256 := Nat.totient_prime (by norm_num : Nat.Prime 257)
private theorem phi_258 : Nat.totient 258 = 84 := by
  change Nat.totient (2 * 129) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 129), phi_2, phi_129]
private theorem phi_259 : Nat.totient 259 = 216 := by
  change Nat.totient (7 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 37), phi_7, phi_37]
private theorem phi_260 : Nat.totient 260 = 96 := by
  change Nat.totient (4 * 65) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 65), phi_4, phi_65]
private theorem phi_261 : Nat.totient 261 = 168 := by
  change Nat.totient (9 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 29), phi_9, phi_29]
private theorem phi_262 : Nat.totient 262 = 130 := by
  change Nat.totient (2 * 131) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 131), phi_2, phi_131]
private theorem phi_263 : Nat.totient 263 = 262 := Nat.totient_prime (by norm_num : Nat.Prime 263)
private theorem phi_264 : Nat.totient 264 = 80 := by
  change Nat.totient (8 * 33) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 33), phi_8, phi_33]
private theorem phi_265 : Nat.totient 265 = 208 := by
  change Nat.totient (5 * 53) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 53), phi_5, phi_53]
private theorem phi_266 : Nat.totient 266 = 108 := by
  change Nat.totient (2 * 133) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 133), phi_2, phi_133]
private theorem phi_268 : Nat.totient 268 = 132 := by
  change Nat.totient (4 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 67), phi_4, phi_67]
private theorem phi_269 : Nat.totient 269 = 268 := Nat.totient_prime (by norm_num : Nat.Prime 269)
private theorem phi_270 : Nat.totient 270 = 72 := by
  change Nat.totient (2 * 135) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 135), phi_2, phi_135]
private theorem phi_273 : Nat.totient 273 = 144 := by
  change Nat.totient (3 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 91), phi_3, phi_91]
private theorem phi_274 : Nat.totient 274 = 136 := by
  change Nat.totient (2 * 137) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 137), phi_2, phi_137]
private theorem phi_275 : Nat.totient 275 = 200 := by
  change Nat.totient (25 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 25 11), phi_25, phi_11]
private theorem phi_276 : Nat.totient 276 = 88 := by
  change Nat.totient (4 * 69) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 69), phi_4, phi_69]
private theorem phi_277 : Nat.totient 277 = 276 := Nat.totient_prime (by norm_num : Nat.Prime 277)
private theorem phi_278 : Nat.totient 278 = 138 := by
  change Nat.totient (2 * 139) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 139), phi_2, phi_139]
private theorem phi_279 : Nat.totient 279 = 180 := by
  change Nat.totient (9 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 31), phi_9, phi_31]
private theorem phi_280 : Nat.totient 280 = 96 := by
  change Nat.totient (8 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 35), phi_8, phi_35]
private theorem phi_281 : Nat.totient 281 = 280 := Nat.totient_prime (by norm_num : Nat.Prime 281)
private theorem phi_282 : Nat.totient 282 = 92 := by
  change Nat.totient (2 * 141) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 141), phi_2, phi_141]
private theorem phi_285 : Nat.totient 285 = 144 := by
  change Nat.totient (3 * 95) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 95), phi_3, phi_95]
private theorem phi_286 : Nat.totient 286 = 120 := by
  change Nat.totient (2 * 143) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 143), phi_2, phi_143]
private theorem phi_287 : Nat.totient 287 = 240 := by
  change Nat.totient (7 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 41), phi_7, phi_41]
private theorem phi_288 : Nat.totient 288 = 96 := by
  change Nat.totient (32 * 9) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 9), phi_32, phi_9]
private theorem phi_289 : Nat.totient 289 = 272 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 17) 1
private theorem phi_290 : Nat.totient 290 = 112 := by
  change Nat.totient (2 * 145) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 145), phi_2, phi_145]
private theorem phi_291 : Nat.totient 291 = 192 := by
  change Nat.totient (3 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 97), phi_3, phi_97]
private theorem phi_292 : Nat.totient 292 = 144 := by
  change Nat.totient (4 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 73), phi_4, phi_73]
private theorem phi_294 : Nat.totient 294 = 84 := by
  change Nat.totient (2 * 147) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 147), phi_2, phi_147]
private theorem phi_296 : Nat.totient 296 = 144 := by
  change Nat.totient (8 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 37), phi_8, phi_37]
private theorem phi_297 : Nat.totient 297 = 180 := by
  change Nat.totient (27 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 11), phi_27, phi_11]
private theorem phi_299 : Nat.totient 299 = 264 := by
  change Nat.totient (13 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 23), phi_13, phi_23]
private theorem phi_300 : Nat.totient 300 = 80 := by
  change Nat.totient (4 * 75) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 75), phi_4, phi_75]
private theorem phi_301 : Nat.totient 301 = 252 := by
  change Nat.totient (7 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 43), phi_7, phi_43]
private theorem phi_302 : Nat.totient 302 = 150 := by
  change Nat.totient (2 * 151) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 151), phi_2, phi_151]
private theorem phi_303 : Nat.totient 303 = 200 := by
  change Nat.totient (3 * 101) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 101), phi_3, phi_101]
private theorem phi_304 : Nat.totient 304 = 144 := by
  change Nat.totient (16 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 19), phi_16, phi_19]
private theorem phi_305 : Nat.totient 305 = 240 := by
  change Nat.totient (5 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 61), phi_5, phi_61]
private theorem phi_306 : Nat.totient 306 = 96 := by
  change Nat.totient (2 * 153) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 153), phi_2, phi_153]
private theorem phi_309 : Nat.totient 309 = 204 := by
  change Nat.totient (3 * 103) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 103), phi_3, phi_103]
private theorem phi_310 : Nat.totient 310 = 120 := by
  change Nat.totient (2 * 155) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 155), phi_2, phi_155]
private theorem phi_312 : Nat.totient 312 = 96 := by
  change Nat.totient (8 * 39) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 39), phi_8, phi_39]
private theorem phi_314 : Nat.totient 314 = 156 := by
  change Nat.totient (2 * 157) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 157), phi_2, phi_157]
private theorem phi_315 : Nat.totient 315 = 144 := by
  change Nat.totient (9 * 35) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 35), phi_9, phi_35]
private theorem phi_316 : Nat.totient 316 = 156 := by
  change Nat.totient (4 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 79), phi_4, phi_79]
private theorem phi_317 : Nat.totient 317 = 316 := Nat.totient_prime (by norm_num : Nat.Prime 317)
private theorem phi_318 : Nat.totient 318 = 104 := by
  change Nat.totient (2 * 159) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 159), phi_2, phi_159]
private theorem phi_319 : Nat.totient 319 = 280 := by
  change Nat.totient (11 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 29), phi_11, phi_29]
private theorem phi_320 : Nat.totient 320 = 128 := by
  change Nat.totient (64 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 64 5), phi_64, phi_5]
private theorem phi_322 : Nat.totient 322 = 132 := by
  change Nat.totient (2 * 161) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 161), phi_2, phi_161]
private theorem phi_324 : Nat.totient 324 = 108 := by
  change Nat.totient (4 * 81) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 81), phi_4, phi_81]
private theorem phi_325 : Nat.totient 325 = 240 := by
  change Nat.totient (25 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 25 13), phi_25, phi_13]
private theorem phi_326 : Nat.totient 326 = 162 := by
  change Nat.totient (2 * 163) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 163), phi_2, phi_163]
private theorem phi_327 : Nat.totient 327 = 216 := by
  change Nat.totient (3 * 109) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 109), phi_3, phi_109]
private theorem phi_328 : Nat.totient 328 = 160 := by
  change Nat.totient (8 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 41), phi_8, phi_41]
private theorem phi_329 : Nat.totient 329 = 276 := by
  change Nat.totient (7 * 47) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 47), phi_7, phi_47]
private theorem phi_330 : Nat.totient 330 = 80 := by
  change Nat.totient (2 * 165) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 165), phi_2, phi_165]
private theorem phi_332 : Nat.totient 332 = 164 := by
  change Nat.totient (4 * 83) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 83), phi_4, phi_83]
private theorem phi_333 : Nat.totient 333 = 216 := by
  change Nat.totient (9 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 37), phi_9, phi_37]
private theorem phi_334 : Nat.totient 334 = 166 := by
  change Nat.totient (2 * 167) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 167), phi_2, phi_167]
private theorem phi_335 : Nat.totient 335 = 264 := by
  change Nat.totient (5 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 67), phi_5, phi_67]
private theorem phi_336 : Nat.totient 336 = 96 := by
  change Nat.totient (16 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 21), phi_16, phi_21]
private theorem phi_337 : Nat.totient 337 = 336 := Nat.totient_prime (by norm_num : Nat.Prime 337)
private theorem phi_338 : Nat.totient 338 = 156 := by
  change Nat.totient (2 * 169) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 169), phi_2, phi_169]
private theorem phi_340 : Nat.totient 340 = 128 := by
  change Nat.totient (4 * 85) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 85), phi_4, phi_85]
private theorem phi_341 : Nat.totient 341 = 300 := by
  change Nat.totient (11 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 31), phi_11, phi_31]
private theorem phi_342 : Nat.totient 342 = 108 := by
  change Nat.totient (2 * 171) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 171), phi_2, phi_171]
private theorem phi_344 : Nat.totient 344 = 168 := by
  change Nat.totient (8 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 43), phi_8, phi_43]
private theorem phi_346 : Nat.totient 346 = 172 := by
  change Nat.totient (2 * 173) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 173), phi_2, phi_173]
private theorem phi_348 : Nat.totient 348 = 112 := by
  change Nat.totient (4 * 87) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 87), phi_4, phi_87]
private theorem phi_349 : Nat.totient 349 = 348 := Nat.totient_prime (by norm_num : Nat.Prime 349)
private theorem phi_350 : Nat.totient 350 = 120 := by
  change Nat.totient (2 * 175) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 175), phi_2, phi_175]
private theorem phi_351 : Nat.totient 351 = 216 := by
  change Nat.totient (27 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 13), phi_27, phi_13]
private theorem phi_352 : Nat.totient 352 = 160 := by
  change Nat.totient (32 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 11), phi_32, phi_11]
private theorem phi_354 : Nat.totient 354 = 116 := by
  change Nat.totient (2 * 177) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 177), phi_2, phi_177]
private theorem phi_355 : Nat.totient 355 = 280 := by
  change Nat.totient (5 * 71) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 71), phi_5, phi_71]
private theorem phi_358 : Nat.totient 358 = 178 := by
  change Nat.totient (2 * 179) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 179), phi_2, phi_179]
private theorem phi_360 : Nat.totient 360 = 96 := by
  change Nat.totient (8 * 45) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 45), phi_8, phi_45]
private theorem phi_362 : Nat.totient 362 = 180 := by
  change Nat.totient (2 * 181) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 181), phi_2, phi_181]
private theorem phi_364 : Nat.totient 364 = 144 := by
  change Nat.totient (4 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 91), phi_4, phi_91]
private theorem phi_366 : Nat.totient 366 = 120 := by
  change Nat.totient (2 * 183) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 183), phi_2, phi_183]
private theorem phi_369 : Nat.totient 369 = 240 := by
  change Nat.totient (9 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 41), phi_9, phi_41]
private theorem phi_372 : Nat.totient 372 = 120 := by
  change Nat.totient (4 * 93) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 93), phi_4, phi_93]
private theorem phi_373 : Nat.totient 373 = 372 := Nat.totient_prime (by norm_num : Nat.Prime 373)
private theorem phi_374 : Nat.totient 374 = 160 := by
  change Nat.totient (2 * 187) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 187), phi_2, phi_187]
private theorem phi_376 : Nat.totient 376 = 184 := by
  change Nat.totient (8 * 47) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 47), phi_8, phi_47]
private theorem phi_377 : Nat.totient 377 = 336 := by
  change Nat.totient (13 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 29), phi_13, phi_29]
private theorem phi_378 : Nat.totient 378 = 108 := by
  change Nat.totient (2 * 189) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 189), phi_2, phi_189]
private theorem phi_380 : Nat.totient 380 = 144 := by
  change Nat.totient (4 * 95) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 95), phi_4, phi_95]
private theorem phi_382 : Nat.totient 382 = 190 := by
  change Nat.totient (2 * 191) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 191), phi_2, phi_191]
private theorem phi_384 : Nat.totient 384 = 128 := by
  change Nat.totient (128 * 3) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 128 3), phi_128, phi_3]
private theorem phi_385 : Nat.totient 385 = 240 := by
  change Nat.totient (5 * 77) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 77), phi_5, phi_77]
private theorem phi_386 : Nat.totient 386 = 192 := by
  change Nat.totient (2 * 193) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 193), phi_2, phi_193]
private theorem phi_387 : Nat.totient 387 = 252 := by
  change Nat.totient (9 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 43), phi_9, phi_43]
private theorem phi_388 : Nat.totient 388 = 192 := by
  change Nat.totient (4 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 97), phi_4, phi_97]
private theorem phi_390 : Nat.totient 390 = 96 := by
  change Nat.totient (2 * 195) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 195), phi_2, phi_195]
private theorem phi_392 : Nat.totient 392 = 168 := by
  change Nat.totient (8 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 49), phi_8, phi_49]
private theorem phi_393 : Nat.totient 393 = 260 := by
  change Nat.totient (3 * 131) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 131), phi_3, phi_131]
private theorem phi_394 : Nat.totient 394 = 196 := by
  change Nat.totient (2 * 197) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 197), phi_2, phi_197]
private theorem phi_396 : Nat.totient 396 = 120 := by
  change Nat.totient (4 * 99) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 99), phi_4, phi_99]
private theorem phi_397 : Nat.totient 397 = 396 := Nat.totient_prime (by norm_num : Nat.Prime 397)
private theorem phi_398 : Nat.totient 398 = 198 := by
  change Nat.totient (2 * 199) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 199), phi_2, phi_199]
private theorem phi_399 : Nat.totient 399 = 216 := by
  change Nat.totient (3 * 133) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 133), phi_3, phi_133]
private theorem phi_400 : Nat.totient 400 = 160 := by
  change Nat.totient (16 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 25), phi_16, phi_25]
private theorem phi_401 : Nat.totient 401 = 400 := Nat.totient_prime (by norm_num : Nat.Prime 401)
private theorem phi_402 : Nat.totient 402 = 132 := by
  change Nat.totient (2 * 201) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 201), phi_2, phi_201]
private theorem phi_405 : Nat.totient 405 = 216 := by
  change Nat.totient (81 * 5) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 81 5), phi_81, phi_5]
private theorem phi_406 : Nat.totient 406 = 168 := by
  change Nat.totient (2 * 203) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 203), phi_2, phi_203]
private theorem phi_408 : Nat.totient 408 = 128 := by
  change Nat.totient (8 * 51) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 51), phi_8, phi_51]
private theorem phi_409 : Nat.totient 409 = 408 := Nat.totient_prime (by norm_num : Nat.Prime 409)
private theorem phi_410 : Nat.totient 410 = 160 := by
  change Nat.totient (2 * 205) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 205), phi_2, phi_205]
private theorem phi_412 : Nat.totient 412 = 204 := by
  change Nat.totient (4 * 103) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 103), phi_4, phi_103]
private theorem phi_413 : Nat.totient 413 = 348 := by
  change Nat.totient (7 * 59) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 59), phi_7, phi_59]
private theorem phi_414 : Nat.totient 414 = 132 := by
  change Nat.totient (2 * 207) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 207), phi_2, phi_207]
private theorem phi_418 : Nat.totient 418 = 180 := by
  change Nat.totient (2 * 209) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 209), phi_2, phi_209]
private theorem phi_420 : Nat.totient 420 = 96 := by
  change Nat.totient (4 * 105) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 105), phi_4, phi_105]
private theorem phi_421 : Nat.totient 421 = 420 := Nat.totient_prime (by norm_num : Nat.Prime 421)
private theorem phi_422 : Nat.totient 422 = 210 := by
  change Nat.totient (2 * 211) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 211), phi_2, phi_211]
private theorem phi_423 : Nat.totient 423 = 276 := by
  change Nat.totient (9 * 47) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 47), phi_9, phi_47]
private theorem phi_424 : Nat.totient 424 = 208 := by
  change Nat.totient (8 * 53) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 53), phi_8, phi_53]
private theorem phi_425 : Nat.totient 425 = 320 := by
  change Nat.totient (25 * 17) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 25 17), phi_25, phi_17]
private theorem phi_426 : Nat.totient 426 = 140 := by
  change Nat.totient (2 * 213) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 213), phi_2, phi_213]
private theorem phi_427 : Nat.totient 427 = 360 := by
  change Nat.totient (7 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 61), phi_7, phi_61]
private theorem phi_428 : Nat.totient 428 = 212 := by
  change Nat.totient (4 * 107) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 107), phi_4, phi_107]
private theorem phi_429 : Nat.totient 429 = 240 := by
  change Nat.totient (3 * 143) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 143), phi_3, phi_143]
private theorem phi_430 : Nat.totient 430 = 168 := by
  change Nat.totient (2 * 215) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 215), phi_2, phi_215]
private theorem phi_432 : Nat.totient 432 = 144 := by
  change Nat.totient (16 * 27) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 27), phi_16, phi_27]
private theorem phi_433 : Nat.totient 433 = 432 := Nat.totient_prime (by norm_num : Nat.Prime 433)
private theorem phi_434 : Nat.totient 434 = 180 := by
  change Nat.totient (2 * 217) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 217), phi_2, phi_217]
private theorem phi_436 : Nat.totient 436 = 216 := by
  change Nat.totient (4 * 109) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 109), phi_4, phi_109]
private theorem phi_437 : Nat.totient 437 = 396 := by
  change Nat.totient (19 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 19 23), phi_19, phi_23]
private theorem phi_438 : Nat.totient 438 = 144 := by
  change Nat.totient (2 * 219) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 219), phi_2, phi_219]
private theorem phi_440 : Nat.totient 440 = 160 := by
  change Nat.totient (8 * 55) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 55), phi_8, phi_55]
private theorem phi_441 : Nat.totient 441 = 252 := by
  change Nat.totient (9 * 49) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 49), phi_9, phi_49]
private theorem phi_444 : Nat.totient 444 = 144 := by
  change Nat.totient (4 * 111) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 111), phi_4, phi_111]
private theorem phi_446 : Nat.totient 446 = 222 := by
  change Nat.totient (2 * 223) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 223), phi_2, phi_223]
private theorem phi_448 : Nat.totient 448 = 192 := by
  change Nat.totient (64 * 7) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 64 7), phi_64, phi_7]
private theorem phi_449 : Nat.totient 449 = 448 := Nat.totient_prime (by norm_num : Nat.Prime 449)
private theorem phi_450 : Nat.totient 450 = 120 := by
  change Nat.totient (2 * 225) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 225), phi_2, phi_225]
private theorem phi_451 : Nat.totient 451 = 400 := by
  change Nat.totient (11 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 41), phi_11, phi_41]
private theorem phi_453 : Nat.totient 453 = 300 := by
  change Nat.totient (3 * 151) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 151), phi_3, phi_151]
private theorem phi_455 : Nat.totient 455 = 288 := by
  change Nat.totient (5 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 91), phi_5, phi_91]
private theorem phi_456 : Nat.totient 456 = 144 := by
  change Nat.totient (8 * 57) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 57), phi_8, phi_57]
private theorem phi_457 : Nat.totient 457 = 456 := Nat.totient_prime (by norm_num : Nat.Prime 457)
private theorem phi_458 : Nat.totient 458 = 228 := by
  change Nat.totient (2 * 229) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 229), phi_2, phi_229]
private theorem phi_460 : Nat.totient 460 = 176 := by
  change Nat.totient (4 * 115) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 115), phi_4, phi_115]
private theorem phi_461 : Nat.totient 461 = 460 := Nat.totient_prime (by norm_num : Nat.Prime 461)
private theorem phi_462 : Nat.totient 462 = 120 := by
  change Nat.totient (2 * 231) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 231), phi_2, phi_231]
private theorem phi_464 : Nat.totient 464 = 224 := by
  change Nat.totient (16 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 29), phi_16, phi_29]
private theorem phi_469 : Nat.totient 469 = 396 := by
  change Nat.totient (7 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 67), phi_7, phi_67]
private theorem phi_470 : Nat.totient 470 = 184 := by
  change Nat.totient (2 * 235) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 235), phi_2, phi_235]
private theorem phi_474 : Nat.totient 474 = 156 := by
  change Nat.totient (2 * 237) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 237), phi_2, phi_237]
private theorem phi_476 : Nat.totient 476 = 192 := by
  change Nat.totient (4 * 119) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 119), phi_4, phi_119]
private theorem phi_478 : Nat.totient 478 = 238 := by
  change Nat.totient (2 * 239) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 239), phi_2, phi_239]
private theorem phi_480 : Nat.totient 480 = 128 := by
  change Nat.totient (32 * 15) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 15), phi_32, phi_15]
private theorem phi_482 : Nat.totient 482 = 240 := by
  change Nat.totient (2 * 241) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 241), phi_2, phi_241]
private theorem phi_484 : Nat.totient 484 = 220 := by
  change Nat.totient (4 * 121) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 121), phi_4, phi_121]
private theorem phi_485 : Nat.totient 485 = 384 := by
  change Nat.totient (5 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 97), phi_5, phi_97]
private theorem phi_488 : Nat.totient 488 = 240 := by
  change Nat.totient (8 * 61) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 61), phi_8, phi_61]
private theorem phi_490 : Nat.totient 490 = 168 := by
  change Nat.totient (2 * 245) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 245), phi_2, phi_245]
private theorem phi_492 : Nat.totient 492 = 160 := by
  change Nat.totient (4 * 123) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 123), phi_4, phi_123]
private theorem phi_494 : Nat.totient 494 = 216 := by
  change Nat.totient (2 * 247) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 247), phi_2, phi_247]
private theorem phi_495 : Nat.totient 495 = 240 := by
  change Nat.totient (9 * 55) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 55), phi_9, phi_55]
private theorem phi_496 : Nat.totient 496 = 240 := by
  change Nat.totient (16 * 31) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 31), phi_16, phi_31]
private theorem phi_497 : Nat.totient 497 = 420 := by
  change Nat.totient (7 * 71) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 71), phi_7, phi_71]
private theorem phi_498 : Nat.totient 498 = 164 := by
  change Nat.totient (2 * 249) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 249), phi_2, phi_249]
private theorem phi_501 : Nat.totient 501 = 332 := by
  change Nat.totient (3 * 167) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 167), phi_3, phi_167]
private theorem phi_502 : Nat.totient 502 = 250 := by
  change Nat.totient (2 * 251) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 251), phi_2, phi_251]
private theorem phi_504 : Nat.totient 504 = 144 := by
  change Nat.totient (8 * 63) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 63), phi_8, phi_63]
private theorem phi_505 : Nat.totient 505 = 400 := by
  change Nat.totient (5 * 101) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 101), phi_5, phi_101]
private theorem phi_506 : Nat.totient 506 = 220 := by
  change Nat.totient (2 * 253) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 253), phi_2, phi_253]
private theorem phi_508 : Nat.totient 508 = 252 := by
  change Nat.totient (4 * 127) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 127), phi_4, phi_127]
private theorem phi_509 : Nat.totient 509 = 508 := Nat.totient_prime (by norm_num : Nat.Prime 509)
private theorem phi_510 : Nat.totient 510 = 128 := by
  change Nat.totient (2 * 255) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 255), phi_2, phi_255]
private theorem phi_513 : Nat.totient 513 = 324 := by
  change Nat.totient (27 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 19), phi_27, phi_19]
private theorem phi_516 : Nat.totient 516 = 168 := by
  change Nat.totient (4 * 129) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 129), phi_4, phi_129]
private theorem phi_517 : Nat.totient 517 = 460 := by
  change Nat.totient (11 * 47) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 47), phi_11, phi_47]
private theorem phi_518 : Nat.totient 518 = 216 := by
  change Nat.totient (2 * 259) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 259), phi_2, phi_259]
private theorem phi_522 : Nat.totient 522 = 168 := by
  change Nat.totient (2 * 261) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 261), phi_2, phi_261]
private theorem phi_528 : Nat.totient 528 = 160 := by
  change Nat.totient (16 * 33) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 33), phi_16, phi_33]
private theorem phi_530 : Nat.totient 530 = 208 := by
  change Nat.totient (2 * 265) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 265), phi_2, phi_265]
private theorem phi_531 : Nat.totient 531 = 348 := by
  change Nat.totient (9 * 59) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 59), phi_9, phi_59]
private theorem phi_532 : Nat.totient 532 = 216 := by
  change Nat.totient (4 * 133) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 133), phi_4, phi_133]
private theorem phi_533 : Nat.totient 533 = 480 := by
  change Nat.totient (13 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 41), phi_13, phi_41]
private theorem phi_539 : Nat.totient 539 = 420 := by
  change Nat.totient (49 * 11) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 49 11), phi_49, phi_11]
private theorem phi_540 : Nat.totient 540 = 144 := by
  change Nat.totient (4 * 135) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 135), phi_4, phi_135]
private theorem phi_543 : Nat.totient 543 = 360 := by
  change Nat.totient (3 * 181) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 181), phi_3, phi_181]
private theorem phi_545 : Nat.totient 545 = 432 := by
  change Nat.totient (5 * 109) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 109), phi_5, phi_109]
private theorem phi_546 : Nat.totient 546 = 144 := by
  change Nat.totient (2 * 273) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 273), phi_2, phi_273]
private theorem phi_551 : Nat.totient 551 = 504 := by
  change Nat.totient (19 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 19 29), phi_19, phi_29]
private theorem phi_553 : Nat.totient 553 = 468 := by
  change Nat.totient (7 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 79), phi_7, phi_79]
private theorem phi_554 : Nat.totient 554 = 276 := by
  change Nat.totient (2 * 277) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 277), phi_2, phi_277]
private theorem phi_556 : Nat.totient 556 = 276 := by
  change Nat.totient (4 * 139) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 139), phi_4, phi_139]
private theorem phi_558 : Nat.totient 558 = 180 := by
  change Nat.totient (2 * 279) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 279), phi_2, phi_279]
private theorem phi_559 : Nat.totient 559 = 504 := by
  change Nat.totient (13 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 13 43), phi_13, phi_43]
private theorem phi_561 : Nat.totient 561 = 320 := by
  change Nat.totient (3 * 187) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 187), phi_3, phi_187]
private theorem phi_562 : Nat.totient 562 = 280 := by
  change Nat.totient (2 * 281) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 281), phi_2, phi_281]
private theorem phi_565 : Nat.totient 565 = 448 := by
  change Nat.totient (5 * 113) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 113), phi_5, phi_113]
private theorem phi_568 : Nat.totient 568 = 280 := by
  change Nat.totient (8 * 71) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 71), phi_8, phi_71]
private theorem phi_570 : Nat.totient 570 = 144 := by
  change Nat.totient (2 * 285) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 285), phi_2, phi_285]
private theorem phi_572 : Nat.totient 572 = 240 := by
  change Nat.totient (4 * 143) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 143), phi_4, phi_143]
private theorem phi_573 : Nat.totient 573 = 380 := by
  change Nat.totient (3 * 191) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 191), phi_3, phi_191]
private theorem phi_574 : Nat.totient 574 = 240 := by
  change Nat.totient (2 * 287) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 287), phi_2, phi_287]
private theorem phi_581 : Nat.totient 581 = 492 := by
  change Nat.totient (7 * 83) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 83), phi_7, phi_83]
private theorem phi_583 : Nat.totient 583 = 520 := by
  change Nat.totient (11 * 53) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 11 53), phi_11, phi_53]
private theorem phi_584 : Nat.totient 584 = 288 := by
  change Nat.totient (8 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 73), phi_8, phi_73]
private theorem phi_585 : Nat.totient 585 = 288 := by
  change Nat.totient (9 * 65) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 65), phi_9, phi_65]
private theorem phi_588 : Nat.totient 588 = 168 := by
  change Nat.totient (4 * 147) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 147), phi_4, phi_147]
private theorem phi_592 : Nat.totient 592 = 288 := by
  change Nat.totient (16 * 37) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 37), phi_16, phi_37]
private theorem phi_594 : Nat.totient 594 = 180 := by
  change Nat.totient (2 * 297) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 297), phi_2, phi_297]
private theorem phi_595 : Nat.totient 595 = 384 := by
  change Nat.totient (5 * 119) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 119), phi_5, phi_119]
private theorem phi_597 : Nat.totient 597 = 396 := by
  change Nat.totient (3 * 199) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 199), phi_3, phi_199]
private theorem phi_598 : Nat.totient 598 = 264 := by
  change Nat.totient (2 * 299) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 299), phi_2, phi_299]
private theorem phi_600 : Nat.totient 600 = 160 := by
  change Nat.totient (8 * 75) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 75), phi_8, phi_75]
private theorem phi_602 : Nat.totient 602 = 252 := by
  change Nat.totient (2 * 301) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 301), phi_2, phi_301]
private theorem phi_603 : Nat.totient 603 = 396 := by
  change Nat.totient (9 * 67) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 67), phi_9, phi_67]
private theorem phi_604 : Nat.totient 604 = 300 := by
  change Nat.totient (4 * 151) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 151), phi_4, phi_151]
private theorem phi_608 : Nat.totient 608 = 288 := by
  change Nat.totient (32 * 19) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 19), phi_32, phi_19]
private theorem phi_610 : Nat.totient 610 = 240 := by
  change Nat.totient (2 * 305) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 305), phi_2, phi_305]
private theorem phi_618 : Nat.totient 618 = 204 := by
  change Nat.totient (2 * 309) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 309), phi_2, phi_309]
private theorem phi_620 : Nat.totient 620 = 240 := by
  change Nat.totient (4 * 155) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 155), phi_4, phi_155]
private theorem phi_621 : Nat.totient 621 = 396 := by
  change Nat.totient (27 * 23) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 23), phi_27, phi_23]
private theorem phi_623 : Nat.totient 623 = 528 := by
  change Nat.totient (7 * 89) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 7 89), phi_7, phi_89]
private theorem phi_624 : Nat.totient 624 = 192 := by
  change Nat.totient (16 * 39) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 39), phi_16, phi_39]
private theorem phi_625 : Nat.totient 625 = 500 := Nat.totient_prime_pow_succ (by decide : Nat.Prime 5) 3
private theorem phi_630 : Nat.totient 630 = 144 := by
  change Nat.totient (2 * 315) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 315), phi_2, phi_315]
private theorem phi_633 : Nat.totient 633 = 420 := by
  change Nat.totient (3 * 211) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 211), phi_3, phi_211]
private theorem phi_634 : Nat.totient 634 = 316 := by
  change Nat.totient (2 * 317) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 317), phi_2, phi_317]
private theorem phi_635 : Nat.totient 635 = 504 := by
  change Nat.totient (5 * 127) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 127), phi_5, phi_127]
private theorem phi_636 : Nat.totient 636 = 208 := by
  change Nat.totient (4 * 159) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 159), phi_4, phi_159]
private theorem phi_637 : Nat.totient 637 = 504 := by
  change Nat.totient (49 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 49 13), phi_49, phi_13]
private theorem phi_638 : Nat.totient 638 = 280 := by
  change Nat.totient (2 * 319) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 319), phi_2, phi_319]
private theorem phi_639 : Nat.totient 639 = 420 := by
  change Nat.totient (9 * 71) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 71), phi_9, phi_71]
private theorem phi_644 : Nat.totient 644 = 264 := by
  change Nat.totient (4 * 161) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 161), phi_4, phi_161]
private theorem phi_650 : Nat.totient 650 = 240 := by
  change Nat.totient (2 * 325) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 325), phi_2, phi_325]
private theorem phi_652 : Nat.totient 652 = 324 := by
  change Nat.totient (4 * 163) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 163), phi_4, phi_163]
private theorem phi_654 : Nat.totient 654 = 216 := by
  change Nat.totient (2 * 327) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 327), phi_2, phi_327]
private theorem phi_655 : Nat.totient 655 = 520 := by
  change Nat.totient (5 * 131) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 131), phi_5, phi_131]
private theorem phi_656 : Nat.totient 656 = 320 := by
  change Nat.totient (16 * 41) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 41), phi_16, phi_41]
private theorem phi_657 : Nat.totient 657 = 432 := by
  change Nat.totient (9 * 73) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 73), phi_9, phi_73]
private theorem phi_658 : Nat.totient 658 = 276 := by
  change Nat.totient (2 * 329) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 329), phi_2, phi_329]
private theorem phi_660 : Nat.totient 660 = 160 := by
  change Nat.totient (4 * 165) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 165), phi_4, phi_165]
private theorem phi_663 : Nat.totient 663 = 384 := by
  change Nat.totient (3 * 221) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 221), phi_3, phi_221]
private theorem phi_664 : Nat.totient 664 = 328 := by
  change Nat.totient (8 * 83) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 83), phi_8, phi_83]
private theorem phi_666 : Nat.totient 666 = 216 := by
  change Nat.totient (2 * 333) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 333), phi_2, phi_333]
private theorem phi_668 : Nat.totient 668 = 332 := by
  change Nat.totient (4 * 167) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 167), phi_4, phi_167]
private theorem phi_669 : Nat.totient 669 = 444 := by
  change Nat.totient (3 * 223) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 223), phi_3, phi_223]
private theorem phi_672 : Nat.totient 672 = 192 := by
  change Nat.totient (32 * 21) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 21), phi_32, phi_21]
private theorem phi_674 : Nat.totient 674 = 336 := by
  change Nat.totient (2 * 337) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 337), phi_2, phi_337]
private theorem phi_675 : Nat.totient 675 = 360 := by
  change Nat.totient (27 * 25) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 25), phi_27, phi_25]
private theorem phi_681 : Nat.totient 681 = 452 := by
  change Nat.totient (3 * 227) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 227), phi_3, phi_227]
private theorem phi_682 : Nat.totient 682 = 300 := by
  change Nat.totient (2 * 341) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 341), phi_2, phi_341]
private theorem phi_684 : Nat.totient 684 = 216 := by
  change Nat.totient (4 * 171) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 171), phi_4, phi_171]
private theorem phi_687 : Nat.totient 687 = 456 := by
  change Nat.totient (3 * 229) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 229), phi_3, phi_229]
private theorem phi_688 : Nat.totient 688 = 336 := by
  change Nat.totient (16 * 43) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 43), phi_16, phi_43]
private theorem phi_698 : Nat.totient 698 = 348 := by
  change Nat.totient (2 * 349) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 349), phi_2, phi_349]
private theorem phi_702 : Nat.totient 702 = 216 := by
  change Nat.totient (2 * 351) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 351), phi_2, phi_351]
private theorem phi_710 : Nat.totient 710 = 280 := by
  change Nat.totient (2 * 355) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 355), phi_2, phi_355]
private theorem phi_711 : Nat.totient 711 = 468 := by
  change Nat.totient (9 * 79) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 79), phi_9, phi_79]
private theorem phi_715 : Nat.totient 715 = 480 := by
  change Nat.totient (5 * 143) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 143), phi_5, phi_143]
private theorem phi_717 : Nat.totient 717 = 476 := by
  change Nat.totient (3 * 239) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 239), phi_3, phi_239]
private theorem phi_720 : Nat.totient 720 = 192 := by
  change Nat.totient (16 * 45) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 45), phi_16, phi_45]
private theorem phi_723 : Nat.totient 723 = 480 := by
  change Nat.totient (3 * 241) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 241), phi_3, phi_241]
private theorem phi_728 : Nat.totient 728 = 288 := by
  change Nat.totient (8 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 91), phi_8, phi_91]
private theorem phi_732 : Nat.totient 732 = 240 := by
  change Nat.totient (4 * 183) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 183), phi_4, phi_183]
private theorem phi_735 : Nat.totient 735 = 336 := by
  change Nat.totient (3 * 245) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 245), phi_3, phi_245]
private theorem phi_740 : Nat.totient 740 = 288 := by
  change Nat.totient (4 * 185) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 185), phi_4, phi_185]
private theorem phi_741 : Nat.totient 741 = 432 := by
  change Nat.totient (3 * 247) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 247), phi_3, phi_247]
private theorem phi_744 : Nat.totient 744 = 240 := by
  change Nat.totient (8 * 93) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 93), phi_8, phi_93]
private theorem phi_746 : Nat.totient 746 = 372 := by
  change Nat.totient (2 * 373) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 373), phi_2, phi_373]
private theorem phi_747 : Nat.totient 747 = 492 := by
  change Nat.totient (9 * 83) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 83), phi_9, phi_83]
private theorem phi_753 : Nat.totient 753 = 500 := by
  change Nat.totient (3 * 251) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 251), phi_3, phi_251]
private theorem phi_754 : Nat.totient 754 = 336 := by
  change Nat.totient (2 * 377) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 377), phi_2, phi_377]
private theorem phi_759 : Nat.totient 759 = 440 := by
  change Nat.totient (3 * 253) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 253), phi_3, phi_253]
private theorem phi_764 : Nat.totient 764 = 380 := by
  change Nat.totient (4 * 191) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 191), phi_4, phi_191]
private theorem phi_765 : Nat.totient 765 = 384 := by
  change Nat.totient (9 * 85) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 85), phi_9, phi_85]
private theorem phi_772 : Nat.totient 772 = 384 := by
  change Nat.totient (4 * 193) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 193), phi_4, phi_193]
private theorem phi_774 : Nat.totient 774 = 252 := by
  change Nat.totient (2 * 387) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 387), phi_2, phi_387]
private theorem phi_776 : Nat.totient 776 = 384 := by
  change Nat.totient (8 * 97) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 97), phi_8, phi_97]
private theorem phi_777 : Nat.totient 777 = 432 := by
  change Nat.totient (3 * 259) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 259), phi_3, phi_259]
private theorem phi_780 : Nat.totient 780 = 192 := by
  change Nat.totient (4 * 195) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 195), phi_4, phi_195]
private theorem phi_783 : Nat.totient 783 = 504 := by
  change Nat.totient (27 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 27 29), phi_27, phi_29]
private theorem phi_786 : Nat.totient 786 = 260 := by
  change Nat.totient (2 * 393) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 393), phi_2, phi_393]
private theorem phi_789 : Nat.totient 789 = 524 := by
  change Nat.totient (3 * 263) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 263), phi_3, phi_263]
private theorem phi_794 : Nat.totient 794 = 396 := by
  change Nat.totient (2 * 397) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 397), phi_2, phi_397]
private theorem phi_796 : Nat.totient 796 = 396 := by
  change Nat.totient (4 * 199) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 199), phi_4, phi_199]
private theorem phi_798 : Nat.totient 798 = 216 := by
  change Nat.totient (2 * 399) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 399), phi_2, phi_399]
private theorem phi_801 : Nat.totient 801 = 528 := by
  change Nat.totient (9 * 89) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 89), phi_9, phi_89]
private theorem phi_802 : Nat.totient 802 = 400 := by
  change Nat.totient (2 * 401) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 401), phi_2, phi_401]
private theorem phi_804 : Nat.totient 804 = 264 := by
  change Nat.totient (4 * 201) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 201), phi_4, phi_201]
private theorem phi_805 : Nat.totient 805 = 528 := by
  change Nat.totient (5 * 161) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 5 161), phi_5, phi_161]
private theorem phi_807 : Nat.totient 807 = 536 := by
  change Nat.totient (3 * 269) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 269), phi_3, phi_269]
private theorem phi_808 : Nat.totient 808 = 400 := by
  change Nat.totient (8 * 101) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 101), phi_8, phi_101]
private theorem phi_812 : Nat.totient 812 = 336 := by
  change Nat.totient (4 * 203) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 203), phi_4, phi_203]
private theorem phi_816 : Nat.totient 816 = 256 := by
  change Nat.totient (16 * 51) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 16 51), phi_16, phi_51]
private theorem phi_818 : Nat.totient 818 = 408 := by
  change Nat.totient (2 * 409) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 409), phi_2, phi_409]
private theorem phi_819 : Nat.totient 819 = 432 := by
  change Nat.totient (9 * 91) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 91), phi_9, phi_91]
private theorem phi_824 : Nat.totient 824 = 408 := by
  change Nat.totient (8 * 103) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 103), phi_8, phi_103]
private theorem phi_825 : Nat.totient 825 = 400 := by
  change Nat.totient (3 * 275) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 275), phi_3, phi_275]
private theorem phi_826 : Nat.totient 826 = 348 := by
  change Nat.totient (2 * 413) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 413), phi_2, phi_413]
private theorem phi_828 : Nat.totient 828 = 264 := by
  change Nat.totient (4 * 207) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 207), phi_4, phi_207]
private theorem phi_832 : Nat.totient 832 = 384 := by
  change Nat.totient (64 * 13) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 64 13), phi_64, phi_13]
private theorem phi_842 : Nat.totient 842 = 420 := by
  change Nat.totient (2 * 421) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 421), phi_2, phi_421]
private theorem phi_844 : Nat.totient 844 = 420 := by
  change Nat.totient (4 * 211) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 211), phi_4, phi_211]
private theorem phi_850 : Nat.totient 850 = 320 := by
  change Nat.totient (2 * 425) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 425), phi_2, phi_425]
private theorem phi_852 : Nat.totient 852 = 280 := by
  change Nat.totient (4 * 213) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 213), phi_4, phi_213]
private theorem phi_854 : Nat.totient 854 = 360 := by
  change Nat.totient (2 * 427) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 427), phi_2, phi_427]
private theorem phi_855 : Nat.totient 855 = 432 := by
  change Nat.totient (9 * 95) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 9 95), phi_9, phi_95]
private theorem phi_856 : Nat.totient 856 = 424 := by
  change Nat.totient (8 * 107) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 107), phi_8, phi_107]
private theorem phi_861 : Nat.totient 861 = 480 := by
  change Nat.totient (3 * 287) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 287), phi_3, phi_287]
private theorem phi_872 : Nat.totient 872 = 432 := by
  change Nat.totient (8 * 109) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 109), phi_8, phi_109]
private theorem phi_874 : Nat.totient 874 = 396 := by
  change Nat.totient (2 * 437) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 437), phi_2, phi_437]
private theorem phi_892 : Nat.totient 892 = 444 := by
  change Nat.totient (4 * 223) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 223), phi_4, phi_223]
private theorem phi_897 : Nat.totient 897 = 528 := by
  change Nat.totient (3 * 299) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 299), phi_3, phi_299]
private theorem phi_898 : Nat.totient 898 = 448 := by
  change Nat.totient (2 * 449) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 449), phi_2, phi_449]
private theorem phi_902 : Nat.totient 902 = 400 := by
  change Nat.totient (2 * 451) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 451), phi_2, phi_451]
private theorem phi_903 : Nat.totient 903 = 504 := by
  change Nat.totient (3 * 301) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 301), phi_3, phi_301]
private theorem phi_904 : Nat.totient 904 = 448 := by
  change Nat.totient (8 * 113) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 8 113), phi_8, phi_113]
private theorem phi_914 : Nat.totient 914 = 456 := by
  change Nat.totient (2 * 457) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 457), phi_2, phi_457]
private theorem phi_915 : Nat.totient 915 = 480 := by
  change Nat.totient (3 * 305) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 3 305), phi_3, phi_305]
private theorem phi_916 : Nat.totient 916 = 456 := by
  change Nat.totient (4 * 229) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 229), phi_4, phi_229]
private theorem phi_922 : Nat.totient 922 = 460 := by
  change Nat.totient (2 * 461) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 2 461), phi_2, phi_461]
private theorem phi_928 : Nat.totient 928 = 448 := by
  change Nat.totient (32 * 29) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 32 29), phi_32, phi_29]
private theorem phi_960 : Nat.totient 960 = 256 := by
  change Nat.totient (64 * 15) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 64 15), phi_64, phi_15]
private theorem phi_964 : Nat.totient 964 = 480 := by
  change Nat.totient (4 * 241) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 4 241), phi_4, phi_241]


private theorem count_prime_step {n c : ℕ} (hc : Nat.count Nat.Prime n = c) (hp : n.Prime) :
    Nat.count Nat.Prime (n+1) = c+1 := by simp [Nat.count_succ, hc, hp]
private theorem count_composite_step {n c : ℕ} (hc : Nat.count Nat.Prime n = c) (hp : ¬ n.Prime) :
    Nat.count Nat.Prime (n+1) = c := by simp [Nat.count_succ, hc, hp]
private theorem counted_0 : Nat.count Nat.Prime 0 = 0 := by simp

private theorem counted_24 : Nat.count Nat.Prime 24 = 9 := by
  have h1 : Nat.count Nat.Prime 1 = 0 := count_composite_step (n := 0) counted_0 (by norm_num)
  have h2 : Nat.count Nat.Prime 2 = 0 := count_composite_step (n := 1) h1 (by norm_num)
  have h3 : Nat.count Nat.Prime 3 = 1 := count_prime_step (n := 2) h2 (by norm_num)
  have h4 : Nat.count Nat.Prime 4 = 2 := count_prime_step (n := 3) h3 (by norm_num)
  have h5 : Nat.count Nat.Prime 5 = 2 := count_composite_step (n := 4) h4 (by norm_num)
  have h6 : Nat.count Nat.Prime 6 = 3 := count_prime_step (n := 5) h5 (by norm_num)
  have h7 : Nat.count Nat.Prime 7 = 3 := count_composite_step (n := 6) h6 (by norm_num)
  have h8 : Nat.count Nat.Prime 8 = 4 := count_prime_step (n := 7) h7 (by norm_num)
  have h9 : Nat.count Nat.Prime 9 = 4 := count_composite_step (n := 8) h8 (by norm_num)
  have h10 : Nat.count Nat.Prime 10 = 4 := count_composite_step (n := 9) h9 (by norm_num)
  have h11 : Nat.count Nat.Prime 11 = 4 := count_composite_step (n := 10) h10 (by norm_num)
  have h12 : Nat.count Nat.Prime 12 = 5 := count_prime_step (n := 11) h11 (by norm_num)
  have h13 : Nat.count Nat.Prime 13 = 5 := count_composite_step (n := 12) h12 (by norm_num)
  have h14 : Nat.count Nat.Prime 14 = 6 := count_prime_step (n := 13) h13 (by norm_num)
  have h15 : Nat.count Nat.Prime 15 = 6 := count_composite_step (n := 14) h14 (by norm_num)
  have h16 : Nat.count Nat.Prime 16 = 6 := count_composite_step (n := 15) h15 (by norm_num)
  have h17 : Nat.count Nat.Prime 17 = 6 := count_composite_step (n := 16) h16 (by norm_num)
  have h18 : Nat.count Nat.Prime 18 = 7 := count_prime_step (n := 17) h17 (by norm_num)
  have h19 : Nat.count Nat.Prime 19 = 7 := count_composite_step (n := 18) h18 (by norm_num)
  have h20 : Nat.count Nat.Prime 20 = 8 := count_prime_step (n := 19) h19 (by norm_num)
  have h21 : Nat.count Nat.Prime 21 = 8 := count_composite_step (n := 20) h20 (by norm_num)
  have h22 : Nat.count Nat.Prime 22 = 8 := count_composite_step (n := 21) h21 (by norm_num)
  have h23 : Nat.count Nat.Prime 23 = 8 := count_composite_step (n := 22) h22 (by norm_num)
  have h24 : Nat.count Nat.Prime 24 = 9 := count_prime_step (n := 23) h23 (by norm_num)
  exact h24

private theorem counted_48 : Nat.count Nat.Prime 48 = 15 := by
  have h25 : Nat.count Nat.Prime 25 = 9 := count_composite_step (n := 24) counted_24 (by norm_num)
  have h26 : Nat.count Nat.Prime 26 = 9 := count_composite_step (n := 25) h25 (by norm_num)
  have h27 : Nat.count Nat.Prime 27 = 9 := count_composite_step (n := 26) h26 (by norm_num)
  have h28 : Nat.count Nat.Prime 28 = 9 := count_composite_step (n := 27) h27 (by norm_num)
  have h29 : Nat.count Nat.Prime 29 = 9 := count_composite_step (n := 28) h28 (by norm_num)
  have h30 : Nat.count Nat.Prime 30 = 10 := count_prime_step (n := 29) h29 (by norm_num)
  have h31 : Nat.count Nat.Prime 31 = 10 := count_composite_step (n := 30) h30 (by norm_num)
  have h32 : Nat.count Nat.Prime 32 = 11 := count_prime_step (n := 31) h31 (by norm_num)
  have h33 : Nat.count Nat.Prime 33 = 11 := count_composite_step (n := 32) h32 (by norm_num)
  have h34 : Nat.count Nat.Prime 34 = 11 := count_composite_step (n := 33) h33 (by norm_num)
  have h35 : Nat.count Nat.Prime 35 = 11 := count_composite_step (n := 34) h34 (by norm_num)
  have h36 : Nat.count Nat.Prime 36 = 11 := count_composite_step (n := 35) h35 (by norm_num)
  have h37 : Nat.count Nat.Prime 37 = 11 := count_composite_step (n := 36) h36 (by norm_num)
  have h38 : Nat.count Nat.Prime 38 = 12 := count_prime_step (n := 37) h37 (by norm_num)
  have h39 : Nat.count Nat.Prime 39 = 12 := count_composite_step (n := 38) h38 (by norm_num)
  have h40 : Nat.count Nat.Prime 40 = 12 := count_composite_step (n := 39) h39 (by norm_num)
  have h41 : Nat.count Nat.Prime 41 = 12 := count_composite_step (n := 40) h40 (by norm_num)
  have h42 : Nat.count Nat.Prime 42 = 13 := count_prime_step (n := 41) h41 (by norm_num)
  have h43 : Nat.count Nat.Prime 43 = 13 := count_composite_step (n := 42) h42 (by norm_num)
  have h44 : Nat.count Nat.Prime 44 = 14 := count_prime_step (n := 43) h43 (by norm_num)
  have h45 : Nat.count Nat.Prime 45 = 14 := count_composite_step (n := 44) h44 (by norm_num)
  have h46 : Nat.count Nat.Prime 46 = 14 := count_composite_step (n := 45) h45 (by norm_num)
  have h47 : Nat.count Nat.Prime 47 = 14 := count_composite_step (n := 46) h46 (by norm_num)
  have h48 : Nat.count Nat.Prime 48 = 15 := count_prime_step (n := 47) h47 (by norm_num)
  exact h48

private theorem counted_72 : Nat.count Nat.Prime 72 = 20 := by
  have h49 : Nat.count Nat.Prime 49 = 15 := count_composite_step (n := 48) counted_48 (by norm_num)
  have h50 : Nat.count Nat.Prime 50 = 15 := count_composite_step (n := 49) h49 (by norm_num)
  have h51 : Nat.count Nat.Prime 51 = 15 := count_composite_step (n := 50) h50 (by norm_num)
  have h52 : Nat.count Nat.Prime 52 = 15 := count_composite_step (n := 51) h51 (by norm_num)
  have h53 : Nat.count Nat.Prime 53 = 15 := count_composite_step (n := 52) h52 (by norm_num)
  have h54 : Nat.count Nat.Prime 54 = 16 := count_prime_step (n := 53) h53 (by norm_num)
  have h55 : Nat.count Nat.Prime 55 = 16 := count_composite_step (n := 54) h54 (by norm_num)
  have h56 : Nat.count Nat.Prime 56 = 16 := count_composite_step (n := 55) h55 (by norm_num)
  have h57 : Nat.count Nat.Prime 57 = 16 := count_composite_step (n := 56) h56 (by norm_num)
  have h58 : Nat.count Nat.Prime 58 = 16 := count_composite_step (n := 57) h57 (by norm_num)
  have h59 : Nat.count Nat.Prime 59 = 16 := count_composite_step (n := 58) h58 (by norm_num)
  have h60 : Nat.count Nat.Prime 60 = 17 := count_prime_step (n := 59) h59 (by norm_num)
  have h61 : Nat.count Nat.Prime 61 = 17 := count_composite_step (n := 60) h60 (by norm_num)
  have h62 : Nat.count Nat.Prime 62 = 18 := count_prime_step (n := 61) h61 (by norm_num)
  have h63 : Nat.count Nat.Prime 63 = 18 := count_composite_step (n := 62) h62 (by norm_num)
  have h64 : Nat.count Nat.Prime 64 = 18 := count_composite_step (n := 63) h63 (by norm_num)
  have h65 : Nat.count Nat.Prime 65 = 18 := count_composite_step (n := 64) h64 (by norm_num)
  have h66 : Nat.count Nat.Prime 66 = 18 := count_composite_step (n := 65) h65 (by norm_num)
  have h67 : Nat.count Nat.Prime 67 = 18 := count_composite_step (n := 66) h66 (by norm_num)
  have h68 : Nat.count Nat.Prime 68 = 19 := count_prime_step (n := 67) h67 (by norm_num)
  have h69 : Nat.count Nat.Prime 69 = 19 := count_composite_step (n := 68) h68 (by norm_num)
  have h70 : Nat.count Nat.Prime 70 = 19 := count_composite_step (n := 69) h69 (by norm_num)
  have h71 : Nat.count Nat.Prime 71 = 19 := count_composite_step (n := 70) h70 (by norm_num)
  have h72 : Nat.count Nat.Prime 72 = 20 := count_prime_step (n := 71) h71 (by norm_num)
  exact h72

private theorem counted_96 : Nat.count Nat.Prime 96 = 24 := by
  have h73 : Nat.count Nat.Prime 73 = 20 := count_composite_step (n := 72) counted_72 (by norm_num)
  have h74 : Nat.count Nat.Prime 74 = 21 := count_prime_step (n := 73) h73 (by norm_num)
  have h75 : Nat.count Nat.Prime 75 = 21 := count_composite_step (n := 74) h74 (by norm_num)
  have h76 : Nat.count Nat.Prime 76 = 21 := count_composite_step (n := 75) h75 (by norm_num)
  have h77 : Nat.count Nat.Prime 77 = 21 := count_composite_step (n := 76) h76 (by norm_num)
  have h78 : Nat.count Nat.Prime 78 = 21 := count_composite_step (n := 77) h77 (by norm_num)
  have h79 : Nat.count Nat.Prime 79 = 21 := count_composite_step (n := 78) h78 (by norm_num)
  have h80 : Nat.count Nat.Prime 80 = 22 := count_prime_step (n := 79) h79 (by norm_num)
  have h81 : Nat.count Nat.Prime 81 = 22 := count_composite_step (n := 80) h80 (by norm_num)
  have h82 : Nat.count Nat.Prime 82 = 22 := count_composite_step (n := 81) h81 (by norm_num)
  have h83 : Nat.count Nat.Prime 83 = 22 := count_composite_step (n := 82) h82 (by norm_num)
  have h84 : Nat.count Nat.Prime 84 = 23 := count_prime_step (n := 83) h83 (by norm_num)
  have h85 : Nat.count Nat.Prime 85 = 23 := count_composite_step (n := 84) h84 (by norm_num)
  have h86 : Nat.count Nat.Prime 86 = 23 := count_composite_step (n := 85) h85 (by norm_num)
  have h87 : Nat.count Nat.Prime 87 = 23 := count_composite_step (n := 86) h86 (by norm_num)
  have h88 : Nat.count Nat.Prime 88 = 23 := count_composite_step (n := 87) h87 (by norm_num)
  have h89 : Nat.count Nat.Prime 89 = 23 := count_composite_step (n := 88) h88 (by norm_num)
  have h90 : Nat.count Nat.Prime 90 = 24 := count_prime_step (n := 89) h89 (by norm_num)
  have h91 : Nat.count Nat.Prime 91 = 24 := count_composite_step (n := 90) h90 (by norm_num)
  have h92 : Nat.count Nat.Prime 92 = 24 := count_composite_step (n := 91) h91 (by norm_num)
  have h93 : Nat.count Nat.Prime 93 = 24 := count_composite_step (n := 92) h92 (by norm_num)
  have h94 : Nat.count Nat.Prime 94 = 24 := count_composite_step (n := 93) h93 (by norm_num)
  have h95 : Nat.count Nat.Prime 95 = 24 := count_composite_step (n := 94) h94 (by norm_num)
  have h96 : Nat.count Nat.Prime 96 = 24 := count_composite_step (n := 95) h95 (by norm_num)
  exact h96

private theorem counted_120 : Nat.count Nat.Prime 120 = 30 := by
  have h97 : Nat.count Nat.Prime 97 = 24 := count_composite_step (n := 96) counted_96 (by norm_num)
  have h98 : Nat.count Nat.Prime 98 = 25 := count_prime_step (n := 97) h97 (by norm_num)
  have h99 : Nat.count Nat.Prime 99 = 25 := count_composite_step (n := 98) h98 (by norm_num)
  have h100 : Nat.count Nat.Prime 100 = 25 := count_composite_step (n := 99) h99 (by norm_num)
  have h101 : Nat.count Nat.Prime 101 = 25 := count_composite_step (n := 100) h100 (by norm_num)
  have h102 : Nat.count Nat.Prime 102 = 26 := count_prime_step (n := 101) h101 (by norm_num)
  have h103 : Nat.count Nat.Prime 103 = 26 := count_composite_step (n := 102) h102 (by norm_num)
  have h104 : Nat.count Nat.Prime 104 = 27 := count_prime_step (n := 103) h103 (by norm_num)
  have h105 : Nat.count Nat.Prime 105 = 27 := count_composite_step (n := 104) h104 (by norm_num)
  have h106 : Nat.count Nat.Prime 106 = 27 := count_composite_step (n := 105) h105 (by norm_num)
  have h107 : Nat.count Nat.Prime 107 = 27 := count_composite_step (n := 106) h106 (by norm_num)
  have h108 : Nat.count Nat.Prime 108 = 28 := count_prime_step (n := 107) h107 (by norm_num)
  have h109 : Nat.count Nat.Prime 109 = 28 := count_composite_step (n := 108) h108 (by norm_num)
  have h110 : Nat.count Nat.Prime 110 = 29 := count_prime_step (n := 109) h109 (by norm_num)
  have h111 : Nat.count Nat.Prime 111 = 29 := count_composite_step (n := 110) h110 (by norm_num)
  have h112 : Nat.count Nat.Prime 112 = 29 := count_composite_step (n := 111) h111 (by norm_num)
  have h113 : Nat.count Nat.Prime 113 = 29 := count_composite_step (n := 112) h112 (by norm_num)
  have h114 : Nat.count Nat.Prime 114 = 30 := count_prime_step (n := 113) h113 (by norm_num)
  have h115 : Nat.count Nat.Prime 115 = 30 := count_composite_step (n := 114) h114 (by norm_num)
  have h116 : Nat.count Nat.Prime 116 = 30 := count_composite_step (n := 115) h115 (by norm_num)
  have h117 : Nat.count Nat.Prime 117 = 30 := count_composite_step (n := 116) h116 (by norm_num)
  have h118 : Nat.count Nat.Prime 118 = 30 := count_composite_step (n := 117) h117 (by norm_num)
  have h119 : Nat.count Nat.Prime 119 = 30 := count_composite_step (n := 118) h118 (by norm_num)
  have h120 : Nat.count Nat.Prime 120 = 30 := count_composite_step (n := 119) h119 (by norm_num)
  exact h120

private theorem counted_144 : Nat.count Nat.Prime 144 = 34 := by
  have h121 : Nat.count Nat.Prime 121 = 30 := count_composite_step (n := 120) counted_120 (by norm_num)
  have h122 : Nat.count Nat.Prime 122 = 30 := count_composite_step (n := 121) h121 (by norm_num)
  have h123 : Nat.count Nat.Prime 123 = 30 := count_composite_step (n := 122) h122 (by norm_num)
  have h124 : Nat.count Nat.Prime 124 = 30 := count_composite_step (n := 123) h123 (by norm_num)
  have h125 : Nat.count Nat.Prime 125 = 30 := count_composite_step (n := 124) h124 (by norm_num)
  have h126 : Nat.count Nat.Prime 126 = 30 := count_composite_step (n := 125) h125 (by norm_num)
  have h127 : Nat.count Nat.Prime 127 = 30 := count_composite_step (n := 126) h126 (by norm_num)
  have h128 : Nat.count Nat.Prime 128 = 31 := count_prime_step (n := 127) h127 (by norm_num)
  have h129 : Nat.count Nat.Prime 129 = 31 := count_composite_step (n := 128) h128 (by norm_num)
  have h130 : Nat.count Nat.Prime 130 = 31 := count_composite_step (n := 129) h129 (by norm_num)
  have h131 : Nat.count Nat.Prime 131 = 31 := count_composite_step (n := 130) h130 (by norm_num)
  have h132 : Nat.count Nat.Prime 132 = 32 := count_prime_step (n := 131) h131 (by norm_num)
  have h133 : Nat.count Nat.Prime 133 = 32 := count_composite_step (n := 132) h132 (by norm_num)
  have h134 : Nat.count Nat.Prime 134 = 32 := count_composite_step (n := 133) h133 (by norm_num)
  have h135 : Nat.count Nat.Prime 135 = 32 := count_composite_step (n := 134) h134 (by norm_num)
  have h136 : Nat.count Nat.Prime 136 = 32 := count_composite_step (n := 135) h135 (by norm_num)
  have h137 : Nat.count Nat.Prime 137 = 32 := count_composite_step (n := 136) h136 (by norm_num)
  have h138 : Nat.count Nat.Prime 138 = 33 := count_prime_step (n := 137) h137 (by norm_num)
  have h139 : Nat.count Nat.Prime 139 = 33 := count_composite_step (n := 138) h138 (by norm_num)
  have h140 : Nat.count Nat.Prime 140 = 34 := count_prime_step (n := 139) h139 (by norm_num)
  have h141 : Nat.count Nat.Prime 141 = 34 := count_composite_step (n := 140) h140 (by norm_num)
  have h142 : Nat.count Nat.Prime 142 = 34 := count_composite_step (n := 141) h141 (by norm_num)
  have h143 : Nat.count Nat.Prime 143 = 34 := count_composite_step (n := 142) h142 (by norm_num)
  have h144 : Nat.count Nat.Prime 144 = 34 := count_composite_step (n := 143) h143 (by norm_num)
  exact h144

private theorem counted_168 : Nat.count Nat.Prime 168 = 39 := by
  have h145 : Nat.count Nat.Prime 145 = 34 := count_composite_step (n := 144) counted_144 (by norm_num)
  have h146 : Nat.count Nat.Prime 146 = 34 := count_composite_step (n := 145) h145 (by norm_num)
  have h147 : Nat.count Nat.Prime 147 = 34 := count_composite_step (n := 146) h146 (by norm_num)
  have h148 : Nat.count Nat.Prime 148 = 34 := count_composite_step (n := 147) h147 (by norm_num)
  have h149 : Nat.count Nat.Prime 149 = 34 := count_composite_step (n := 148) h148 (by norm_num)
  have h150 : Nat.count Nat.Prime 150 = 35 := count_prime_step (n := 149) h149 (by norm_num)
  have h151 : Nat.count Nat.Prime 151 = 35 := count_composite_step (n := 150) h150 (by norm_num)
  have h152 : Nat.count Nat.Prime 152 = 36 := count_prime_step (n := 151) h151 (by norm_num)
  have h153 : Nat.count Nat.Prime 153 = 36 := count_composite_step (n := 152) h152 (by norm_num)
  have h154 : Nat.count Nat.Prime 154 = 36 := count_composite_step (n := 153) h153 (by norm_num)
  have h155 : Nat.count Nat.Prime 155 = 36 := count_composite_step (n := 154) h154 (by norm_num)
  have h156 : Nat.count Nat.Prime 156 = 36 := count_composite_step (n := 155) h155 (by norm_num)
  have h157 : Nat.count Nat.Prime 157 = 36 := count_composite_step (n := 156) h156 (by norm_num)
  have h158 : Nat.count Nat.Prime 158 = 37 := count_prime_step (n := 157) h157 (by norm_num)
  have h159 : Nat.count Nat.Prime 159 = 37 := count_composite_step (n := 158) h158 (by norm_num)
  have h160 : Nat.count Nat.Prime 160 = 37 := count_composite_step (n := 159) h159 (by norm_num)
  have h161 : Nat.count Nat.Prime 161 = 37 := count_composite_step (n := 160) h160 (by norm_num)
  have h162 : Nat.count Nat.Prime 162 = 37 := count_composite_step (n := 161) h161 (by norm_num)
  have h163 : Nat.count Nat.Prime 163 = 37 := count_composite_step (n := 162) h162 (by norm_num)
  have h164 : Nat.count Nat.Prime 164 = 38 := count_prime_step (n := 163) h163 (by norm_num)
  have h165 : Nat.count Nat.Prime 165 = 38 := count_composite_step (n := 164) h164 (by norm_num)
  have h166 : Nat.count Nat.Prime 166 = 38 := count_composite_step (n := 165) h165 (by norm_num)
  have h167 : Nat.count Nat.Prime 167 = 38 := count_composite_step (n := 166) h166 (by norm_num)
  have h168 : Nat.count Nat.Prime 168 = 39 := count_prime_step (n := 167) h167 (by norm_num)
  exact h168

private theorem counted_179 : Nat.count Nat.Prime 179 = 40 := by
  have h169 : Nat.count Nat.Prime 169 = 39 := count_composite_step (n := 168) counted_168 (by norm_num)
  have h170 : Nat.count Nat.Prime 170 = 39 := count_composite_step (n := 169) h169 (by norm_num)
  have h171 : Nat.count Nat.Prime 171 = 39 := count_composite_step (n := 170) h170 (by norm_num)
  have h172 : Nat.count Nat.Prime 172 = 39 := count_composite_step (n := 171) h171 (by norm_num)
  have h173 : Nat.count Nat.Prime 173 = 39 := count_composite_step (n := 172) h172 (by norm_num)
  have h174 : Nat.count Nat.Prime 174 = 40 := count_prime_step (n := 173) h173 (by norm_num)
  have h175 : Nat.count Nat.Prime 175 = 40 := count_composite_step (n := 174) h174 (by norm_num)
  have h176 : Nat.count Nat.Prime 176 = 40 := count_composite_step (n := 175) h175 (by norm_num)
  have h177 : Nat.count Nat.Prime 177 = 40 := count_composite_step (n := 176) h176 (by norm_num)
  have h178 : Nat.count Nat.Prime 178 = 40 := count_composite_step (n := 177) h177 (by norm_num)
  have h179 : Nat.count Nat.Prime 179 = 40 := count_composite_step (n := 178) h178 (by norm_num)
  exact h179

private theorem counted_192 : Nat.count Nat.Prime 192 = 43 := by
  have h180 : Nat.count Nat.Prime 180 = 41 := count_prime_step (n := 179) counted_179 (by norm_num)
  have h181 : Nat.count Nat.Prime 181 = 41 := count_composite_step (n := 180) h180 (by norm_num)
  have h182 : Nat.count Nat.Prime 182 = 42 := count_prime_step (n := 181) h181 (by norm_num)
  have h183 : Nat.count Nat.Prime 183 = 42 := count_composite_step (n := 182) h182 (by norm_num)
  have h184 : Nat.count Nat.Prime 184 = 42 := count_composite_step (n := 183) h183 (by norm_num)
  have h185 : Nat.count Nat.Prime 185 = 42 := count_composite_step (n := 184) h184 (by norm_num)
  have h186 : Nat.count Nat.Prime 186 = 42 := count_composite_step (n := 185) h185 (by norm_num)
  have h187 : Nat.count Nat.Prime 187 = 42 := count_composite_step (n := 186) h186 (by norm_num)
  have h188 : Nat.count Nat.Prime 188 = 42 := count_composite_step (n := 187) h187 (by norm_num)
  have h189 : Nat.count Nat.Prime 189 = 42 := count_composite_step (n := 188) h188 (by norm_num)
  have h190 : Nat.count Nat.Prime 190 = 42 := count_composite_step (n := 189) h189 (by norm_num)
  have h191 : Nat.count Nat.Prime 191 = 42 := count_composite_step (n := 190) h190 (by norm_num)
  have h192 : Nat.count Nat.Prime 192 = 43 := count_prime_step (n := 191) h191 (by norm_num)
  exact h192

private theorem counted_216 : Nat.count Nat.Prime 216 = 47 := by
  have h193 : Nat.count Nat.Prime 193 = 43 := count_composite_step (n := 192) counted_192 (by norm_num)
  have h194 : Nat.count Nat.Prime 194 = 44 := count_prime_step (n := 193) h193 (by norm_num)
  have h195 : Nat.count Nat.Prime 195 = 44 := count_composite_step (n := 194) h194 (by norm_num)
  have h196 : Nat.count Nat.Prime 196 = 44 := count_composite_step (n := 195) h195 (by norm_num)
  have h197 : Nat.count Nat.Prime 197 = 44 := count_composite_step (n := 196) h196 (by norm_num)
  have h198 : Nat.count Nat.Prime 198 = 45 := count_prime_step (n := 197) h197 (by norm_num)
  have h199 : Nat.count Nat.Prime 199 = 45 := count_composite_step (n := 198) h198 (by norm_num)
  have h200 : Nat.count Nat.Prime 200 = 46 := count_prime_step (n := 199) h199 (by norm_num)
  have h201 : Nat.count Nat.Prime 201 = 46 := count_composite_step (n := 200) h200 (by norm_num)
  have h202 : Nat.count Nat.Prime 202 = 46 := count_composite_step (n := 201) h201 (by norm_num)
  have h203 : Nat.count Nat.Prime 203 = 46 := count_composite_step (n := 202) h202 (by norm_num)
  have h204 : Nat.count Nat.Prime 204 = 46 := count_composite_step (n := 203) h203 (by norm_num)
  have h205 : Nat.count Nat.Prime 205 = 46 := count_composite_step (n := 204) h204 (by norm_num)
  have h206 : Nat.count Nat.Prime 206 = 46 := count_composite_step (n := 205) h205 (by norm_num)
  have h207 : Nat.count Nat.Prime 207 = 46 := count_composite_step (n := 206) h206 (by norm_num)
  have h208 : Nat.count Nat.Prime 208 = 46 := count_composite_step (n := 207) h207 (by norm_num)
  have h209 : Nat.count Nat.Prime 209 = 46 := count_composite_step (n := 208) h208 (by norm_num)
  have h210 : Nat.count Nat.Prime 210 = 46 := count_composite_step (n := 209) h209 (by norm_num)
  have h211 : Nat.count Nat.Prime 211 = 46 := count_composite_step (n := 210) h210 (by norm_num)
  have h212 : Nat.count Nat.Prime 212 = 47 := count_prime_step (n := 211) h211 (by norm_num)
  have h213 : Nat.count Nat.Prime 213 = 47 := count_composite_step (n := 212) h212 (by norm_num)
  have h214 : Nat.count Nat.Prime 214 = 47 := count_composite_step (n := 213) h213 (by norm_num)
  have h215 : Nat.count Nat.Prime 215 = 47 := count_composite_step (n := 214) h214 (by norm_num)
  have h216 : Nat.count Nat.Prime 216 = 47 := count_composite_step (n := 215) h215 (by norm_num)
  exact h216

private theorem counted_240 : Nat.count Nat.Prime 240 = 52 := by
  have h217 : Nat.count Nat.Prime 217 = 47 := count_composite_step (n := 216) counted_216 (by norm_num)
  have h218 : Nat.count Nat.Prime 218 = 47 := count_composite_step (n := 217) h217 (by norm_num)
  have h219 : Nat.count Nat.Prime 219 = 47 := count_composite_step (n := 218) h218 (by norm_num)
  have h220 : Nat.count Nat.Prime 220 = 47 := count_composite_step (n := 219) h219 (by norm_num)
  have h221 : Nat.count Nat.Prime 221 = 47 := count_composite_step (n := 220) h220 (by norm_num)
  have h222 : Nat.count Nat.Prime 222 = 47 := count_composite_step (n := 221) h221 (by norm_num)
  have h223 : Nat.count Nat.Prime 223 = 47 := count_composite_step (n := 222) h222 (by norm_num)
  have h224 : Nat.count Nat.Prime 224 = 48 := count_prime_step (n := 223) h223 (by norm_num)
  have h225 : Nat.count Nat.Prime 225 = 48 := count_composite_step (n := 224) h224 (by norm_num)
  have h226 : Nat.count Nat.Prime 226 = 48 := count_composite_step (n := 225) h225 (by norm_num)
  have h227 : Nat.count Nat.Prime 227 = 48 := count_composite_step (n := 226) h226 (by norm_num)
  have h228 : Nat.count Nat.Prime 228 = 49 := count_prime_step (n := 227) h227 (by norm_num)
  have h229 : Nat.count Nat.Prime 229 = 49 := count_composite_step (n := 228) h228 (by norm_num)
  have h230 : Nat.count Nat.Prime 230 = 50 := count_prime_step (n := 229) h229 (by norm_num)
  have h231 : Nat.count Nat.Prime 231 = 50 := count_composite_step (n := 230) h230 (by norm_num)
  have h232 : Nat.count Nat.Prime 232 = 50 := count_composite_step (n := 231) h231 (by norm_num)
  have h233 : Nat.count Nat.Prime 233 = 50 := count_composite_step (n := 232) h232 (by norm_num)
  have h234 : Nat.count Nat.Prime 234 = 51 := count_prime_step (n := 233) h233 (by norm_num)
  have h235 : Nat.count Nat.Prime 235 = 51 := count_composite_step (n := 234) h234 (by norm_num)
  have h236 : Nat.count Nat.Prime 236 = 51 := count_composite_step (n := 235) h235 (by norm_num)
  have h237 : Nat.count Nat.Prime 237 = 51 := count_composite_step (n := 236) h236 (by norm_num)
  have h238 : Nat.count Nat.Prime 238 = 51 := count_composite_step (n := 237) h237 (by norm_num)
  have h239 : Nat.count Nat.Prime 239 = 51 := count_composite_step (n := 238) h238 (by norm_num)
  have h240 : Nat.count Nat.Prime 240 = 52 := count_prime_step (n := 239) h239 (by norm_num)
  exact h240

private theorem counted_264 : Nat.count Nat.Prime 264 = 56 := by
  have h241 : Nat.count Nat.Prime 241 = 52 := count_composite_step (n := 240) counted_240 (by norm_num)
  have h242 : Nat.count Nat.Prime 242 = 53 := count_prime_step (n := 241) h241 (by norm_num)
  have h243 : Nat.count Nat.Prime 243 = 53 := count_composite_step (n := 242) h242 (by norm_num)
  have h244 : Nat.count Nat.Prime 244 = 53 := count_composite_step (n := 243) h243 (by norm_num)
  have h245 : Nat.count Nat.Prime 245 = 53 := count_composite_step (n := 244) h244 (by norm_num)
  have h246 : Nat.count Nat.Prime 246 = 53 := count_composite_step (n := 245) h245 (by norm_num)
  have h247 : Nat.count Nat.Prime 247 = 53 := count_composite_step (n := 246) h246 (by norm_num)
  have h248 : Nat.count Nat.Prime 248 = 53 := count_composite_step (n := 247) h247 (by norm_num)
  have h249 : Nat.count Nat.Prime 249 = 53 := count_composite_step (n := 248) h248 (by norm_num)
  have h250 : Nat.count Nat.Prime 250 = 53 := count_composite_step (n := 249) h249 (by norm_num)
  have h251 : Nat.count Nat.Prime 251 = 53 := count_composite_step (n := 250) h250 (by norm_num)
  have h252 : Nat.count Nat.Prime 252 = 54 := count_prime_step (n := 251) h251 (by norm_num)
  have h253 : Nat.count Nat.Prime 253 = 54 := count_composite_step (n := 252) h252 (by norm_num)
  have h254 : Nat.count Nat.Prime 254 = 54 := count_composite_step (n := 253) h253 (by norm_num)
  have h255 : Nat.count Nat.Prime 255 = 54 := count_composite_step (n := 254) h254 (by norm_num)
  have h256 : Nat.count Nat.Prime 256 = 54 := count_composite_step (n := 255) h255 (by norm_num)
  have h257 : Nat.count Nat.Prime 257 = 54 := count_composite_step (n := 256) h256 (by norm_num)
  have h258 : Nat.count Nat.Prime 258 = 55 := count_prime_step (n := 257) h257 (by norm_num)
  have h259 : Nat.count Nat.Prime 259 = 55 := count_composite_step (n := 258) h258 (by norm_num)
  have h260 : Nat.count Nat.Prime 260 = 55 := count_composite_step (n := 259) h259 (by norm_num)
  have h261 : Nat.count Nat.Prime 261 = 55 := count_composite_step (n := 260) h260 (by norm_num)
  have h262 : Nat.count Nat.Prime 262 = 55 := count_composite_step (n := 261) h261 (by norm_num)
  have h263 : Nat.count Nat.Prime 263 = 55 := count_composite_step (n := 262) h262 (by norm_num)
  have h264 : Nat.count Nat.Prime 264 = 56 := count_prime_step (n := 263) h263 (by norm_num)
  exact h264

private theorem counted_283 : Nat.count Nat.Prime 283 = 60 := by
  have h265 : Nat.count Nat.Prime 265 = 56 := count_composite_step (n := 264) counted_264 (by norm_num)
  have h266 : Nat.count Nat.Prime 266 = 56 := count_composite_step (n := 265) h265 (by norm_num)
  have h267 : Nat.count Nat.Prime 267 = 56 := count_composite_step (n := 266) h266 (by norm_num)
  have h268 : Nat.count Nat.Prime 268 = 56 := count_composite_step (n := 267) h267 (by norm_num)
  have h269 : Nat.count Nat.Prime 269 = 56 := count_composite_step (n := 268) h268 (by norm_num)
  have h270 : Nat.count Nat.Prime 270 = 57 := count_prime_step (n := 269) h269 (by norm_num)
  have h271 : Nat.count Nat.Prime 271 = 57 := count_composite_step (n := 270) h270 (by norm_num)
  have h272 : Nat.count Nat.Prime 272 = 58 := count_prime_step (n := 271) h271 (by norm_num)
  have h273 : Nat.count Nat.Prime 273 = 58 := count_composite_step (n := 272) h272 (by norm_num)
  have h274 : Nat.count Nat.Prime 274 = 58 := count_composite_step (n := 273) h273 (by norm_num)
  have h275 : Nat.count Nat.Prime 275 = 58 := count_composite_step (n := 274) h274 (by norm_num)
  have h276 : Nat.count Nat.Prime 276 = 58 := count_composite_step (n := 275) h275 (by norm_num)
  have h277 : Nat.count Nat.Prime 277 = 58 := count_composite_step (n := 276) h276 (by norm_num)
  have h278 : Nat.count Nat.Prime 278 = 59 := count_prime_step (n := 277) h277 (by norm_num)
  have h279 : Nat.count Nat.Prime 279 = 59 := count_composite_step (n := 278) h278 (by norm_num)
  have h280 : Nat.count Nat.Prime 280 = 59 := count_composite_step (n := 279) h279 (by norm_num)
  have h281 : Nat.count Nat.Prime 281 = 59 := count_composite_step (n := 280) h280 (by norm_num)
  have h282 : Nat.count Nat.Prime 282 = 60 := count_prime_step (n := 281) h281 (by norm_num)
  have h283 : Nat.count Nat.Prime 283 = 60 := count_composite_step (n := 282) h282 (by norm_num)
  exact h283

private theorem counted_288 : Nat.count Nat.Prime 288 = 61 := by
  have h284 : Nat.count Nat.Prime 284 = 61 := count_prime_step (n := 283) counted_283 (by norm_num)
  have h285 : Nat.count Nat.Prime 285 = 61 := count_composite_step (n := 284) h284 (by norm_num)
  have h286 : Nat.count Nat.Prime 286 = 61 := count_composite_step (n := 285) h285 (by norm_num)
  have h287 : Nat.count Nat.Prime 287 = 61 := count_composite_step (n := 286) h286 (by norm_num)
  have h288 : Nat.count Nat.Prime 288 = 61 := count_composite_step (n := 287) h287 (by norm_num)
  exact h288

private theorem counted_312 : Nat.count Nat.Prime 312 = 64 := by
  have h289 : Nat.count Nat.Prime 289 = 61 := count_composite_step (n := 288) counted_288 (by norm_num)
  have h290 : Nat.count Nat.Prime 290 = 61 := count_composite_step (n := 289) h289 (by norm_num)
  have h291 : Nat.count Nat.Prime 291 = 61 := count_composite_step (n := 290) h290 (by norm_num)
  have h292 : Nat.count Nat.Prime 292 = 61 := count_composite_step (n := 291) h291 (by norm_num)
  have h293 : Nat.count Nat.Prime 293 = 61 := count_composite_step (n := 292) h292 (by norm_num)
  have h294 : Nat.count Nat.Prime 294 = 62 := count_prime_step (n := 293) h293 (by norm_num)
  have h295 : Nat.count Nat.Prime 295 = 62 := count_composite_step (n := 294) h294 (by norm_num)
  have h296 : Nat.count Nat.Prime 296 = 62 := count_composite_step (n := 295) h295 (by norm_num)
  have h297 : Nat.count Nat.Prime 297 = 62 := count_composite_step (n := 296) h296 (by norm_num)
  have h298 : Nat.count Nat.Prime 298 = 62 := count_composite_step (n := 297) h297 (by norm_num)
  have h299 : Nat.count Nat.Prime 299 = 62 := count_composite_step (n := 298) h298 (by norm_num)
  have h300 : Nat.count Nat.Prime 300 = 62 := count_composite_step (n := 299) h299 (by norm_num)
  have h301 : Nat.count Nat.Prime 301 = 62 := count_composite_step (n := 300) h300 (by norm_num)
  have h302 : Nat.count Nat.Prime 302 = 62 := count_composite_step (n := 301) h301 (by norm_num)
  have h303 : Nat.count Nat.Prime 303 = 62 := count_composite_step (n := 302) h302 (by norm_num)
  have h304 : Nat.count Nat.Prime 304 = 62 := count_composite_step (n := 303) h303 (by norm_num)
  have h305 : Nat.count Nat.Prime 305 = 62 := count_composite_step (n := 304) h304 (by norm_num)
  have h306 : Nat.count Nat.Prime 306 = 62 := count_composite_step (n := 305) h305 (by norm_num)
  have h307 : Nat.count Nat.Prime 307 = 62 := count_composite_step (n := 306) h306 (by norm_num)
  have h308 : Nat.count Nat.Prime 308 = 63 := count_prime_step (n := 307) h307 (by norm_num)
  have h309 : Nat.count Nat.Prime 309 = 63 := count_composite_step (n := 308) h308 (by norm_num)
  have h310 : Nat.count Nat.Prime 310 = 63 := count_composite_step (n := 309) h309 (by norm_num)
  have h311 : Nat.count Nat.Prime 311 = 63 := count_composite_step (n := 310) h310 (by norm_num)
  have h312 : Nat.count Nat.Prime 312 = 64 := count_prime_step (n := 311) h311 (by norm_num)
  exact h312

private theorem counted_336 : Nat.count Nat.Prime 336 = 67 := by
  have h313 : Nat.count Nat.Prime 313 = 64 := count_composite_step (n := 312) counted_312 (by norm_num)
  have h314 : Nat.count Nat.Prime 314 = 65 := count_prime_step (n := 313) h313 (by norm_num)
  have h315 : Nat.count Nat.Prime 315 = 65 := count_composite_step (n := 314) h314 (by norm_num)
  have h316 : Nat.count Nat.Prime 316 = 65 := count_composite_step (n := 315) h315 (by norm_num)
  have h317 : Nat.count Nat.Prime 317 = 65 := count_composite_step (n := 316) h316 (by norm_num)
  have h318 : Nat.count Nat.Prime 318 = 66 := count_prime_step (n := 317) h317 (by norm_num)
  have h319 : Nat.count Nat.Prime 319 = 66 := count_composite_step (n := 318) h318 (by norm_num)
  have h320 : Nat.count Nat.Prime 320 = 66 := count_composite_step (n := 319) h319 (by norm_num)
  have h321 : Nat.count Nat.Prime 321 = 66 := count_composite_step (n := 320) h320 (by norm_num)
  have h322 : Nat.count Nat.Prime 322 = 66 := count_composite_step (n := 321) h321 (by norm_num)
  have h323 : Nat.count Nat.Prime 323 = 66 := count_composite_step (n := 322) h322 (by norm_num)
  have h324 : Nat.count Nat.Prime 324 = 66 := count_composite_step (n := 323) h323 (by norm_num)
  have h325 : Nat.count Nat.Prime 325 = 66 := count_composite_step (n := 324) h324 (by norm_num)
  have h326 : Nat.count Nat.Prime 326 = 66 := count_composite_step (n := 325) h325 (by norm_num)
  have h327 : Nat.count Nat.Prime 327 = 66 := count_composite_step (n := 326) h326 (by norm_num)
  have h328 : Nat.count Nat.Prime 328 = 66 := count_composite_step (n := 327) h327 (by norm_num)
  have h329 : Nat.count Nat.Prime 329 = 66 := count_composite_step (n := 328) h328 (by norm_num)
  have h330 : Nat.count Nat.Prime 330 = 66 := count_composite_step (n := 329) h329 (by norm_num)
  have h331 : Nat.count Nat.Prime 331 = 66 := count_composite_step (n := 330) h330 (by norm_num)
  have h332 : Nat.count Nat.Prime 332 = 67 := count_prime_step (n := 331) h331 (by norm_num)
  have h333 : Nat.count Nat.Prime 333 = 67 := count_composite_step (n := 332) h332 (by norm_num)
  have h334 : Nat.count Nat.Prime 334 = 67 := count_composite_step (n := 333) h333 (by norm_num)
  have h335 : Nat.count Nat.Prime 335 = 67 := count_composite_step (n := 334) h334 (by norm_num)
  have h336 : Nat.count Nat.Prime 336 = 67 := count_composite_step (n := 335) h335 (by norm_num)
  exact h336

private theorem counted_353 : Nat.count Nat.Prime 353 = 70 := by
  have h337 : Nat.count Nat.Prime 337 = 67 := count_composite_step (n := 336) counted_336 (by norm_num)
  have h338 : Nat.count Nat.Prime 338 = 68 := count_prime_step (n := 337) h337 (by norm_num)
  have h339 : Nat.count Nat.Prime 339 = 68 := count_composite_step (n := 338) h338 (by norm_num)
  have h340 : Nat.count Nat.Prime 340 = 68 := count_composite_step (n := 339) h339 (by norm_num)
  have h341 : Nat.count Nat.Prime 341 = 68 := count_composite_step (n := 340) h340 (by norm_num)
  have h342 : Nat.count Nat.Prime 342 = 68 := count_composite_step (n := 341) h341 (by norm_num)
  have h343 : Nat.count Nat.Prime 343 = 68 := count_composite_step (n := 342) h342 (by norm_num)
  have h344 : Nat.count Nat.Prime 344 = 68 := count_composite_step (n := 343) h343 (by norm_num)
  have h345 : Nat.count Nat.Prime 345 = 68 := count_composite_step (n := 344) h344 (by norm_num)
  have h346 : Nat.count Nat.Prime 346 = 68 := count_composite_step (n := 345) h345 (by norm_num)
  have h347 : Nat.count Nat.Prime 347 = 68 := count_composite_step (n := 346) h346 (by norm_num)
  have h348 : Nat.count Nat.Prime 348 = 69 := count_prime_step (n := 347) h347 (by norm_num)
  have h349 : Nat.count Nat.Prime 349 = 69 := count_composite_step (n := 348) h348 (by norm_num)
  have h350 : Nat.count Nat.Prime 350 = 70 := count_prime_step (n := 349) h349 (by norm_num)
  have h351 : Nat.count Nat.Prime 351 = 70 := count_composite_step (n := 350) h350 (by norm_num)
  have h352 : Nat.count Nat.Prime 352 = 70 := count_composite_step (n := 351) h351 (by norm_num)
  have h353 : Nat.count Nat.Prime 353 = 70 := count_composite_step (n := 352) h352 (by norm_num)
  exact h353

private theorem counted_360 : Nat.count Nat.Prime 360 = 72 := by
  have h354 : Nat.count Nat.Prime 354 = 71 := count_prime_step (n := 353) counted_353 (by norm_num)
  have h355 : Nat.count Nat.Prime 355 = 71 := count_composite_step (n := 354) h354 (by norm_num)
  have h356 : Nat.count Nat.Prime 356 = 71 := count_composite_step (n := 355) h355 (by norm_num)
  have h357 : Nat.count Nat.Prime 357 = 71 := count_composite_step (n := 356) h356 (by norm_num)
  have h358 : Nat.count Nat.Prime 358 = 71 := count_composite_step (n := 357) h357 (by norm_num)
  have h359 : Nat.count Nat.Prime 359 = 71 := count_composite_step (n := 358) h358 (by norm_num)
  have h360 : Nat.count Nat.Prime 360 = 72 := count_prime_step (n := 359) h359 (by norm_num)
  exact h360

private theorem counted_384 : Nat.count Nat.Prime 384 = 76 := by
  have h361 : Nat.count Nat.Prime 361 = 72 := count_composite_step (n := 360) counted_360 (by norm_num)
  have h362 : Nat.count Nat.Prime 362 = 72 := count_composite_step (n := 361) h361 (by norm_num)
  have h363 : Nat.count Nat.Prime 363 = 72 := count_composite_step (n := 362) h362 (by norm_num)
  have h364 : Nat.count Nat.Prime 364 = 72 := count_composite_step (n := 363) h363 (by norm_num)
  have h365 : Nat.count Nat.Prime 365 = 72 := count_composite_step (n := 364) h364 (by norm_num)
  have h366 : Nat.count Nat.Prime 366 = 72 := count_composite_step (n := 365) h365 (by norm_num)
  have h367 : Nat.count Nat.Prime 367 = 72 := count_composite_step (n := 366) h366 (by norm_num)
  have h368 : Nat.count Nat.Prime 368 = 73 := count_prime_step (n := 367) h367 (by norm_num)
  have h369 : Nat.count Nat.Prime 369 = 73 := count_composite_step (n := 368) h368 (by norm_num)
  have h370 : Nat.count Nat.Prime 370 = 73 := count_composite_step (n := 369) h369 (by norm_num)
  have h371 : Nat.count Nat.Prime 371 = 73 := count_composite_step (n := 370) h370 (by norm_num)
  have h372 : Nat.count Nat.Prime 372 = 73 := count_composite_step (n := 371) h371 (by norm_num)
  have h373 : Nat.count Nat.Prime 373 = 73 := count_composite_step (n := 372) h372 (by norm_num)
  have h374 : Nat.count Nat.Prime 374 = 74 := count_prime_step (n := 373) h373 (by norm_num)
  have h375 : Nat.count Nat.Prime 375 = 74 := count_composite_step (n := 374) h374 (by norm_num)
  have h376 : Nat.count Nat.Prime 376 = 74 := count_composite_step (n := 375) h375 (by norm_num)
  have h377 : Nat.count Nat.Prime 377 = 74 := count_composite_step (n := 376) h376 (by norm_num)
  have h378 : Nat.count Nat.Prime 378 = 74 := count_composite_step (n := 377) h377 (by norm_num)
  have h379 : Nat.count Nat.Prime 379 = 74 := count_composite_step (n := 378) h378 (by norm_num)
  have h380 : Nat.count Nat.Prime 380 = 75 := count_prime_step (n := 379) h379 (by norm_num)
  have h381 : Nat.count Nat.Prime 381 = 75 := count_composite_step (n := 380) h380 (by norm_num)
  have h382 : Nat.count Nat.Prime 382 = 75 := count_composite_step (n := 381) h381 (by norm_num)
  have h383 : Nat.count Nat.Prime 383 = 75 := count_composite_step (n := 382) h382 (by norm_num)
  have h384 : Nat.count Nat.Prime 384 = 76 := count_prime_step (n := 383) h383 (by norm_num)
  exact h384

private theorem counted_408 : Nat.count Nat.Prime 408 = 79 := by
  have h385 : Nat.count Nat.Prime 385 = 76 := count_composite_step (n := 384) counted_384 (by norm_num)
  have h386 : Nat.count Nat.Prime 386 = 76 := count_composite_step (n := 385) h385 (by norm_num)
  have h387 : Nat.count Nat.Prime 387 = 76 := count_composite_step (n := 386) h386 (by norm_num)
  have h388 : Nat.count Nat.Prime 388 = 76 := count_composite_step (n := 387) h387 (by norm_num)
  have h389 : Nat.count Nat.Prime 389 = 76 := count_composite_step (n := 388) h388 (by norm_num)
  have h390 : Nat.count Nat.Prime 390 = 77 := count_prime_step (n := 389) h389 (by norm_num)
  have h391 : Nat.count Nat.Prime 391 = 77 := count_composite_step (n := 390) h390 (by norm_num)
  have h392 : Nat.count Nat.Prime 392 = 77 := count_composite_step (n := 391) h391 (by norm_num)
  have h393 : Nat.count Nat.Prime 393 = 77 := count_composite_step (n := 392) h392 (by norm_num)
  have h394 : Nat.count Nat.Prime 394 = 77 := count_composite_step (n := 393) h393 (by norm_num)
  have h395 : Nat.count Nat.Prime 395 = 77 := count_composite_step (n := 394) h394 (by norm_num)
  have h396 : Nat.count Nat.Prime 396 = 77 := count_composite_step (n := 395) h395 (by norm_num)
  have h397 : Nat.count Nat.Prime 397 = 77 := count_composite_step (n := 396) h396 (by norm_num)
  have h398 : Nat.count Nat.Prime 398 = 78 := count_prime_step (n := 397) h397 (by norm_num)
  have h399 : Nat.count Nat.Prime 399 = 78 := count_composite_step (n := 398) h398 (by norm_num)
  have h400 : Nat.count Nat.Prime 400 = 78 := count_composite_step (n := 399) h399 (by norm_num)
  have h401 : Nat.count Nat.Prime 401 = 78 := count_composite_step (n := 400) h400 (by norm_num)
  have h402 : Nat.count Nat.Prime 402 = 79 := count_prime_step (n := 401) h401 (by norm_num)
  have h403 : Nat.count Nat.Prime 403 = 79 := count_composite_step (n := 402) h402 (by norm_num)
  have h404 : Nat.count Nat.Prime 404 = 79 := count_composite_step (n := 403) h403 (by norm_num)
  have h405 : Nat.count Nat.Prime 405 = 79 := count_composite_step (n := 404) h404 (by norm_num)
  have h406 : Nat.count Nat.Prime 406 = 79 := count_composite_step (n := 405) h405 (by norm_num)
  have h407 : Nat.count Nat.Prime 407 = 79 := count_composite_step (n := 406) h406 (by norm_num)
  have h408 : Nat.count Nat.Prime 408 = 79 := count_composite_step (n := 407) h407 (by norm_num)
  exact h408

private theorem counted_432 : Nat.count Nat.Prime 432 = 83 := by
  have h409 : Nat.count Nat.Prime 409 = 79 := count_composite_step (n := 408) counted_408 (by norm_num)
  have h410 : Nat.count Nat.Prime 410 = 80 := count_prime_step (n := 409) h409 (by norm_num)
  have h411 : Nat.count Nat.Prime 411 = 80 := count_composite_step (n := 410) h410 (by norm_num)
  have h412 : Nat.count Nat.Prime 412 = 80 := count_composite_step (n := 411) h411 (by norm_num)
  have h413 : Nat.count Nat.Prime 413 = 80 := count_composite_step (n := 412) h412 (by norm_num)
  have h414 : Nat.count Nat.Prime 414 = 80 := count_composite_step (n := 413) h413 (by norm_num)
  have h415 : Nat.count Nat.Prime 415 = 80 := count_composite_step (n := 414) h414 (by norm_num)
  have h416 : Nat.count Nat.Prime 416 = 80 := count_composite_step (n := 415) h415 (by norm_num)
  have h417 : Nat.count Nat.Prime 417 = 80 := count_composite_step (n := 416) h416 (by norm_num)
  have h418 : Nat.count Nat.Prime 418 = 80 := count_composite_step (n := 417) h417 (by norm_num)
  have h419 : Nat.count Nat.Prime 419 = 80 := count_composite_step (n := 418) h418 (by norm_num)
  have h420 : Nat.count Nat.Prime 420 = 81 := count_prime_step (n := 419) h419 (by norm_num)
  have h421 : Nat.count Nat.Prime 421 = 81 := count_composite_step (n := 420) h420 (by norm_num)
  have h422 : Nat.count Nat.Prime 422 = 82 := count_prime_step (n := 421) h421 (by norm_num)
  have h423 : Nat.count Nat.Prime 423 = 82 := count_composite_step (n := 422) h422 (by norm_num)
  have h424 : Nat.count Nat.Prime 424 = 82 := count_composite_step (n := 423) h423 (by norm_num)
  have h425 : Nat.count Nat.Prime 425 = 82 := count_composite_step (n := 424) h424 (by norm_num)
  have h426 : Nat.count Nat.Prime 426 = 82 := count_composite_step (n := 425) h425 (by norm_num)
  have h427 : Nat.count Nat.Prime 427 = 82 := count_composite_step (n := 426) h426 (by norm_num)
  have h428 : Nat.count Nat.Prime 428 = 82 := count_composite_step (n := 427) h427 (by norm_num)
  have h429 : Nat.count Nat.Prime 429 = 82 := count_composite_step (n := 428) h428 (by norm_num)
  have h430 : Nat.count Nat.Prime 430 = 82 := count_composite_step (n := 429) h429 (by norm_num)
  have h431 : Nat.count Nat.Prime 431 = 82 := count_composite_step (n := 430) h430 (by norm_num)
  have h432 : Nat.count Nat.Prime 432 = 83 := count_prime_step (n := 431) h431 (by norm_num)
  exact h432

private theorem counted_456 : Nat.count Nat.Prime 456 = 87 := by
  have h433 : Nat.count Nat.Prime 433 = 83 := count_composite_step (n := 432) counted_432 (by norm_num)
  have h434 : Nat.count Nat.Prime 434 = 84 := count_prime_step (n := 433) h433 (by norm_num)
  have h435 : Nat.count Nat.Prime 435 = 84 := count_composite_step (n := 434) h434 (by norm_num)
  have h436 : Nat.count Nat.Prime 436 = 84 := count_composite_step (n := 435) h435 (by norm_num)
  have h437 : Nat.count Nat.Prime 437 = 84 := count_composite_step (n := 436) h436 (by norm_num)
  have h438 : Nat.count Nat.Prime 438 = 84 := count_composite_step (n := 437) h437 (by norm_num)
  have h439 : Nat.count Nat.Prime 439 = 84 := count_composite_step (n := 438) h438 (by norm_num)
  have h440 : Nat.count Nat.Prime 440 = 85 := count_prime_step (n := 439) h439 (by norm_num)
  have h441 : Nat.count Nat.Prime 441 = 85 := count_composite_step (n := 440) h440 (by norm_num)
  have h442 : Nat.count Nat.Prime 442 = 85 := count_composite_step (n := 441) h441 (by norm_num)
  have h443 : Nat.count Nat.Prime 443 = 85 := count_composite_step (n := 442) h442 (by norm_num)
  have h444 : Nat.count Nat.Prime 444 = 86 := count_prime_step (n := 443) h443 (by norm_num)
  have h445 : Nat.count Nat.Prime 445 = 86 := count_composite_step (n := 444) h444 (by norm_num)
  have h446 : Nat.count Nat.Prime 446 = 86 := count_composite_step (n := 445) h445 (by norm_num)
  have h447 : Nat.count Nat.Prime 447 = 86 := count_composite_step (n := 446) h446 (by norm_num)
  have h448 : Nat.count Nat.Prime 448 = 86 := count_composite_step (n := 447) h447 (by norm_num)
  have h449 : Nat.count Nat.Prime 449 = 86 := count_composite_step (n := 448) h448 (by norm_num)
  have h450 : Nat.count Nat.Prime 450 = 87 := count_prime_step (n := 449) h449 (by norm_num)
  have h451 : Nat.count Nat.Prime 451 = 87 := count_composite_step (n := 450) h450 (by norm_num)
  have h452 : Nat.count Nat.Prime 452 = 87 := count_composite_step (n := 451) h451 (by norm_num)
  have h453 : Nat.count Nat.Prime 453 = 87 := count_composite_step (n := 452) h452 (by norm_num)
  have h454 : Nat.count Nat.Prime 454 = 87 := count_composite_step (n := 453) h453 (by norm_num)
  have h455 : Nat.count Nat.Prime 455 = 87 := count_composite_step (n := 454) h454 (by norm_num)
  have h456 : Nat.count Nat.Prime 456 = 87 := count_composite_step (n := 455) h455 (by norm_num)
  exact h456

private theorem counted_461 : Nat.count Nat.Prime 461 = 88 := by
  have h457 : Nat.count Nat.Prime 457 = 87 := count_composite_step (n := 456) counted_456 (by norm_num)
  have h458 : Nat.count Nat.Prime 458 = 88 := count_prime_step (n := 457) h457 (by norm_num)
  have h459 : Nat.count Nat.Prime 459 = 88 := count_composite_step (n := 458) h458 (by norm_num)
  have h460 : Nat.count Nat.Prime 460 = 88 := count_composite_step (n := 459) h459 (by norm_num)
  have h461 : Nat.count Nat.Prime 461 = 88 := count_composite_step (n := 460) h460 (by norm_num)
  exact h461

private theorem counted_480 : Nat.count Nat.Prime 480 = 92 := by
  have h462 : Nat.count Nat.Prime 462 = 89 := count_prime_step (n := 461) counted_461 (by norm_num)
  have h463 : Nat.count Nat.Prime 463 = 89 := count_composite_step (n := 462) h462 (by norm_num)
  have h464 : Nat.count Nat.Prime 464 = 90 := count_prime_step (n := 463) h463 (by norm_num)
  have h465 : Nat.count Nat.Prime 465 = 90 := count_composite_step (n := 464) h464 (by norm_num)
  have h466 : Nat.count Nat.Prime 466 = 90 := count_composite_step (n := 465) h465 (by norm_num)
  have h467 : Nat.count Nat.Prime 467 = 90 := count_composite_step (n := 466) h466 (by norm_num)
  have h468 : Nat.count Nat.Prime 468 = 91 := count_prime_step (n := 467) h467 (by norm_num)
  have h469 : Nat.count Nat.Prime 469 = 91 := count_composite_step (n := 468) h468 (by norm_num)
  have h470 : Nat.count Nat.Prime 470 = 91 := count_composite_step (n := 469) h469 (by norm_num)
  have h471 : Nat.count Nat.Prime 471 = 91 := count_composite_step (n := 470) h470 (by norm_num)
  have h472 : Nat.count Nat.Prime 472 = 91 := count_composite_step (n := 471) h471 (by norm_num)
  have h473 : Nat.count Nat.Prime 473 = 91 := count_composite_step (n := 472) h472 (by norm_num)
  have h474 : Nat.count Nat.Prime 474 = 91 := count_composite_step (n := 473) h473 (by norm_num)
  have h475 : Nat.count Nat.Prime 475 = 91 := count_composite_step (n := 474) h474 (by norm_num)
  have h476 : Nat.count Nat.Prime 476 = 91 := count_composite_step (n := 475) h475 (by norm_num)
  have h477 : Nat.count Nat.Prime 477 = 91 := count_composite_step (n := 476) h476 (by norm_num)
  have h478 : Nat.count Nat.Prime 478 = 91 := count_composite_step (n := 477) h477 (by norm_num)
  have h479 : Nat.count Nat.Prime 479 = 91 := count_composite_step (n := 478) h478 (by norm_num)
  have h480 : Nat.count Nat.Prime 480 = 92 := count_prime_step (n := 479) h479 (by norm_num)
  exact h480

private theorem counted_504 : Nat.count Nat.Prime 504 = 96 := by
  have h481 : Nat.count Nat.Prime 481 = 92 := count_composite_step (n := 480) counted_480 (by norm_num)
  have h482 : Nat.count Nat.Prime 482 = 92 := count_composite_step (n := 481) h481 (by norm_num)
  have h483 : Nat.count Nat.Prime 483 = 92 := count_composite_step (n := 482) h482 (by norm_num)
  have h484 : Nat.count Nat.Prime 484 = 92 := count_composite_step (n := 483) h483 (by norm_num)
  have h485 : Nat.count Nat.Prime 485 = 92 := count_composite_step (n := 484) h484 (by norm_num)
  have h486 : Nat.count Nat.Prime 486 = 92 := count_composite_step (n := 485) h485 (by norm_num)
  have h487 : Nat.count Nat.Prime 487 = 92 := count_composite_step (n := 486) h486 (by norm_num)
  have h488 : Nat.count Nat.Prime 488 = 93 := count_prime_step (n := 487) h487 (by norm_num)
  have h489 : Nat.count Nat.Prime 489 = 93 := count_composite_step (n := 488) h488 (by norm_num)
  have h490 : Nat.count Nat.Prime 490 = 93 := count_composite_step (n := 489) h489 (by norm_num)
  have h491 : Nat.count Nat.Prime 491 = 93 := count_composite_step (n := 490) h490 (by norm_num)
  have h492 : Nat.count Nat.Prime 492 = 94 := count_prime_step (n := 491) h491 (by norm_num)
  have h493 : Nat.count Nat.Prime 493 = 94 := count_composite_step (n := 492) h492 (by norm_num)
  have h494 : Nat.count Nat.Prime 494 = 94 := count_composite_step (n := 493) h493 (by norm_num)
  have h495 : Nat.count Nat.Prime 495 = 94 := count_composite_step (n := 494) h494 (by norm_num)
  have h496 : Nat.count Nat.Prime 496 = 94 := count_composite_step (n := 495) h495 (by norm_num)
  have h497 : Nat.count Nat.Prime 497 = 94 := count_composite_step (n := 496) h496 (by norm_num)
  have h498 : Nat.count Nat.Prime 498 = 94 := count_composite_step (n := 497) h497 (by norm_num)
  have h499 : Nat.count Nat.Prime 499 = 94 := count_composite_step (n := 498) h498 (by norm_num)
  have h500 : Nat.count Nat.Prime 500 = 95 := count_prime_step (n := 499) h499 (by norm_num)
  have h501 : Nat.count Nat.Prime 501 = 95 := count_composite_step (n := 500) h500 (by norm_num)
  have h502 : Nat.count Nat.Prime 502 = 95 := count_composite_step (n := 501) h501 (by norm_num)
  have h503 : Nat.count Nat.Prime 503 = 95 := count_composite_step (n := 502) h502 (by norm_num)
  have h504 : Nat.count Nat.Prime 504 = 96 := count_prime_step (n := 503) h503 (by norm_num)
  exact h504

private theorem counted_528 : Nat.count Nat.Prime 528 = 99 := by
  have h505 : Nat.count Nat.Prime 505 = 96 := count_composite_step (n := 504) counted_504 (by norm_num)
  have h506 : Nat.count Nat.Prime 506 = 96 := count_composite_step (n := 505) h505 (by norm_num)
  have h507 : Nat.count Nat.Prime 507 = 96 := count_composite_step (n := 506) h506 (by norm_num)
  have h508 : Nat.count Nat.Prime 508 = 96 := count_composite_step (n := 507) h507 (by norm_num)
  have h509 : Nat.count Nat.Prime 509 = 96 := count_composite_step (n := 508) h508 (by norm_num)
  have h510 : Nat.count Nat.Prime 510 = 97 := count_prime_step (n := 509) h509 (by norm_num)
  have h511 : Nat.count Nat.Prime 511 = 97 := count_composite_step (n := 510) h510 (by norm_num)
  have h512 : Nat.count Nat.Prime 512 = 97 := count_composite_step (n := 511) h511 (by norm_num)
  have h513 : Nat.count Nat.Prime 513 = 97 := count_composite_step (n := 512) h512 (by norm_num)
  have h514 : Nat.count Nat.Prime 514 = 97 := count_composite_step (n := 513) h513 (by norm_num)
  have h515 : Nat.count Nat.Prime 515 = 97 := count_composite_step (n := 514) h514 (by norm_num)
  have h516 : Nat.count Nat.Prime 516 = 97 := count_composite_step (n := 515) h515 (by norm_num)
  have h517 : Nat.count Nat.Prime 517 = 97 := count_composite_step (n := 516) h516 (by norm_num)
  have h518 : Nat.count Nat.Prime 518 = 97 := count_composite_step (n := 517) h517 (by norm_num)
  have h519 : Nat.count Nat.Prime 519 = 97 := count_composite_step (n := 518) h518 (by norm_num)
  have h520 : Nat.count Nat.Prime 520 = 97 := count_composite_step (n := 519) h519 (by norm_num)
  have h521 : Nat.count Nat.Prime 521 = 97 := count_composite_step (n := 520) h520 (by norm_num)
  have h522 : Nat.count Nat.Prime 522 = 98 := count_prime_step (n := 521) h521 (by norm_num)
  have h523 : Nat.count Nat.Prime 523 = 98 := count_composite_step (n := 522) h522 (by norm_num)
  have h524 : Nat.count Nat.Prime 524 = 99 := count_prime_step (n := 523) h523 (by norm_num)
  have h525 : Nat.count Nat.Prime 525 = 99 := count_composite_step (n := 524) h524 (by norm_num)
  have h526 : Nat.count Nat.Prime 526 = 99 := count_composite_step (n := 525) h525 (by norm_num)
  have h527 : Nat.count Nat.Prime 527 = 99 := count_composite_step (n := 526) h526 (by norm_num)
  have h528 : Nat.count Nat.Prime 528 = 99 := count_composite_step (n := 527) h527 (by norm_num)
  exact h528

private theorem counted_552 : Nat.count Nat.Prime 552 = 101 := by
  have h529 : Nat.count Nat.Prime 529 = 99 := count_composite_step (n := 528) counted_528 (by norm_num)
  have h530 : Nat.count Nat.Prime 530 = 99 := count_composite_step (n := 529) h529 (by norm_num)
  have h531 : Nat.count Nat.Prime 531 = 99 := count_composite_step (n := 530) h530 (by norm_num)
  have h532 : Nat.count Nat.Prime 532 = 99 := count_composite_step (n := 531) h531 (by norm_num)
  have h533 : Nat.count Nat.Prime 533 = 99 := count_composite_step (n := 532) h532 (by norm_num)
  have h534 : Nat.count Nat.Prime 534 = 99 := count_composite_step (n := 533) h533 (by norm_num)
  have h535 : Nat.count Nat.Prime 535 = 99 := count_composite_step (n := 534) h534 (by norm_num)
  have h536 : Nat.count Nat.Prime 536 = 99 := count_composite_step (n := 535) h535 (by norm_num)
  have h537 : Nat.count Nat.Prime 537 = 99 := count_composite_step (n := 536) h536 (by norm_num)
  have h538 : Nat.count Nat.Prime 538 = 99 := count_composite_step (n := 537) h537 (by norm_num)
  have h539 : Nat.count Nat.Prime 539 = 99 := count_composite_step (n := 538) h538 (by norm_num)
  have h540 : Nat.count Nat.Prime 540 = 99 := count_composite_step (n := 539) h539 (by norm_num)
  have h541 : Nat.count Nat.Prime 541 = 99 := count_composite_step (n := 540) h540 (by norm_num)
  have h542 : Nat.count Nat.Prime 542 = 100 := count_prime_step (n := 541) h541 (by norm_num)
  have h543 : Nat.count Nat.Prime 543 = 100 := count_composite_step (n := 542) h542 (by norm_num)
  have h544 : Nat.count Nat.Prime 544 = 100 := count_composite_step (n := 543) h543 (by norm_num)
  have h545 : Nat.count Nat.Prime 545 = 100 := count_composite_step (n := 544) h544 (by norm_num)
  have h546 : Nat.count Nat.Prime 546 = 100 := count_composite_step (n := 545) h545 (by norm_num)
  have h547 : Nat.count Nat.Prime 547 = 100 := count_composite_step (n := 546) h546 (by norm_num)
  have h548 : Nat.count Nat.Prime 548 = 101 := count_prime_step (n := 547) h547 (by norm_num)
  have h549 : Nat.count Nat.Prime 549 = 101 := count_composite_step (n := 548) h548 (by norm_num)
  have h550 : Nat.count Nat.Prime 550 = 101 := count_composite_step (n := 549) h549 (by norm_num)
  have h551 : Nat.count Nat.Prime 551 = 101 := count_composite_step (n := 550) h550 (by norm_num)
  have h552 : Nat.count Nat.Prime 552 = 101 := count_composite_step (n := 551) h551 (by norm_num)
  exact h552

private theorem counted_576 : Nat.count Nat.Prime 576 = 105 := by
  have h553 : Nat.count Nat.Prime 553 = 101 := count_composite_step (n := 552) counted_552 (by norm_num)
  have h554 : Nat.count Nat.Prime 554 = 101 := count_composite_step (n := 553) h553 (by norm_num)
  have h555 : Nat.count Nat.Prime 555 = 101 := count_composite_step (n := 554) h554 (by norm_num)
  have h556 : Nat.count Nat.Prime 556 = 101 := count_composite_step (n := 555) h555 (by norm_num)
  have h557 : Nat.count Nat.Prime 557 = 101 := count_composite_step (n := 556) h556 (by norm_num)
  have h558 : Nat.count Nat.Prime 558 = 102 := count_prime_step (n := 557) h557 (by norm_num)
  have h559 : Nat.count Nat.Prime 559 = 102 := count_composite_step (n := 558) h558 (by norm_num)
  have h560 : Nat.count Nat.Prime 560 = 102 := count_composite_step (n := 559) h559 (by norm_num)
  have h561 : Nat.count Nat.Prime 561 = 102 := count_composite_step (n := 560) h560 (by norm_num)
  have h562 : Nat.count Nat.Prime 562 = 102 := count_composite_step (n := 561) h561 (by norm_num)
  have h563 : Nat.count Nat.Prime 563 = 102 := count_composite_step (n := 562) h562 (by norm_num)
  have h564 : Nat.count Nat.Prime 564 = 103 := count_prime_step (n := 563) h563 (by norm_num)
  have h565 : Nat.count Nat.Prime 565 = 103 := count_composite_step (n := 564) h564 (by norm_num)
  have h566 : Nat.count Nat.Prime 566 = 103 := count_composite_step (n := 565) h565 (by norm_num)
  have h567 : Nat.count Nat.Prime 567 = 103 := count_composite_step (n := 566) h566 (by norm_num)
  have h568 : Nat.count Nat.Prime 568 = 103 := count_composite_step (n := 567) h567 (by norm_num)
  have h569 : Nat.count Nat.Prime 569 = 103 := count_composite_step (n := 568) h568 (by norm_num)
  have h570 : Nat.count Nat.Prime 570 = 104 := count_prime_step (n := 569) h569 (by norm_num)
  have h571 : Nat.count Nat.Prime 571 = 104 := count_composite_step (n := 570) h570 (by norm_num)
  have h572 : Nat.count Nat.Prime 572 = 105 := count_prime_step (n := 571) h571 (by norm_num)
  have h573 : Nat.count Nat.Prime 573 = 105 := count_composite_step (n := 572) h572 (by norm_num)
  have h574 : Nat.count Nat.Prime 574 = 105 := count_composite_step (n := 573) h573 (by norm_num)
  have h575 : Nat.count Nat.Prime 575 = 105 := count_composite_step (n := 574) h574 (by norm_num)
  have h576 : Nat.count Nat.Prime 576 = 105 := count_composite_step (n := 575) h575 (by norm_num)
  exact h576

private theorem counted_600 : Nat.count Nat.Prime 600 = 109 := by
  have h577 : Nat.count Nat.Prime 577 = 105 := count_composite_step (n := 576) counted_576 (by norm_num)
  have h578 : Nat.count Nat.Prime 578 = 106 := count_prime_step (n := 577) h577 (by norm_num)
  have h579 : Nat.count Nat.Prime 579 = 106 := count_composite_step (n := 578) h578 (by norm_num)
  have h580 : Nat.count Nat.Prime 580 = 106 := count_composite_step (n := 579) h579 (by norm_num)
  have h581 : Nat.count Nat.Prime 581 = 106 := count_composite_step (n := 580) h580 (by norm_num)
  have h582 : Nat.count Nat.Prime 582 = 106 := count_composite_step (n := 581) h581 (by norm_num)
  have h583 : Nat.count Nat.Prime 583 = 106 := count_composite_step (n := 582) h582 (by norm_num)
  have h584 : Nat.count Nat.Prime 584 = 106 := count_composite_step (n := 583) h583 (by norm_num)
  have h585 : Nat.count Nat.Prime 585 = 106 := count_composite_step (n := 584) h584 (by norm_num)
  have h586 : Nat.count Nat.Prime 586 = 106 := count_composite_step (n := 585) h585 (by norm_num)
  have h587 : Nat.count Nat.Prime 587 = 106 := count_composite_step (n := 586) h586 (by norm_num)
  have h588 : Nat.count Nat.Prime 588 = 107 := count_prime_step (n := 587) h587 (by norm_num)
  have h589 : Nat.count Nat.Prime 589 = 107 := count_composite_step (n := 588) h588 (by norm_num)
  have h590 : Nat.count Nat.Prime 590 = 107 := count_composite_step (n := 589) h589 (by norm_num)
  have h591 : Nat.count Nat.Prime 591 = 107 := count_composite_step (n := 590) h590 (by norm_num)
  have h592 : Nat.count Nat.Prime 592 = 107 := count_composite_step (n := 591) h591 (by norm_num)
  have h593 : Nat.count Nat.Prime 593 = 107 := count_composite_step (n := 592) h592 (by norm_num)
  have h594 : Nat.count Nat.Prime 594 = 108 := count_prime_step (n := 593) h593 (by norm_num)
  have h595 : Nat.count Nat.Prime 595 = 108 := count_composite_step (n := 594) h594 (by norm_num)
  have h596 : Nat.count Nat.Prime 596 = 108 := count_composite_step (n := 595) h595 (by norm_num)
  have h597 : Nat.count Nat.Prime 597 = 108 := count_composite_step (n := 596) h596 (by norm_num)
  have h598 : Nat.count Nat.Prime 598 = 108 := count_composite_step (n := 597) h597 (by norm_num)
  have h599 : Nat.count Nat.Prime 599 = 108 := count_composite_step (n := 598) h598 (by norm_num)
  have h600 : Nat.count Nat.Prime 600 = 109 := count_prime_step (n := 599) h599 (by norm_num)
  exact h600

private theorem counted_624 : Nat.count Nat.Prime 624 = 114 := by
  have h601 : Nat.count Nat.Prime 601 = 109 := count_composite_step (n := 600) counted_600 (by norm_num)
  have h602 : Nat.count Nat.Prime 602 = 110 := count_prime_step (n := 601) h601 (by norm_num)
  have h603 : Nat.count Nat.Prime 603 = 110 := count_composite_step (n := 602) h602 (by norm_num)
  have h604 : Nat.count Nat.Prime 604 = 110 := count_composite_step (n := 603) h603 (by norm_num)
  have h605 : Nat.count Nat.Prime 605 = 110 := count_composite_step (n := 604) h604 (by norm_num)
  have h606 : Nat.count Nat.Prime 606 = 110 := count_composite_step (n := 605) h605 (by norm_num)
  have h607 : Nat.count Nat.Prime 607 = 110 := count_composite_step (n := 606) h606 (by norm_num)
  have h608 : Nat.count Nat.Prime 608 = 111 := count_prime_step (n := 607) h607 (by norm_num)
  have h609 : Nat.count Nat.Prime 609 = 111 := count_composite_step (n := 608) h608 (by norm_num)
  have h610 : Nat.count Nat.Prime 610 = 111 := count_composite_step (n := 609) h609 (by norm_num)
  have h611 : Nat.count Nat.Prime 611 = 111 := count_composite_step (n := 610) h610 (by norm_num)
  have h612 : Nat.count Nat.Prime 612 = 111 := count_composite_step (n := 611) h611 (by norm_num)
  have h613 : Nat.count Nat.Prime 613 = 111 := count_composite_step (n := 612) h612 (by norm_num)
  have h614 : Nat.count Nat.Prime 614 = 112 := count_prime_step (n := 613) h613 (by norm_num)
  have h615 : Nat.count Nat.Prime 615 = 112 := count_composite_step (n := 614) h614 (by norm_num)
  have h616 : Nat.count Nat.Prime 616 = 112 := count_composite_step (n := 615) h615 (by norm_num)
  have h617 : Nat.count Nat.Prime 617 = 112 := count_composite_step (n := 616) h616 (by norm_num)
  have h618 : Nat.count Nat.Prime 618 = 113 := count_prime_step (n := 617) h617 (by norm_num)
  have h619 : Nat.count Nat.Prime 619 = 113 := count_composite_step (n := 618) h618 (by norm_num)
  have h620 : Nat.count Nat.Prime 620 = 114 := count_prime_step (n := 619) h619 (by norm_num)
  have h621 : Nat.count Nat.Prime 621 = 114 := count_composite_step (n := 620) h620 (by norm_num)
  have h622 : Nat.count Nat.Prime 622 = 114 := count_composite_step (n := 621) h621 (by norm_num)
  have h623 : Nat.count Nat.Prime 623 = 114 := count_composite_step (n := 622) h622 (by norm_num)
  have h624 : Nat.count Nat.Prime 624 = 114 := count_composite_step (n := 623) h623 (by norm_num)
  exact h624

private theorem counted_648 : Nat.count Nat.Prime 648 = 118 := by
  have h625 : Nat.count Nat.Prime 625 = 114 := count_composite_step (n := 624) counted_624 (by norm_num)
  have h626 : Nat.count Nat.Prime 626 = 114 := count_composite_step (n := 625) h625 (by norm_num)
  have h627 : Nat.count Nat.Prime 627 = 114 := count_composite_step (n := 626) h626 (by norm_num)
  have h628 : Nat.count Nat.Prime 628 = 114 := count_composite_step (n := 627) h627 (by norm_num)
  have h629 : Nat.count Nat.Prime 629 = 114 := count_composite_step (n := 628) h628 (by norm_num)
  have h630 : Nat.count Nat.Prime 630 = 114 := count_composite_step (n := 629) h629 (by norm_num)
  have h631 : Nat.count Nat.Prime 631 = 114 := count_composite_step (n := 630) h630 (by norm_num)
  have h632 : Nat.count Nat.Prime 632 = 115 := count_prime_step (n := 631) h631 (by norm_num)
  have h633 : Nat.count Nat.Prime 633 = 115 := count_composite_step (n := 632) h632 (by norm_num)
  have h634 : Nat.count Nat.Prime 634 = 115 := count_composite_step (n := 633) h633 (by norm_num)
  have h635 : Nat.count Nat.Prime 635 = 115 := count_composite_step (n := 634) h634 (by norm_num)
  have h636 : Nat.count Nat.Prime 636 = 115 := count_composite_step (n := 635) h635 (by norm_num)
  have h637 : Nat.count Nat.Prime 637 = 115 := count_composite_step (n := 636) h636 (by norm_num)
  have h638 : Nat.count Nat.Prime 638 = 115 := count_composite_step (n := 637) h637 (by norm_num)
  have h639 : Nat.count Nat.Prime 639 = 115 := count_composite_step (n := 638) h638 (by norm_num)
  have h640 : Nat.count Nat.Prime 640 = 115 := count_composite_step (n := 639) h639 (by norm_num)
  have h641 : Nat.count Nat.Prime 641 = 115 := count_composite_step (n := 640) h640 (by norm_num)
  have h642 : Nat.count Nat.Prime 642 = 116 := count_prime_step (n := 641) h641 (by norm_num)
  have h643 : Nat.count Nat.Prime 643 = 116 := count_composite_step (n := 642) h642 (by norm_num)
  have h644 : Nat.count Nat.Prime 644 = 117 := count_prime_step (n := 643) h643 (by norm_num)
  have h645 : Nat.count Nat.Prime 645 = 117 := count_composite_step (n := 644) h644 (by norm_num)
  have h646 : Nat.count Nat.Prime 646 = 117 := count_composite_step (n := 645) h645 (by norm_num)
  have h647 : Nat.count Nat.Prime 647 = 117 := count_composite_step (n := 646) h646 (by norm_num)
  have h648 : Nat.count Nat.Prime 648 = 118 := count_prime_step (n := 647) h647 (by norm_num)
  exact h648

private theorem counted_672 : Nat.count Nat.Prime 672 = 121 := by
  have h649 : Nat.count Nat.Prime 649 = 118 := count_composite_step (n := 648) counted_648 (by norm_num)
  have h650 : Nat.count Nat.Prime 650 = 118 := count_composite_step (n := 649) h649 (by norm_num)
  have h651 : Nat.count Nat.Prime 651 = 118 := count_composite_step (n := 650) h650 (by norm_num)
  have h652 : Nat.count Nat.Prime 652 = 118 := count_composite_step (n := 651) h651 (by norm_num)
  have h653 : Nat.count Nat.Prime 653 = 118 := count_composite_step (n := 652) h652 (by norm_num)
  have h654 : Nat.count Nat.Prime 654 = 119 := count_prime_step (n := 653) h653 (by norm_num)
  have h655 : Nat.count Nat.Prime 655 = 119 := count_composite_step (n := 654) h654 (by norm_num)
  have h656 : Nat.count Nat.Prime 656 = 119 := count_composite_step (n := 655) h655 (by norm_num)
  have h657 : Nat.count Nat.Prime 657 = 119 := count_composite_step (n := 656) h656 (by norm_num)
  have h658 : Nat.count Nat.Prime 658 = 119 := count_composite_step (n := 657) h657 (by norm_num)
  have h659 : Nat.count Nat.Prime 659 = 119 := count_composite_step (n := 658) h658 (by norm_num)
  have h660 : Nat.count Nat.Prime 660 = 120 := count_prime_step (n := 659) h659 (by norm_num)
  have h661 : Nat.count Nat.Prime 661 = 120 := count_composite_step (n := 660) h660 (by norm_num)
  have h662 : Nat.count Nat.Prime 662 = 121 := count_prime_step (n := 661) h661 (by norm_num)
  have h663 : Nat.count Nat.Prime 663 = 121 := count_composite_step (n := 662) h662 (by norm_num)
  have h664 : Nat.count Nat.Prime 664 = 121 := count_composite_step (n := 663) h663 (by norm_num)
  have h665 : Nat.count Nat.Prime 665 = 121 := count_composite_step (n := 664) h664 (by norm_num)
  have h666 : Nat.count Nat.Prime 666 = 121 := count_composite_step (n := 665) h665 (by norm_num)
  have h667 : Nat.count Nat.Prime 667 = 121 := count_composite_step (n := 666) h666 (by norm_num)
  have h668 : Nat.count Nat.Prime 668 = 121 := count_composite_step (n := 667) h667 (by norm_num)
  have h669 : Nat.count Nat.Prime 669 = 121 := count_composite_step (n := 668) h668 (by norm_num)
  have h670 : Nat.count Nat.Prime 670 = 121 := count_composite_step (n := 669) h669 (by norm_num)
  have h671 : Nat.count Nat.Prime 671 = 121 := count_composite_step (n := 670) h670 (by norm_num)
  have h672 : Nat.count Nat.Prime 672 = 121 := count_composite_step (n := 671) h671 (by norm_num)
  exact h672

private theorem counted_696 : Nat.count Nat.Prime 696 = 125 := by
  have h673 : Nat.count Nat.Prime 673 = 121 := count_composite_step (n := 672) counted_672 (by norm_num)
  have h674 : Nat.count Nat.Prime 674 = 122 := count_prime_step (n := 673) h673 (by norm_num)
  have h675 : Nat.count Nat.Prime 675 = 122 := count_composite_step (n := 674) h674 (by norm_num)
  have h676 : Nat.count Nat.Prime 676 = 122 := count_composite_step (n := 675) h675 (by norm_num)
  have h677 : Nat.count Nat.Prime 677 = 122 := count_composite_step (n := 676) h676 (by norm_num)
  have h678 : Nat.count Nat.Prime 678 = 123 := count_prime_step (n := 677) h677 (by norm_num)
  have h679 : Nat.count Nat.Prime 679 = 123 := count_composite_step (n := 678) h678 (by norm_num)
  have h680 : Nat.count Nat.Prime 680 = 123 := count_composite_step (n := 679) h679 (by norm_num)
  have h681 : Nat.count Nat.Prime 681 = 123 := count_composite_step (n := 680) h680 (by norm_num)
  have h682 : Nat.count Nat.Prime 682 = 123 := count_composite_step (n := 681) h681 (by norm_num)
  have h683 : Nat.count Nat.Prime 683 = 123 := count_composite_step (n := 682) h682 (by norm_num)
  have h684 : Nat.count Nat.Prime 684 = 124 := count_prime_step (n := 683) h683 (by norm_num)
  have h685 : Nat.count Nat.Prime 685 = 124 := count_composite_step (n := 684) h684 (by norm_num)
  have h686 : Nat.count Nat.Prime 686 = 124 := count_composite_step (n := 685) h685 (by norm_num)
  have h687 : Nat.count Nat.Prime 687 = 124 := count_composite_step (n := 686) h686 (by norm_num)
  have h688 : Nat.count Nat.Prime 688 = 124 := count_composite_step (n := 687) h687 (by norm_num)
  have h689 : Nat.count Nat.Prime 689 = 124 := count_composite_step (n := 688) h688 (by norm_num)
  have h690 : Nat.count Nat.Prime 690 = 124 := count_composite_step (n := 689) h689 (by norm_num)
  have h691 : Nat.count Nat.Prime 691 = 124 := count_composite_step (n := 690) h690 (by norm_num)
  have h692 : Nat.count Nat.Prime 692 = 125 := count_prime_step (n := 691) h691 (by norm_num)
  have h693 : Nat.count Nat.Prime 693 = 125 := count_composite_step (n := 692) h692 (by norm_num)
  have h694 : Nat.count Nat.Prime 694 = 125 := count_composite_step (n := 693) h693 (by norm_num)
  have h695 : Nat.count Nat.Prime 695 = 125 := count_composite_step (n := 694) h694 (by norm_num)
  have h696 : Nat.count Nat.Prime 696 = 125 := count_composite_step (n := 695) h695 (by norm_num)
  exact h696

private theorem counted_720 : Nat.count Nat.Prime 720 = 128 := by
  have h697 : Nat.count Nat.Prime 697 = 125 := count_composite_step (n := 696) counted_696 (by norm_num)
  have h698 : Nat.count Nat.Prime 698 = 125 := count_composite_step (n := 697) h697 (by norm_num)
  have h699 : Nat.count Nat.Prime 699 = 125 := count_composite_step (n := 698) h698 (by norm_num)
  have h700 : Nat.count Nat.Prime 700 = 125 := count_composite_step (n := 699) h699 (by norm_num)
  have h701 : Nat.count Nat.Prime 701 = 125 := count_composite_step (n := 700) h700 (by norm_num)
  have h702 : Nat.count Nat.Prime 702 = 126 := count_prime_step (n := 701) h701 (by norm_num)
  have h703 : Nat.count Nat.Prime 703 = 126 := count_composite_step (n := 702) h702 (by norm_num)
  have h704 : Nat.count Nat.Prime 704 = 126 := count_composite_step (n := 703) h703 (by norm_num)
  have h705 : Nat.count Nat.Prime 705 = 126 := count_composite_step (n := 704) h704 (by norm_num)
  have h706 : Nat.count Nat.Prime 706 = 126 := count_composite_step (n := 705) h705 (by norm_num)
  have h707 : Nat.count Nat.Prime 707 = 126 := count_composite_step (n := 706) h706 (by norm_num)
  have h708 : Nat.count Nat.Prime 708 = 126 := count_composite_step (n := 707) h707 (by norm_num)
  have h709 : Nat.count Nat.Prime 709 = 126 := count_composite_step (n := 708) h708 (by norm_num)
  have h710 : Nat.count Nat.Prime 710 = 127 := count_prime_step (n := 709) h709 (by norm_num)
  have h711 : Nat.count Nat.Prime 711 = 127 := count_composite_step (n := 710) h710 (by norm_num)
  have h712 : Nat.count Nat.Prime 712 = 127 := count_composite_step (n := 711) h711 (by norm_num)
  have h713 : Nat.count Nat.Prime 713 = 127 := count_composite_step (n := 712) h712 (by norm_num)
  have h714 : Nat.count Nat.Prime 714 = 127 := count_composite_step (n := 713) h713 (by norm_num)
  have h715 : Nat.count Nat.Prime 715 = 127 := count_composite_step (n := 714) h714 (by norm_num)
  have h716 : Nat.count Nat.Prime 716 = 127 := count_composite_step (n := 715) h715 (by norm_num)
  have h717 : Nat.count Nat.Prime 717 = 127 := count_composite_step (n := 716) h716 (by norm_num)
  have h718 : Nat.count Nat.Prime 718 = 127 := count_composite_step (n := 717) h717 (by norm_num)
  have h719 : Nat.count Nat.Prime 719 = 127 := count_composite_step (n := 718) h718 (by norm_num)
  have h720 : Nat.count Nat.Prime 720 = 128 := count_prime_step (n := 719) h719 (by norm_num)
  exact h720

private theorem counted_744 : Nat.count Nat.Prime 744 = 132 := by
  have h721 : Nat.count Nat.Prime 721 = 128 := count_composite_step (n := 720) counted_720 (by norm_num)
  have h722 : Nat.count Nat.Prime 722 = 128 := count_composite_step (n := 721) h721 (by norm_num)
  have h723 : Nat.count Nat.Prime 723 = 128 := count_composite_step (n := 722) h722 (by norm_num)
  have h724 : Nat.count Nat.Prime 724 = 128 := count_composite_step (n := 723) h723 (by norm_num)
  have h725 : Nat.count Nat.Prime 725 = 128 := count_composite_step (n := 724) h724 (by norm_num)
  have h726 : Nat.count Nat.Prime 726 = 128 := count_composite_step (n := 725) h725 (by norm_num)
  have h727 : Nat.count Nat.Prime 727 = 128 := count_composite_step (n := 726) h726 (by norm_num)
  have h728 : Nat.count Nat.Prime 728 = 129 := count_prime_step (n := 727) h727 (by norm_num)
  have h729 : Nat.count Nat.Prime 729 = 129 := count_composite_step (n := 728) h728 (by norm_num)
  have h730 : Nat.count Nat.Prime 730 = 129 := count_composite_step (n := 729) h729 (by norm_num)
  have h731 : Nat.count Nat.Prime 731 = 129 := count_composite_step (n := 730) h730 (by norm_num)
  have h732 : Nat.count Nat.Prime 732 = 129 := count_composite_step (n := 731) h731 (by norm_num)
  have h733 : Nat.count Nat.Prime 733 = 129 := count_composite_step (n := 732) h732 (by norm_num)
  have h734 : Nat.count Nat.Prime 734 = 130 := count_prime_step (n := 733) h733 (by norm_num)
  have h735 : Nat.count Nat.Prime 735 = 130 := count_composite_step (n := 734) h734 (by norm_num)
  have h736 : Nat.count Nat.Prime 736 = 130 := count_composite_step (n := 735) h735 (by norm_num)
  have h737 : Nat.count Nat.Prime 737 = 130 := count_composite_step (n := 736) h736 (by norm_num)
  have h738 : Nat.count Nat.Prime 738 = 130 := count_composite_step (n := 737) h737 (by norm_num)
  have h739 : Nat.count Nat.Prime 739 = 130 := count_composite_step (n := 738) h738 (by norm_num)
  have h740 : Nat.count Nat.Prime 740 = 131 := count_prime_step (n := 739) h739 (by norm_num)
  have h741 : Nat.count Nat.Prime 741 = 131 := count_composite_step (n := 740) h740 (by norm_num)
  have h742 : Nat.count Nat.Prime 742 = 131 := count_composite_step (n := 741) h741 (by norm_num)
  have h743 : Nat.count Nat.Prime 743 = 131 := count_composite_step (n := 742) h742 (by norm_num)
  have h744 : Nat.count Nat.Prime 744 = 132 := count_prime_step (n := 743) h743 (by norm_num)
  exact h744

private theorem counted_768 : Nat.count Nat.Prime 768 = 135 := by
  have h745 : Nat.count Nat.Prime 745 = 132 := count_composite_step (n := 744) counted_744 (by norm_num)
  have h746 : Nat.count Nat.Prime 746 = 132 := count_composite_step (n := 745) h745 (by norm_num)
  have h747 : Nat.count Nat.Prime 747 = 132 := count_composite_step (n := 746) h746 (by norm_num)
  have h748 : Nat.count Nat.Prime 748 = 132 := count_composite_step (n := 747) h747 (by norm_num)
  have h749 : Nat.count Nat.Prime 749 = 132 := count_composite_step (n := 748) h748 (by norm_num)
  have h750 : Nat.count Nat.Prime 750 = 132 := count_composite_step (n := 749) h749 (by norm_num)
  have h751 : Nat.count Nat.Prime 751 = 132 := count_composite_step (n := 750) h750 (by norm_num)
  have h752 : Nat.count Nat.Prime 752 = 133 := count_prime_step (n := 751) h751 (by norm_num)
  have h753 : Nat.count Nat.Prime 753 = 133 := count_composite_step (n := 752) h752 (by norm_num)
  have h754 : Nat.count Nat.Prime 754 = 133 := count_composite_step (n := 753) h753 (by norm_num)
  have h755 : Nat.count Nat.Prime 755 = 133 := count_composite_step (n := 754) h754 (by norm_num)
  have h756 : Nat.count Nat.Prime 756 = 133 := count_composite_step (n := 755) h755 (by norm_num)
  have h757 : Nat.count Nat.Prime 757 = 133 := count_composite_step (n := 756) h756 (by norm_num)
  have h758 : Nat.count Nat.Prime 758 = 134 := count_prime_step (n := 757) h757 (by norm_num)
  have h759 : Nat.count Nat.Prime 759 = 134 := count_composite_step (n := 758) h758 (by norm_num)
  have h760 : Nat.count Nat.Prime 760 = 134 := count_composite_step (n := 759) h759 (by norm_num)
  have h761 : Nat.count Nat.Prime 761 = 134 := count_composite_step (n := 760) h760 (by norm_num)
  have h762 : Nat.count Nat.Prime 762 = 135 := count_prime_step (n := 761) h761 (by norm_num)
  have h763 : Nat.count Nat.Prime 763 = 135 := count_composite_step (n := 762) h762 (by norm_num)
  have h764 : Nat.count Nat.Prime 764 = 135 := count_composite_step (n := 763) h763 (by norm_num)
  have h765 : Nat.count Nat.Prime 765 = 135 := count_composite_step (n := 764) h764 (by norm_num)
  have h766 : Nat.count Nat.Prime 766 = 135 := count_composite_step (n := 765) h765 (by norm_num)
  have h767 : Nat.count Nat.Prime 767 = 135 := count_composite_step (n := 766) h766 (by norm_num)
  have h768 : Nat.count Nat.Prime 768 = 135 := count_composite_step (n := 767) h767 (by norm_num)
  exact h768

private theorem counted_792 : Nat.count Nat.Prime 792 = 138 := by
  have h769 : Nat.count Nat.Prime 769 = 135 := count_composite_step (n := 768) counted_768 (by norm_num)
  have h770 : Nat.count Nat.Prime 770 = 136 := count_prime_step (n := 769) h769 (by norm_num)
  have h771 : Nat.count Nat.Prime 771 = 136 := count_composite_step (n := 770) h770 (by norm_num)
  have h772 : Nat.count Nat.Prime 772 = 136 := count_composite_step (n := 771) h771 (by norm_num)
  have h773 : Nat.count Nat.Prime 773 = 136 := count_composite_step (n := 772) h772 (by norm_num)
  have h774 : Nat.count Nat.Prime 774 = 137 := count_prime_step (n := 773) h773 (by norm_num)
  have h775 : Nat.count Nat.Prime 775 = 137 := count_composite_step (n := 774) h774 (by norm_num)
  have h776 : Nat.count Nat.Prime 776 = 137 := count_composite_step (n := 775) h775 (by norm_num)
  have h777 : Nat.count Nat.Prime 777 = 137 := count_composite_step (n := 776) h776 (by norm_num)
  have h778 : Nat.count Nat.Prime 778 = 137 := count_composite_step (n := 777) h777 (by norm_num)
  have h779 : Nat.count Nat.Prime 779 = 137 := count_composite_step (n := 778) h778 (by norm_num)
  have h780 : Nat.count Nat.Prime 780 = 137 := count_composite_step (n := 779) h779 (by norm_num)
  have h781 : Nat.count Nat.Prime 781 = 137 := count_composite_step (n := 780) h780 (by norm_num)
  have h782 : Nat.count Nat.Prime 782 = 137 := count_composite_step (n := 781) h781 (by norm_num)
  have h783 : Nat.count Nat.Prime 783 = 137 := count_composite_step (n := 782) h782 (by norm_num)
  have h784 : Nat.count Nat.Prime 784 = 137 := count_composite_step (n := 783) h783 (by norm_num)
  have h785 : Nat.count Nat.Prime 785 = 137 := count_composite_step (n := 784) h784 (by norm_num)
  have h786 : Nat.count Nat.Prime 786 = 137 := count_composite_step (n := 785) h785 (by norm_num)
  have h787 : Nat.count Nat.Prime 787 = 137 := count_composite_step (n := 786) h786 (by norm_num)
  have h788 : Nat.count Nat.Prime 788 = 138 := count_prime_step (n := 787) h787 (by norm_num)
  have h789 : Nat.count Nat.Prime 789 = 138 := count_composite_step (n := 788) h788 (by norm_num)
  have h790 : Nat.count Nat.Prime 790 = 138 := count_composite_step (n := 789) h789 (by norm_num)
  have h791 : Nat.count Nat.Prime 791 = 138 := count_composite_step (n := 790) h790 (by norm_num)
  have h792 : Nat.count Nat.Prime 792 = 138 := count_composite_step (n := 791) h791 (by norm_num)
  exact h792

private theorem counted_816 : Nat.count Nat.Prime 816 = 141 := by
  have h793 : Nat.count Nat.Prime 793 = 138 := count_composite_step (n := 792) counted_792 (by norm_num)
  have h794 : Nat.count Nat.Prime 794 = 138 := count_composite_step (n := 793) h793 (by norm_num)
  have h795 : Nat.count Nat.Prime 795 = 138 := count_composite_step (n := 794) h794 (by norm_num)
  have h796 : Nat.count Nat.Prime 796 = 138 := count_composite_step (n := 795) h795 (by norm_num)
  have h797 : Nat.count Nat.Prime 797 = 138 := count_composite_step (n := 796) h796 (by norm_num)
  have h798 : Nat.count Nat.Prime 798 = 139 := count_prime_step (n := 797) h797 (by norm_num)
  have h799 : Nat.count Nat.Prime 799 = 139 := count_composite_step (n := 798) h798 (by norm_num)
  have h800 : Nat.count Nat.Prime 800 = 139 := count_composite_step (n := 799) h799 (by norm_num)
  have h801 : Nat.count Nat.Prime 801 = 139 := count_composite_step (n := 800) h800 (by norm_num)
  have h802 : Nat.count Nat.Prime 802 = 139 := count_composite_step (n := 801) h801 (by norm_num)
  have h803 : Nat.count Nat.Prime 803 = 139 := count_composite_step (n := 802) h802 (by norm_num)
  have h804 : Nat.count Nat.Prime 804 = 139 := count_composite_step (n := 803) h803 (by norm_num)
  have h805 : Nat.count Nat.Prime 805 = 139 := count_composite_step (n := 804) h804 (by norm_num)
  have h806 : Nat.count Nat.Prime 806 = 139 := count_composite_step (n := 805) h805 (by norm_num)
  have h807 : Nat.count Nat.Prime 807 = 139 := count_composite_step (n := 806) h806 (by norm_num)
  have h808 : Nat.count Nat.Prime 808 = 139 := count_composite_step (n := 807) h807 (by norm_num)
  have h809 : Nat.count Nat.Prime 809 = 139 := count_composite_step (n := 808) h808 (by norm_num)
  have h810 : Nat.count Nat.Prime 810 = 140 := count_prime_step (n := 809) h809 (by norm_num)
  have h811 : Nat.count Nat.Prime 811 = 140 := count_composite_step (n := 810) h810 (by norm_num)
  have h812 : Nat.count Nat.Prime 812 = 141 := count_prime_step (n := 811) h811 (by norm_num)
  have h813 : Nat.count Nat.Prime 813 = 141 := count_composite_step (n := 812) h812 (by norm_num)
  have h814 : Nat.count Nat.Prime 814 = 141 := count_composite_step (n := 813) h813 (by norm_num)
  have h815 : Nat.count Nat.Prime 815 = 141 := count_composite_step (n := 814) h814 (by norm_num)
  have h816 : Nat.count Nat.Prime 816 = 141 := count_composite_step (n := 815) h815 (by norm_num)
  exact h816

private theorem counted_840 : Nat.count Nat.Prime 840 = 146 := by
  have h817 : Nat.count Nat.Prime 817 = 141 := count_composite_step (n := 816) counted_816 (by norm_num)
  have h818 : Nat.count Nat.Prime 818 = 141 := count_composite_step (n := 817) h817 (by norm_num)
  have h819 : Nat.count Nat.Prime 819 = 141 := count_composite_step (n := 818) h818 (by norm_num)
  have h820 : Nat.count Nat.Prime 820 = 141 := count_composite_step (n := 819) h819 (by norm_num)
  have h821 : Nat.count Nat.Prime 821 = 141 := count_composite_step (n := 820) h820 (by norm_num)
  have h822 : Nat.count Nat.Prime 822 = 142 := count_prime_step (n := 821) h821 (by norm_num)
  have h823 : Nat.count Nat.Prime 823 = 142 := count_composite_step (n := 822) h822 (by norm_num)
  have h824 : Nat.count Nat.Prime 824 = 143 := count_prime_step (n := 823) h823 (by norm_num)
  have h825 : Nat.count Nat.Prime 825 = 143 := count_composite_step (n := 824) h824 (by norm_num)
  have h826 : Nat.count Nat.Prime 826 = 143 := count_composite_step (n := 825) h825 (by norm_num)
  have h827 : Nat.count Nat.Prime 827 = 143 := count_composite_step (n := 826) h826 (by norm_num)
  have h828 : Nat.count Nat.Prime 828 = 144 := count_prime_step (n := 827) h827 (by norm_num)
  have h829 : Nat.count Nat.Prime 829 = 144 := count_composite_step (n := 828) h828 (by norm_num)
  have h830 : Nat.count Nat.Prime 830 = 145 := count_prime_step (n := 829) h829 (by norm_num)
  have h831 : Nat.count Nat.Prime 831 = 145 := count_composite_step (n := 830) h830 (by norm_num)
  have h832 : Nat.count Nat.Prime 832 = 145 := count_composite_step (n := 831) h831 (by norm_num)
  have h833 : Nat.count Nat.Prime 833 = 145 := count_composite_step (n := 832) h832 (by norm_num)
  have h834 : Nat.count Nat.Prime 834 = 145 := count_composite_step (n := 833) h833 (by norm_num)
  have h835 : Nat.count Nat.Prime 835 = 145 := count_composite_step (n := 834) h834 (by norm_num)
  have h836 : Nat.count Nat.Prime 836 = 145 := count_composite_step (n := 835) h835 (by norm_num)
  have h837 : Nat.count Nat.Prime 837 = 145 := count_composite_step (n := 836) h836 (by norm_num)
  have h838 : Nat.count Nat.Prime 838 = 145 := count_composite_step (n := 837) h837 (by norm_num)
  have h839 : Nat.count Nat.Prime 839 = 145 := count_composite_step (n := 838) h838 (by norm_num)
  have h840 : Nat.count Nat.Prime 840 = 146 := count_prime_step (n := 839) h839 (by norm_num)
  exact h840

private theorem counted_864 : Nat.count Nat.Prime 864 = 150 := by
  have h841 : Nat.count Nat.Prime 841 = 146 := count_composite_step (n := 840) counted_840 (by norm_num)
  have h842 : Nat.count Nat.Prime 842 = 146 := count_composite_step (n := 841) h841 (by norm_num)
  have h843 : Nat.count Nat.Prime 843 = 146 := count_composite_step (n := 842) h842 (by norm_num)
  have h844 : Nat.count Nat.Prime 844 = 146 := count_composite_step (n := 843) h843 (by norm_num)
  have h845 : Nat.count Nat.Prime 845 = 146 := count_composite_step (n := 844) h844 (by norm_num)
  have h846 : Nat.count Nat.Prime 846 = 146 := count_composite_step (n := 845) h845 (by norm_num)
  have h847 : Nat.count Nat.Prime 847 = 146 := count_composite_step (n := 846) h846 (by norm_num)
  have h848 : Nat.count Nat.Prime 848 = 146 := count_composite_step (n := 847) h847 (by norm_num)
  have h849 : Nat.count Nat.Prime 849 = 146 := count_composite_step (n := 848) h848 (by norm_num)
  have h850 : Nat.count Nat.Prime 850 = 146 := count_composite_step (n := 849) h849 (by norm_num)
  have h851 : Nat.count Nat.Prime 851 = 146 := count_composite_step (n := 850) h850 (by norm_num)
  have h852 : Nat.count Nat.Prime 852 = 146 := count_composite_step (n := 851) h851 (by norm_num)
  have h853 : Nat.count Nat.Prime 853 = 146 := count_composite_step (n := 852) h852 (by norm_num)
  have h854 : Nat.count Nat.Prime 854 = 147 := count_prime_step (n := 853) h853 (by norm_num)
  have h855 : Nat.count Nat.Prime 855 = 147 := count_composite_step (n := 854) h854 (by norm_num)
  have h856 : Nat.count Nat.Prime 856 = 147 := count_composite_step (n := 855) h855 (by norm_num)
  have h857 : Nat.count Nat.Prime 857 = 147 := count_composite_step (n := 856) h856 (by norm_num)
  have h858 : Nat.count Nat.Prime 858 = 148 := count_prime_step (n := 857) h857 (by norm_num)
  have h859 : Nat.count Nat.Prime 859 = 148 := count_composite_step (n := 858) h858 (by norm_num)
  have h860 : Nat.count Nat.Prime 860 = 149 := count_prime_step (n := 859) h859 (by norm_num)
  have h861 : Nat.count Nat.Prime 861 = 149 := count_composite_step (n := 860) h860 (by norm_num)
  have h862 : Nat.count Nat.Prime 862 = 149 := count_composite_step (n := 861) h861 (by norm_num)
  have h863 : Nat.count Nat.Prime 863 = 149 := count_composite_step (n := 862) h862 (by norm_num)
  have h864 : Nat.count Nat.Prime 864 = 150 := count_prime_step (n := 863) h863 (by norm_num)
  exact h864

private theorem counted_888 : Nat.count Nat.Prime 888 = 154 := by
  have h865 : Nat.count Nat.Prime 865 = 150 := count_composite_step (n := 864) counted_864 (by norm_num)
  have h866 : Nat.count Nat.Prime 866 = 150 := count_composite_step (n := 865) h865 (by norm_num)
  have h867 : Nat.count Nat.Prime 867 = 150 := count_composite_step (n := 866) h866 (by norm_num)
  have h868 : Nat.count Nat.Prime 868 = 150 := count_composite_step (n := 867) h867 (by norm_num)
  have h869 : Nat.count Nat.Prime 869 = 150 := count_composite_step (n := 868) h868 (by norm_num)
  have h870 : Nat.count Nat.Prime 870 = 150 := count_composite_step (n := 869) h869 (by norm_num)
  have h871 : Nat.count Nat.Prime 871 = 150 := count_composite_step (n := 870) h870 (by norm_num)
  have h872 : Nat.count Nat.Prime 872 = 150 := count_composite_step (n := 871) h871 (by norm_num)
  have h873 : Nat.count Nat.Prime 873 = 150 := count_composite_step (n := 872) h872 (by norm_num)
  have h874 : Nat.count Nat.Prime 874 = 150 := count_composite_step (n := 873) h873 (by norm_num)
  have h875 : Nat.count Nat.Prime 875 = 150 := count_composite_step (n := 874) h874 (by norm_num)
  have h876 : Nat.count Nat.Prime 876 = 150 := count_composite_step (n := 875) h875 (by norm_num)
  have h877 : Nat.count Nat.Prime 877 = 150 := count_composite_step (n := 876) h876 (by norm_num)
  have h878 : Nat.count Nat.Prime 878 = 151 := count_prime_step (n := 877) h877 (by norm_num)
  have h879 : Nat.count Nat.Prime 879 = 151 := count_composite_step (n := 878) h878 (by norm_num)
  have h880 : Nat.count Nat.Prime 880 = 151 := count_composite_step (n := 879) h879 (by norm_num)
  have h881 : Nat.count Nat.Prime 881 = 151 := count_composite_step (n := 880) h880 (by norm_num)
  have h882 : Nat.count Nat.Prime 882 = 152 := count_prime_step (n := 881) h881 (by norm_num)
  have h883 : Nat.count Nat.Prime 883 = 152 := count_composite_step (n := 882) h882 (by norm_num)
  have h884 : Nat.count Nat.Prime 884 = 153 := count_prime_step (n := 883) h883 (by norm_num)
  have h885 : Nat.count Nat.Prime 885 = 153 := count_composite_step (n := 884) h884 (by norm_num)
  have h886 : Nat.count Nat.Prime 886 = 153 := count_composite_step (n := 885) h885 (by norm_num)
  have h887 : Nat.count Nat.Prime 887 = 153 := count_composite_step (n := 886) h886 (by norm_num)
  have h888 : Nat.count Nat.Prime 888 = 154 := count_prime_step (n := 887) h887 (by norm_num)
  exact h888

private theorem counted_912 : Nat.count Nat.Prime 912 = 156 := by
  have h889 : Nat.count Nat.Prime 889 = 154 := count_composite_step (n := 888) counted_888 (by norm_num)
  have h890 : Nat.count Nat.Prime 890 = 154 := count_composite_step (n := 889) h889 (by norm_num)
  have h891 : Nat.count Nat.Prime 891 = 154 := count_composite_step (n := 890) h890 (by norm_num)
  have h892 : Nat.count Nat.Prime 892 = 154 := count_composite_step (n := 891) h891 (by norm_num)
  have h893 : Nat.count Nat.Prime 893 = 154 := count_composite_step (n := 892) h892 (by norm_num)
  have h894 : Nat.count Nat.Prime 894 = 154 := count_composite_step (n := 893) h893 (by norm_num)
  have h895 : Nat.count Nat.Prime 895 = 154 := count_composite_step (n := 894) h894 (by norm_num)
  have h896 : Nat.count Nat.Prime 896 = 154 := count_composite_step (n := 895) h895 (by norm_num)
  have h897 : Nat.count Nat.Prime 897 = 154 := count_composite_step (n := 896) h896 (by norm_num)
  have h898 : Nat.count Nat.Prime 898 = 154 := count_composite_step (n := 897) h897 (by norm_num)
  have h899 : Nat.count Nat.Prime 899 = 154 := count_composite_step (n := 898) h898 (by norm_num)
  have h900 : Nat.count Nat.Prime 900 = 154 := count_composite_step (n := 899) h899 (by norm_num)
  have h901 : Nat.count Nat.Prime 901 = 154 := count_composite_step (n := 900) h900 (by norm_num)
  have h902 : Nat.count Nat.Prime 902 = 154 := count_composite_step (n := 901) h901 (by norm_num)
  have h903 : Nat.count Nat.Prime 903 = 154 := count_composite_step (n := 902) h902 (by norm_num)
  have h904 : Nat.count Nat.Prime 904 = 154 := count_composite_step (n := 903) h903 (by norm_num)
  have h905 : Nat.count Nat.Prime 905 = 154 := count_composite_step (n := 904) h904 (by norm_num)
  have h906 : Nat.count Nat.Prime 906 = 154 := count_composite_step (n := 905) h905 (by norm_num)
  have h907 : Nat.count Nat.Prime 907 = 154 := count_composite_step (n := 906) h906 (by norm_num)
  have h908 : Nat.count Nat.Prime 908 = 155 := count_prime_step (n := 907) h907 (by norm_num)
  have h909 : Nat.count Nat.Prime 909 = 155 := count_composite_step (n := 908) h908 (by norm_num)
  have h910 : Nat.count Nat.Prime 910 = 155 := count_composite_step (n := 909) h909 (by norm_num)
  have h911 : Nat.count Nat.Prime 911 = 155 := count_composite_step (n := 910) h910 (by norm_num)
  have h912 : Nat.count Nat.Prime 912 = 156 := count_prime_step (n := 911) h911 (by norm_num)
  exact h912

private theorem counted_936 : Nat.count Nat.Prime 936 = 158 := by
  have h913 : Nat.count Nat.Prime 913 = 156 := count_composite_step (n := 912) counted_912 (by norm_num)
  have h914 : Nat.count Nat.Prime 914 = 156 := count_composite_step (n := 913) h913 (by norm_num)
  have h915 : Nat.count Nat.Prime 915 = 156 := count_composite_step (n := 914) h914 (by norm_num)
  have h916 : Nat.count Nat.Prime 916 = 156 := count_composite_step (n := 915) h915 (by norm_num)
  have h917 : Nat.count Nat.Prime 917 = 156 := count_composite_step (n := 916) h916 (by norm_num)
  have h918 : Nat.count Nat.Prime 918 = 156 := count_composite_step (n := 917) h917 (by norm_num)
  have h919 : Nat.count Nat.Prime 919 = 156 := count_composite_step (n := 918) h918 (by norm_num)
  have h920 : Nat.count Nat.Prime 920 = 157 := count_prime_step (n := 919) h919 (by norm_num)
  have h921 : Nat.count Nat.Prime 921 = 157 := count_composite_step (n := 920) h920 (by norm_num)
  have h922 : Nat.count Nat.Prime 922 = 157 := count_composite_step (n := 921) h921 (by norm_num)
  have h923 : Nat.count Nat.Prime 923 = 157 := count_composite_step (n := 922) h922 (by norm_num)
  have h924 : Nat.count Nat.Prime 924 = 157 := count_composite_step (n := 923) h923 (by norm_num)
  have h925 : Nat.count Nat.Prime 925 = 157 := count_composite_step (n := 924) h924 (by norm_num)
  have h926 : Nat.count Nat.Prime 926 = 157 := count_composite_step (n := 925) h925 (by norm_num)
  have h927 : Nat.count Nat.Prime 927 = 157 := count_composite_step (n := 926) h926 (by norm_num)
  have h928 : Nat.count Nat.Prime 928 = 157 := count_composite_step (n := 927) h927 (by norm_num)
  have h929 : Nat.count Nat.Prime 929 = 157 := count_composite_step (n := 928) h928 (by norm_num)
  have h930 : Nat.count Nat.Prime 930 = 158 := count_prime_step (n := 929) h929 (by norm_num)
  have h931 : Nat.count Nat.Prime 931 = 158 := count_composite_step (n := 930) h930 (by norm_num)
  have h932 : Nat.count Nat.Prime 932 = 158 := count_composite_step (n := 931) h931 (by norm_num)
  have h933 : Nat.count Nat.Prime 933 = 158 := count_composite_step (n := 932) h932 (by norm_num)
  have h934 : Nat.count Nat.Prime 934 = 158 := count_composite_step (n := 933) h933 (by norm_num)
  have h935 : Nat.count Nat.Prime 935 = 158 := count_composite_step (n := 934) h934 (by norm_num)
  have h936 : Nat.count Nat.Prime 936 = 158 := count_composite_step (n := 935) h935 (by norm_num)
  exact h936

private theorem counted_960 : Nat.count Nat.Prime 960 = 162 := by
  have h937 : Nat.count Nat.Prime 937 = 158 := count_composite_step (n := 936) counted_936 (by norm_num)
  have h938 : Nat.count Nat.Prime 938 = 159 := count_prime_step (n := 937) h937 (by norm_num)
  have h939 : Nat.count Nat.Prime 939 = 159 := count_composite_step (n := 938) h938 (by norm_num)
  have h940 : Nat.count Nat.Prime 940 = 159 := count_composite_step (n := 939) h939 (by norm_num)
  have h941 : Nat.count Nat.Prime 941 = 159 := count_composite_step (n := 940) h940 (by norm_num)
  have h942 : Nat.count Nat.Prime 942 = 160 := count_prime_step (n := 941) h941 (by norm_num)
  have h943 : Nat.count Nat.Prime 943 = 160 := count_composite_step (n := 942) h942 (by norm_num)
  have h944 : Nat.count Nat.Prime 944 = 160 := count_composite_step (n := 943) h943 (by norm_num)
  have h945 : Nat.count Nat.Prime 945 = 160 := count_composite_step (n := 944) h944 (by norm_num)
  have h946 : Nat.count Nat.Prime 946 = 160 := count_composite_step (n := 945) h945 (by norm_num)
  have h947 : Nat.count Nat.Prime 947 = 160 := count_composite_step (n := 946) h946 (by norm_num)
  have h948 : Nat.count Nat.Prime 948 = 161 := count_prime_step (n := 947) h947 (by norm_num)
  have h949 : Nat.count Nat.Prime 949 = 161 := count_composite_step (n := 948) h948 (by norm_num)
  have h950 : Nat.count Nat.Prime 950 = 161 := count_composite_step (n := 949) h949 (by norm_num)
  have h951 : Nat.count Nat.Prime 951 = 161 := count_composite_step (n := 950) h950 (by norm_num)
  have h952 : Nat.count Nat.Prime 952 = 161 := count_composite_step (n := 951) h951 (by norm_num)
  have h953 : Nat.count Nat.Prime 953 = 161 := count_composite_step (n := 952) h952 (by norm_num)
  have h954 : Nat.count Nat.Prime 954 = 162 := count_prime_step (n := 953) h953 (by norm_num)
  have h955 : Nat.count Nat.Prime 955 = 162 := count_composite_step (n := 954) h954 (by norm_num)
  have h956 : Nat.count Nat.Prime 956 = 162 := count_composite_step (n := 955) h955 (by norm_num)
  have h957 : Nat.count Nat.Prime 957 = 162 := count_composite_step (n := 956) h956 (by norm_num)
  have h958 : Nat.count Nat.Prime 958 = 162 := count_composite_step (n := 957) h957 (by norm_num)
  have h959 : Nat.count Nat.Prime 959 = 162 := count_composite_step (n := 958) h958 (by norm_num)
  have h960 : Nat.count Nat.Prime 960 = 162 := count_composite_step (n := 959) h959 (by norm_num)
  exact h960

private theorem counted_984 : Nat.count Nat.Prime 984 = 166 := by
  have h961 : Nat.count Nat.Prime 961 = 162 := count_composite_step (n := 960) counted_960 (by norm_num)
  have h962 : Nat.count Nat.Prime 962 = 162 := count_composite_step (n := 961) h961 (by norm_num)
  have h963 : Nat.count Nat.Prime 963 = 162 := count_composite_step (n := 962) h962 (by norm_num)
  have h964 : Nat.count Nat.Prime 964 = 162 := count_composite_step (n := 963) h963 (by norm_num)
  have h965 : Nat.count Nat.Prime 965 = 162 := count_composite_step (n := 964) h964 (by norm_num)
  have h966 : Nat.count Nat.Prime 966 = 162 := count_composite_step (n := 965) h965 (by norm_num)
  have h967 : Nat.count Nat.Prime 967 = 162 := count_composite_step (n := 966) h966 (by norm_num)
  have h968 : Nat.count Nat.Prime 968 = 163 := count_prime_step (n := 967) h967 (by norm_num)
  have h969 : Nat.count Nat.Prime 969 = 163 := count_composite_step (n := 968) h968 (by norm_num)
  have h970 : Nat.count Nat.Prime 970 = 163 := count_composite_step (n := 969) h969 (by norm_num)
  have h971 : Nat.count Nat.Prime 971 = 163 := count_composite_step (n := 970) h970 (by norm_num)
  have h972 : Nat.count Nat.Prime 972 = 164 := count_prime_step (n := 971) h971 (by norm_num)
  have h973 : Nat.count Nat.Prime 973 = 164 := count_composite_step (n := 972) h972 (by norm_num)
  have h974 : Nat.count Nat.Prime 974 = 164 := count_composite_step (n := 973) h973 (by norm_num)
  have h975 : Nat.count Nat.Prime 975 = 164 := count_composite_step (n := 974) h974 (by norm_num)
  have h976 : Nat.count Nat.Prime 976 = 164 := count_composite_step (n := 975) h975 (by norm_num)
  have h977 : Nat.count Nat.Prime 977 = 164 := count_composite_step (n := 976) h976 (by norm_num)
  have h978 : Nat.count Nat.Prime 978 = 165 := count_prime_step (n := 977) h977 (by norm_num)
  have h979 : Nat.count Nat.Prime 979 = 165 := count_composite_step (n := 978) h978 (by norm_num)
  have h980 : Nat.count Nat.Prime 980 = 165 := count_composite_step (n := 979) h979 (by norm_num)
  have h981 : Nat.count Nat.Prime 981 = 165 := count_composite_step (n := 980) h980 (by norm_num)
  have h982 : Nat.count Nat.Prime 982 = 165 := count_composite_step (n := 981) h981 (by norm_num)
  have h983 : Nat.count Nat.Prime 983 = 165 := count_composite_step (n := 982) h982 (by norm_num)
  have h984 : Nat.count Nat.Prime 984 = 166 := count_prime_step (n := 983) h983 (by norm_num)
  exact h984

private theorem counted_1008 : Nat.count Nat.Prime 1008 = 168 := by
  have h985 : Nat.count Nat.Prime 985 = 166 := count_composite_step (n := 984) counted_984 (by norm_num)
  have h986 : Nat.count Nat.Prime 986 = 166 := count_composite_step (n := 985) h985 (by norm_num)
  have h987 : Nat.count Nat.Prime 987 = 166 := count_composite_step (n := 986) h986 (by norm_num)
  have h988 : Nat.count Nat.Prime 988 = 166 := count_composite_step (n := 987) h987 (by norm_num)
  have h989 : Nat.count Nat.Prime 989 = 166 := count_composite_step (n := 988) h988 (by norm_num)
  have h990 : Nat.count Nat.Prime 990 = 166 := count_composite_step (n := 989) h989 (by norm_num)
  have h991 : Nat.count Nat.Prime 991 = 166 := count_composite_step (n := 990) h990 (by norm_num)
  have h992 : Nat.count Nat.Prime 992 = 167 := count_prime_step (n := 991) h991 (by norm_num)
  have h993 : Nat.count Nat.Prime 993 = 167 := count_composite_step (n := 992) h992 (by norm_num)
  have h994 : Nat.count Nat.Prime 994 = 167 := count_composite_step (n := 993) h993 (by norm_num)
  have h995 : Nat.count Nat.Prime 995 = 167 := count_composite_step (n := 994) h994 (by norm_num)
  have h996 : Nat.count Nat.Prime 996 = 167 := count_composite_step (n := 995) h995 (by norm_num)
  have h997 : Nat.count Nat.Prime 997 = 167 := count_composite_step (n := 996) h996 (by norm_num)
  have h998 : Nat.count Nat.Prime 998 = 168 := count_prime_step (n := 997) h997 (by norm_num)
  have h999 : Nat.count Nat.Prime 999 = 168 := count_composite_step (n := 998) h998 (by norm_num)
  have h1000 : Nat.count Nat.Prime 1000 = 168 := count_composite_step (n := 999) h999 (by norm_num)
  have h1001 : Nat.count Nat.Prime 1001 = 168 := count_composite_step (n := 1000) h1000 (by norm_num)
  have h1002 : Nat.count Nat.Prime 1002 = 168 := count_composite_step (n := 1001) h1001 (by norm_num)
  have h1003 : Nat.count Nat.Prime 1003 = 168 := count_composite_step (n := 1002) h1002 (by norm_num)
  have h1004 : Nat.count Nat.Prime 1004 = 168 := count_composite_step (n := 1003) h1003 (by norm_num)
  have h1005 : Nat.count Nat.Prime 1005 = 168 := count_composite_step (n := 1004) h1004 (by norm_num)
  have h1006 : Nat.count Nat.Prime 1006 = 168 := count_composite_step (n := 1005) h1005 (by norm_num)
  have h1007 : Nat.count Nat.Prime 1007 = 168 := count_composite_step (n := 1006) h1006 (by norm_num)
  have h1008 : Nat.count Nat.Prime 1008 = 168 := count_composite_step (n := 1007) h1007 (by norm_num)
  exact h1008

private theorem counted_1032 : Nat.count Nat.Prime 1032 = 173 := by
  have h1009 : Nat.count Nat.Prime 1009 = 168 := count_composite_step (n := 1008) counted_1008 (by norm_num)
  have h1010 : Nat.count Nat.Prime 1010 = 169 := count_prime_step (n := 1009) h1009 (by norm_num)
  have h1011 : Nat.count Nat.Prime 1011 = 169 := count_composite_step (n := 1010) h1010 (by norm_num)
  have h1012 : Nat.count Nat.Prime 1012 = 169 := count_composite_step (n := 1011) h1011 (by norm_num)
  have h1013 : Nat.count Nat.Prime 1013 = 169 := count_composite_step (n := 1012) h1012 (by norm_num)
  have h1014 : Nat.count Nat.Prime 1014 = 170 := count_prime_step (n := 1013) h1013 (by norm_num)
  have h1015 : Nat.count Nat.Prime 1015 = 170 := count_composite_step (n := 1014) h1014 (by norm_num)
  have h1016 : Nat.count Nat.Prime 1016 = 170 := count_composite_step (n := 1015) h1015 (by norm_num)
  have h1017 : Nat.count Nat.Prime 1017 = 170 := count_composite_step (n := 1016) h1016 (by norm_num)
  have h1018 : Nat.count Nat.Prime 1018 = 170 := count_composite_step (n := 1017) h1017 (by norm_num)
  have h1019 : Nat.count Nat.Prime 1019 = 170 := count_composite_step (n := 1018) h1018 (by norm_num)
  have h1020 : Nat.count Nat.Prime 1020 = 171 := count_prime_step (n := 1019) h1019 (by norm_num)
  have h1021 : Nat.count Nat.Prime 1021 = 171 := count_composite_step (n := 1020) h1020 (by norm_num)
  have h1022 : Nat.count Nat.Prime 1022 = 172 := count_prime_step (n := 1021) h1021 (by norm_num)
  have h1023 : Nat.count Nat.Prime 1023 = 172 := count_composite_step (n := 1022) h1022 (by norm_num)
  have h1024 : Nat.count Nat.Prime 1024 = 172 := count_composite_step (n := 1023) h1023 (by norm_num)
  have h1025 : Nat.count Nat.Prime 1025 = 172 := count_composite_step (n := 1024) h1024 (by norm_num)
  have h1026 : Nat.count Nat.Prime 1026 = 172 := count_composite_step (n := 1025) h1025 (by norm_num)
  have h1027 : Nat.count Nat.Prime 1027 = 172 := count_composite_step (n := 1026) h1026 (by norm_num)
  have h1028 : Nat.count Nat.Prime 1028 = 172 := count_composite_step (n := 1027) h1027 (by norm_num)
  have h1029 : Nat.count Nat.Prime 1029 = 172 := count_composite_step (n := 1028) h1028 (by norm_num)
  have h1030 : Nat.count Nat.Prime 1030 = 172 := count_composite_step (n := 1029) h1029 (by norm_num)
  have h1031 : Nat.count Nat.Prime 1031 = 172 := count_composite_step (n := 1030) h1030 (by norm_num)
  have h1032 : Nat.count Nat.Prime 1032 = 173 := count_prime_step (n := 1031) h1031 (by norm_num)
  exact h1032

private theorem counted_1056 : Nat.count Nat.Prime 1056 = 177 := by
  have h1033 : Nat.count Nat.Prime 1033 = 173 := count_composite_step (n := 1032) counted_1032 (by norm_num)
  have h1034 : Nat.count Nat.Prime 1034 = 174 := count_prime_step (n := 1033) h1033 (by norm_num)
  have h1035 : Nat.count Nat.Prime 1035 = 174 := count_composite_step (n := 1034) h1034 (by norm_num)
  have h1036 : Nat.count Nat.Prime 1036 = 174 := count_composite_step (n := 1035) h1035 (by norm_num)
  have h1037 : Nat.count Nat.Prime 1037 = 174 := count_composite_step (n := 1036) h1036 (by norm_num)
  have h1038 : Nat.count Nat.Prime 1038 = 174 := count_composite_step (n := 1037) h1037 (by norm_num)
  have h1039 : Nat.count Nat.Prime 1039 = 174 := count_composite_step (n := 1038) h1038 (by norm_num)
  have h1040 : Nat.count Nat.Prime 1040 = 175 := count_prime_step (n := 1039) h1039 (by norm_num)
  have h1041 : Nat.count Nat.Prime 1041 = 175 := count_composite_step (n := 1040) h1040 (by norm_num)
  have h1042 : Nat.count Nat.Prime 1042 = 175 := count_composite_step (n := 1041) h1041 (by norm_num)
  have h1043 : Nat.count Nat.Prime 1043 = 175 := count_composite_step (n := 1042) h1042 (by norm_num)
  have h1044 : Nat.count Nat.Prime 1044 = 175 := count_composite_step (n := 1043) h1043 (by norm_num)
  have h1045 : Nat.count Nat.Prime 1045 = 175 := count_composite_step (n := 1044) h1044 (by norm_num)
  have h1046 : Nat.count Nat.Prime 1046 = 175 := count_composite_step (n := 1045) h1045 (by norm_num)
  have h1047 : Nat.count Nat.Prime 1047 = 175 := count_composite_step (n := 1046) h1046 (by norm_num)
  have h1048 : Nat.count Nat.Prime 1048 = 175 := count_composite_step (n := 1047) h1047 (by norm_num)
  have h1049 : Nat.count Nat.Prime 1049 = 175 := count_composite_step (n := 1048) h1048 (by norm_num)
  have h1050 : Nat.count Nat.Prime 1050 = 176 := count_prime_step (n := 1049) h1049 (by norm_num)
  have h1051 : Nat.count Nat.Prime 1051 = 176 := count_composite_step (n := 1050) h1050 (by norm_num)
  have h1052 : Nat.count Nat.Prime 1052 = 177 := count_prime_step (n := 1051) h1051 (by norm_num)
  have h1053 : Nat.count Nat.Prime 1053 = 177 := count_composite_step (n := 1052) h1052 (by norm_num)
  have h1054 : Nat.count Nat.Prime 1054 = 177 := count_composite_step (n := 1053) h1053 (by norm_num)
  have h1055 : Nat.count Nat.Prime 1055 = 177 := count_composite_step (n := 1054) h1054 (by norm_num)
  have h1056 : Nat.count Nat.Prime 1056 = 177 := count_composite_step (n := 1055) h1055 (by norm_num)
  exact h1056

private theorem counted_1080 : Nat.count Nat.Prime 1080 = 180 := by
  have h1057 : Nat.count Nat.Prime 1057 = 177 := count_composite_step (n := 1056) counted_1056 (by norm_num)
  have h1058 : Nat.count Nat.Prime 1058 = 177 := count_composite_step (n := 1057) h1057 (by norm_num)
  have h1059 : Nat.count Nat.Prime 1059 = 177 := count_composite_step (n := 1058) h1058 (by norm_num)
  have h1060 : Nat.count Nat.Prime 1060 = 177 := count_composite_step (n := 1059) h1059 (by norm_num)
  have h1061 : Nat.count Nat.Prime 1061 = 177 := count_composite_step (n := 1060) h1060 (by norm_num)
  have h1062 : Nat.count Nat.Prime 1062 = 178 := count_prime_step (n := 1061) h1061 (by norm_num)
  have h1063 : Nat.count Nat.Prime 1063 = 178 := count_composite_step (n := 1062) h1062 (by norm_num)
  have h1064 : Nat.count Nat.Prime 1064 = 179 := count_prime_step (n := 1063) h1063 (by norm_num)
  have h1065 : Nat.count Nat.Prime 1065 = 179 := count_composite_step (n := 1064) h1064 (by norm_num)
  have h1066 : Nat.count Nat.Prime 1066 = 179 := count_composite_step (n := 1065) h1065 (by norm_num)
  have h1067 : Nat.count Nat.Prime 1067 = 179 := count_composite_step (n := 1066) h1066 (by norm_num)
  have h1068 : Nat.count Nat.Prime 1068 = 179 := count_composite_step (n := 1067) h1067 (by norm_num)
  have h1069 : Nat.count Nat.Prime 1069 = 179 := count_composite_step (n := 1068) h1068 (by norm_num)
  have h1070 : Nat.count Nat.Prime 1070 = 180 := count_prime_step (n := 1069) h1069 (by norm_num)
  have h1071 : Nat.count Nat.Prime 1071 = 180 := count_composite_step (n := 1070) h1070 (by norm_num)
  have h1072 : Nat.count Nat.Prime 1072 = 180 := count_composite_step (n := 1071) h1071 (by norm_num)
  have h1073 : Nat.count Nat.Prime 1073 = 180 := count_composite_step (n := 1072) h1072 (by norm_num)
  have h1074 : Nat.count Nat.Prime 1074 = 180 := count_composite_step (n := 1073) h1073 (by norm_num)
  have h1075 : Nat.count Nat.Prime 1075 = 180 := count_composite_step (n := 1074) h1074 (by norm_num)
  have h1076 : Nat.count Nat.Prime 1076 = 180 := count_composite_step (n := 1075) h1075 (by norm_num)
  have h1077 : Nat.count Nat.Prime 1077 = 180 := count_composite_step (n := 1076) h1076 (by norm_num)
  have h1078 : Nat.count Nat.Prime 1078 = 180 := count_composite_step (n := 1077) h1077 (by norm_num)
  have h1079 : Nat.count Nat.Prime 1079 = 180 := count_composite_step (n := 1078) h1078 (by norm_num)
  have h1080 : Nat.count Nat.Prime 1080 = 180 := count_composite_step (n := 1079) h1079 (by norm_num)
  exact h1080

private theorem counted_1104 : Nat.count Nat.Prime 1104 = 185 := by
  have h1081 : Nat.count Nat.Prime 1081 = 180 := count_composite_step (n := 1080) counted_1080 (by norm_num)
  have h1082 : Nat.count Nat.Prime 1082 = 180 := count_composite_step (n := 1081) h1081 (by norm_num)
  have h1083 : Nat.count Nat.Prime 1083 = 180 := count_composite_step (n := 1082) h1082 (by norm_num)
  have h1084 : Nat.count Nat.Prime 1084 = 180 := count_composite_step (n := 1083) h1083 (by norm_num)
  have h1085 : Nat.count Nat.Prime 1085 = 180 := count_composite_step (n := 1084) h1084 (by norm_num)
  have h1086 : Nat.count Nat.Prime 1086 = 180 := count_composite_step (n := 1085) h1085 (by norm_num)
  have h1087 : Nat.count Nat.Prime 1087 = 180 := count_composite_step (n := 1086) h1086 (by norm_num)
  have h1088 : Nat.count Nat.Prime 1088 = 181 := count_prime_step (n := 1087) h1087 (by norm_num)
  have h1089 : Nat.count Nat.Prime 1089 = 181 := count_composite_step (n := 1088) h1088 (by norm_num)
  have h1090 : Nat.count Nat.Prime 1090 = 181 := count_composite_step (n := 1089) h1089 (by norm_num)
  have h1091 : Nat.count Nat.Prime 1091 = 181 := count_composite_step (n := 1090) h1090 (by norm_num)
  have h1092 : Nat.count Nat.Prime 1092 = 182 := count_prime_step (n := 1091) h1091 (by norm_num)
  have h1093 : Nat.count Nat.Prime 1093 = 182 := count_composite_step (n := 1092) h1092 (by norm_num)
  have h1094 : Nat.count Nat.Prime 1094 = 183 := count_prime_step (n := 1093) h1093 (by norm_num)
  have h1095 : Nat.count Nat.Prime 1095 = 183 := count_composite_step (n := 1094) h1094 (by norm_num)
  have h1096 : Nat.count Nat.Prime 1096 = 183 := count_composite_step (n := 1095) h1095 (by norm_num)
  have h1097 : Nat.count Nat.Prime 1097 = 183 := count_composite_step (n := 1096) h1096 (by norm_num)
  have h1098 : Nat.count Nat.Prime 1098 = 184 := count_prime_step (n := 1097) h1097 (by norm_num)
  have h1099 : Nat.count Nat.Prime 1099 = 184 := count_composite_step (n := 1098) h1098 (by norm_num)
  have h1100 : Nat.count Nat.Prime 1100 = 184 := count_composite_step (n := 1099) h1099 (by norm_num)
  have h1101 : Nat.count Nat.Prime 1101 = 184 := count_composite_step (n := 1100) h1100 (by norm_num)
  have h1102 : Nat.count Nat.Prime 1102 = 184 := count_composite_step (n := 1101) h1101 (by norm_num)
  have h1103 : Nat.count Nat.Prime 1103 = 184 := count_composite_step (n := 1102) h1102 (by norm_num)
  have h1104 : Nat.count Nat.Prime 1104 = 185 := count_prime_step (n := 1103) h1103 (by norm_num)
  exact h1104

private theorem counted_1128 : Nat.count Nat.Prime 1128 = 188 := by
  have h1105 : Nat.count Nat.Prime 1105 = 185 := count_composite_step (n := 1104) counted_1104 (by norm_num)
  have h1106 : Nat.count Nat.Prime 1106 = 185 := count_composite_step (n := 1105) h1105 (by norm_num)
  have h1107 : Nat.count Nat.Prime 1107 = 185 := count_composite_step (n := 1106) h1106 (by norm_num)
  have h1108 : Nat.count Nat.Prime 1108 = 185 := count_composite_step (n := 1107) h1107 (by norm_num)
  have h1109 : Nat.count Nat.Prime 1109 = 185 := count_composite_step (n := 1108) h1108 (by norm_num)
  have h1110 : Nat.count Nat.Prime 1110 = 186 := count_prime_step (n := 1109) h1109 (by norm_num)
  have h1111 : Nat.count Nat.Prime 1111 = 186 := count_composite_step (n := 1110) h1110 (by norm_num)
  have h1112 : Nat.count Nat.Prime 1112 = 186 := count_composite_step (n := 1111) h1111 (by norm_num)
  have h1113 : Nat.count Nat.Prime 1113 = 186 := count_composite_step (n := 1112) h1112 (by norm_num)
  have h1114 : Nat.count Nat.Prime 1114 = 186 := count_composite_step (n := 1113) h1113 (by norm_num)
  have h1115 : Nat.count Nat.Prime 1115 = 186 := count_composite_step (n := 1114) h1114 (by norm_num)
  have h1116 : Nat.count Nat.Prime 1116 = 186 := count_composite_step (n := 1115) h1115 (by norm_num)
  have h1117 : Nat.count Nat.Prime 1117 = 186 := count_composite_step (n := 1116) h1116 (by norm_num)
  have h1118 : Nat.count Nat.Prime 1118 = 187 := count_prime_step (n := 1117) h1117 (by norm_num)
  have h1119 : Nat.count Nat.Prime 1119 = 187 := count_composite_step (n := 1118) h1118 (by norm_num)
  have h1120 : Nat.count Nat.Prime 1120 = 187 := count_composite_step (n := 1119) h1119 (by norm_num)
  have h1121 : Nat.count Nat.Prime 1121 = 187 := count_composite_step (n := 1120) h1120 (by norm_num)
  have h1122 : Nat.count Nat.Prime 1122 = 187 := count_composite_step (n := 1121) h1121 (by norm_num)
  have h1123 : Nat.count Nat.Prime 1123 = 187 := count_composite_step (n := 1122) h1122 (by norm_num)
  have h1124 : Nat.count Nat.Prime 1124 = 188 := count_prime_step (n := 1123) h1123 (by norm_num)
  have h1125 : Nat.count Nat.Prime 1125 = 188 := count_composite_step (n := 1124) h1124 (by norm_num)
  have h1126 : Nat.count Nat.Prime 1126 = 188 := count_composite_step (n := 1125) h1125 (by norm_num)
  have h1127 : Nat.count Nat.Prime 1127 = 188 := count_composite_step (n := 1126) h1126 (by norm_num)
  have h1128 : Nat.count Nat.Prime 1128 = 188 := count_composite_step (n := 1127) h1127 (by norm_num)
  exact h1128

private theorem counted_1152 : Nat.count Nat.Prime 1152 = 190 := by
  have h1129 : Nat.count Nat.Prime 1129 = 188 := count_composite_step (n := 1128) counted_1128 (by norm_num)
  have h1130 : Nat.count Nat.Prime 1130 = 189 := count_prime_step (n := 1129) h1129 (by norm_num)
  have h1131 : Nat.count Nat.Prime 1131 = 189 := count_composite_step (n := 1130) h1130 (by norm_num)
  have h1132 : Nat.count Nat.Prime 1132 = 189 := count_composite_step (n := 1131) h1131 (by norm_num)
  have h1133 : Nat.count Nat.Prime 1133 = 189 := count_composite_step (n := 1132) h1132 (by norm_num)
  have h1134 : Nat.count Nat.Prime 1134 = 189 := count_composite_step (n := 1133) h1133 (by norm_num)
  have h1135 : Nat.count Nat.Prime 1135 = 189 := count_composite_step (n := 1134) h1134 (by norm_num)
  have h1136 : Nat.count Nat.Prime 1136 = 189 := count_composite_step (n := 1135) h1135 (by norm_num)
  have h1137 : Nat.count Nat.Prime 1137 = 189 := count_composite_step (n := 1136) h1136 (by norm_num)
  have h1138 : Nat.count Nat.Prime 1138 = 189 := count_composite_step (n := 1137) h1137 (by norm_num)
  have h1139 : Nat.count Nat.Prime 1139 = 189 := count_composite_step (n := 1138) h1138 (by norm_num)
  have h1140 : Nat.count Nat.Prime 1140 = 189 := count_composite_step (n := 1139) h1139 (by norm_num)
  have h1141 : Nat.count Nat.Prime 1141 = 189 := count_composite_step (n := 1140) h1140 (by norm_num)
  have h1142 : Nat.count Nat.Prime 1142 = 189 := count_composite_step (n := 1141) h1141 (by norm_num)
  have h1143 : Nat.count Nat.Prime 1143 = 189 := count_composite_step (n := 1142) h1142 (by norm_num)
  have h1144 : Nat.count Nat.Prime 1144 = 189 := count_composite_step (n := 1143) h1143 (by norm_num)
  have h1145 : Nat.count Nat.Prime 1145 = 189 := count_composite_step (n := 1144) h1144 (by norm_num)
  have h1146 : Nat.count Nat.Prime 1146 = 189 := count_composite_step (n := 1145) h1145 (by norm_num)
  have h1147 : Nat.count Nat.Prime 1147 = 189 := count_composite_step (n := 1146) h1146 (by norm_num)
  have h1148 : Nat.count Nat.Prime 1148 = 189 := count_composite_step (n := 1147) h1147 (by norm_num)
  have h1149 : Nat.count Nat.Prime 1149 = 189 := count_composite_step (n := 1148) h1148 (by norm_num)
  have h1150 : Nat.count Nat.Prime 1150 = 189 := count_composite_step (n := 1149) h1149 (by norm_num)
  have h1151 : Nat.count Nat.Prime 1151 = 189 := count_composite_step (n := 1150) h1150 (by norm_num)
  have h1152 : Nat.count Nat.Prime 1152 = 190 := count_prime_step (n := 1151) h1151 (by norm_num)
  exact h1152

private theorem counted_1176 : Nat.count Nat.Prime 1176 = 193 := by
  have h1153 : Nat.count Nat.Prime 1153 = 190 := count_composite_step (n := 1152) counted_1152 (by norm_num)
  have h1154 : Nat.count Nat.Prime 1154 = 191 := count_prime_step (n := 1153) h1153 (by norm_num)
  have h1155 : Nat.count Nat.Prime 1155 = 191 := count_composite_step (n := 1154) h1154 (by norm_num)
  have h1156 : Nat.count Nat.Prime 1156 = 191 := count_composite_step (n := 1155) h1155 (by norm_num)
  have h1157 : Nat.count Nat.Prime 1157 = 191 := count_composite_step (n := 1156) h1156 (by norm_num)
  have h1158 : Nat.count Nat.Prime 1158 = 191 := count_composite_step (n := 1157) h1157 (by norm_num)
  have h1159 : Nat.count Nat.Prime 1159 = 191 := count_composite_step (n := 1158) h1158 (by norm_num)
  have h1160 : Nat.count Nat.Prime 1160 = 191 := count_composite_step (n := 1159) h1159 (by norm_num)
  have h1161 : Nat.count Nat.Prime 1161 = 191 := count_composite_step (n := 1160) h1160 (by norm_num)
  have h1162 : Nat.count Nat.Prime 1162 = 191 := count_composite_step (n := 1161) h1161 (by norm_num)
  have h1163 : Nat.count Nat.Prime 1163 = 191 := count_composite_step (n := 1162) h1162 (by norm_num)
  have h1164 : Nat.count Nat.Prime 1164 = 192 := count_prime_step (n := 1163) h1163 (by norm_num)
  have h1165 : Nat.count Nat.Prime 1165 = 192 := count_composite_step (n := 1164) h1164 (by norm_num)
  have h1166 : Nat.count Nat.Prime 1166 = 192 := count_composite_step (n := 1165) h1165 (by norm_num)
  have h1167 : Nat.count Nat.Prime 1167 = 192 := count_composite_step (n := 1166) h1166 (by norm_num)
  have h1168 : Nat.count Nat.Prime 1168 = 192 := count_composite_step (n := 1167) h1167 (by norm_num)
  have h1169 : Nat.count Nat.Prime 1169 = 192 := count_composite_step (n := 1168) h1168 (by norm_num)
  have h1170 : Nat.count Nat.Prime 1170 = 192 := count_composite_step (n := 1169) h1169 (by norm_num)
  have h1171 : Nat.count Nat.Prime 1171 = 192 := count_composite_step (n := 1170) h1170 (by norm_num)
  have h1172 : Nat.count Nat.Prime 1172 = 193 := count_prime_step (n := 1171) h1171 (by norm_num)
  have h1173 : Nat.count Nat.Prime 1173 = 193 := count_composite_step (n := 1172) h1172 (by norm_num)
  have h1174 : Nat.count Nat.Prime 1174 = 193 := count_composite_step (n := 1173) h1173 (by norm_num)
  have h1175 : Nat.count Nat.Prime 1175 = 193 := count_composite_step (n := 1174) h1174 (by norm_num)
  have h1176 : Nat.count Nat.Prime 1176 = 193 := count_composite_step (n := 1175) h1175 (by norm_num)
  exact h1176

private theorem counted_1200 : Nat.count Nat.Prime 1200 = 196 := by
  have h1177 : Nat.count Nat.Prime 1177 = 193 := count_composite_step (n := 1176) counted_1176 (by norm_num)
  have h1178 : Nat.count Nat.Prime 1178 = 193 := count_composite_step (n := 1177) h1177 (by norm_num)
  have h1179 : Nat.count Nat.Prime 1179 = 193 := count_composite_step (n := 1178) h1178 (by norm_num)
  have h1180 : Nat.count Nat.Prime 1180 = 193 := count_composite_step (n := 1179) h1179 (by norm_num)
  have h1181 : Nat.count Nat.Prime 1181 = 193 := count_composite_step (n := 1180) h1180 (by norm_num)
  have h1182 : Nat.count Nat.Prime 1182 = 194 := count_prime_step (n := 1181) h1181 (by norm_num)
  have h1183 : Nat.count Nat.Prime 1183 = 194 := count_composite_step (n := 1182) h1182 (by norm_num)
  have h1184 : Nat.count Nat.Prime 1184 = 194 := count_composite_step (n := 1183) h1183 (by norm_num)
  have h1185 : Nat.count Nat.Prime 1185 = 194 := count_composite_step (n := 1184) h1184 (by norm_num)
  have h1186 : Nat.count Nat.Prime 1186 = 194 := count_composite_step (n := 1185) h1185 (by norm_num)
  have h1187 : Nat.count Nat.Prime 1187 = 194 := count_composite_step (n := 1186) h1186 (by norm_num)
  have h1188 : Nat.count Nat.Prime 1188 = 195 := count_prime_step (n := 1187) h1187 (by norm_num)
  have h1189 : Nat.count Nat.Prime 1189 = 195 := count_composite_step (n := 1188) h1188 (by norm_num)
  have h1190 : Nat.count Nat.Prime 1190 = 195 := count_composite_step (n := 1189) h1189 (by norm_num)
  have h1191 : Nat.count Nat.Prime 1191 = 195 := count_composite_step (n := 1190) h1190 (by norm_num)
  have h1192 : Nat.count Nat.Prime 1192 = 195 := count_composite_step (n := 1191) h1191 (by norm_num)
  have h1193 : Nat.count Nat.Prime 1193 = 195 := count_composite_step (n := 1192) h1192 (by norm_num)
  have h1194 : Nat.count Nat.Prime 1194 = 196 := count_prime_step (n := 1193) h1193 (by norm_num)
  have h1195 : Nat.count Nat.Prime 1195 = 196 := count_composite_step (n := 1194) h1194 (by norm_num)
  have h1196 : Nat.count Nat.Prime 1196 = 196 := count_composite_step (n := 1195) h1195 (by norm_num)
  have h1197 : Nat.count Nat.Prime 1197 = 196 := count_composite_step (n := 1196) h1196 (by norm_num)
  have h1198 : Nat.count Nat.Prime 1198 = 196 := count_composite_step (n := 1197) h1197 (by norm_num)
  have h1199 : Nat.count Nat.Prime 1199 = 196 := count_composite_step (n := 1198) h1198 (by norm_num)
  have h1200 : Nat.count Nat.Prime 1200 = 196 := count_composite_step (n := 1199) h1199 (by norm_num)
  exact h1200

private theorem counted_1224 : Nat.count Nat.Prime 1224 = 200 := by
  have h1201 : Nat.count Nat.Prime 1201 = 196 := count_composite_step (n := 1200) counted_1200 (by norm_num)
  have h1202 : Nat.count Nat.Prime 1202 = 197 := count_prime_step (n := 1201) h1201 (by norm_num)
  have h1203 : Nat.count Nat.Prime 1203 = 197 := count_composite_step (n := 1202) h1202 (by norm_num)
  have h1204 : Nat.count Nat.Prime 1204 = 197 := count_composite_step (n := 1203) h1203 (by norm_num)
  have h1205 : Nat.count Nat.Prime 1205 = 197 := count_composite_step (n := 1204) h1204 (by norm_num)
  have h1206 : Nat.count Nat.Prime 1206 = 197 := count_composite_step (n := 1205) h1205 (by norm_num)
  have h1207 : Nat.count Nat.Prime 1207 = 197 := count_composite_step (n := 1206) h1206 (by norm_num)
  have h1208 : Nat.count Nat.Prime 1208 = 197 := count_composite_step (n := 1207) h1207 (by norm_num)
  have h1209 : Nat.count Nat.Prime 1209 = 197 := count_composite_step (n := 1208) h1208 (by norm_num)
  have h1210 : Nat.count Nat.Prime 1210 = 197 := count_composite_step (n := 1209) h1209 (by norm_num)
  have h1211 : Nat.count Nat.Prime 1211 = 197 := count_composite_step (n := 1210) h1210 (by norm_num)
  have h1212 : Nat.count Nat.Prime 1212 = 197 := count_composite_step (n := 1211) h1211 (by norm_num)
  have h1213 : Nat.count Nat.Prime 1213 = 197 := count_composite_step (n := 1212) h1212 (by norm_num)
  have h1214 : Nat.count Nat.Prime 1214 = 198 := count_prime_step (n := 1213) h1213 (by norm_num)
  have h1215 : Nat.count Nat.Prime 1215 = 198 := count_composite_step (n := 1214) h1214 (by norm_num)
  have h1216 : Nat.count Nat.Prime 1216 = 198 := count_composite_step (n := 1215) h1215 (by norm_num)
  have h1217 : Nat.count Nat.Prime 1217 = 198 := count_composite_step (n := 1216) h1216 (by norm_num)
  have h1218 : Nat.count Nat.Prime 1218 = 199 := count_prime_step (n := 1217) h1217 (by norm_num)
  have h1219 : Nat.count Nat.Prime 1219 = 199 := count_composite_step (n := 1218) h1218 (by norm_num)
  have h1220 : Nat.count Nat.Prime 1220 = 199 := count_composite_step (n := 1219) h1219 (by norm_num)
  have h1221 : Nat.count Nat.Prime 1221 = 199 := count_composite_step (n := 1220) h1220 (by norm_num)
  have h1222 : Nat.count Nat.Prime 1222 = 199 := count_composite_step (n := 1221) h1221 (by norm_num)
  have h1223 : Nat.count Nat.Prime 1223 = 199 := count_composite_step (n := 1222) h1222 (by norm_num)
  have h1224 : Nat.count Nat.Prime 1224 = 200 := count_prime_step (n := 1223) h1223 (by norm_num)
  exact h1224

private theorem counted_1248 : Nat.count Nat.Prime 1248 = 203 := by
  have h1225 : Nat.count Nat.Prime 1225 = 200 := count_composite_step (n := 1224) counted_1224 (by norm_num)
  have h1226 : Nat.count Nat.Prime 1226 = 200 := count_composite_step (n := 1225) h1225 (by norm_num)
  have h1227 : Nat.count Nat.Prime 1227 = 200 := count_composite_step (n := 1226) h1226 (by norm_num)
  have h1228 : Nat.count Nat.Prime 1228 = 200 := count_composite_step (n := 1227) h1227 (by norm_num)
  have h1229 : Nat.count Nat.Prime 1229 = 200 := count_composite_step (n := 1228) h1228 (by norm_num)
  have h1230 : Nat.count Nat.Prime 1230 = 201 := count_prime_step (n := 1229) h1229 (by norm_num)
  have h1231 : Nat.count Nat.Prime 1231 = 201 := count_composite_step (n := 1230) h1230 (by norm_num)
  have h1232 : Nat.count Nat.Prime 1232 = 202 := count_prime_step (n := 1231) h1231 (by norm_num)
  have h1233 : Nat.count Nat.Prime 1233 = 202 := count_composite_step (n := 1232) h1232 (by norm_num)
  have h1234 : Nat.count Nat.Prime 1234 = 202 := count_composite_step (n := 1233) h1233 (by norm_num)
  have h1235 : Nat.count Nat.Prime 1235 = 202 := count_composite_step (n := 1234) h1234 (by norm_num)
  have h1236 : Nat.count Nat.Prime 1236 = 202 := count_composite_step (n := 1235) h1235 (by norm_num)
  have h1237 : Nat.count Nat.Prime 1237 = 202 := count_composite_step (n := 1236) h1236 (by norm_num)
  have h1238 : Nat.count Nat.Prime 1238 = 203 := count_prime_step (n := 1237) h1237 (by norm_num)
  have h1239 : Nat.count Nat.Prime 1239 = 203 := count_composite_step (n := 1238) h1238 (by norm_num)
  have h1240 : Nat.count Nat.Prime 1240 = 203 := count_composite_step (n := 1239) h1239 (by norm_num)
  have h1241 : Nat.count Nat.Prime 1241 = 203 := count_composite_step (n := 1240) h1240 (by norm_num)
  have h1242 : Nat.count Nat.Prime 1242 = 203 := count_composite_step (n := 1241) h1241 (by norm_num)
  have h1243 : Nat.count Nat.Prime 1243 = 203 := count_composite_step (n := 1242) h1242 (by norm_num)
  have h1244 : Nat.count Nat.Prime 1244 = 203 := count_composite_step (n := 1243) h1243 (by norm_num)
  have h1245 : Nat.count Nat.Prime 1245 = 203 := count_composite_step (n := 1244) h1244 (by norm_num)
  have h1246 : Nat.count Nat.Prime 1246 = 203 := count_composite_step (n := 1245) h1245 (by norm_num)
  have h1247 : Nat.count Nat.Prime 1247 = 203 := count_composite_step (n := 1246) h1246 (by norm_num)
  have h1248 : Nat.count Nat.Prime 1248 = 203 := count_composite_step (n := 1247) h1247 (by norm_num)
  exact h1248

private theorem counted_1272 : Nat.count Nat.Prime 1272 = 205 := by
  have h1249 : Nat.count Nat.Prime 1249 = 203 := count_composite_step (n := 1248) counted_1248 (by norm_num)
  have h1250 : Nat.count Nat.Prime 1250 = 204 := count_prime_step (n := 1249) h1249 (by norm_num)
  have h1251 : Nat.count Nat.Prime 1251 = 204 := count_composite_step (n := 1250) h1250 (by norm_num)
  have h1252 : Nat.count Nat.Prime 1252 = 204 := count_composite_step (n := 1251) h1251 (by norm_num)
  have h1253 : Nat.count Nat.Prime 1253 = 204 := count_composite_step (n := 1252) h1252 (by norm_num)
  have h1254 : Nat.count Nat.Prime 1254 = 204 := count_composite_step (n := 1253) h1253 (by norm_num)
  have h1255 : Nat.count Nat.Prime 1255 = 204 := count_composite_step (n := 1254) h1254 (by norm_num)
  have h1256 : Nat.count Nat.Prime 1256 = 204 := count_composite_step (n := 1255) h1255 (by norm_num)
  have h1257 : Nat.count Nat.Prime 1257 = 204 := count_composite_step (n := 1256) h1256 (by norm_num)
  have h1258 : Nat.count Nat.Prime 1258 = 204 := count_composite_step (n := 1257) h1257 (by norm_num)
  have h1259 : Nat.count Nat.Prime 1259 = 204 := count_composite_step (n := 1258) h1258 (by norm_num)
  have h1260 : Nat.count Nat.Prime 1260 = 205 := count_prime_step (n := 1259) h1259 (by norm_num)
  have h1261 : Nat.count Nat.Prime 1261 = 205 := count_composite_step (n := 1260) h1260 (by norm_num)
  have h1262 : Nat.count Nat.Prime 1262 = 205 := count_composite_step (n := 1261) h1261 (by norm_num)
  have h1263 : Nat.count Nat.Prime 1263 = 205 := count_composite_step (n := 1262) h1262 (by norm_num)
  have h1264 : Nat.count Nat.Prime 1264 = 205 := count_composite_step (n := 1263) h1263 (by norm_num)
  have h1265 : Nat.count Nat.Prime 1265 = 205 := count_composite_step (n := 1264) h1264 (by norm_num)
  have h1266 : Nat.count Nat.Prime 1266 = 205 := count_composite_step (n := 1265) h1265 (by norm_num)
  have h1267 : Nat.count Nat.Prime 1267 = 205 := count_composite_step (n := 1266) h1266 (by norm_num)
  have h1268 : Nat.count Nat.Prime 1268 = 205 := count_composite_step (n := 1267) h1267 (by norm_num)
  have h1269 : Nat.count Nat.Prime 1269 = 205 := count_composite_step (n := 1268) h1268 (by norm_num)
  have h1270 : Nat.count Nat.Prime 1270 = 205 := count_composite_step (n := 1269) h1269 (by norm_num)
  have h1271 : Nat.count Nat.Prime 1271 = 205 := count_composite_step (n := 1270) h1270 (by norm_num)
  have h1272 : Nat.count Nat.Prime 1272 = 205 := count_composite_step (n := 1271) h1271 (by norm_num)
  exact h1272

private theorem counted_1296 : Nat.count Nat.Prime 1296 = 210 := by
  have h1273 : Nat.count Nat.Prime 1273 = 205 := count_composite_step (n := 1272) counted_1272 (by norm_num)
  have h1274 : Nat.count Nat.Prime 1274 = 205 := count_composite_step (n := 1273) h1273 (by norm_num)
  have h1275 : Nat.count Nat.Prime 1275 = 205 := count_composite_step (n := 1274) h1274 (by norm_num)
  have h1276 : Nat.count Nat.Prime 1276 = 205 := count_composite_step (n := 1275) h1275 (by norm_num)
  have h1277 : Nat.count Nat.Prime 1277 = 205 := count_composite_step (n := 1276) h1276 (by norm_num)
  have h1278 : Nat.count Nat.Prime 1278 = 206 := count_prime_step (n := 1277) h1277 (by norm_num)
  have h1279 : Nat.count Nat.Prime 1279 = 206 := count_composite_step (n := 1278) h1278 (by norm_num)
  have h1280 : Nat.count Nat.Prime 1280 = 207 := count_prime_step (n := 1279) h1279 (by norm_num)
  have h1281 : Nat.count Nat.Prime 1281 = 207 := count_composite_step (n := 1280) h1280 (by norm_num)
  have h1282 : Nat.count Nat.Prime 1282 = 207 := count_composite_step (n := 1281) h1281 (by norm_num)
  have h1283 : Nat.count Nat.Prime 1283 = 207 := count_composite_step (n := 1282) h1282 (by norm_num)
  have h1284 : Nat.count Nat.Prime 1284 = 208 := count_prime_step (n := 1283) h1283 (by norm_num)
  have h1285 : Nat.count Nat.Prime 1285 = 208 := count_composite_step (n := 1284) h1284 (by norm_num)
  have h1286 : Nat.count Nat.Prime 1286 = 208 := count_composite_step (n := 1285) h1285 (by norm_num)
  have h1287 : Nat.count Nat.Prime 1287 = 208 := count_composite_step (n := 1286) h1286 (by norm_num)
  have h1288 : Nat.count Nat.Prime 1288 = 208 := count_composite_step (n := 1287) h1287 (by norm_num)
  have h1289 : Nat.count Nat.Prime 1289 = 208 := count_composite_step (n := 1288) h1288 (by norm_num)
  have h1290 : Nat.count Nat.Prime 1290 = 209 := count_prime_step (n := 1289) h1289 (by norm_num)
  have h1291 : Nat.count Nat.Prime 1291 = 209 := count_composite_step (n := 1290) h1290 (by norm_num)
  have h1292 : Nat.count Nat.Prime 1292 = 210 := count_prime_step (n := 1291) h1291 (by norm_num)
  have h1293 : Nat.count Nat.Prime 1293 = 210 := count_composite_step (n := 1292) h1292 (by norm_num)
  have h1294 : Nat.count Nat.Prime 1294 = 210 := count_composite_step (n := 1293) h1293 (by norm_num)
  have h1295 : Nat.count Nat.Prime 1295 = 210 := count_composite_step (n := 1294) h1294 (by norm_num)
  have h1296 : Nat.count Nat.Prime 1296 = 210 := count_composite_step (n := 1295) h1295 (by norm_num)
  exact h1296

private theorem counted_1320 : Nat.count Nat.Prime 1320 = 215 := by
  have h1297 : Nat.count Nat.Prime 1297 = 210 := count_composite_step (n := 1296) counted_1296 (by norm_num)
  have h1298 : Nat.count Nat.Prime 1298 = 211 := count_prime_step (n := 1297) h1297 (by norm_num)
  have h1299 : Nat.count Nat.Prime 1299 = 211 := count_composite_step (n := 1298) h1298 (by norm_num)
  have h1300 : Nat.count Nat.Prime 1300 = 211 := count_composite_step (n := 1299) h1299 (by norm_num)
  have h1301 : Nat.count Nat.Prime 1301 = 211 := count_composite_step (n := 1300) h1300 (by norm_num)
  have h1302 : Nat.count Nat.Prime 1302 = 212 := count_prime_step (n := 1301) h1301 (by norm_num)
  have h1303 : Nat.count Nat.Prime 1303 = 212 := count_composite_step (n := 1302) h1302 (by norm_num)
  have h1304 : Nat.count Nat.Prime 1304 = 213 := count_prime_step (n := 1303) h1303 (by norm_num)
  have h1305 : Nat.count Nat.Prime 1305 = 213 := count_composite_step (n := 1304) h1304 (by norm_num)
  have h1306 : Nat.count Nat.Prime 1306 = 213 := count_composite_step (n := 1305) h1305 (by norm_num)
  have h1307 : Nat.count Nat.Prime 1307 = 213 := count_composite_step (n := 1306) h1306 (by norm_num)
  have h1308 : Nat.count Nat.Prime 1308 = 214 := count_prime_step (n := 1307) h1307 (by norm_num)
  have h1309 : Nat.count Nat.Prime 1309 = 214 := count_composite_step (n := 1308) h1308 (by norm_num)
  have h1310 : Nat.count Nat.Prime 1310 = 214 := count_composite_step (n := 1309) h1309 (by norm_num)
  have h1311 : Nat.count Nat.Prime 1311 = 214 := count_composite_step (n := 1310) h1310 (by norm_num)
  have h1312 : Nat.count Nat.Prime 1312 = 214 := count_composite_step (n := 1311) h1311 (by norm_num)
  have h1313 : Nat.count Nat.Prime 1313 = 214 := count_composite_step (n := 1312) h1312 (by norm_num)
  have h1314 : Nat.count Nat.Prime 1314 = 214 := count_composite_step (n := 1313) h1313 (by norm_num)
  have h1315 : Nat.count Nat.Prime 1315 = 214 := count_composite_step (n := 1314) h1314 (by norm_num)
  have h1316 : Nat.count Nat.Prime 1316 = 214 := count_composite_step (n := 1315) h1315 (by norm_num)
  have h1317 : Nat.count Nat.Prime 1317 = 214 := count_composite_step (n := 1316) h1316 (by norm_num)
  have h1318 : Nat.count Nat.Prime 1318 = 214 := count_composite_step (n := 1317) h1317 (by norm_num)
  have h1319 : Nat.count Nat.Prime 1319 = 214 := count_composite_step (n := 1318) h1318 (by norm_num)
  have h1320 : Nat.count Nat.Prime 1320 = 215 := count_prime_step (n := 1319) h1319 (by norm_num)
  exact h1320

private theorem counted_1344 : Nat.count Nat.Prime 1344 = 217 := by
  have h1321 : Nat.count Nat.Prime 1321 = 215 := count_composite_step (n := 1320) counted_1320 (by norm_num)
  have h1322 : Nat.count Nat.Prime 1322 = 216 := count_prime_step (n := 1321) h1321 (by norm_num)
  have h1323 : Nat.count Nat.Prime 1323 = 216 := count_composite_step (n := 1322) h1322 (by norm_num)
  have h1324 : Nat.count Nat.Prime 1324 = 216 := count_composite_step (n := 1323) h1323 (by norm_num)
  have h1325 : Nat.count Nat.Prime 1325 = 216 := count_composite_step (n := 1324) h1324 (by norm_num)
  have h1326 : Nat.count Nat.Prime 1326 = 216 := count_composite_step (n := 1325) h1325 (by norm_num)
  have h1327 : Nat.count Nat.Prime 1327 = 216 := count_composite_step (n := 1326) h1326 (by norm_num)
  have h1328 : Nat.count Nat.Prime 1328 = 217 := count_prime_step (n := 1327) h1327 (by norm_num)
  have h1329 : Nat.count Nat.Prime 1329 = 217 := count_composite_step (n := 1328) h1328 (by norm_num)
  have h1330 : Nat.count Nat.Prime 1330 = 217 := count_composite_step (n := 1329) h1329 (by norm_num)
  have h1331 : Nat.count Nat.Prime 1331 = 217 := count_composite_step (n := 1330) h1330 (by norm_num)
  have h1332 : Nat.count Nat.Prime 1332 = 217 := count_composite_step (n := 1331) h1331 (by norm_num)
  have h1333 : Nat.count Nat.Prime 1333 = 217 := count_composite_step (n := 1332) h1332 (by norm_num)
  have h1334 : Nat.count Nat.Prime 1334 = 217 := count_composite_step (n := 1333) h1333 (by norm_num)
  have h1335 : Nat.count Nat.Prime 1335 = 217 := count_composite_step (n := 1334) h1334 (by norm_num)
  have h1336 : Nat.count Nat.Prime 1336 = 217 := count_composite_step (n := 1335) h1335 (by norm_num)
  have h1337 : Nat.count Nat.Prime 1337 = 217 := count_composite_step (n := 1336) h1336 (by norm_num)
  have h1338 : Nat.count Nat.Prime 1338 = 217 := count_composite_step (n := 1337) h1337 (by norm_num)
  have h1339 : Nat.count Nat.Prime 1339 = 217 := count_composite_step (n := 1338) h1338 (by norm_num)
  have h1340 : Nat.count Nat.Prime 1340 = 217 := count_composite_step (n := 1339) h1339 (by norm_num)
  have h1341 : Nat.count Nat.Prime 1341 = 217 := count_composite_step (n := 1340) h1340 (by norm_num)
  have h1342 : Nat.count Nat.Prime 1342 = 217 := count_composite_step (n := 1341) h1341 (by norm_num)
  have h1343 : Nat.count Nat.Prime 1343 = 217 := count_composite_step (n := 1342) h1342 (by norm_num)
  have h1344 : Nat.count Nat.Prime 1344 = 217 := count_composite_step (n := 1343) h1343 (by norm_num)
  exact h1344

private theorem counted_1368 : Nat.count Nat.Prime 1368 = 219 := by
  have h1345 : Nat.count Nat.Prime 1345 = 217 := count_composite_step (n := 1344) counted_1344 (by norm_num)
  have h1346 : Nat.count Nat.Prime 1346 = 217 := count_composite_step (n := 1345) h1345 (by norm_num)
  have h1347 : Nat.count Nat.Prime 1347 = 217 := count_composite_step (n := 1346) h1346 (by norm_num)
  have h1348 : Nat.count Nat.Prime 1348 = 217 := count_composite_step (n := 1347) h1347 (by norm_num)
  have h1349 : Nat.count Nat.Prime 1349 = 217 := count_composite_step (n := 1348) h1348 (by norm_num)
  have h1350 : Nat.count Nat.Prime 1350 = 217 := count_composite_step (n := 1349) h1349 (by norm_num)
  have h1351 : Nat.count Nat.Prime 1351 = 217 := count_composite_step (n := 1350) h1350 (by norm_num)
  have h1352 : Nat.count Nat.Prime 1352 = 217 := count_composite_step (n := 1351) h1351 (by norm_num)
  have h1353 : Nat.count Nat.Prime 1353 = 217 := count_composite_step (n := 1352) h1352 (by norm_num)
  have h1354 : Nat.count Nat.Prime 1354 = 217 := count_composite_step (n := 1353) h1353 (by norm_num)
  have h1355 : Nat.count Nat.Prime 1355 = 217 := count_composite_step (n := 1354) h1354 (by norm_num)
  have h1356 : Nat.count Nat.Prime 1356 = 217 := count_composite_step (n := 1355) h1355 (by norm_num)
  have h1357 : Nat.count Nat.Prime 1357 = 217 := count_composite_step (n := 1356) h1356 (by norm_num)
  have h1358 : Nat.count Nat.Prime 1358 = 217 := count_composite_step (n := 1357) h1357 (by norm_num)
  have h1359 : Nat.count Nat.Prime 1359 = 217 := count_composite_step (n := 1358) h1358 (by norm_num)
  have h1360 : Nat.count Nat.Prime 1360 = 217 := count_composite_step (n := 1359) h1359 (by norm_num)
  have h1361 : Nat.count Nat.Prime 1361 = 217 := count_composite_step (n := 1360) h1360 (by norm_num)
  have h1362 : Nat.count Nat.Prime 1362 = 218 := count_prime_step (n := 1361) h1361 (by norm_num)
  have h1363 : Nat.count Nat.Prime 1363 = 218 := count_composite_step (n := 1362) h1362 (by norm_num)
  have h1364 : Nat.count Nat.Prime 1364 = 218 := count_composite_step (n := 1363) h1363 (by norm_num)
  have h1365 : Nat.count Nat.Prime 1365 = 218 := count_composite_step (n := 1364) h1364 (by norm_num)
  have h1366 : Nat.count Nat.Prime 1366 = 218 := count_composite_step (n := 1365) h1365 (by norm_num)
  have h1367 : Nat.count Nat.Prime 1367 = 218 := count_composite_step (n := 1366) h1366 (by norm_num)
  have h1368 : Nat.count Nat.Prime 1368 = 219 := count_prime_step (n := 1367) h1367 (by norm_num)
  exact h1368

private theorem counted_1392 : Nat.count Nat.Prime 1392 = 221 := by
  have h1369 : Nat.count Nat.Prime 1369 = 219 := count_composite_step (n := 1368) counted_1368 (by norm_num)
  have h1370 : Nat.count Nat.Prime 1370 = 219 := count_composite_step (n := 1369) h1369 (by norm_num)
  have h1371 : Nat.count Nat.Prime 1371 = 219 := count_composite_step (n := 1370) h1370 (by norm_num)
  have h1372 : Nat.count Nat.Prime 1372 = 219 := count_composite_step (n := 1371) h1371 (by norm_num)
  have h1373 : Nat.count Nat.Prime 1373 = 219 := count_composite_step (n := 1372) h1372 (by norm_num)
  have h1374 : Nat.count Nat.Prime 1374 = 220 := count_prime_step (n := 1373) h1373 (by norm_num)
  have h1375 : Nat.count Nat.Prime 1375 = 220 := count_composite_step (n := 1374) h1374 (by norm_num)
  have h1376 : Nat.count Nat.Prime 1376 = 220 := count_composite_step (n := 1375) h1375 (by norm_num)
  have h1377 : Nat.count Nat.Prime 1377 = 220 := count_composite_step (n := 1376) h1376 (by norm_num)
  have h1378 : Nat.count Nat.Prime 1378 = 220 := count_composite_step (n := 1377) h1377 (by norm_num)
  have h1379 : Nat.count Nat.Prime 1379 = 220 := count_composite_step (n := 1378) h1378 (by norm_num)
  have h1380 : Nat.count Nat.Prime 1380 = 220 := count_composite_step (n := 1379) h1379 (by norm_num)
  have h1381 : Nat.count Nat.Prime 1381 = 220 := count_composite_step (n := 1380) h1380 (by norm_num)
  have h1382 : Nat.count Nat.Prime 1382 = 221 := count_prime_step (n := 1381) h1381 (by norm_num)
  have h1383 : Nat.count Nat.Prime 1383 = 221 := count_composite_step (n := 1382) h1382 (by norm_num)
  have h1384 : Nat.count Nat.Prime 1384 = 221 := count_composite_step (n := 1383) h1383 (by norm_num)
  have h1385 : Nat.count Nat.Prime 1385 = 221 := count_composite_step (n := 1384) h1384 (by norm_num)
  have h1386 : Nat.count Nat.Prime 1386 = 221 := count_composite_step (n := 1385) h1385 (by norm_num)
  have h1387 : Nat.count Nat.Prime 1387 = 221 := count_composite_step (n := 1386) h1386 (by norm_num)
  have h1388 : Nat.count Nat.Prime 1388 = 221 := count_composite_step (n := 1387) h1387 (by norm_num)
  have h1389 : Nat.count Nat.Prime 1389 = 221 := count_composite_step (n := 1388) h1388 (by norm_num)
  have h1390 : Nat.count Nat.Prime 1390 = 221 := count_composite_step (n := 1389) h1389 (by norm_num)
  have h1391 : Nat.count Nat.Prime 1391 = 221 := count_composite_step (n := 1390) h1390 (by norm_num)
  have h1392 : Nat.count Nat.Prime 1392 = 221 := count_composite_step (n := 1391) h1391 (by norm_num)
  exact h1392

private theorem counted_1416 : Nat.count Nat.Prime 1416 = 223 := by
  have h1393 : Nat.count Nat.Prime 1393 = 221 := count_composite_step (n := 1392) counted_1392 (by norm_num)
  have h1394 : Nat.count Nat.Prime 1394 = 221 := count_composite_step (n := 1393) h1393 (by norm_num)
  have h1395 : Nat.count Nat.Prime 1395 = 221 := count_composite_step (n := 1394) h1394 (by norm_num)
  have h1396 : Nat.count Nat.Prime 1396 = 221 := count_composite_step (n := 1395) h1395 (by norm_num)
  have h1397 : Nat.count Nat.Prime 1397 = 221 := count_composite_step (n := 1396) h1396 (by norm_num)
  have h1398 : Nat.count Nat.Prime 1398 = 221 := count_composite_step (n := 1397) h1397 (by norm_num)
  have h1399 : Nat.count Nat.Prime 1399 = 221 := count_composite_step (n := 1398) h1398 (by norm_num)
  have h1400 : Nat.count Nat.Prime 1400 = 222 := count_prime_step (n := 1399) h1399 (by norm_num)
  have h1401 : Nat.count Nat.Prime 1401 = 222 := count_composite_step (n := 1400) h1400 (by norm_num)
  have h1402 : Nat.count Nat.Prime 1402 = 222 := count_composite_step (n := 1401) h1401 (by norm_num)
  have h1403 : Nat.count Nat.Prime 1403 = 222 := count_composite_step (n := 1402) h1402 (by norm_num)
  have h1404 : Nat.count Nat.Prime 1404 = 222 := count_composite_step (n := 1403) h1403 (by norm_num)
  have h1405 : Nat.count Nat.Prime 1405 = 222 := count_composite_step (n := 1404) h1404 (by norm_num)
  have h1406 : Nat.count Nat.Prime 1406 = 222 := count_composite_step (n := 1405) h1405 (by norm_num)
  have h1407 : Nat.count Nat.Prime 1407 = 222 := count_composite_step (n := 1406) h1406 (by norm_num)
  have h1408 : Nat.count Nat.Prime 1408 = 222 := count_composite_step (n := 1407) h1407 (by norm_num)
  have h1409 : Nat.count Nat.Prime 1409 = 222 := count_composite_step (n := 1408) h1408 (by norm_num)
  have h1410 : Nat.count Nat.Prime 1410 = 223 := count_prime_step (n := 1409) h1409 (by norm_num)
  have h1411 : Nat.count Nat.Prime 1411 = 223 := count_composite_step (n := 1410) h1410 (by norm_num)
  have h1412 : Nat.count Nat.Prime 1412 = 223 := count_composite_step (n := 1411) h1411 (by norm_num)
  have h1413 : Nat.count Nat.Prime 1413 = 223 := count_composite_step (n := 1412) h1412 (by norm_num)
  have h1414 : Nat.count Nat.Prime 1414 = 223 := count_composite_step (n := 1413) h1413 (by norm_num)
  have h1415 : Nat.count Nat.Prime 1415 = 223 := count_composite_step (n := 1414) h1414 (by norm_num)
  have h1416 : Nat.count Nat.Prime 1416 = 223 := count_composite_step (n := 1415) h1415 (by norm_num)
  exact h1416

private theorem counted_1440 : Nat.count Nat.Prime 1440 = 228 := by
  have h1417 : Nat.count Nat.Prime 1417 = 223 := count_composite_step (n := 1416) counted_1416 (by norm_num)
  have h1418 : Nat.count Nat.Prime 1418 = 223 := count_composite_step (n := 1417) h1417 (by norm_num)
  have h1419 : Nat.count Nat.Prime 1419 = 223 := count_composite_step (n := 1418) h1418 (by norm_num)
  have h1420 : Nat.count Nat.Prime 1420 = 223 := count_composite_step (n := 1419) h1419 (by norm_num)
  have h1421 : Nat.count Nat.Prime 1421 = 223 := count_composite_step (n := 1420) h1420 (by norm_num)
  have h1422 : Nat.count Nat.Prime 1422 = 223 := count_composite_step (n := 1421) h1421 (by norm_num)
  have h1423 : Nat.count Nat.Prime 1423 = 223 := count_composite_step (n := 1422) h1422 (by norm_num)
  have h1424 : Nat.count Nat.Prime 1424 = 224 := count_prime_step (n := 1423) h1423 (by norm_num)
  have h1425 : Nat.count Nat.Prime 1425 = 224 := count_composite_step (n := 1424) h1424 (by norm_num)
  have h1426 : Nat.count Nat.Prime 1426 = 224 := count_composite_step (n := 1425) h1425 (by norm_num)
  have h1427 : Nat.count Nat.Prime 1427 = 224 := count_composite_step (n := 1426) h1426 (by norm_num)
  have h1428 : Nat.count Nat.Prime 1428 = 225 := count_prime_step (n := 1427) h1427 (by norm_num)
  have h1429 : Nat.count Nat.Prime 1429 = 225 := count_composite_step (n := 1428) h1428 (by norm_num)
  have h1430 : Nat.count Nat.Prime 1430 = 226 := count_prime_step (n := 1429) h1429 (by norm_num)
  have h1431 : Nat.count Nat.Prime 1431 = 226 := count_composite_step (n := 1430) h1430 (by norm_num)
  have h1432 : Nat.count Nat.Prime 1432 = 226 := count_composite_step (n := 1431) h1431 (by norm_num)
  have h1433 : Nat.count Nat.Prime 1433 = 226 := count_composite_step (n := 1432) h1432 (by norm_num)
  have h1434 : Nat.count Nat.Prime 1434 = 227 := count_prime_step (n := 1433) h1433 (by norm_num)
  have h1435 : Nat.count Nat.Prime 1435 = 227 := count_composite_step (n := 1434) h1434 (by norm_num)
  have h1436 : Nat.count Nat.Prime 1436 = 227 := count_composite_step (n := 1435) h1435 (by norm_num)
  have h1437 : Nat.count Nat.Prime 1437 = 227 := count_composite_step (n := 1436) h1436 (by norm_num)
  have h1438 : Nat.count Nat.Prime 1438 = 227 := count_composite_step (n := 1437) h1437 (by norm_num)
  have h1439 : Nat.count Nat.Prime 1439 = 227 := count_composite_step (n := 1438) h1438 (by norm_num)
  have h1440 : Nat.count Nat.Prime 1440 = 228 := count_prime_step (n := 1439) h1439 (by norm_num)
  exact h1440

private theorem counted_1464 : Nat.count Nat.Prime 1464 = 232 := by
  have h1441 : Nat.count Nat.Prime 1441 = 228 := count_composite_step (n := 1440) counted_1440 (by norm_num)
  have h1442 : Nat.count Nat.Prime 1442 = 228 := count_composite_step (n := 1441) h1441 (by norm_num)
  have h1443 : Nat.count Nat.Prime 1443 = 228 := count_composite_step (n := 1442) h1442 (by norm_num)
  have h1444 : Nat.count Nat.Prime 1444 = 228 := count_composite_step (n := 1443) h1443 (by norm_num)
  have h1445 : Nat.count Nat.Prime 1445 = 228 := count_composite_step (n := 1444) h1444 (by norm_num)
  have h1446 : Nat.count Nat.Prime 1446 = 228 := count_composite_step (n := 1445) h1445 (by norm_num)
  have h1447 : Nat.count Nat.Prime 1447 = 228 := count_composite_step (n := 1446) h1446 (by norm_num)
  have h1448 : Nat.count Nat.Prime 1448 = 229 := count_prime_step (n := 1447) h1447 (by norm_num)
  have h1449 : Nat.count Nat.Prime 1449 = 229 := count_composite_step (n := 1448) h1448 (by norm_num)
  have h1450 : Nat.count Nat.Prime 1450 = 229 := count_composite_step (n := 1449) h1449 (by norm_num)
  have h1451 : Nat.count Nat.Prime 1451 = 229 := count_composite_step (n := 1450) h1450 (by norm_num)
  have h1452 : Nat.count Nat.Prime 1452 = 230 := count_prime_step (n := 1451) h1451 (by norm_num)
  have h1453 : Nat.count Nat.Prime 1453 = 230 := count_composite_step (n := 1452) h1452 (by norm_num)
  have h1454 : Nat.count Nat.Prime 1454 = 231 := count_prime_step (n := 1453) h1453 (by norm_num)
  have h1455 : Nat.count Nat.Prime 1455 = 231 := count_composite_step (n := 1454) h1454 (by norm_num)
  have h1456 : Nat.count Nat.Prime 1456 = 231 := count_composite_step (n := 1455) h1455 (by norm_num)
  have h1457 : Nat.count Nat.Prime 1457 = 231 := count_composite_step (n := 1456) h1456 (by norm_num)
  have h1458 : Nat.count Nat.Prime 1458 = 231 := count_composite_step (n := 1457) h1457 (by norm_num)
  have h1459 : Nat.count Nat.Prime 1459 = 231 := count_composite_step (n := 1458) h1458 (by norm_num)
  have h1460 : Nat.count Nat.Prime 1460 = 232 := count_prime_step (n := 1459) h1459 (by norm_num)
  have h1461 : Nat.count Nat.Prime 1461 = 232 := count_composite_step (n := 1460) h1460 (by norm_num)
  have h1462 : Nat.count Nat.Prime 1462 = 232 := count_composite_step (n := 1461) h1461 (by norm_num)
  have h1463 : Nat.count Nat.Prime 1463 = 232 := count_composite_step (n := 1462) h1462 (by norm_num)
  have h1464 : Nat.count Nat.Prime 1464 = 232 := count_composite_step (n := 1463) h1463 (by norm_num)
  exact h1464

private theorem counted_1488 : Nat.count Nat.Prime 1488 = 236 := by
  have h1465 : Nat.count Nat.Prime 1465 = 232 := count_composite_step (n := 1464) counted_1464 (by norm_num)
  have h1466 : Nat.count Nat.Prime 1466 = 232 := count_composite_step (n := 1465) h1465 (by norm_num)
  have h1467 : Nat.count Nat.Prime 1467 = 232 := count_composite_step (n := 1466) h1466 (by norm_num)
  have h1468 : Nat.count Nat.Prime 1468 = 232 := count_composite_step (n := 1467) h1467 (by norm_num)
  have h1469 : Nat.count Nat.Prime 1469 = 232 := count_composite_step (n := 1468) h1468 (by norm_num)
  have h1470 : Nat.count Nat.Prime 1470 = 232 := count_composite_step (n := 1469) h1469 (by norm_num)
  have h1471 : Nat.count Nat.Prime 1471 = 232 := count_composite_step (n := 1470) h1470 (by norm_num)
  have h1472 : Nat.count Nat.Prime 1472 = 233 := count_prime_step (n := 1471) h1471 (by norm_num)
  have h1473 : Nat.count Nat.Prime 1473 = 233 := count_composite_step (n := 1472) h1472 (by norm_num)
  have h1474 : Nat.count Nat.Prime 1474 = 233 := count_composite_step (n := 1473) h1473 (by norm_num)
  have h1475 : Nat.count Nat.Prime 1475 = 233 := count_composite_step (n := 1474) h1474 (by norm_num)
  have h1476 : Nat.count Nat.Prime 1476 = 233 := count_composite_step (n := 1475) h1475 (by norm_num)
  have h1477 : Nat.count Nat.Prime 1477 = 233 := count_composite_step (n := 1476) h1476 (by norm_num)
  have h1478 : Nat.count Nat.Prime 1478 = 233 := count_composite_step (n := 1477) h1477 (by norm_num)
  have h1479 : Nat.count Nat.Prime 1479 = 233 := count_composite_step (n := 1478) h1478 (by norm_num)
  have h1480 : Nat.count Nat.Prime 1480 = 233 := count_composite_step (n := 1479) h1479 (by norm_num)
  have h1481 : Nat.count Nat.Prime 1481 = 233 := count_composite_step (n := 1480) h1480 (by norm_num)
  have h1482 : Nat.count Nat.Prime 1482 = 234 := count_prime_step (n := 1481) h1481 (by norm_num)
  have h1483 : Nat.count Nat.Prime 1483 = 234 := count_composite_step (n := 1482) h1482 (by norm_num)
  have h1484 : Nat.count Nat.Prime 1484 = 235 := count_prime_step (n := 1483) h1483 (by norm_num)
  have h1485 : Nat.count Nat.Prime 1485 = 235 := count_composite_step (n := 1484) h1484 (by norm_num)
  have h1486 : Nat.count Nat.Prime 1486 = 235 := count_composite_step (n := 1485) h1485 (by norm_num)
  have h1487 : Nat.count Nat.Prime 1487 = 235 := count_composite_step (n := 1486) h1486 (by norm_num)
  have h1488 : Nat.count Nat.Prime 1488 = 236 := count_prime_step (n := 1487) h1487 (by norm_num)
  exact h1488

private theorem counted_1512 : Nat.count Nat.Prime 1512 = 240 := by
  have h1489 : Nat.count Nat.Prime 1489 = 236 := count_composite_step (n := 1488) counted_1488 (by norm_num)
  have h1490 : Nat.count Nat.Prime 1490 = 237 := count_prime_step (n := 1489) h1489 (by norm_num)
  have h1491 : Nat.count Nat.Prime 1491 = 237 := count_composite_step (n := 1490) h1490 (by norm_num)
  have h1492 : Nat.count Nat.Prime 1492 = 237 := count_composite_step (n := 1491) h1491 (by norm_num)
  have h1493 : Nat.count Nat.Prime 1493 = 237 := count_composite_step (n := 1492) h1492 (by norm_num)
  have h1494 : Nat.count Nat.Prime 1494 = 238 := count_prime_step (n := 1493) h1493 (by norm_num)
  have h1495 : Nat.count Nat.Prime 1495 = 238 := count_composite_step (n := 1494) h1494 (by norm_num)
  have h1496 : Nat.count Nat.Prime 1496 = 238 := count_composite_step (n := 1495) h1495 (by norm_num)
  have h1497 : Nat.count Nat.Prime 1497 = 238 := count_composite_step (n := 1496) h1496 (by norm_num)
  have h1498 : Nat.count Nat.Prime 1498 = 238 := count_composite_step (n := 1497) h1497 (by norm_num)
  have h1499 : Nat.count Nat.Prime 1499 = 238 := count_composite_step (n := 1498) h1498 (by norm_num)
  have h1500 : Nat.count Nat.Prime 1500 = 239 := count_prime_step (n := 1499) h1499 (by norm_num)
  have h1501 : Nat.count Nat.Prime 1501 = 239 := count_composite_step (n := 1500) h1500 (by norm_num)
  have h1502 : Nat.count Nat.Prime 1502 = 239 := count_composite_step (n := 1501) h1501 (by norm_num)
  have h1503 : Nat.count Nat.Prime 1503 = 239 := count_composite_step (n := 1502) h1502 (by norm_num)
  have h1504 : Nat.count Nat.Prime 1504 = 239 := count_composite_step (n := 1503) h1503 (by norm_num)
  have h1505 : Nat.count Nat.Prime 1505 = 239 := count_composite_step (n := 1504) h1504 (by norm_num)
  have h1506 : Nat.count Nat.Prime 1506 = 239 := count_composite_step (n := 1505) h1505 (by norm_num)
  have h1507 : Nat.count Nat.Prime 1507 = 239 := count_composite_step (n := 1506) h1506 (by norm_num)
  have h1508 : Nat.count Nat.Prime 1508 = 239 := count_composite_step (n := 1507) h1507 (by norm_num)
  have h1509 : Nat.count Nat.Prime 1509 = 239 := count_composite_step (n := 1508) h1508 (by norm_num)
  have h1510 : Nat.count Nat.Prime 1510 = 239 := count_composite_step (n := 1509) h1509 (by norm_num)
  have h1511 : Nat.count Nat.Prime 1511 = 239 := count_composite_step (n := 1510) h1510 (by norm_num)
  have h1512 : Nat.count Nat.Prime 1512 = 240 := count_prime_step (n := 1511) h1511 (by norm_num)
  exact h1512

private theorem counted_1536 : Nat.count Nat.Prime 1536 = 242 := by
  have h1513 : Nat.count Nat.Prime 1513 = 240 := count_composite_step (n := 1512) counted_1512 (by norm_num)
  have h1514 : Nat.count Nat.Prime 1514 = 240 := count_composite_step (n := 1513) h1513 (by norm_num)
  have h1515 : Nat.count Nat.Prime 1515 = 240 := count_composite_step (n := 1514) h1514 (by norm_num)
  have h1516 : Nat.count Nat.Prime 1516 = 240 := count_composite_step (n := 1515) h1515 (by norm_num)
  have h1517 : Nat.count Nat.Prime 1517 = 240 := count_composite_step (n := 1516) h1516 (by norm_num)
  have h1518 : Nat.count Nat.Prime 1518 = 240 := count_composite_step (n := 1517) h1517 (by norm_num)
  have h1519 : Nat.count Nat.Prime 1519 = 240 := count_composite_step (n := 1518) h1518 (by norm_num)
  have h1520 : Nat.count Nat.Prime 1520 = 240 := count_composite_step (n := 1519) h1519 (by norm_num)
  have h1521 : Nat.count Nat.Prime 1521 = 240 := count_composite_step (n := 1520) h1520 (by norm_num)
  have h1522 : Nat.count Nat.Prime 1522 = 240 := count_composite_step (n := 1521) h1521 (by norm_num)
  have h1523 : Nat.count Nat.Prime 1523 = 240 := count_composite_step (n := 1522) h1522 (by norm_num)
  have h1524 : Nat.count Nat.Prime 1524 = 241 := count_prime_step (n := 1523) h1523 (by norm_num)
  have h1525 : Nat.count Nat.Prime 1525 = 241 := count_composite_step (n := 1524) h1524 (by norm_num)
  have h1526 : Nat.count Nat.Prime 1526 = 241 := count_composite_step (n := 1525) h1525 (by norm_num)
  have h1527 : Nat.count Nat.Prime 1527 = 241 := count_composite_step (n := 1526) h1526 (by norm_num)
  have h1528 : Nat.count Nat.Prime 1528 = 241 := count_composite_step (n := 1527) h1527 (by norm_num)
  have h1529 : Nat.count Nat.Prime 1529 = 241 := count_composite_step (n := 1528) h1528 (by norm_num)
  have h1530 : Nat.count Nat.Prime 1530 = 241 := count_composite_step (n := 1529) h1529 (by norm_num)
  have h1531 : Nat.count Nat.Prime 1531 = 241 := count_composite_step (n := 1530) h1530 (by norm_num)
  have h1532 : Nat.count Nat.Prime 1532 = 242 := count_prime_step (n := 1531) h1531 (by norm_num)
  have h1533 : Nat.count Nat.Prime 1533 = 242 := count_composite_step (n := 1532) h1532 (by norm_num)
  have h1534 : Nat.count Nat.Prime 1534 = 242 := count_composite_step (n := 1533) h1533 (by norm_num)
  have h1535 : Nat.count Nat.Prime 1535 = 242 := count_composite_step (n := 1534) h1534 (by norm_num)
  have h1536 : Nat.count Nat.Prime 1536 = 242 := count_composite_step (n := 1535) h1535 (by norm_num)
  exact h1536

private theorem counted_1560 : Nat.count Nat.Prime 1560 = 246 := by
  have h1537 : Nat.count Nat.Prime 1537 = 242 := count_composite_step (n := 1536) counted_1536 (by norm_num)
  have h1538 : Nat.count Nat.Prime 1538 = 242 := count_composite_step (n := 1537) h1537 (by norm_num)
  have h1539 : Nat.count Nat.Prime 1539 = 242 := count_composite_step (n := 1538) h1538 (by norm_num)
  have h1540 : Nat.count Nat.Prime 1540 = 242 := count_composite_step (n := 1539) h1539 (by norm_num)
  have h1541 : Nat.count Nat.Prime 1541 = 242 := count_composite_step (n := 1540) h1540 (by norm_num)
  have h1542 : Nat.count Nat.Prime 1542 = 242 := count_composite_step (n := 1541) h1541 (by norm_num)
  have h1543 : Nat.count Nat.Prime 1543 = 242 := count_composite_step (n := 1542) h1542 (by norm_num)
  have h1544 : Nat.count Nat.Prime 1544 = 243 := count_prime_step (n := 1543) h1543 (by norm_num)
  have h1545 : Nat.count Nat.Prime 1545 = 243 := count_composite_step (n := 1544) h1544 (by norm_num)
  have h1546 : Nat.count Nat.Prime 1546 = 243 := count_composite_step (n := 1545) h1545 (by norm_num)
  have h1547 : Nat.count Nat.Prime 1547 = 243 := count_composite_step (n := 1546) h1546 (by norm_num)
  have h1548 : Nat.count Nat.Prime 1548 = 243 := count_composite_step (n := 1547) h1547 (by norm_num)
  have h1549 : Nat.count Nat.Prime 1549 = 243 := count_composite_step (n := 1548) h1548 (by norm_num)
  have h1550 : Nat.count Nat.Prime 1550 = 244 := count_prime_step (n := 1549) h1549 (by norm_num)
  have h1551 : Nat.count Nat.Prime 1551 = 244 := count_composite_step (n := 1550) h1550 (by norm_num)
  have h1552 : Nat.count Nat.Prime 1552 = 244 := count_composite_step (n := 1551) h1551 (by norm_num)
  have h1553 : Nat.count Nat.Prime 1553 = 244 := count_composite_step (n := 1552) h1552 (by norm_num)
  have h1554 : Nat.count Nat.Prime 1554 = 245 := count_prime_step (n := 1553) h1553 (by norm_num)
  have h1555 : Nat.count Nat.Prime 1555 = 245 := count_composite_step (n := 1554) h1554 (by norm_num)
  have h1556 : Nat.count Nat.Prime 1556 = 245 := count_composite_step (n := 1555) h1555 (by norm_num)
  have h1557 : Nat.count Nat.Prime 1557 = 245 := count_composite_step (n := 1556) h1556 (by norm_num)
  have h1558 : Nat.count Nat.Prime 1558 = 245 := count_composite_step (n := 1557) h1557 (by norm_num)
  have h1559 : Nat.count Nat.Prime 1559 = 245 := count_composite_step (n := 1558) h1558 (by norm_num)
  have h1560 : Nat.count Nat.Prime 1560 = 246 := count_prime_step (n := 1559) h1559 (by norm_num)
  exact h1560

private theorem counted_1584 : Nat.count Nat.Prime 1584 = 250 := by
  have h1561 : Nat.count Nat.Prime 1561 = 246 := count_composite_step (n := 1560) counted_1560 (by norm_num)
  have h1562 : Nat.count Nat.Prime 1562 = 246 := count_composite_step (n := 1561) h1561 (by norm_num)
  have h1563 : Nat.count Nat.Prime 1563 = 246 := count_composite_step (n := 1562) h1562 (by norm_num)
  have h1564 : Nat.count Nat.Prime 1564 = 246 := count_composite_step (n := 1563) h1563 (by norm_num)
  have h1565 : Nat.count Nat.Prime 1565 = 246 := count_composite_step (n := 1564) h1564 (by norm_num)
  have h1566 : Nat.count Nat.Prime 1566 = 246 := count_composite_step (n := 1565) h1565 (by norm_num)
  have h1567 : Nat.count Nat.Prime 1567 = 246 := count_composite_step (n := 1566) h1566 (by norm_num)
  have h1568 : Nat.count Nat.Prime 1568 = 247 := count_prime_step (n := 1567) h1567 (by norm_num)
  have h1569 : Nat.count Nat.Prime 1569 = 247 := count_composite_step (n := 1568) h1568 (by norm_num)
  have h1570 : Nat.count Nat.Prime 1570 = 247 := count_composite_step (n := 1569) h1569 (by norm_num)
  have h1571 : Nat.count Nat.Prime 1571 = 247 := count_composite_step (n := 1570) h1570 (by norm_num)
  have h1572 : Nat.count Nat.Prime 1572 = 248 := count_prime_step (n := 1571) h1571 (by norm_num)
  have h1573 : Nat.count Nat.Prime 1573 = 248 := count_composite_step (n := 1572) h1572 (by norm_num)
  have h1574 : Nat.count Nat.Prime 1574 = 248 := count_composite_step (n := 1573) h1573 (by norm_num)
  have h1575 : Nat.count Nat.Prime 1575 = 248 := count_composite_step (n := 1574) h1574 (by norm_num)
  have h1576 : Nat.count Nat.Prime 1576 = 248 := count_composite_step (n := 1575) h1575 (by norm_num)
  have h1577 : Nat.count Nat.Prime 1577 = 248 := count_composite_step (n := 1576) h1576 (by norm_num)
  have h1578 : Nat.count Nat.Prime 1578 = 248 := count_composite_step (n := 1577) h1577 (by norm_num)
  have h1579 : Nat.count Nat.Prime 1579 = 248 := count_composite_step (n := 1578) h1578 (by norm_num)
  have h1580 : Nat.count Nat.Prime 1580 = 249 := count_prime_step (n := 1579) h1579 (by norm_num)
  have h1581 : Nat.count Nat.Prime 1581 = 249 := count_composite_step (n := 1580) h1580 (by norm_num)
  have h1582 : Nat.count Nat.Prime 1582 = 249 := count_composite_step (n := 1581) h1581 (by norm_num)
  have h1583 : Nat.count Nat.Prime 1583 = 249 := count_composite_step (n := 1582) h1582 (by norm_num)
  have h1584 : Nat.count Nat.Prime 1584 = 250 := count_prime_step (n := 1583) h1583 (by norm_num)
  exact h1584

private theorem counted_1608 : Nat.count Nat.Prime 1608 = 253 := by
  have h1585 : Nat.count Nat.Prime 1585 = 250 := count_composite_step (n := 1584) counted_1584 (by norm_num)
  have h1586 : Nat.count Nat.Prime 1586 = 250 := count_composite_step (n := 1585) h1585 (by norm_num)
  have h1587 : Nat.count Nat.Prime 1587 = 250 := count_composite_step (n := 1586) h1586 (by norm_num)
  have h1588 : Nat.count Nat.Prime 1588 = 250 := count_composite_step (n := 1587) h1587 (by norm_num)
  have h1589 : Nat.count Nat.Prime 1589 = 250 := count_composite_step (n := 1588) h1588 (by norm_num)
  have h1590 : Nat.count Nat.Prime 1590 = 250 := count_composite_step (n := 1589) h1589 (by norm_num)
  have h1591 : Nat.count Nat.Prime 1591 = 250 := count_composite_step (n := 1590) h1590 (by norm_num)
  have h1592 : Nat.count Nat.Prime 1592 = 250 := count_composite_step (n := 1591) h1591 (by norm_num)
  have h1593 : Nat.count Nat.Prime 1593 = 250 := count_composite_step (n := 1592) h1592 (by norm_num)
  have h1594 : Nat.count Nat.Prime 1594 = 250 := count_composite_step (n := 1593) h1593 (by norm_num)
  have h1595 : Nat.count Nat.Prime 1595 = 250 := count_composite_step (n := 1594) h1594 (by norm_num)
  have h1596 : Nat.count Nat.Prime 1596 = 250 := count_composite_step (n := 1595) h1595 (by norm_num)
  have h1597 : Nat.count Nat.Prime 1597 = 250 := count_composite_step (n := 1596) h1596 (by norm_num)
  have h1598 : Nat.count Nat.Prime 1598 = 251 := count_prime_step (n := 1597) h1597 (by norm_num)
  have h1599 : Nat.count Nat.Prime 1599 = 251 := count_composite_step (n := 1598) h1598 (by norm_num)
  have h1600 : Nat.count Nat.Prime 1600 = 251 := count_composite_step (n := 1599) h1599 (by norm_num)
  have h1601 : Nat.count Nat.Prime 1601 = 251 := count_composite_step (n := 1600) h1600 (by norm_num)
  have h1602 : Nat.count Nat.Prime 1602 = 252 := count_prime_step (n := 1601) h1601 (by norm_num)
  have h1603 : Nat.count Nat.Prime 1603 = 252 := count_composite_step (n := 1602) h1602 (by norm_num)
  have h1604 : Nat.count Nat.Prime 1604 = 252 := count_composite_step (n := 1603) h1603 (by norm_num)
  have h1605 : Nat.count Nat.Prime 1605 = 252 := count_composite_step (n := 1604) h1604 (by norm_num)
  have h1606 : Nat.count Nat.Prime 1606 = 252 := count_composite_step (n := 1605) h1605 (by norm_num)
  have h1607 : Nat.count Nat.Prime 1607 = 252 := count_composite_step (n := 1606) h1606 (by norm_num)
  have h1608 : Nat.count Nat.Prime 1608 = 253 := count_prime_step (n := 1607) h1607 (by norm_num)
  exact h1608

private theorem counted_1632 : Nat.count Nat.Prime 1632 = 258 := by
  have h1609 : Nat.count Nat.Prime 1609 = 253 := count_composite_step (n := 1608) counted_1608 (by norm_num)
  have h1610 : Nat.count Nat.Prime 1610 = 254 := count_prime_step (n := 1609) h1609 (by norm_num)
  have h1611 : Nat.count Nat.Prime 1611 = 254 := count_composite_step (n := 1610) h1610 (by norm_num)
  have h1612 : Nat.count Nat.Prime 1612 = 254 := count_composite_step (n := 1611) h1611 (by norm_num)
  have h1613 : Nat.count Nat.Prime 1613 = 254 := count_composite_step (n := 1612) h1612 (by norm_num)
  have h1614 : Nat.count Nat.Prime 1614 = 255 := count_prime_step (n := 1613) h1613 (by norm_num)
  have h1615 : Nat.count Nat.Prime 1615 = 255 := count_composite_step (n := 1614) h1614 (by norm_num)
  have h1616 : Nat.count Nat.Prime 1616 = 255 := count_composite_step (n := 1615) h1615 (by norm_num)
  have h1617 : Nat.count Nat.Prime 1617 = 255 := count_composite_step (n := 1616) h1616 (by norm_num)
  have h1618 : Nat.count Nat.Prime 1618 = 255 := count_composite_step (n := 1617) h1617 (by norm_num)
  have h1619 : Nat.count Nat.Prime 1619 = 255 := count_composite_step (n := 1618) h1618 (by norm_num)
  have h1620 : Nat.count Nat.Prime 1620 = 256 := count_prime_step (n := 1619) h1619 (by norm_num)
  have h1621 : Nat.count Nat.Prime 1621 = 256 := count_composite_step (n := 1620) h1620 (by norm_num)
  have h1622 : Nat.count Nat.Prime 1622 = 257 := count_prime_step (n := 1621) h1621 (by norm_num)
  have h1623 : Nat.count Nat.Prime 1623 = 257 := count_composite_step (n := 1622) h1622 (by norm_num)
  have h1624 : Nat.count Nat.Prime 1624 = 257 := count_composite_step (n := 1623) h1623 (by norm_num)
  have h1625 : Nat.count Nat.Prime 1625 = 257 := count_composite_step (n := 1624) h1624 (by norm_num)
  have h1626 : Nat.count Nat.Prime 1626 = 257 := count_composite_step (n := 1625) h1625 (by norm_num)
  have h1627 : Nat.count Nat.Prime 1627 = 257 := count_composite_step (n := 1626) h1626 (by norm_num)
  have h1628 : Nat.count Nat.Prime 1628 = 258 := count_prime_step (n := 1627) h1627 (by norm_num)
  have h1629 : Nat.count Nat.Prime 1629 = 258 := count_composite_step (n := 1628) h1628 (by norm_num)
  have h1630 : Nat.count Nat.Prime 1630 = 258 := count_composite_step (n := 1629) h1629 (by norm_num)
  have h1631 : Nat.count Nat.Prime 1631 = 258 := count_composite_step (n := 1630) h1630 (by norm_num)
  have h1632 : Nat.count Nat.Prime 1632 = 258 := count_composite_step (n := 1631) h1631 (by norm_num)
  exact h1632

private theorem counted_1656 : Nat.count Nat.Prime 1656 = 259 := by
  have h1633 : Nat.count Nat.Prime 1633 = 258 := count_composite_step (n := 1632) counted_1632 (by norm_num)
  have h1634 : Nat.count Nat.Prime 1634 = 258 := count_composite_step (n := 1633) h1633 (by norm_num)
  have h1635 : Nat.count Nat.Prime 1635 = 258 := count_composite_step (n := 1634) h1634 (by norm_num)
  have h1636 : Nat.count Nat.Prime 1636 = 258 := count_composite_step (n := 1635) h1635 (by norm_num)
  have h1637 : Nat.count Nat.Prime 1637 = 258 := count_composite_step (n := 1636) h1636 (by norm_num)
  have h1638 : Nat.count Nat.Prime 1638 = 259 := count_prime_step (n := 1637) h1637 (by norm_num)
  have h1639 : Nat.count Nat.Prime 1639 = 259 := count_composite_step (n := 1638) h1638 (by norm_num)
  have h1640 : Nat.count Nat.Prime 1640 = 259 := count_composite_step (n := 1639) h1639 (by norm_num)
  have h1641 : Nat.count Nat.Prime 1641 = 259 := count_composite_step (n := 1640) h1640 (by norm_num)
  have h1642 : Nat.count Nat.Prime 1642 = 259 := count_composite_step (n := 1641) h1641 (by norm_num)
  have h1643 : Nat.count Nat.Prime 1643 = 259 := count_composite_step (n := 1642) h1642 (by norm_num)
  have h1644 : Nat.count Nat.Prime 1644 = 259 := count_composite_step (n := 1643) h1643 (by norm_num)
  have h1645 : Nat.count Nat.Prime 1645 = 259 := count_composite_step (n := 1644) h1644 (by norm_num)
  have h1646 : Nat.count Nat.Prime 1646 = 259 := count_composite_step (n := 1645) h1645 (by norm_num)
  have h1647 : Nat.count Nat.Prime 1647 = 259 := count_composite_step (n := 1646) h1646 (by norm_num)
  have h1648 : Nat.count Nat.Prime 1648 = 259 := count_composite_step (n := 1647) h1647 (by norm_num)
  have h1649 : Nat.count Nat.Prime 1649 = 259 := count_composite_step (n := 1648) h1648 (by norm_num)
  have h1650 : Nat.count Nat.Prime 1650 = 259 := count_composite_step (n := 1649) h1649 (by norm_num)
  have h1651 : Nat.count Nat.Prime 1651 = 259 := count_composite_step (n := 1650) h1650 (by norm_num)
  have h1652 : Nat.count Nat.Prime 1652 = 259 := count_composite_step (n := 1651) h1651 (by norm_num)
  have h1653 : Nat.count Nat.Prime 1653 = 259 := count_composite_step (n := 1652) h1652 (by norm_num)
  have h1654 : Nat.count Nat.Prime 1654 = 259 := count_composite_step (n := 1653) h1653 (by norm_num)
  have h1655 : Nat.count Nat.Prime 1655 = 259 := count_composite_step (n := 1654) h1654 (by norm_num)
  have h1656 : Nat.count Nat.Prime 1656 = 259 := count_composite_step (n := 1655) h1655 (by norm_num)
  exact h1656

private theorem counted_1680 : Nat.count Nat.Prime 1680 = 263 := by
  have h1657 : Nat.count Nat.Prime 1657 = 259 := count_composite_step (n := 1656) counted_1656 (by norm_num)
  have h1658 : Nat.count Nat.Prime 1658 = 260 := count_prime_step (n := 1657) h1657 (by norm_num)
  have h1659 : Nat.count Nat.Prime 1659 = 260 := count_composite_step (n := 1658) h1658 (by norm_num)
  have h1660 : Nat.count Nat.Prime 1660 = 260 := count_composite_step (n := 1659) h1659 (by norm_num)
  have h1661 : Nat.count Nat.Prime 1661 = 260 := count_composite_step (n := 1660) h1660 (by norm_num)
  have h1662 : Nat.count Nat.Prime 1662 = 260 := count_composite_step (n := 1661) h1661 (by norm_num)
  have h1663 : Nat.count Nat.Prime 1663 = 260 := count_composite_step (n := 1662) h1662 (by norm_num)
  have h1664 : Nat.count Nat.Prime 1664 = 261 := count_prime_step (n := 1663) h1663 (by norm_num)
  have h1665 : Nat.count Nat.Prime 1665 = 261 := count_composite_step (n := 1664) h1664 (by norm_num)
  have h1666 : Nat.count Nat.Prime 1666 = 261 := count_composite_step (n := 1665) h1665 (by norm_num)
  have h1667 : Nat.count Nat.Prime 1667 = 261 := count_composite_step (n := 1666) h1666 (by norm_num)
  have h1668 : Nat.count Nat.Prime 1668 = 262 := count_prime_step (n := 1667) h1667 (by norm_num)
  have h1669 : Nat.count Nat.Prime 1669 = 262 := count_composite_step (n := 1668) h1668 (by norm_num)
  have h1670 : Nat.count Nat.Prime 1670 = 263 := count_prime_step (n := 1669) h1669 (by norm_num)
  have h1671 : Nat.count Nat.Prime 1671 = 263 := count_composite_step (n := 1670) h1670 (by norm_num)
  have h1672 : Nat.count Nat.Prime 1672 = 263 := count_composite_step (n := 1671) h1671 (by norm_num)
  have h1673 : Nat.count Nat.Prime 1673 = 263 := count_composite_step (n := 1672) h1672 (by norm_num)
  have h1674 : Nat.count Nat.Prime 1674 = 263 := count_composite_step (n := 1673) h1673 (by norm_num)
  have h1675 : Nat.count Nat.Prime 1675 = 263 := count_composite_step (n := 1674) h1674 (by norm_num)
  have h1676 : Nat.count Nat.Prime 1676 = 263 := count_composite_step (n := 1675) h1675 (by norm_num)
  have h1677 : Nat.count Nat.Prime 1677 = 263 := count_composite_step (n := 1676) h1676 (by norm_num)
  have h1678 : Nat.count Nat.Prime 1678 = 263 := count_composite_step (n := 1677) h1677 (by norm_num)
  have h1679 : Nat.count Nat.Prime 1679 = 263 := count_composite_step (n := 1678) h1678 (by norm_num)
  have h1680 : Nat.count Nat.Prime 1680 = 263 := count_composite_step (n := 1679) h1679 (by norm_num)
  exact h1680

private theorem counted_1704 : Nat.count Nat.Prime 1704 = 266 := by
  have h1681 : Nat.count Nat.Prime 1681 = 263 := count_composite_step (n := 1680) counted_1680 (by norm_num)
  have h1682 : Nat.count Nat.Prime 1682 = 263 := count_composite_step (n := 1681) h1681 (by norm_num)
  have h1683 : Nat.count Nat.Prime 1683 = 263 := count_composite_step (n := 1682) h1682 (by norm_num)
  have h1684 : Nat.count Nat.Prime 1684 = 263 := count_composite_step (n := 1683) h1683 (by norm_num)
  have h1685 : Nat.count Nat.Prime 1685 = 263 := count_composite_step (n := 1684) h1684 (by norm_num)
  have h1686 : Nat.count Nat.Prime 1686 = 263 := count_composite_step (n := 1685) h1685 (by norm_num)
  have h1687 : Nat.count Nat.Prime 1687 = 263 := count_composite_step (n := 1686) h1686 (by norm_num)
  have h1688 : Nat.count Nat.Prime 1688 = 263 := count_composite_step (n := 1687) h1687 (by norm_num)
  have h1689 : Nat.count Nat.Prime 1689 = 263 := count_composite_step (n := 1688) h1688 (by norm_num)
  have h1690 : Nat.count Nat.Prime 1690 = 263 := count_composite_step (n := 1689) h1689 (by norm_num)
  have h1691 : Nat.count Nat.Prime 1691 = 263 := count_composite_step (n := 1690) h1690 (by norm_num)
  have h1692 : Nat.count Nat.Prime 1692 = 263 := count_composite_step (n := 1691) h1691 (by norm_num)
  have h1693 : Nat.count Nat.Prime 1693 = 263 := count_composite_step (n := 1692) h1692 (by norm_num)
  have h1694 : Nat.count Nat.Prime 1694 = 264 := count_prime_step (n := 1693) h1693 (by norm_num)
  have h1695 : Nat.count Nat.Prime 1695 = 264 := count_composite_step (n := 1694) h1694 (by norm_num)
  have h1696 : Nat.count Nat.Prime 1696 = 264 := count_composite_step (n := 1695) h1695 (by norm_num)
  have h1697 : Nat.count Nat.Prime 1697 = 264 := count_composite_step (n := 1696) h1696 (by norm_num)
  have h1698 : Nat.count Nat.Prime 1698 = 265 := count_prime_step (n := 1697) h1697 (by norm_num)
  have h1699 : Nat.count Nat.Prime 1699 = 265 := count_composite_step (n := 1698) h1698 (by norm_num)
  have h1700 : Nat.count Nat.Prime 1700 = 266 := count_prime_step (n := 1699) h1699 (by norm_num)
  have h1701 : Nat.count Nat.Prime 1701 = 266 := count_composite_step (n := 1700) h1700 (by norm_num)
  have h1702 : Nat.count Nat.Prime 1702 = 266 := count_composite_step (n := 1701) h1701 (by norm_num)
  have h1703 : Nat.count Nat.Prime 1703 = 266 := count_composite_step (n := 1702) h1702 (by norm_num)
  have h1704 : Nat.count Nat.Prime 1704 = 266 := count_composite_step (n := 1703) h1703 (by norm_num)
  exact h1704

private theorem counted_1728 : Nat.count Nat.Prime 1728 = 269 := by
  have h1705 : Nat.count Nat.Prime 1705 = 266 := count_composite_step (n := 1704) counted_1704 (by norm_num)
  have h1706 : Nat.count Nat.Prime 1706 = 266 := count_composite_step (n := 1705) h1705 (by norm_num)
  have h1707 : Nat.count Nat.Prime 1707 = 266 := count_composite_step (n := 1706) h1706 (by norm_num)
  have h1708 : Nat.count Nat.Prime 1708 = 266 := count_composite_step (n := 1707) h1707 (by norm_num)
  have h1709 : Nat.count Nat.Prime 1709 = 266 := count_composite_step (n := 1708) h1708 (by norm_num)
  have h1710 : Nat.count Nat.Prime 1710 = 267 := count_prime_step (n := 1709) h1709 (by norm_num)
  have h1711 : Nat.count Nat.Prime 1711 = 267 := count_composite_step (n := 1710) h1710 (by norm_num)
  have h1712 : Nat.count Nat.Prime 1712 = 267 := count_composite_step (n := 1711) h1711 (by norm_num)
  have h1713 : Nat.count Nat.Prime 1713 = 267 := count_composite_step (n := 1712) h1712 (by norm_num)
  have h1714 : Nat.count Nat.Prime 1714 = 267 := count_composite_step (n := 1713) h1713 (by norm_num)
  have h1715 : Nat.count Nat.Prime 1715 = 267 := count_composite_step (n := 1714) h1714 (by norm_num)
  have h1716 : Nat.count Nat.Prime 1716 = 267 := count_composite_step (n := 1715) h1715 (by norm_num)
  have h1717 : Nat.count Nat.Prime 1717 = 267 := count_composite_step (n := 1716) h1716 (by norm_num)
  have h1718 : Nat.count Nat.Prime 1718 = 267 := count_composite_step (n := 1717) h1717 (by norm_num)
  have h1719 : Nat.count Nat.Prime 1719 = 267 := count_composite_step (n := 1718) h1718 (by norm_num)
  have h1720 : Nat.count Nat.Prime 1720 = 267 := count_composite_step (n := 1719) h1719 (by norm_num)
  have h1721 : Nat.count Nat.Prime 1721 = 267 := count_composite_step (n := 1720) h1720 (by norm_num)
  have h1722 : Nat.count Nat.Prime 1722 = 268 := count_prime_step (n := 1721) h1721 (by norm_num)
  have h1723 : Nat.count Nat.Prime 1723 = 268 := count_composite_step (n := 1722) h1722 (by norm_num)
  have h1724 : Nat.count Nat.Prime 1724 = 269 := count_prime_step (n := 1723) h1723 (by norm_num)
  have h1725 : Nat.count Nat.Prime 1725 = 269 := count_composite_step (n := 1724) h1724 (by norm_num)
  have h1726 : Nat.count Nat.Prime 1726 = 269 := count_composite_step (n := 1725) h1725 (by norm_num)
  have h1727 : Nat.count Nat.Prime 1727 = 269 := count_composite_step (n := 1726) h1726 (by norm_num)
  have h1728 : Nat.count Nat.Prime 1728 = 269 := count_composite_step (n := 1727) h1727 (by norm_num)
  exact h1728

private theorem counted_1741 : Nat.count Nat.Prime 1741 = 270 := by
  have h1729 : Nat.count Nat.Prime 1729 = 269 := count_composite_step (n := 1728) counted_1728 (by norm_num)
  have h1730 : Nat.count Nat.Prime 1730 = 269 := count_composite_step (n := 1729) h1729 (by norm_num)
  have h1731 : Nat.count Nat.Prime 1731 = 269 := count_composite_step (n := 1730) h1730 (by norm_num)
  have h1732 : Nat.count Nat.Prime 1732 = 269 := count_composite_step (n := 1731) h1731 (by norm_num)
  have h1733 : Nat.count Nat.Prime 1733 = 269 := count_composite_step (n := 1732) h1732 (by norm_num)
  have h1734 : Nat.count Nat.Prime 1734 = 270 := count_prime_step (n := 1733) h1733 (by norm_num)
  have h1735 : Nat.count Nat.Prime 1735 = 270 := count_composite_step (n := 1734) h1734 (by norm_num)
  have h1736 : Nat.count Nat.Prime 1736 = 270 := count_composite_step (n := 1735) h1735 (by norm_num)
  have h1737 : Nat.count Nat.Prime 1737 = 270 := count_composite_step (n := 1736) h1736 (by norm_num)
  have h1738 : Nat.count Nat.Prime 1738 = 270 := count_composite_step (n := 1737) h1737 (by norm_num)
  have h1739 : Nat.count Nat.Prime 1739 = 270 := count_composite_step (n := 1738) h1738 (by norm_num)
  have h1740 : Nat.count Nat.Prime 1740 = 270 := count_composite_step (n := 1739) h1739 (by norm_num)
  have h1741 : Nat.count Nat.Prime 1741 = 270 := count_composite_step (n := 1740) h1740 (by norm_num)
  exact h1741

private theorem counted_1752 : Nat.count Nat.Prime 1752 = 272 := by
  have h1742 : Nat.count Nat.Prime 1742 = 271 := count_prime_step (n := 1741) counted_1741 (by norm_num)
  have h1743 : Nat.count Nat.Prime 1743 = 271 := count_composite_step (n := 1742) h1742 (by norm_num)
  have h1744 : Nat.count Nat.Prime 1744 = 271 := count_composite_step (n := 1743) h1743 (by norm_num)
  have h1745 : Nat.count Nat.Prime 1745 = 271 := count_composite_step (n := 1744) h1744 (by norm_num)
  have h1746 : Nat.count Nat.Prime 1746 = 271 := count_composite_step (n := 1745) h1745 (by norm_num)
  have h1747 : Nat.count Nat.Prime 1747 = 271 := count_composite_step (n := 1746) h1746 (by norm_num)
  have h1748 : Nat.count Nat.Prime 1748 = 272 := count_prime_step (n := 1747) h1747 (by norm_num)
  have h1749 : Nat.count Nat.Prime 1749 = 272 := count_composite_step (n := 1748) h1748 (by norm_num)
  have h1750 : Nat.count Nat.Prime 1750 = 272 := count_composite_step (n := 1749) h1749 (by norm_num)
  have h1751 : Nat.count Nat.Prime 1751 = 272 := count_composite_step (n := 1750) h1750 (by norm_num)
  have h1752 : Nat.count Nat.Prime 1752 = 272 := count_composite_step (n := 1751) h1751 (by norm_num)
  exact h1752

private theorem counted_1776 : Nat.count Nat.Prime 1776 = 274 := by
  have h1753 : Nat.count Nat.Prime 1753 = 272 := count_composite_step (n := 1752) counted_1752 (by norm_num)
  have h1754 : Nat.count Nat.Prime 1754 = 273 := count_prime_step (n := 1753) h1753 (by norm_num)
  have h1755 : Nat.count Nat.Prime 1755 = 273 := count_composite_step (n := 1754) h1754 (by norm_num)
  have h1756 : Nat.count Nat.Prime 1756 = 273 := count_composite_step (n := 1755) h1755 (by norm_num)
  have h1757 : Nat.count Nat.Prime 1757 = 273 := count_composite_step (n := 1756) h1756 (by norm_num)
  have h1758 : Nat.count Nat.Prime 1758 = 273 := count_composite_step (n := 1757) h1757 (by norm_num)
  have h1759 : Nat.count Nat.Prime 1759 = 273 := count_composite_step (n := 1758) h1758 (by norm_num)
  have h1760 : Nat.count Nat.Prime 1760 = 274 := count_prime_step (n := 1759) h1759 (by norm_num)
  have h1761 : Nat.count Nat.Prime 1761 = 274 := count_composite_step (n := 1760) h1760 (by norm_num)
  have h1762 : Nat.count Nat.Prime 1762 = 274 := count_composite_step (n := 1761) h1761 (by norm_num)
  have h1763 : Nat.count Nat.Prime 1763 = 274 := count_composite_step (n := 1762) h1762 (by norm_num)
  have h1764 : Nat.count Nat.Prime 1764 = 274 := count_composite_step (n := 1763) h1763 (by norm_num)
  have h1765 : Nat.count Nat.Prime 1765 = 274 := count_composite_step (n := 1764) h1764 (by norm_num)
  have h1766 : Nat.count Nat.Prime 1766 = 274 := count_composite_step (n := 1765) h1765 (by norm_num)
  have h1767 : Nat.count Nat.Prime 1767 = 274 := count_composite_step (n := 1766) h1766 (by norm_num)
  have h1768 : Nat.count Nat.Prime 1768 = 274 := count_composite_step (n := 1767) h1767 (by norm_num)
  have h1769 : Nat.count Nat.Prime 1769 = 274 := count_composite_step (n := 1768) h1768 (by norm_num)
  have h1770 : Nat.count Nat.Prime 1770 = 274 := count_composite_step (n := 1769) h1769 (by norm_num)
  have h1771 : Nat.count Nat.Prime 1771 = 274 := count_composite_step (n := 1770) h1770 (by norm_num)
  have h1772 : Nat.count Nat.Prime 1772 = 274 := count_composite_step (n := 1771) h1771 (by norm_num)
  have h1773 : Nat.count Nat.Prime 1773 = 274 := count_composite_step (n := 1772) h1772 (by norm_num)
  have h1774 : Nat.count Nat.Prime 1774 = 274 := count_composite_step (n := 1773) h1773 (by norm_num)
  have h1775 : Nat.count Nat.Prime 1775 = 274 := count_composite_step (n := 1774) h1774 (by norm_num)
  have h1776 : Nat.count Nat.Prime 1776 = 274 := count_composite_step (n := 1775) h1775 (by norm_num)
  exact h1776

private theorem counted_1800 : Nat.count Nat.Prime 1800 = 278 := by
  have h1777 : Nat.count Nat.Prime 1777 = 274 := count_composite_step (n := 1776) counted_1776 (by norm_num)
  have h1778 : Nat.count Nat.Prime 1778 = 275 := count_prime_step (n := 1777) h1777 (by norm_num)
  have h1779 : Nat.count Nat.Prime 1779 = 275 := count_composite_step (n := 1778) h1778 (by norm_num)
  have h1780 : Nat.count Nat.Prime 1780 = 275 := count_composite_step (n := 1779) h1779 (by norm_num)
  have h1781 : Nat.count Nat.Prime 1781 = 275 := count_composite_step (n := 1780) h1780 (by norm_num)
  have h1782 : Nat.count Nat.Prime 1782 = 275 := count_composite_step (n := 1781) h1781 (by norm_num)
  have h1783 : Nat.count Nat.Prime 1783 = 275 := count_composite_step (n := 1782) h1782 (by norm_num)
  have h1784 : Nat.count Nat.Prime 1784 = 276 := count_prime_step (n := 1783) h1783 (by norm_num)
  have h1785 : Nat.count Nat.Prime 1785 = 276 := count_composite_step (n := 1784) h1784 (by norm_num)
  have h1786 : Nat.count Nat.Prime 1786 = 276 := count_composite_step (n := 1785) h1785 (by norm_num)
  have h1787 : Nat.count Nat.Prime 1787 = 276 := count_composite_step (n := 1786) h1786 (by norm_num)
  have h1788 : Nat.count Nat.Prime 1788 = 277 := count_prime_step (n := 1787) h1787 (by norm_num)
  have h1789 : Nat.count Nat.Prime 1789 = 277 := count_composite_step (n := 1788) h1788 (by norm_num)
  have h1790 : Nat.count Nat.Prime 1790 = 278 := count_prime_step (n := 1789) h1789 (by norm_num)
  have h1791 : Nat.count Nat.Prime 1791 = 278 := count_composite_step (n := 1790) h1790 (by norm_num)
  have h1792 : Nat.count Nat.Prime 1792 = 278 := count_composite_step (n := 1791) h1791 (by norm_num)
  have h1793 : Nat.count Nat.Prime 1793 = 278 := count_composite_step (n := 1792) h1792 (by norm_num)
  have h1794 : Nat.count Nat.Prime 1794 = 278 := count_composite_step (n := 1793) h1793 (by norm_num)
  have h1795 : Nat.count Nat.Prime 1795 = 278 := count_composite_step (n := 1794) h1794 (by norm_num)
  have h1796 : Nat.count Nat.Prime 1796 = 278 := count_composite_step (n := 1795) h1795 (by norm_num)
  have h1797 : Nat.count Nat.Prime 1797 = 278 := count_composite_step (n := 1796) h1796 (by norm_num)
  have h1798 : Nat.count Nat.Prime 1798 = 278 := count_composite_step (n := 1797) h1797 (by norm_num)
  have h1799 : Nat.count Nat.Prime 1799 = 278 := count_composite_step (n := 1798) h1798 (by norm_num)
  have h1800 : Nat.count Nat.Prime 1800 = 278 := count_composite_step (n := 1799) h1799 (by norm_num)
  exact h1800

private theorem counted_1823 : Nat.count Nat.Prime 1823 = 280 := by
  have h1801 : Nat.count Nat.Prime 1801 = 278 := count_composite_step (n := 1800) counted_1800 (by norm_num)
  have h1802 : Nat.count Nat.Prime 1802 = 279 := count_prime_step (n := 1801) h1801 (by norm_num)
  have h1803 : Nat.count Nat.Prime 1803 = 279 := count_composite_step (n := 1802) h1802 (by norm_num)
  have h1804 : Nat.count Nat.Prime 1804 = 279 := count_composite_step (n := 1803) h1803 (by norm_num)
  have h1805 : Nat.count Nat.Prime 1805 = 279 := count_composite_step (n := 1804) h1804 (by norm_num)
  have h1806 : Nat.count Nat.Prime 1806 = 279 := count_composite_step (n := 1805) h1805 (by norm_num)
  have h1807 : Nat.count Nat.Prime 1807 = 279 := count_composite_step (n := 1806) h1806 (by norm_num)
  have h1808 : Nat.count Nat.Prime 1808 = 279 := count_composite_step (n := 1807) h1807 (by norm_num)
  have h1809 : Nat.count Nat.Prime 1809 = 279 := count_composite_step (n := 1808) h1808 (by norm_num)
  have h1810 : Nat.count Nat.Prime 1810 = 279 := count_composite_step (n := 1809) h1809 (by norm_num)
  have h1811 : Nat.count Nat.Prime 1811 = 279 := count_composite_step (n := 1810) h1810 (by norm_num)
  have h1812 : Nat.count Nat.Prime 1812 = 280 := count_prime_step (n := 1811) h1811 (by norm_num)
  have h1813 : Nat.count Nat.Prime 1813 = 280 := count_composite_step (n := 1812) h1812 (by norm_num)
  have h1814 : Nat.count Nat.Prime 1814 = 280 := count_composite_step (n := 1813) h1813 (by norm_num)
  have h1815 : Nat.count Nat.Prime 1815 = 280 := count_composite_step (n := 1814) h1814 (by norm_num)
  have h1816 : Nat.count Nat.Prime 1816 = 280 := count_composite_step (n := 1815) h1815 (by norm_num)
  have h1817 : Nat.count Nat.Prime 1817 = 280 := count_composite_step (n := 1816) h1816 (by norm_num)
  have h1818 : Nat.count Nat.Prime 1818 = 280 := count_composite_step (n := 1817) h1817 (by norm_num)
  have h1819 : Nat.count Nat.Prime 1819 = 280 := count_composite_step (n := 1818) h1818 (by norm_num)
  have h1820 : Nat.count Nat.Prime 1820 = 280 := count_composite_step (n := 1819) h1819 (by norm_num)
  have h1821 : Nat.count Nat.Prime 1821 = 280 := count_composite_step (n := 1820) h1820 (by norm_num)
  have h1822 : Nat.count Nat.Prime 1822 = 280 := count_composite_step (n := 1821) h1821 (by norm_num)
  have h1823 : Nat.count Nat.Prime 1823 = 280 := count_composite_step (n := 1822) h1822 (by norm_num)
  exact h1823

private theorem counted_1824 : Nat.count Nat.Prime 1824 = 281 := by
  have h1824 : Nat.count Nat.Prime 1824 = 281 := count_prime_step (n := 1823) counted_1823 (by norm_num)
  exact h1824

private theorem counted_1848 : Nat.count Nat.Prime 1848 = 283 := by
  have h1825 : Nat.count Nat.Prime 1825 = 281 := count_composite_step (n := 1824) counted_1824 (by norm_num)
  have h1826 : Nat.count Nat.Prime 1826 = 281 := count_composite_step (n := 1825) h1825 (by norm_num)
  have h1827 : Nat.count Nat.Prime 1827 = 281 := count_composite_step (n := 1826) h1826 (by norm_num)
  have h1828 : Nat.count Nat.Prime 1828 = 281 := count_composite_step (n := 1827) h1827 (by norm_num)
  have h1829 : Nat.count Nat.Prime 1829 = 281 := count_composite_step (n := 1828) h1828 (by norm_num)
  have h1830 : Nat.count Nat.Prime 1830 = 281 := count_composite_step (n := 1829) h1829 (by norm_num)
  have h1831 : Nat.count Nat.Prime 1831 = 281 := count_composite_step (n := 1830) h1830 (by norm_num)
  have h1832 : Nat.count Nat.Prime 1832 = 282 := count_prime_step (n := 1831) h1831 (by norm_num)
  have h1833 : Nat.count Nat.Prime 1833 = 282 := count_composite_step (n := 1832) h1832 (by norm_num)
  have h1834 : Nat.count Nat.Prime 1834 = 282 := count_composite_step (n := 1833) h1833 (by norm_num)
  have h1835 : Nat.count Nat.Prime 1835 = 282 := count_composite_step (n := 1834) h1834 (by norm_num)
  have h1836 : Nat.count Nat.Prime 1836 = 282 := count_composite_step (n := 1835) h1835 (by norm_num)
  have h1837 : Nat.count Nat.Prime 1837 = 282 := count_composite_step (n := 1836) h1836 (by norm_num)
  have h1838 : Nat.count Nat.Prime 1838 = 282 := count_composite_step (n := 1837) h1837 (by norm_num)
  have h1839 : Nat.count Nat.Prime 1839 = 282 := count_composite_step (n := 1838) h1838 (by norm_num)
  have h1840 : Nat.count Nat.Prime 1840 = 282 := count_composite_step (n := 1839) h1839 (by norm_num)
  have h1841 : Nat.count Nat.Prime 1841 = 282 := count_composite_step (n := 1840) h1840 (by norm_num)
  have h1842 : Nat.count Nat.Prime 1842 = 282 := count_composite_step (n := 1841) h1841 (by norm_num)
  have h1843 : Nat.count Nat.Prime 1843 = 282 := count_composite_step (n := 1842) h1842 (by norm_num)
  have h1844 : Nat.count Nat.Prime 1844 = 282 := count_composite_step (n := 1843) h1843 (by norm_num)
  have h1845 : Nat.count Nat.Prime 1845 = 282 := count_composite_step (n := 1844) h1844 (by norm_num)
  have h1846 : Nat.count Nat.Prime 1846 = 282 := count_composite_step (n := 1845) h1845 (by norm_num)
  have h1847 : Nat.count Nat.Prime 1847 = 282 := count_composite_step (n := 1846) h1846 (by norm_num)
  have h1848 : Nat.count Nat.Prime 1848 = 283 := count_prime_step (n := 1847) h1847 (by norm_num)
  exact h1848

private theorem counted_1872 : Nat.count Nat.Prime 1872 = 286 := by
  have h1849 : Nat.count Nat.Prime 1849 = 283 := count_composite_step (n := 1848) counted_1848 (by norm_num)
  have h1850 : Nat.count Nat.Prime 1850 = 283 := count_composite_step (n := 1849) h1849 (by norm_num)
  have h1851 : Nat.count Nat.Prime 1851 = 283 := count_composite_step (n := 1850) h1850 (by norm_num)
  have h1852 : Nat.count Nat.Prime 1852 = 283 := count_composite_step (n := 1851) h1851 (by norm_num)
  have h1853 : Nat.count Nat.Prime 1853 = 283 := count_composite_step (n := 1852) h1852 (by norm_num)
  have h1854 : Nat.count Nat.Prime 1854 = 283 := count_composite_step (n := 1853) h1853 (by norm_num)
  have h1855 : Nat.count Nat.Prime 1855 = 283 := count_composite_step (n := 1854) h1854 (by norm_num)
  have h1856 : Nat.count Nat.Prime 1856 = 283 := count_composite_step (n := 1855) h1855 (by norm_num)
  have h1857 : Nat.count Nat.Prime 1857 = 283 := count_composite_step (n := 1856) h1856 (by norm_num)
  have h1858 : Nat.count Nat.Prime 1858 = 283 := count_composite_step (n := 1857) h1857 (by norm_num)
  have h1859 : Nat.count Nat.Prime 1859 = 283 := count_composite_step (n := 1858) h1858 (by norm_num)
  have h1860 : Nat.count Nat.Prime 1860 = 283 := count_composite_step (n := 1859) h1859 (by norm_num)
  have h1861 : Nat.count Nat.Prime 1861 = 283 := count_composite_step (n := 1860) h1860 (by norm_num)
  have h1862 : Nat.count Nat.Prime 1862 = 284 := count_prime_step (n := 1861) h1861 (by norm_num)
  have h1863 : Nat.count Nat.Prime 1863 = 284 := count_composite_step (n := 1862) h1862 (by norm_num)
  have h1864 : Nat.count Nat.Prime 1864 = 284 := count_composite_step (n := 1863) h1863 (by norm_num)
  have h1865 : Nat.count Nat.Prime 1865 = 284 := count_composite_step (n := 1864) h1864 (by norm_num)
  have h1866 : Nat.count Nat.Prime 1866 = 284 := count_composite_step (n := 1865) h1865 (by norm_num)
  have h1867 : Nat.count Nat.Prime 1867 = 284 := count_composite_step (n := 1866) h1866 (by norm_num)
  have h1868 : Nat.count Nat.Prime 1868 = 285 := count_prime_step (n := 1867) h1867 (by norm_num)
  have h1869 : Nat.count Nat.Prime 1869 = 285 := count_composite_step (n := 1868) h1868 (by norm_num)
  have h1870 : Nat.count Nat.Prime 1870 = 285 := count_composite_step (n := 1869) h1869 (by norm_num)
  have h1871 : Nat.count Nat.Prime 1871 = 285 := count_composite_step (n := 1870) h1870 (by norm_num)
  have h1872 : Nat.count Nat.Prime 1872 = 286 := count_prime_step (n := 1871) h1871 (by norm_num)
  exact h1872

private theorem counted_1896 : Nat.count Nat.Prime 1896 = 290 := by
  have h1873 : Nat.count Nat.Prime 1873 = 286 := count_composite_step (n := 1872) counted_1872 (by norm_num)
  have h1874 : Nat.count Nat.Prime 1874 = 287 := count_prime_step (n := 1873) h1873 (by norm_num)
  have h1875 : Nat.count Nat.Prime 1875 = 287 := count_composite_step (n := 1874) h1874 (by norm_num)
  have h1876 : Nat.count Nat.Prime 1876 = 287 := count_composite_step (n := 1875) h1875 (by norm_num)
  have h1877 : Nat.count Nat.Prime 1877 = 287 := count_composite_step (n := 1876) h1876 (by norm_num)
  have h1878 : Nat.count Nat.Prime 1878 = 288 := count_prime_step (n := 1877) h1877 (by norm_num)
  have h1879 : Nat.count Nat.Prime 1879 = 288 := count_composite_step (n := 1878) h1878 (by norm_num)
  have h1880 : Nat.count Nat.Prime 1880 = 289 := count_prime_step (n := 1879) h1879 (by norm_num)
  have h1881 : Nat.count Nat.Prime 1881 = 289 := count_composite_step (n := 1880) h1880 (by norm_num)
  have h1882 : Nat.count Nat.Prime 1882 = 289 := count_composite_step (n := 1881) h1881 (by norm_num)
  have h1883 : Nat.count Nat.Prime 1883 = 289 := count_composite_step (n := 1882) h1882 (by norm_num)
  have h1884 : Nat.count Nat.Prime 1884 = 289 := count_composite_step (n := 1883) h1883 (by norm_num)
  have h1885 : Nat.count Nat.Prime 1885 = 289 := count_composite_step (n := 1884) h1884 (by norm_num)
  have h1886 : Nat.count Nat.Prime 1886 = 289 := count_composite_step (n := 1885) h1885 (by norm_num)
  have h1887 : Nat.count Nat.Prime 1887 = 289 := count_composite_step (n := 1886) h1886 (by norm_num)
  have h1888 : Nat.count Nat.Prime 1888 = 289 := count_composite_step (n := 1887) h1887 (by norm_num)
  have h1889 : Nat.count Nat.Prime 1889 = 289 := count_composite_step (n := 1888) h1888 (by norm_num)
  have h1890 : Nat.count Nat.Prime 1890 = 290 := count_prime_step (n := 1889) h1889 (by norm_num)
  have h1891 : Nat.count Nat.Prime 1891 = 290 := count_composite_step (n := 1890) h1890 (by norm_num)
  have h1892 : Nat.count Nat.Prime 1892 = 290 := count_composite_step (n := 1891) h1891 (by norm_num)
  have h1893 : Nat.count Nat.Prime 1893 = 290 := count_composite_step (n := 1892) h1892 (by norm_num)
  have h1894 : Nat.count Nat.Prime 1894 = 290 := count_composite_step (n := 1893) h1893 (by norm_num)
  have h1895 : Nat.count Nat.Prime 1895 = 290 := count_composite_step (n := 1894) h1894 (by norm_num)
  have h1896 : Nat.count Nat.Prime 1896 = 290 := count_composite_step (n := 1895) h1895 (by norm_num)
  exact h1896

private theorem counted_1913 : Nat.count Nat.Prime 1913 = 292 := by
  have h1897 : Nat.count Nat.Prime 1897 = 290 := count_composite_step (n := 1896) counted_1896 (by norm_num)
  have h1898 : Nat.count Nat.Prime 1898 = 290 := count_composite_step (n := 1897) h1897 (by norm_num)
  have h1899 : Nat.count Nat.Prime 1899 = 290 := count_composite_step (n := 1898) h1898 (by norm_num)
  have h1900 : Nat.count Nat.Prime 1900 = 290 := count_composite_step (n := 1899) h1899 (by norm_num)
  have h1901 : Nat.count Nat.Prime 1901 = 290 := count_composite_step (n := 1900) h1900 (by norm_num)
  have h1902 : Nat.count Nat.Prime 1902 = 291 := count_prime_step (n := 1901) h1901 (by norm_num)
  have h1903 : Nat.count Nat.Prime 1903 = 291 := count_composite_step (n := 1902) h1902 (by norm_num)
  have h1904 : Nat.count Nat.Prime 1904 = 291 := count_composite_step (n := 1903) h1903 (by norm_num)
  have h1905 : Nat.count Nat.Prime 1905 = 291 := count_composite_step (n := 1904) h1904 (by norm_num)
  have h1906 : Nat.count Nat.Prime 1906 = 291 := count_composite_step (n := 1905) h1905 (by norm_num)
  have h1907 : Nat.count Nat.Prime 1907 = 291 := count_composite_step (n := 1906) h1906 (by norm_num)
  have h1908 : Nat.count Nat.Prime 1908 = 292 := count_prime_step (n := 1907) h1907 (by norm_num)
  have h1909 : Nat.count Nat.Prime 1909 = 292 := count_composite_step (n := 1908) h1908 (by norm_num)
  have h1910 : Nat.count Nat.Prime 1910 = 292 := count_composite_step (n := 1909) h1909 (by norm_num)
  have h1911 : Nat.count Nat.Prime 1911 = 292 := count_composite_step (n := 1910) h1910 (by norm_num)
  have h1912 : Nat.count Nat.Prime 1912 = 292 := count_composite_step (n := 1911) h1911 (by norm_num)
  have h1913 : Nat.count Nat.Prime 1913 = 292 := count_composite_step (n := 1912) h1912 (by norm_num)
  exact h1913

private theorem cond_41 : primeConditions 41 := by
  apply conditions_of_index (q := 179) (by norm_num) (by norm_num) counted_179 <;> norm_num

private theorem cond_61 : primeConditions 61 := by
  apply conditions_of_index (q := 283) (by norm_num) (by norm_num) counted_283 <;> norm_num

private theorem cond_71 : primeConditions 71 := by
  apply conditions_of_index (q := 353) (by norm_num) (by norm_num) counted_353 <;> norm_num

private theorem cond_89 : primeConditions 89 := by
  apply conditions_of_index (q := 461) (by norm_num) (by norm_num) counted_461 <;> norm_num

private theorem cond_271 : primeConditions 271 := by
  apply conditions_of_index (q := 1741) (by norm_num) (by norm_num) counted_1741 <;> norm_num

private theorem cond_281 : primeConditions 281 := by
  apply conditions_of_index (q := 1823) (by norm_num) (by norm_num) counted_1823 <;> norm_num

private theorem cond_293 : primeConditions 293 := by
  apply conditions_of_index (q := 1913) (by norm_num) (by norm_num) counted_1913 <;> norm_num

private theorem rows_85 (n : ℕ) (hl : 85 ≤ n) (hh : n ≤ 116) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 12) (m := 73) (by decide) phi_12 phi_73 cond_41
  · exact from_witness (k := 23) (m := 63) (by decide) phi_23 phi_63 cond_41
  · exact from_witness (k := 57) (m := 30) (by decide) phi_57 phi_30 cond_41
  · exact from_witness (k := 11) (m := 77) (by decide) phi_11 phi_77 cond_41
  · exact from_witness (k := 74) (m := 15) (by decide) phi_74 phi_15 cond_41
  · exact from_witness (k := 39) (m := 51) (by decide) phi_39 phi_51 cond_41
  · exact from_witness (k := 50) (m := 41) (by decide) phi_50 phi_41 cond_41
  · exact from_witness (k := 76) (m := 16) (by decide) phi_76 phi_16 cond_41
  · exact from_witness (k := 58) (m := 35) (by decide) phi_58 phi_35 cond_41
  · exact from_witness (k := 74) (m := 20) (by decide) phi_74 phi_20 cond_41
  · exact from_witness (k := 62) (m := 33) (by decide) phi_62 phi_33 cond_41
  · exact from_witness (k := 5) (m := 91) (by decide) phi_5 phi_91 cond_41
  · exact from_witness (k := 23) (m := 74) (by decide) phi_23 phi_74 cond_41
  · exact from_witness (k := 64) (m := 34) (by decide) phi_64 phi_34 cond_41
  · exact from_witness (k := 8) (m := 91) (by decide) phi_8 phi_91 cond_41
  · exact from_witness (k := 5) (m := 95) (by decide) phi_5 phi_95 cond_41
  · exact from_witness (k := 10) (m := 91) (by decide) phi_10 phi_91 cond_41
  · exact from_witness (k := 68) (m := 34) (by decide) phi_68 phi_34 cond_41
  · exact from_witness (k := 8) (m := 95) (by decide) phi_8 phi_95 cond_41
  · exact from_witness (k := 11) (m := 93) (by decide) phi_11 phi_93 cond_41
  · exact from_witness (k := 10) (m := 95) (by decide) phi_10 phi_95 cond_41
  · exact from_witness (k := 62) (m := 44) (by decide) phi_62 phi_44 cond_41
  · exact from_witness (k := 12) (m := 95) (by decide) phi_12 phi_95 cond_41
  · exact from_witness (k := 21) (m := 87) (by decide) phi_21 phi_87 cond_41
  · exact from_witness (k := 24) (m := 85) (by decide) phi_24 phi_85 cond_41
  · exact from_witness (k := 11) (m := 99) (by decide) phi_11 phi_99 cond_41
  · exact from_witness (k := 19) (m := 92) (by decide) phi_19 phi_92 cond_41
  · exact from_witness (k := 62) (m := 50) (by decide) phi_62 phi_50 cond_41
  · exact from_witness (k := 25) (m := 88) (by decide) phi_25 phi_88 cond_41
  · exact from_witness (k := 58) (m := 56) (by decide) phi_58 phi_56 cond_41
  · exact from_witness (k := 22) (m := 93) (by decide) phi_22 phi_93 cond_41
  · exact from_witness (k := 5) (m := 111) (by decide) phi_5 phi_111 cond_41

private theorem rows_117 (n : ℕ) (hl : 117 ≤ n) (hh : n ≤ 148) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 43) (m := 74) (by decide) phi_43 phi_74 cond_61
  · exact from_witness (k := 5) (m := 113) (by decide) phi_5 phi_113 cond_61
  · exact from_witness (k := 8) (m := 111) (by decide) phi_8 phi_111 cond_41
  · exact from_witness (k := 46) (m := 74) (by decide) phi_46 phi_74 cond_41
  · exact from_witness (k := 10) (m := 111) (by decide) phi_10 phi_111 cond_41
  · exact from_witness (k := 5) (m := 117) (by decide) phi_5 phi_117 cond_41
  · exact from_witness (k := 12) (m := 111) (by decide) phi_12 phi_111 cond_41
  · exact from_witness (k := 56) (m := 68) (by decide) phi_56 phi_68 cond_41
  · exact from_witness (k := 8) (m := 117) (by decide) phi_8 phi_117 cond_41
  · exact from_witness (k := 44) (m := 82) (by decide) phi_44 phi_82 cond_41
  · exact from_witness (k := 10) (m := 117) (by decide) phi_10 phi_117 cond_41
  · exact from_witness (k := 58) (m := 70) (by decide) phi_58 phi_70 cond_41
  · exact from_witness (k := 12) (m := 117) (by decide) phi_12 phi_117 cond_41
  · exact from_witness (k := 38) (m := 92) (by decide) phi_38 phi_92 cond_41
  · exact from_witness (k := 23) (m := 108) (by decide) phi_23 phi_108 cond_41
  · exact from_witness (k := 44) (m := 88) (by decide) phi_44 phi_88 cond_41
  · exact from_witness (k := 11) (m := 122) (by decide) phi_11 phi_122 cond_41
  · exact from_witness (k := 70) (m := 64) (by decide) phi_70 phi_64 cond_41
  · exact from_witness (k := 11) (m := 124) (by decide) phi_11 phi_124 cond_41
  · exact from_witness (k := 32) (m := 104) (by decide) phi_32 phi_104 cond_41
  · exact from_witness (k := 21) (m := 116) (by decide) phi_21 phi_116 cond_41
  · exact from_witness (k := 34) (m := 104) (by decide) phi_34 phi_104 cond_41
  · exact from_witness (k := 34) (m := 105) (by decide) phi_34 phi_105 cond_41
  · exact from_witness (k := 5) (m := 135) (by decide) phi_5 phi_135 cond_41
  · exact from_witness (k := 39) (m := 102) (by decide) phi_39 phi_102 cond_41
  · exact from_witness (k := 26) (m := 116) (by decide) phi_26 phi_116 cond_41
  · exact from_witness (k := 8) (m := 135) (by decide) phi_8 phi_135 cond_41
  · exact from_witness (k := 16) (m := 128) (by decide) phi_16 phi_128 cond_41
  · exact from_witness (k := 10) (m := 135) (by decide) phi_10 phi_135 cond_41
  · exact from_witness (k := 22) (m := 124) (by decide) phi_22 phi_124 cond_41
  · exact from_witness (k := 12) (m := 135) (by decide) phi_12 phi_135 cond_41
  · exact from_witness (k := 20) (m := 128) (by decide) phi_20 phi_128 cond_41

private theorem rows_149 (n : ℕ) (hl : 149 ≤ n) (hh : n ≤ 180) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 23) (m := 126) (by decide) phi_23 phi_126 cond_41
  · exact from_witness (k := 50) (m := 100) (by decide) phi_50 phi_100 cond_41
  · exact from_witness (k := 5) (m := 146) (by decide) phi_5 phi_146 cond_41
  · exact from_witness (k := 16) (m := 136) (by decide) phi_16 phi_136 cond_41
  · exact from_witness (k := 5) (m := 148) (by decide) phi_5 phi_148 cond_41
  · exact from_witness (k := 8) (m := 146) (by decide) phi_8 phi_146 cond_41
  · exact from_witness (k := 35) (m := 120) (by decide) phi_35 phi_120 cond_41
  · exact from_witness (k := 8) (m := 148) (by decide) phi_8 phi_148 cond_41
  · exact from_witness (k := 5) (m := 152) (by decide) phi_5 phi_152 cond_41
  · exact from_witness (k := 10) (m := 148) (by decide) phi_10 phi_148 cond_41
  · exact from_witness (k := 1) (m := 158) (by decide) phi_1 phi_158 cond_41
  · exact from_witness (k := 2) (m := 158) (by decide) phi_2 phi_158 cond_41
  · exact from_witness (k := 17) (m := 144) (by decide) phi_17 phi_144 cond_41
  · exact from_witness (k := 10) (m := 152) (by decide) phi_10 phi_152 cond_41
  · exact from_witness (k := 48) (m := 115) (by decide) phi_48 phi_115 cond_61
  · exact from_witness (k := 12) (m := 152) (by decide) phi_12 phi_152 cond_41
  · exact from_witness (k := 11) (m := 154) (by decide) phi_11 phi_154 cond_41
  · exact from_witness (k := 30) (m := 136) (by decide) phi_30 phi_136 cond_41
  · exact from_witness (k := 37) (m := 130) (by decide) phi_37 phi_130 cond_61
  · exact from_witness (k := 72) (m := 96) (by decide) phi_72 phi_96 cond_41
  · exact from_witness (k := 43) (m := 126) (by decide) phi_43 phi_126 cond_61
  · exact from_witness (k := 40) (m := 130) (by decide) phi_40 phi_130 cond_41
  · exact from_witness (k := 69) (m := 102) (by decide) phi_69 phi_102 cond_61
  · exact from_witness (k := 32) (m := 140) (by decide) phi_32 phi_140 cond_41
  · exact from_witness (k := 17) (m := 156) (by decide) phi_17 phi_156 cond_41
  · exact from_witness (k := 34) (m := 140) (by decide) phi_34 phi_140 cond_41
  · exact from_witness (k := 15) (m := 160) (by decide) phi_15 phi_160 cond_41
  · exact from_witness (k := 16) (m := 160) (by decide) phi_16 phi_160 cond_41
  · exact from_witness (k := 37) (m := 140) (by decide) phi_37 phi_140 cond_61
  · exact from_witness (k := 34) (m := 144) (by decide) phi_34 phi_144 cond_41
  · exact from_witness (k := 20) (m := 159) (by decide) phi_20 phi_159 cond_61
  · exact from_witness (k := 20) (m := 160) (by decide) phi_20 phi_160 cond_41

private theorem rows_181 (n : ℕ) (hl : 181 ≤ n) (hh : n ≤ 212) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 4) (m := 177) (by decide) phi_4 phi_177 cond_61
  · exact from_witness (k := 50) (m := 132) (by decide) phi_50 phi_132 cond_41
  · exact from_witness (k := 33) (m := 150) (by decide) phi_33 phi_150 cond_41
  · exact from_witness (k := 24) (m := 160) (by decide) phi_24 phi_160 cond_41
  · exact from_witness (k := 15) (m := 170) (by decide) phi_15 phi_170 cond_41
  · exact from_witness (k := 16) (m := 170) (by decide) phi_16 phi_170 cond_41
  · exact from_witness (k := 5) (m := 182) (by decide) phi_5 phi_182 cond_41
  · exact from_witness (k := 32) (m := 156) (by decide) phi_32 phi_156 cond_41
  · exact from_witness (k := 18) (m := 171) (by decide) phi_18 phi_171 cond_61
  · exact from_witness (k := 8) (m := 182) (by decide) phi_8 phi_182 cond_41
  · exact from_witness (k := 19) (m := 172) (by decide) phi_19 phi_172 cond_61
  · exact from_witness (k := 10) (m := 182) (by decide) phi_10 phi_182 cond_41
  · exact from_witness (k := 37) (m := 156) (by decide) phi_37 phi_156 cond_61
  · exact from_witness (k := 12) (m := 182) (by decide) phi_12 phi_182 cond_41
  · exact from_witness (k := 5) (m := 190) (by decide) phi_5 phi_190 cond_41
  · exact from_witness (k := 40) (m := 156) (by decide) phi_40 phi_156 cond_41
  · exact from_witness (k := 11) (m := 186) (by decide) phi_11 phi_186 cond_41
  · exact from_witness (k := 8) (m := 190) (by decide) phi_8 phi_190 cond_41
  · exact from_witness (k := 27) (m := 172) (by decide) phi_27 phi_172 cond_61
  · exact from_witness (k := 10) (m := 190) (by decide) phi_10 phi_190 cond_41
  · exact from_witness (k := 17) (m := 184) (by decide) phi_17 phi_184 cond_61
  · exact from_witness (k := 12) (m := 190) (by decide) phi_12 phi_190 cond_41
  · exact from_witness (k := 14) (m := 189) (by decide) phi_14 phi_189 cond_61
  · exact from_witness (k := 48) (m := 156) (by decide) phi_48 phi_156 cond_41
  · exact from_witness (k := 37) (m := 168) (by decide) phi_37 phi_168 cond_61
  · exact from_witness (k := 76) (m := 130) (by decide) phi_76 phi_130 cond_61
  · exact from_witness (k := 15) (m := 192) (by decide) phi_15 phi_192 cond_41
  · exact from_witness (k := 16) (m := 192) (by decide) phi_16 phi_192 cond_41
  · exact from_witness (k := 11) (m := 198) (by decide) phi_11 phi_198 cond_41
  · exact from_witness (k := 36) (m := 174) (by decide) phi_36 phi_174 cond_41
  · exact from_witness (k := 10) (m := 201) (by decide) phi_10 phi_201 cond_71
  · exact from_witness (k := 20) (m := 192) (by decide) phi_20 phi_192 cond_41

private theorem rows_213 (n : ℕ) (hl : 213 ≤ n) (hh : n ≤ 244) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 11) (m := 202) (by decide) phi_11 phi_202 cond_61
  · exact from_witness (k := 34) (m := 180) (by decide) phi_34 phi_180 cond_41
  · exact from_witness (k := 19) (m := 196) (by decide) phi_19 phi_196 cond_61
  · exact from_witness (k := 24) (m := 192) (by decide) phi_24 phi_192 cond_41
  · exact from_witness (k := 31) (m := 186) (by decide) phi_31 phi_186 cond_61
  · exact from_witness (k := 34) (m := 184) (by decide) phi_34 phi_184 cond_61
  · exact from_witness (k := 15) (m := 204) (by decide) phi_15 phi_204 cond_41
  · exact from_witness (k := 16) (m := 204) (by decide) phi_16 phi_204 cond_41
  · exact from_witness (k := 5) (m := 216) (by decide) phi_5 phi_216 cond_41
  · exact from_witness (k := 30) (m := 192) (by decide) phi_30 phi_192 cond_41
  · exact from_witness (k := 27) (m := 196) (by decide) phi_27 phi_196 cond_61
  · exact from_witness (k := 8) (m := 216) (by decide) phi_8 phi_216 cond_41
  · exact from_witness (k := 7) (m := 218) (by decide) phi_7 phi_218 cond_61
  · exact from_witness (k := 10) (m := 216) (by decide) phi_10 phi_216 cond_41
  · exact from_witness (k := 5) (m := 222) (by decide) phi_5 phi_222 cond_41
  · exact from_witness (k := 12) (m := 216) (by decide) phi_12 phi_216 cond_41
  · exact from_witness (k := 21) (m := 208) (by decide) phi_21 phi_208 cond_61
  · exact from_witness (k := 8) (m := 222) (by decide) phi_8 phi_222 cond_41
  · exact from_witness (k := 5) (m := 226) (by decide) phi_5 phi_226 cond_61
  · exact from_witness (k := 10) (m := 222) (by decide) phi_10 phi_222 cond_41
  · exact from_witness (k := 5) (m := 228) (by decide) phi_5 phi_228 cond_41
  · exact from_witness (k := 12) (m := 222) (by decide) phi_12 phi_222 cond_41
  · exact from_witness (k := 45) (m := 190) (by decide) phi_45 phi_190 cond_61
  · exact from_witness (k := 8) (m := 228) (by decide) phi_8 phi_228 cond_41
  · exact from_witness (k := 5) (m := 232) (by decide) phi_5 phi_232 cond_61
  · exact from_witness (k := 10) (m := 228) (by decide) phi_10 phi_228 cond_41
  · exact from_witness (k := 5) (m := 234) (by decide) phi_5 phi_234 cond_41
  · exact from_witness (k := 12) (m := 228) (by decide) phi_12 phi_228 cond_41
  · exact from_witness (k := 46) (m := 195) (by decide) phi_46 phi_195 cond_71
  · exact from_witness (k := 8) (m := 234) (by decide) phi_8 phi_234 cond_41
  · exact from_witness (k := 63) (m := 180) (by decide) phi_63 phi_180 cond_61
  · exact from_witness (k := 10) (m := 234) (by decide) phi_10 phi_234 cond_41

private theorem rows_245 (n : ℕ) (hl : 245 ≤ n) (hh : n ≤ 276) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 21) (m := 224) (by decide) phi_21 phi_224 cond_61
  · exact from_witness (k := 12) (m := 234) (by decide) phi_12 phi_234 cond_41
  · exact from_witness (k := 17) (m := 230) (by decide) phi_17 phi_230 cond_61
  · exact from_witness (k := 62) (m := 186) (by decide) phi_62 phi_186 cond_61
  · exact from_witness (k := 210) (m := 39) (by decide) phi_210 phi_39 cond_61
  · exact from_witness (k := 40) (m := 210) (by decide) phi_40 phi_210 cond_41
  · exact from_witness (k := 13) (m := 238) (by decide) phi_13 phi_238 cond_61
  · exact from_witness (k := 28) (m := 224) (by decide) phi_28 phi_224 cond_61
  · exact from_witness (k := 33) (m := 220) (by decide) phi_33 phi_220 cond_61
  · exact from_witness (k := 72) (m := 182) (by decide) phi_72 phi_182 cond_61
  · exact from_witness (k := 15) (m := 240) (by decide) phi_15 phi_240 cond_41
  · exact from_witness (k := 16) (m := 240) (by decide) phi_16 phi_240 cond_41
  · exact from_witness (k := 5) (m := 252) (by decide) phi_5 phi_252 cond_41
  · exact from_witness (k := 48) (m := 210) (by decide) phi_48 phi_210 cond_41
  · exact from_witness (k := 21) (m := 238) (by decide) phi_21 phi_238 cond_61
  · exact from_witness (k := 8) (m := 252) (by decide) phi_8 phi_252 cond_41
  · exact from_witness (k := 11) (m := 250) (by decide) phi_11 phi_250 cond_61
  · exact from_witness (k := 10) (m := 252) (by decide) phi_10 phi_252 cond_41
  · exact from_witness (k := 35) (m := 228) (by decide) phi_35 phi_228 cond_61
  · exact from_witness (k := 12) (m := 252) (by decide) phi_12 phi_252 cond_41
  · exact from_witness (k := 9) (m := 256) (by decide) phi_9 phi_256 cond_71
  · exact from_witness (k := 28) (m := 238) (by decide) phi_28 phi_238 cond_61
  · exact from_witness (k := 39) (m := 228) (by decide) phi_39 phi_228 cond_61
  · exact from_witness (k := 52) (m := 216) (by decide) phi_52 phi_216 cond_61
  · exact from_witness (k := 29) (m := 240) (by decide) phi_29 phi_240 cond_61
  · exact from_witness (k := 30) (m := 240) (by decide) phi_30 phi_240 cond_41
  · exact from_witness (k := 25) (m := 246) (by decide) phi_25 phi_246 cond_61
  · exact from_witness (k := 22) (m := 250) (by decide) phi_22 phi_250 cond_61
  · exact from_witness (k := 7) (m := 266) (by decide) phi_7 phi_266 cond_61
  · exact from_witness (k := 36) (m := 238) (by decide) phi_36 phi_238 cond_61
  · exact from_witness (k := 5) (m := 270) (by decide) phi_5 phi_270 cond_41
  · exact from_witness (k := 102) (m := 174) (by decide) phi_102 phi_174 cond_61

private theorem rows_277 (n : ℕ) (hl : 277 ≤ n) (hh : n ≤ 308) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 19) (m := 258) (by decide) phi_19 phi_258 cond_61
  · exact from_witness (k := 8) (m := 270) (by decide) phi_8 phi_270 cond_41
  · exact from_witness (k := 33) (m := 246) (by decide) phi_33 phi_246 cond_61
  · exact from_witness (k := 10) (m := 270) (by decide) phi_10 phi_270 cond_41
  · exact from_witness (k := 21) (m := 260) (by decide) phi_21 phi_260 cond_61
  · exact from_witness (k := 12) (m := 270) (by decide) phi_12 phi_270 cond_41
  · exact from_witness (k := 17) (m := 266) (by decide) phi_17 phi_266 cond_71
  · exact from_witness (k := 18) (m := 266) (by decide) phi_18 phi_266 cond_61
  · exact from_witness (k := 27) (m := 258) (by decide) phi_27 phi_258 cond_61
  · exact from_witness (k := 26) (m := 260) (by decide) phi_26 phi_260 cond_61
  · exact from_witness (k := 35) (m := 252) (by decide) phi_35 phi_252 cond_61
  · exact from_witness (k := 28) (m := 260) (by decide) phi_28 phi_260 cond_61
  · exact from_witness (k := 25) (m := 264) (by decide) phi_25 phi_264 cond_61
  · exact from_witness (k := 44) (m := 246) (by decide) phi_44 phi_246 cond_61
  · exact from_witness (k := 39) (m := 252) (by decide) phi_39 phi_252 cond_61
  · exact from_witness (k := 70) (m := 222) (by decide) phi_70 phi_222 cond_61
  · exact from_witness (k := 13) (m := 280) (by decide) phi_13 phi_280 cond_61
  · exact from_witness (k := 72) (m := 222) (by decide) phi_72 phi_222 cond_61
  · exact from_witness (k := 5) (m := 290) (by decide) phi_5 phi_290 cond_61
  · exact from_witness (k := 36) (m := 260) (by decide) phi_36 phi_260 cond_61
  · exact from_witness (k := 33) (m := 264) (by decide) phi_33 phi_264 cond_61
  · exact from_witness (k := 8) (m := 290) (by decide) phi_8 phi_290 cond_61
  · exact from_witness (k := 25) (m := 274) (by decide) phi_25 phi_274 cond_89
  · exact from_witness (k := 10) (m := 290) (by decide) phi_10 phi_290 cond_61
  · exact from_witness (k := 13) (m := 288) (by decide) phi_13 phi_288 cond_61
  · exact from_witness (k := 12) (m := 290) (by decide) phi_12 phi_290 cond_61
  · exact from_witness (k := 23) (m := 280) (by decide) phi_23 phi_280 cond_71
  · exact from_witness (k := 52) (m := 252) (by decide) phi_52 phi_252 cond_61
  · exact from_witness (k := 35) (m := 270) (by decide) phi_35 phi_270 cond_61
  · exact from_witness (k := 26) (m := 280) (by decide) phi_26 phi_280 cond_61
  · exact from_witness (k := 33) (m := 274) (by decide) phi_33 phi_274 cond_89
  · exact from_witness (k := 28) (m := 280) (by decide) phi_28 phi_280 cond_61

private theorem rows_309 (n : ℕ) (hl : 309 ≤ n) (hh : n ≤ 340) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 21) (m := 288) (by decide) phi_21 phi_288 cond_61
  · exact from_witness (k := 34) (m := 276) (by decide) phi_34 phi_276 cond_61
  · exact from_witness (k := 23) (m := 288) (by decide) phi_23 phi_288 cond_71
  · exact from_witness (k := 54) (m := 258) (by decide) phi_54 phi_258 cond_61
  · exact from_witness (k := 19) (m := 294) (by decide) phi_19 phi_294 cond_61
  · exact from_witness (k := 26) (m := 288) (by decide) phi_26 phi_288 cond_61
  · exact from_witness (k := 45) (m := 270) (by decide) phi_45 phi_270 cond_61
  · exact from_witness (k := 28) (m := 288) (by decide) phi_28 phi_288 cond_61
  · exact from_witness (k := 35) (m := 282) (by decide) phi_35 phi_282 cond_71
  · exact from_witness (k := 84) (m := 234) (by decide) phi_84 phi_234 cond_61
  · exact from_witness (k := 13) (m := 306) (by decide) phi_13 phi_306 cond_61
  · exact from_witness (k := 82) (m := 238) (by decide) phi_82 phi_238 cond_89
  · exact from_witness (k := 27) (m := 294) (by decide) phi_27 phi_294 cond_61
  · exact from_witness (k := 42) (m := 280) (by decide) phi_42 phi_280 cond_61
  · exact from_witness (k := 29) (m := 294) (by decide) phi_29 phi_294 cond_71
  · exact from_witness (k := 36) (m := 288) (by decide) phi_36 phi_288 cond_61
  · exact from_witness (k := 13) (m := 312) (by decide) phi_13 phi_312 cond_61
  · exact from_witness (k := 56) (m := 270) (by decide) phi_56 phi_270 cond_61
  · exact from_witness (k := 21) (m := 306) (by decide) phi_21 phi_306 cond_61
  · exact from_witness (k := 32) (m := 296) (by decide) phi_32 phi_296 cond_89
  · exact from_witness (k := 9) (m := 320) (by decide) phi_9 phi_320 cond_71
  · exact from_witness (k := 42) (m := 288) (by decide) phi_42 phi_288 cond_61
  · exact from_witness (k := 7) (m := 324) (by decide) phi_7 phi_324 cond_61
  · exact from_witness (k := 26) (m := 306) (by decide) phi_26 phi_306 cond_61
  · exact from_witness (k := 9) (m := 324) (by decide) phi_9 phi_324 cond_61
  · exact from_witness (k := 16) (m := 318) (by decide) phi_16 phi_318 cond_61
  · exact from_witness (k := 23) (m := 312) (by decide) phi_23 phi_312 cond_71
  · exact from_witness (k := 60) (m := 276) (by decide) phi_60 phi_276 cond_61
  · exact from_witness (k := 19) (m := 318) (by decide) phi_19 phi_318 cond_71
  · exact from_witness (k := 14) (m := 324) (by decide) phi_14 phi_324 cond_61
  · exact from_witness (k := 7) (m := 332) (by decide) phi_7 phi_332 cond_89
  · exact from_witness (k := 28) (m := 312) (by decide) phi_28 phi_312 cond_61

private theorem rows_341 (n : ℕ) (hl : 341 ≤ n) (hh : n ≤ 372) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 17) (m := 324) (by decide) phi_17 phi_324 cond_71
  · exact from_witness (k := 18) (m := 324) (by decide) phi_18 phi_324 cond_61
  · exact from_witness (k := 15) (m := 328) (by decide) phi_15 phi_328 cond_89
  · exact from_witness (k := 44) (m := 300) (by decide) phi_44 phi_300 cond_61
  · exact from_witness (k := 27) (m := 318) (by decide) phi_27 phi_318 cond_71
  · exact from_witness (k := 14) (m := 332) (by decide) phi_14 phi_332 cond_89
  · exact from_witness (k := 7) (m := 340) (by decide) phi_7 phi_340 cond_71
  · exact from_witness (k := 30) (m := 318) (by decide) phi_30 phi_318 cond_61
  · exact from_witness (k := 7) (m := 342) (by decide) phi_7 phi_342 cond_61
  · exact from_witness (k := 50) (m := 300) (by decide) phi_50 phi_300 cond_61
  · exact from_witness (k := 9) (m := 342) (by decide) phi_9 phi_342 cond_61
  · exact from_witness (k := 46) (m := 306) (by decide) phi_46 phi_306 cond_71
  · exact from_witness (k := 5) (m := 348) (by decide) phi_5 phi_348 cond_61
  · exact from_witness (k := 42) (m := 312) (by decide) phi_42 phi_312 cond_61
  · exact from_witness (k := 25) (m := 330) (by decide) phi_25 phi_330 cond_61
  · exact from_witness (k := 8) (m := 348) (by decide) phi_8 phi_348 cond_61
  · exact from_witness (k := 3) (m := 354) (by decide) phi_3 phi_354 cond_61
  · exact from_witness (k := 4) (m := 354) (by decide) phi_4 phi_354 cond_61
  · exact from_witness (k := 17) (m := 342) (by decide) phi_17 phi_342 cond_71
  · exact from_witness (k := 6) (m := 354) (by decide) phi_6 phi_354 cond_61
  · exact from_witness (k := 11) (m := 350) (by decide) phi_11 phi_350 cond_71
  · exact from_witness (k := 26) (m := 336) (by decide) phi_26 phi_336 cond_61
  · exact from_witness (k := 33) (m := 330) (by decide) phi_33 phi_330 cond_61
  · exact from_witness (k := 28) (m := 336) (by decide) phi_28 phi_336 cond_61
  · exact from_witness (k := 45) (m := 320) (by decide) phi_45 phi_320 cond_89
  · exact from_witness (k := 66) (m := 300) (by decide) phi_66 phi_300 cond_61
  · exact from_witness (k := 13) (m := 354) (by decide) phi_13 phi_354 cond_71
  · exact from_witness (k := 16) (m := 352) (by decide) phi_16 phi_352 cond_89
  · exact from_witness (k := 105) (m := 264) (by decide) phi_105 phi_264 cond_89
  · exact from_witness (k := 80) (m := 290) (by decide) phi_80 phi_290 cond_89
  · exact from_witness (k := 335) (m := 36) (by decide) phi_335 phi_36 cond_271
  · exact from_witness (k := 36) (m := 336) (by decide) phi_36 phi_336 cond_61

private theorem rows_373 (n : ℕ) (hl : 373 ≤ n) (hh : n ≤ 404) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 13) (m := 360) (by decide) phi_13 phi_360 cond_61
  · exact from_witness (k := 44) (m := 330) (by decide) phi_44 phi_330 cond_61
  · exact from_witness (k := 21) (m := 354) (by decide) phi_21 phi_354 cond_71
  · exact from_witness (k := 34) (m := 342) (by decide) phi_34 phi_342 cond_71
  · exact from_witness (k := 11) (m := 366) (by decide) phi_11 phi_366 cond_71
  · exact from_witness (k := 42) (m := 336) (by decide) phi_42 phi_336 cond_61
  · exact from_witness (k := 29) (m := 350) (by decide) phi_29 phi_350 cond_89
  · exact from_witness (k := 50) (m := 330) (by decide) phi_50 phi_330 cond_61
  · exact from_witness (k := 21) (m := 360) (by decide) phi_21 phi_360 cond_61
  · exact from_witness (k := 28) (m := 354) (by decide) phi_28 phi_354 cond_71
  · exact from_witness (k := 11) (m := 372) (by decide) phi_11 phi_372 cond_71
  · exact from_witness (k := 60) (m := 324) (by decide) phi_60 phi_324 cond_71
  · exact from_witness (k := 7) (m := 378) (by decide) phi_7 phi_378 cond_61
  · exact from_witness (k := 26) (m := 360) (by decide) phi_26 phi_360 cond_61
  · exact from_witness (k := 9) (m := 378) (by decide) phi_9 phi_378 cond_61
  · exact from_witness (k := 28) (m := 360) (by decide) phi_28 phi_360 cond_61
  · exact from_witness (k := 15) (m := 374) (by decide) phi_15 phi_374 cond_89
  · exact from_witness (k := 36) (m := 354) (by decide) phi_36 phi_354 cond_71
  · exact from_witness (k := 7) (m := 384) (by decide) phi_7 phi_384 cond_71
  · exact from_witness (k := 14) (m := 378) (by decide) phi_14 phi_378 cond_61
  · exact from_witness (k := 9) (m := 384) (by decide) phi_9 phi_384 cond_71
  · exact from_witness (k := 22) (m := 372) (by decide) phi_22 phi_372 cond_71
  · exact from_witness (k := 17) (m := 378) (by decide) phi_17 phi_378 cond_71
  · exact from_witness (k := 18) (m := 378) (by decide) phi_18 phi_378 cond_61
  · exact from_witness (k := 5) (m := 392) (by decide) phi_5 phi_392 cond_89
  · exact from_witness (k := 14) (m := 384) (by decide) phi_14 phi_384 cond_71
  · exact from_witness (k := 51) (m := 348) (by decide) phi_51 phi_348 cond_89
  · exact from_witness (k := 8) (m := 392) (by decide) phi_8 phi_392 cond_89
  · exact from_witness (k := 29) (m := 372) (by decide) phi_29 phi_372 cond_89
  · exact from_witness (k := 42) (m := 360) (by decide) phi_42 phi_360 cond_61
  · exact from_witness (k := 13) (m := 390) (by decide) phi_13 phi_390 cond_61
  · exact from_witness (k := 12) (m := 392) (by decide) phi_12 phi_392 cond_89

private theorem rows_405 (n : ℕ) (hl : 405 ≤ n) (hh : n ≤ 436) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 105) (m := 300) (by decide) phi_105 phi_300 cond_89
  · exact from_witness (k := 46) (m := 360) (by decide) phi_46 phi_360 cond_71
  · exact from_witness (k := 5) (m := 402) (by decide) phi_5 phi_402 cond_71
  · exact from_witness (k := 58) (m := 350) (by decide) phi_58 phi_350 cond_89
  · exact from_witness (k := 239) (m := 170) (by decide) phi_239 phi_170 cond_271
  · exact from_witness (k := 8) (m := 402) (by decide) phi_8 phi_402 cond_71
  · exact from_witness (k := 21) (m := 390) (by decide) phi_21 phi_390 cond_61
  · exact from_witness (k := 10) (m := 402) (by decide) phi_10 phi_402 cond_71
  · exact from_witness (k := 23) (m := 390) (by decide) phi_23 phi_390 cond_71
  · exact from_witness (k := 12) (m := 402) (by decide) phi_12 phi_402 cond_71
  · exact from_witness (k := 7) (m := 408) (by decide) phi_7 phi_408 cond_71
  · exact from_witness (k := 26) (m := 390) (by decide) phi_26 phi_390 cond_61
  · exact from_witness (k := 9) (m := 408) (by decide) phi_9 phi_408 cond_71
  · exact from_witness (k := 28) (m := 390) (by decide) phi_28 phi_390 cond_61
  · exact from_witness (k := 5) (m := 414) (by decide) phi_5 phi_414 cond_71
  · exact from_witness (k := 20) (m := 400) (by decide) phi_20 phi_400 cond_89
  · exact from_witness (k := 289) (m := 132) (by decide) phi_289 phi_132 cond_293
  · exact from_witness (k := 8) (m := 414) (by decide) phi_8 phi_414 cond_71
  · exact from_witness (k := 39) (m := 384) (by decide) phi_39 phi_384 cond_89
  · exact from_witness (k := 10) (m := 414) (by decide) phi_10 phi_414 cond_71
  · exact from_witness (k := 15) (m := 410) (by decide) phi_15 phi_410 cond_89
  · exact from_witness (k := 36) (m := 390) (by decide) phi_36 phi_390 cond_61
  · exact from_witness (k := 241) (m := 186) (by decide) phi_241 phi_186 cond_271
  · exact from_witness (k := 48) (m := 380) (by decide) phi_48 phi_380 cond_89
  · exact from_witness (k := 45) (m := 384) (by decide) phi_45 phi_384 cond_89
  · exact from_witness (k := 20) (m := 410) (by decide) phi_20 phi_410 cond_89
  · exact from_witness (k := 41) (m := 390) (by decide) phi_41 phi_390 cond_89
  · exact from_witness (k := 42) (m := 390) (by decide) phi_42 phi_390 cond_61
  · exact from_witness (k := 13) (m := 420) (by decide) phi_13 phi_420 cond_61
  · exact from_witness (k := 24) (m := 410) (by decide) phi_24 phi_410 cond_89
  · exact from_witness (k := 5) (m := 430) (by decide) phi_5 phi_430 cond_89
  · exact from_witness (k := 46) (m := 390) (by decide) phi_46 phi_390 cond_71

private theorem rows_437 (n : ℕ) (hl : 437 ≤ n) (hh : n ≤ 468) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 23) (m := 414) (by decide) phi_23 phi_414 cond_89
  · exact from_witness (k := 60) (m := 378) (by decide) phi_60 phi_378 cond_71
  · exact from_witness (k := 241) (m := 198) (by decide) phi_241 phi_198 cond_271
  · exact from_witness (k := 10) (m := 430) (by decide) phi_10 phi_430 cond_89
  · exact from_witness (k := 21) (m := 420) (by decide) phi_21 phi_420 cond_61
  · exact from_witness (k := 12) (m := 430) (by decide) phi_12 phi_430 cond_89
  · exact from_witness (k := 23) (m := 420) (by decide) phi_23 phi_420 cond_71
  · exact from_witness (k := 96) (m := 348) (by decide) phi_96 phi_348 cond_89
  · exact from_witness (k := 19) (m := 426) (by decide) phi_19 phi_426 cond_89
  · exact from_witness (k := 26) (m := 420) (by decide) phi_26 phi_420 cond_61
  · exact from_witness (k := 39) (m := 408) (by decide) phi_39 phi_408 cond_89
  · exact from_witness (k := 28) (m := 420) (by decide) phi_28 phi_420 cond_61
  · exact from_witness (k := 17) (m := 432) (by decide) phi_17 phi_432 cond_89
  · exact from_witness (k := 102) (m := 348) (by decide) phi_102 phi_348 cond_89
  · exact from_witness (k := 287) (m := 164) (by decide) phi_287 phi_164 cond_281
  · exact from_witness (k := 287) (m := 165) (by decide) phi_287 phi_165 cond_281
  · exact from_witness (k := 27) (m := 426) (by decide) phi_27 phi_426 cond_89
  · exact from_witness (k := 58) (m := 396) (by decide) phi_58 phi_396 cond_89
  · exact from_witness (k := 15) (m := 440) (by decide) phi_15 phi_440 cond_89
  · exact from_witness (k := 36) (m := 420) (by decide) phi_36 phi_420 cond_61
  · exact from_witness (k := 227) (m := 230) (by decide) phi_227 phi_230 cond_271
  · exact from_witness (k := 205) (m := 253) (by decide) phi_205 phi_253 cond_271
  · exact from_witness (k := 211) (m := 248) (by decide) phi_211 phi_248 cond_271
  · exact from_witness (k := 20) (m := 440) (by decide) phi_20 phi_440 cond_89
  · exact from_witness (k := 11) (m := 450) (by decide) phi_11 phi_450 cond_71
  · exact from_witness (k := 42) (m := 420) (by decide) phi_42 phi_420 cond_61
  · exact from_witness (k := 387) (m := 76) (by decide) phi_387 phi_76 cond_271
  · exact from_witness (k := 24) (m := 440) (by decide) phi_24 phi_440 cond_89
  · exact from_witness (k := 75) (m := 390) (by decide) phi_75 phi_390 cond_89
  · exact from_witness (k := 46) (m := 420) (by decide) phi_46 phi_420 cond_71
  · exact from_witness (k := 257) (m := 210) (by decide) phi_257 phi_210 cond_281
  · exact from_witness (k := 84) (m := 384) (by decide) phi_84 phi_384 cond_89

private theorem rows_469 (n : ℕ) (hl : 469 ≤ n) (hh : n ≤ 500) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 305) (m := 164) (by decide) phi_305 phi_164 cond_281
  · exact from_witness (k := 30) (m := 440) (by decide) phi_30 phi_440 cond_89
  · exact from_witness (k := 233) (m := 238) (by decide) phi_233 phi_238 cond_281
  · exact from_witness (k := 22) (m := 450) (by decide) phi_22 phi_450 cond_71
  · exact from_witness (k := 11) (m := 462) (by decide) phi_11 phi_462 cond_71
  · exact from_witness (k := 90) (m := 384) (by decide) phi_90 phi_384 cond_89
  · exact from_witness (k := 55) (m := 420) (by decide) phi_55 phi_420 cond_89
  · exact from_witness (k := 32) (m := 444) (by decide) phi_32 phi_444 cond_89
  · exact from_witness (k := 259) (m := 218) (by decide) phi_259 phi_218 cond_271
  · exact from_witness (k := 34) (m := 444) (by decide) phi_34 phi_444 cond_89
  · exact from_witness (k := 29) (m := 450) (by decide) phi_29 phi_450 cond_89
  · exact from_witness (k := 48) (m := 432) (by decide) phi_48 phi_432 cond_89
  · exact from_witness (k := 305) (m := 176) (by decide) phi_305 phi_176 cond_281
  · exact from_witness (k := 61) (m := 421) (by decide) phi_61 phi_421 cond_271
  · exact from_witness (k := 223) (m := 260) (by decide) phi_223 phi_260 cond_271
  · exact from_witness (k := 22) (m := 462) (by decide) phi_22 phi_462 cond_71
  · exact from_witness (k := 11) (m := 474) (by decide) phi_11 phi_474 cond_89
  · exact from_witness (k := 48) (m := 438) (by decide) phi_48 phi_438 cond_89
  · exact from_witness (k := 7) (m := 480) (by decide) phi_7 phi_480 cond_71
  · exact from_witness (k := 32) (m := 456) (by decide) phi_32 phi_456 cond_89
  · exact from_witness (k := 9) (m := 480) (by decide) phi_9 phi_480 cond_71
  · exact from_witness (k := 34) (m := 456) (by decide) phi_34 phi_456 cond_89
  · exact from_witness (k := 29) (m := 462) (by decide) phi_29 phi_462 cond_89
  · exact from_witness (k := 48) (m := 444) (by decide) phi_48 phi_444 cond_89
  · exact from_witness (k := 369) (m := 124) (by decide) phi_369 phi_124 cond_271
  · exact from_witness (k := 14) (m := 480) (by decide) phi_14 phi_480 cond_71
  · exact from_witness (k := 5) (m := 490) (by decide) phi_5 phi_490 cond_89
  · exact from_witness (k := 22) (m := 474) (by decide) phi_22 phi_474 cond_89
  · exact from_witness (k := 211) (m := 286) (by decide) phi_211 phi_286 cond_271
  · exact from_witness (k := 18) (m := 480) (by decide) phi_18 phi_480 cond_71
  · exact from_witness (k := 287) (m := 212) (by decide) phi_287 phi_212 cond_293
  · exact from_witness (k := 10) (m := 490) (by decide) phi_10 phi_490 cond_89

private theorem rows_501 (n : ℕ) (hl : 501 ≤ n) (hh : n ≤ 532) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 387) (m := 114) (by decide) phi_387 phi_114 cond_271
  · exact from_witness (k := 12) (m := 490) (by decide) phi_12 phi_490 cond_89
  · exact from_witness (k := 199) (m := 304) (by decide) phi_199 phi_304 cond_271
  · exact from_witness (k := 48) (m := 456) (by decide) phi_48 phi_456 cond_89
  · exact from_witness (k := 7) (m := 498) (by decide) phi_7 phi_498 cond_89
  · exact from_witness (k := 49) (m := 457) (by decide) phi_49 phi_457 cond_271
  · exact from_witness (k := 9) (m := 498) (by decide) phi_9 phi_498 cond_89
  · exact from_witness (k := 16) (m := 492) (by decide) phi_16 phi_492 cond_89
  · exact from_witness (k := 193) (m := 316) (by decide) phi_193 phi_316 cond_271
  · exact from_witness (k := 150) (m := 360) (by decide) phi_150 phi_360 cond_89
  · exact from_witness (k := 223) (m := 288) (by decide) phi_223 phi_288 cond_271
  · exact from_witness (k := 14) (m := 498) (by decide) phi_14 phi_498 cond_89
  · exact from_witness (k := 247) (m := 266) (by decide) phi_247 phi_266 cond_271
  · exact from_witness (k := 81) (m := 433) (by decide) phi_81 phi_433 cond_271
  · exact from_witness (k := 35) (m := 480) (by decide) phi_35 phi_480 cond_89
  · exact from_witness (k := 18) (m := 498) (by decide) phi_18 phi_498 cond_89
  · exact from_witness (k := 7) (m := 510) (by decide) phi_7 phi_510 cond_71
  · exact from_witness (k := 85) (m := 433) (by decide) phi_85 phi_433 cond_281
  · exact from_witness (k := 9) (m := 510) (by decide) phi_9 phi_510 cond_71
  · exact from_witness (k := 58) (m := 462) (by decide) phi_58 phi_462 cond_89
  · exact from_witness (k := 5) (m := 516) (by decide) phi_5 phi_516 cond_89
  · exact from_witness (k := 30) (m := 492) (by decide) phi_30 phi_492 cond_89
  · exact from_witness (k := 229) (m := 294) (by decide) phi_229 phi_294 cond_271
  · exact from_witness (k := 14) (m := 510) (by decide) phi_14 phi_510 cond_71
  · exact from_witness (k := 45) (m := 480) (by decide) phi_45 phi_480 cond_89
  · exact from_witness (k := 10) (m := 516) (by decide) phi_10 phi_516 cond_89
  · exact from_witness (k := 5) (m := 522) (by decide) phi_5 phi_522 cond_89
  · exact from_witness (k := 18) (m := 510) (by decide) phi_18 phi_510 cond_71
  · exact from_witness (k := 223) (m := 306) (by decide) phi_223 phi_306 cond_271
  · exact from_witness (k := 8) (m := 522) (by decide) phi_8 phi_522 cond_89
  · exact from_witness (k := 193) (m := 338) (by decide) phi_193 phi_338 cond_271
  · exact from_witness (k := 10) (m := 522) (by decide) phi_10 phi_522 cond_89

private theorem rows_533 (n : ℕ) (hl : 533 ≤ n) (hh : n ≤ 564) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 239) (m := 294) (by decide) phi_239 phi_294 cond_281
  · exact from_witness (k := 12) (m := 522) (by decide) phi_12 phi_522 cond_89
  · exact from_witness (k := 221) (m := 314) (by decide) phi_221 phi_314 cond_271
  · exact from_witness (k := 32) (m := 504) (by decide) phi_32 phi_504 cond_89
  · exact from_witness (k := 221) (m := 316) (by decide) phi_221 phi_316 cond_271
  · exact from_witness (k := 34) (m := 504) (by decide) phi_34 phi_504 cond_89
  · exact from_witness (k := 385) (m := 154) (by decide) phi_385 phi_154 cond_271
  · exact from_witness (k := 150) (m := 390) (by decide) phi_150 phi_390 cond_89
  · exact from_witness (k := 32) (m := 509) (by decide) phi_32 phi_509 cond_271
  · exact from_witness (k := 73) (m := 469) (by decide) phi_73 phi_469 cond_271
  · exact from_witness (k := 15) (m := 528) (by decide) phi_15 phi_528 cond_89
  · exact from_witness (k := 16) (m := 528) (by decide) phi_16 phi_528 cond_89
  · exact from_witness (k := 35) (m := 510) (by decide) phi_35 phi_510 cond_89
  · exact from_witness (k := 121) (m := 425) (by decide) phi_121 phi_425 cond_271
  · exact from_witness (k := 229) (m := 318) (by decide) phi_229 phi_318 cond_281
  · exact from_witness (k := 20) (m := 528) (by decide) phi_20 phi_528 cond_89
  · exact from_witness (k := 39) (m := 510) (by decide) phi_39 phi_510 cond_89
  · exact from_witness (k := 70) (m := 480) (by decide) phi_70 phi_480 cond_89
  · exact from_witness (k := 333) (m := 218) (by decide) phi_333 phi_218 cond_271
  · exact from_witness (k := 24) (m := 528) (by decide) phi_24 phi_528 cond_89
  · exact from_witness (k := 429) (m := 124) (by decide) phi_429 phi_124 cond_271
  · exact from_witness (k := 117) (m := 437) (by decide) phi_117 phi_437 cond_271
  · exact from_witness (k := 45) (m := 510) (by decide) phi_45 phi_510 cond_89
  · exact from_witness (k := 495) (m := 61) (by decide) phi_495 phi_61 cond_271
  · exact from_witness (k := 17) (m := 540) (by decide) phi_17 phi_540 cond_89
  · exact from_witness (k := 30) (m := 528) (by decide) phi_30 phi_528 cond_89
  · exact from_witness (k := 221) (m := 338) (by decide) phi_221 phi_338 cond_271
  · exact from_witness (k := 91) (m := 469) (by decide) phi_91 phi_469 cond_271
  · exact from_witness (k := 100) (m := 461) (by decide) phi_100 phi_461 cond_271
  · exact from_witness (k := 52) (m := 510) (by decide) phi_52 phi_510 cond_89
  · exact from_witness (k := 17) (m := 546) (by decide) phi_17 phi_546 cond_89
  · exact from_witness (k := 60) (m := 504) (by decide) phi_60 phi_504 cond_89

private theorem rows_565 (n : ℕ) (hl : 565 ≤ n) (hh : n ≤ 596) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 191) (m := 374) (by decide) phi_191 phi_374 cond_271
  · exact from_witness (k := 56) (m := 510) (by decide) phi_56 phi_510 cond_89
  · exact from_witness (k := 173) (m := 394) (by decide) phi_173 phi_394 cond_271
  · exact from_witness (k := 163) (m := 405) (by decide) phi_163 phi_405 cond_271
  · exact from_witness (k := 60) (m := 509) (by decide) phi_60 phi_509 cond_271
  · exact from_witness (k := 90) (m := 480) (by decide) phi_90 phi_480 cond_89
  · exact from_witness (k := 110) (m := 461) (by decide) phi_110 phi_461 cond_271
  · exact from_witness (k := 32) (m := 540) (by decide) phi_32 phi_540 cond_89
  · exact from_witness (k := 224) (m := 349) (by decide) phi_224 phi_349 cond_271
  · exact from_witness (k := 34) (m := 540) (by decide) phi_34 phi_540 cond_89
  · exact from_witness (k := 154) (m := 421) (by decide) phi_154 phi_421 cond_271
  · exact from_witness (k := 71) (m := 505) (by decide) phi_71 phi_505 cond_271
  · exact from_witness (k := 211) (m := 366) (by decide) phi_211 phi_366 cond_271
  · exact from_witness (k := 32) (m := 546) (by decide) phi_32 phi_546 cond_89
  · exact from_witness (k := 182) (m := 397) (by decide) phi_182 phi_397 cond_271
  · exact from_witness (k := 34) (m := 546) (by decide) phi_34 phi_546 cond_89
  · exact from_witness (k := 235) (m := 346) (by decide) phi_235 phi_346 cond_271
  · exact from_witness (k := 72) (m := 510) (by decide) phi_72 phi_510 cond_89
  · exact from_witness (k := 146) (m := 437) (by decide) phi_146 phi_437 cond_271
  · exact from_witness (k := 161) (m := 423) (by decide) phi_161 phi_423 cond_271
  · exact from_witness (k := 148) (m := 437) (by decide) phi_148 phi_437 cond_271
  · exact from_witness (k := 40) (m := 546) (by decide) phi_40 phi_546 cond_89
  · exact from_witness (k := 17) (m := 570) (by decide) phi_17 phi_570 cond_89
  · exact from_witness (k := 48) (m := 540) (by decide) phi_48 phi_540 cond_89
  · exact from_witness (k := 38) (m := 551) (by decide) phi_38 phi_551 cond_271
  · exact from_witness (k := 37) (m := 553) (by decide) phi_37 phi_553 cond_271
  · exact from_witness (k := 167) (m := 424) (by decide) phi_167 phi_424 cond_271
  · exact from_witness (k := 75) (m := 517) (by decide) phi_75 phi_517 cond_271
  · exact from_witness (k := 5) (m := 588) (by decide) phi_5 phi_588 cond_89
  · exact from_witness (k := 48) (m := 546) (by decide) phi_48 phi_546 cond_89
  · exact from_witness (k := 62) (m := 533) (by decide) phi_62 phi_533 cond_271
  · exact from_witness (k := 8) (m := 588) (by decide) phi_8 phi_588 cond_89

private theorem rows_597 (n : ℕ) (hl : 597 ≤ n) (hh : n ≤ 628) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 38) (m := 559) (by decide) phi_38 phi_559 cond_271
  · exact from_witness (k := 10) (m := 588) (by decide) phi_10 phi_588 cond_89
  · exact from_witness (k := 82) (m := 517) (by decide) phi_82 phi_517 cond_271
  · exact from_witness (k := 12) (m := 588) (by decide) phi_12 phi_588 cond_89
  · exact from_witness (k := 191) (m := 410) (by decide) phi_191 phi_410 cond_271
  · exact from_witness (k := 32) (m := 570) (by decide) phi_32 phi_570 cond_89
  · exact from_witness (k := 494) (m := 109) (by decide) phi_494 phi_109 cond_271
  · exact from_witness (k := 34) (m := 570) (by decide) phi_34 phi_570 cond_89
  · exact from_witness (k := 22) (m := 583) (by decide) phi_22 phi_583 cond_271
  · exact from_witness (k := 60) (m := 546) (by decide) phi_60 phi_546 cond_89
  · exact from_witness (k := 186) (m := 421) (by decide) phi_186 phi_421 cond_271
  · exact from_witness (k := 155) (m := 453) (by decide) phi_155 phi_453 cond_271
  · exact from_witness (k := 260) (m := 349) (by decide) phi_260 phi_349 cond_271
  · exact from_witness (k := 40) (m := 570) (by decide) phi_40 phi_570 cond_89
  · exact from_witness (k := 150) (m := 461) (by decide) phi_150 phi_461 cond_271
  · exact from_witness (k := 47) (m := 565) (by decide) phi_47 phi_565 cond_271
  · exact from_witness (k := 54) (m := 559) (by decide) phi_54 phi_559 cond_271
  · exact from_witness (k := 478) (m := 136) (by decide) phi_478 phi_136 cond_271
  · exact from_witness (k := 15) (m := 600) (by decide) phi_15 phi_600 cond_89
  · exact from_witness (k := 16) (m := 600) (by decide) phi_16 phi_600 cond_89
  · exact from_witness (k := 100) (m := 517) (by decide) phi_100 phi_517 cond_271
  · exact from_witness (k := 48) (m := 570) (by decide) phi_48 phi_570 cond_89
  · exact from_witness (k := 122) (m := 497) (by decide) phi_122 phi_497 cond_271
  · exact from_witness (k := 20) (m := 600) (by decide) phi_20 phi_600 cond_89
  · exact from_witness (k := 124) (m := 497) (by decide) phi_124 phi_497 cond_271
  · exact from_witness (k := 109) (m := 513) (by decide) phi_109 phi_513 cond_271
  · exact from_witness (k := 386) (m := 237) (by decide) phi_386 phi_237 cond_271
  · exact from_witness (k := 24) (m := 600) (by decide) phi_24 phi_600 cond_89
  · exact from_witness (k := 228) (m := 397) (by decide) phi_228 phi_397 cond_271
  · exact from_witness (k := 45) (m := 581) (by decide) phi_45 phi_581 cond_271
  · exact from_witness (k := 74) (m := 553) (by decide) phi_74 phi_553 cond_271
  · exact from_witness (k := 97) (m := 531) (by decide) phi_97 phi_531 cond_271

private theorem rows_629 (n : ℕ) (hl : 629 ≤ n) (hh : n ≤ 660) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 76) (m := 553) (by decide) phi_76 phi_553 cond_271
  · exact from_witness (k := 30) (m := 600) (by decide) phi_30 phi_600 cond_89
  · exact from_witness (k := 191) (m := 440) (by decide) phi_191 phi_440 cond_271
  · exact from_witness (k := 9) (m := 623) (by decide) phi_9 phi_623 cond_271
  · exact from_witness (k := 52) (m := 581) (by decide) phi_52 phi_581 cond_271
  · exact from_witness (k := 502) (m := 132) (by decide) phi_502 phi_132 cond_271
  · exact from_witness (k := 217) (m := 418) (by decide) phi_217 phi_418 cond_271
  · exact from_witness (k := 183) (m := 453) (by decide) phi_183 phi_453 cond_271
  · exact from_witness (k := 14) (m := 623) (by decide) phi_14 phi_623 cond_271
  · exact from_witness (k := 99) (m := 539) (by decide) phi_99 phi_539 cond_271
  · exact from_witness (k := 151) (m := 488) (by decide) phi_151 phi_488 cond_271
  · exact from_witness (k := 446) (m := 194) (by decide) phi_446 phi_194 cond_271
  · exact from_witness (k := 18) (m := 623) (by decide) phi_18 phi_623 cond_271
  · exact from_witness (k := 243) (m := 399) (by decide) phi_243 phi_399 cond_271
  · exact from_witness (k := 158) (m := 485) (by decide) phi_158 phi_485 cond_271
  · exact from_witness (k := 101) (m := 543) (by decide) phi_101 phi_543 cond_281
  · exact from_witness (k := 476) (m := 169) (by decide) phi_476 phi_169 cond_271
  · exact from_witness (k := 133) (m := 513) (by decide) phi_133 phi_513 cond_271
  · exact from_witness (k := 17) (m := 630) (by decide) phi_17 phi_630 cond_89
  · exact from_witness (k := 243) (m := 405) (by decide) phi_243 phi_405 cond_271
  · exact from_witness (k := 132) (m := 517) (by decide) phi_132 phi_517 cond_271
  · exact from_witness (k := 25) (m := 625) (by decide) phi_25 phi_625 cond_271
  · exact from_witness (k := 70) (m := 581) (by decide) phi_70 phi_581 cond_271
  · exact from_witness (k := 464) (m := 188) (by decide) phi_464 phi_188 cond_271
  · exact from_witness (k := 72) (m := 581) (by decide) phi_72 phi_581 cond_271
  · exact from_witness (k := 19) (m := 635) (by decide) phi_19 phi_635 cond_271
  · exact from_witness (k := 199) (m := 456) (by decide) phi_199 phi_456 cond_271
  · exact from_witness (k := 19) (m := 637) (by decide) phi_19 phi_637 cond_271
  · exact from_witness (k := 163) (m := 494) (by decide) phi_163 phi_494 cond_271
  · exact from_witness (k := 33) (m := 625) (by decide) phi_33 phi_625 cond_271
  · exact from_witness (k := 78) (m := 581) (by decide) phi_78 phi_581 cond_271
  · exact from_witness (k := 159) (m := 501) (by decide) phi_159 phi_501 cond_271

private theorem rows_661 (n : ℕ) (hl : 661 ≤ n) (hh : n ≤ 692) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 108) (m := 553) (by decide) phi_108 phi_553 cond_271
  · exact from_witness (k := 32) (m := 630) (by decide) phi_32 phi_630 cond_89
  · exact from_witness (k := 124) (m := 539) (by decide) phi_124 phi_539 cond_271
  · exact from_witness (k := 34) (m := 630) (by decide) phi_34 phi_630 cond_89
  · exact from_witness (k := 84) (m := 581) (by decide) phi_84 phi_581 cond_271
  · exact from_witness (k := 11) (m := 655) (by decide) phi_11 phi_655 cond_271
  · exact from_witness (k := 114) (m := 553) (by decide) phi_114 phi_553 cond_271
  · exact from_witness (k := 482) (m := 186) (by decide) phi_482 phi_186 cond_271
  · exact from_witness (k := 44) (m := 625) (by decide) phi_44 phi_625 cond_271
  · exact from_witness (k := 40) (m := 630) (by decide) phi_40 phi_630 cond_89
  · exact from_witness (k := 90) (m := 581) (by decide) phi_90 phi_581 cond_271
  · exact from_witness (k := 285) (m := 387) (by decide) phi_285 phi_387 cond_271
  · exact from_witness (k := 38) (m := 635) (by decide) phi_38 phi_635 cond_271
  · exact from_witness (k := 79) (m := 595) (by decide) phi_79 phi_595 cond_271
  · exact from_witness (k := 15) (m := 660) (by decide) phi_15 phi_660 cond_89
  · exact from_witness (k := 16) (m := 660) (by decide) phi_16 phi_660 cond_89
  · exact from_witness (k := 22) (m := 655) (by decide) phi_22 phi_655 cond_271
  · exact from_witness (k := 48) (m := 630) (by decide) phi_48 phi_630 cond_89
  · exact from_witness (k := 126) (m := 553) (by decide) phi_126 phi_553 cond_271
  · exact from_witness (k := 20) (m := 660) (by decide) phi_20 phi_660 cond_89
  · exact from_witness (k := 163) (m := 518) (by decide) phi_163 phi_518 cond_271
  · exact from_witness (k := 121) (m := 561) (by decide) phi_121 phi_561 cond_271
  · exact from_witness (k := 186) (m := 497) (by decide) phi_186 phi_497 cond_271
  · exact from_witness (k := 24) (m := 660) (by decide) phi_24 phi_660 cond_89
  · exact from_witness (k := 216) (m := 469) (by decide) phi_216 phi_469 cond_271
  · exact from_witness (k := 484) (m := 202) (by decide) phi_484 phi_202 cond_271
  · exact from_witness (k := 302) (m := 385) (by decide) phi_302 phi_385 cond_271
  · exact from_witness (k := 91) (m := 597) (by decide) phi_91 phi_597 cond_271
  · exact from_witness (k := 54) (m := 635) (by decide) phi_54 phi_635 cond_271
  · exact from_witness (k := 30) (m := 660) (by decide) phi_30 phi_660 cond_89
  · exact from_witness (k := 54) (m := 637) (by decide) phi_54 phi_637 cond_271
  · exact from_witness (k := 95) (m := 597) (by decide) phi_95 phi_597 cond_271

private theorem rows_693 (n : ℕ) (hl : 693 ≤ n) (hh : n ≤ 724) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 131) (m := 562) (by decide) phi_131 phi_562 cond_271
  · exact from_witness (k := 61) (m := 633) (by decide) phi_61 phi_633 cond_271
  · exact from_witness (k := 163) (m := 532) (by decide) phi_163 phi_532 cond_271
  · exact from_witness (k := 123) (m := 573) (by decide) phi_123 phi_573 cond_271
  · exact from_witness (k := 167) (m := 530) (by decide) phi_167 phi_530 cond_271
  · exact from_witness (k := 95) (m := 603) (by decide) phi_95 phi_603 cond_271
  · exact from_witness (k := 131) (m := 568) (by decide) phi_131 phi_568 cond_271
  · exact from_witness (k := 61) (m := 639) (by decide) phi_61 phi_639 cond_271
  · exact from_witness (k := 248) (m := 453) (by decide) phi_248 phi_453 cond_271
  · exact from_witness (k := 189) (m := 513) (by decide) phi_189 phi_513 cond_271
  · exact from_witness (k := 199) (m := 504) (by decide) phi_199 phi_504 cond_271
  · exact from_witness (k := 388) (m := 316) (by decide) phi_388 phi_316 cond_271
  · exact from_witness (k := 327) (m := 378) (by decide) phi_327 phi_378 cond_271
  · exact from_witness (k := 446) (m := 260) (by decide) phi_446 phi_260 cond_271
  · exact from_witness (k := 162) (m := 545) (by decide) phi_162 phi_545 cond_271
  · exact from_witness (k := 111) (m := 597) (by decide) phi_111 phi_597 cond_271
  · exact from_witness (k := 254) (m := 455) (by decide) phi_254 phi_455 cond_271
  · exact from_witness (k := 77) (m := 633) (by decide) phi_77 phi_633 cond_271
  · exact from_witness (k := 127) (m := 584) (by decide) phi_127 phi_584 cond_271
  · exact from_witness (k := 91) (m := 621) (by decide) phi_91 phi_621 cond_271
  · exact from_witness (k := 212) (m := 501) (by decide) phi_212 phi_501 cond_271
  · exact from_witness (k := 111) (m := 603) (by decide) phi_111 phi_603 cond_271
  · exact from_witness (k := 161) (m := 554) (by decide) phi_161 phi_554 cond_271
  · exact from_witness (k := 77) (m := 639) (by decide) phi_77 phi_639 cond_271
  · exact from_witness (k := 161) (m := 556) (by decide) phi_161 phi_556 cond_271
  · exact from_witness (k := 478) (m := 240) (by decide) phi_478 phi_240 cond_271
  · exact from_witness (k := 127) (m := 592) (by decide) phi_127 phi_592 cond_271
  · exact from_witness (k := 117) (m := 603) (by decide) phi_117 phi_603 cond_271
  · exact from_witness (k := 252) (m := 469) (by decide) phi_252 phi_469 cond_271
  · exact from_witness (k := 376) (m := 346) (by decide) phi_376 phi_346 cond_271
  · exact from_witness (k := 151) (m := 572) (by decide) phi_151 phi_572 cond_271
  · exact from_witness (k := 362) (m := 362) (by decide) phi_362 phi_362 cond_271

private theorem rows_725 (n : ℕ) (hl : 725 ≤ n) (hh : n ≤ 756) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 151) (m := 574) (by decide) phi_151 phi_574 cond_271
  · exact from_witness (k := 93) (m := 633) (by decide) phi_93 phi_633 cond_271
  · exact from_witness (k := 219) (m := 508) (by decide) phi_219 phi_508 cond_271
  · exact from_witness (k := 574) (m := 154) (by decide) phi_574 phi_154 cond_271
  · exact from_witness (k := 303) (m := 426) (by decide) phi_303 phi_426 cond_271
  · exact from_witness (k := 43) (m := 687) (by decide) phi_43 phi_687 cond_271
  · exact from_witness (k := 218) (m := 513) (by decide) phi_218 phi_513 cond_271
  · exact from_witness (k := 93) (m := 639) (by decide) phi_93 phi_639 cond_271
  · exact from_witness (k := 292) (m := 441) (by decide) phi_292 phi_441 cond_271
  · exact from_witness (k := 65) (m := 669) (by decide) phi_65 phi_669 cond_271
  · exact from_witness (k := 127) (m := 608) (by decide) phi_127 phi_608 cond_271
  · exact from_witness (k := 49) (m := 687) (by decide) phi_49 phi_687 cond_271
  · exact from_witness (k := 139) (m := 598) (by decide) phi_139 phi_598 cond_271
  · exact from_witness (k := 81) (m := 657) (by decide) phi_81 phi_657 cond_271
  · exact from_witness (k := 181) (m := 558) (by decide) phi_181 phi_558 cond_271
  · exact from_witness (k := 346) (m := 394) (by decide) phi_346 phi_394 cond_271
  · exact from_witness (k := 399) (m := 342) (by decide) phi_399 phi_342 cond_271
  · exact from_witness (k := 79) (m := 663) (by decide) phi_79 phi_663 cond_271
  · exact from_witness (k := 146) (m := 597) (by decide) phi_146 phi_597 cond_271
  · exact from_witness (k := 620) (m := 124) (by decide) phi_620 phi_124 cond_271
  · exact from_witness (k := 148) (m := 597) (by decide) phi_148 phi_597 cond_271
  · exact from_witness (k := 31) (m := 715) (by decide) phi_31 phi_715 cond_271
  · exact from_witness (k := 113) (m := 634) (by decide) phi_113 phi_634 cond_271
  · exact from_witness (k := 37) (m := 711) (by decide) phi_37 phi_711 cond_271
  · exact from_witness (k := 146) (m := 603) (by decide) phi_146 phi_603 cond_271
  · exact from_witness (k := 69) (m := 681) (by decide) phi_69 phi_681 cond_271
  · exact from_witness (k := 148) (m := 603) (by decide) phi_148 phi_603 cond_271
  · exact from_witness (k := 446) (m := 306) (by decide) phi_446 phi_306 cond_271
  · exact from_witness (k := 158) (m := 595) (by decide) phi_158 phi_595 cond_271
  · exact from_witness (k := 31) (m := 723) (by decide) phi_31 phi_723 cond_271
  · exact from_witness (k := 122) (m := 633) (by decide) phi_122 phi_633 cond_271
  · exact from_witness (k := 135) (m := 621) (by decide) phi_135 phi_621 cond_271

private theorem rows_757 (n : ℕ) (hl : 757 ≤ n) (hh : n ≤ 788) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 124) (m := 633) (by decide) phi_124 phi_633 cond_271
  · exact from_witness (k := 334) (m := 424) (by decide) phi_334 phi_424 cond_271
  · exact from_witness (k := 155) (m := 604) (by decide) phi_155 phi_604 cond_271
  · exact from_witness (k := 332) (m := 428) (by decide) phi_332 phi_428 cond_271
  · exact from_witness (k := 109) (m := 652) (by decide) phi_109 phi_652 cond_271
  · exact from_witness (k := 326) (m := 436) (by decide) phi_326 phi_436 cond_271
  · exact from_witness (k := 124) (m := 639) (by decide) phi_124 phi_639 cond_271
  · exact from_witness (k := 448) (m := 316) (by decide) phi_448 phi_316 cond_271
  · exact from_witness (k := 291) (m := 474) (by decide) phi_291 phi_474 cond_271
  · exact from_witness (k := 49) (m := 717) (by decide) phi_49 phi_717 cond_281
  · exact from_witness (k := 146) (m := 621) (by decide) phi_146 phi_621 cond_271
  · exact from_witness (k := 51) (m := 717) (by decide) phi_51 phi_717 cond_271
  · exact from_witness (k := 131) (m := 638) (by decide) phi_131 phi_638 cond_271
  · exact from_witness (k := 572) (m := 198) (by decide) phi_572 phi_198 cond_271
  · exact from_witness (k := 107) (m := 664) (by decide) phi_107 phi_664 cond_271
  · exact from_witness (k := 314) (m := 458) (by decide) phi_314 phi_458 cond_271
  · exact from_witness (k := 86) (m := 687) (by decide) phi_86 phi_687 cond_271
  · exact from_witness (k := 63) (m := 711) (by decide) phi_63 phi_711 cond_271
  · exact from_witness (k := 181) (m := 594) (by decide) phi_181 phi_594 cond_271
  · exact from_witness (k := 101) (m := 675) (by decide) phi_101 phi_675 cond_281
  · exact from_witness (k := 62) (m := 715) (by decide) phi_62 phi_715 cond_271
  · exact from_witness (k := 25) (m := 753) (by decide) phi_25 phi_753 cond_271
  · exact from_witness (k := 145) (m := 634) (by decide) phi_145 phi_634 cond_271
  · exact from_witness (k := 362) (m := 418) (by decide) phi_362 phi_418 cond_271
  · exact from_witness (k := 64) (m := 717) (by decide) phi_64 phi_717 cond_271
  · exact from_witness (k := 35) (m := 747) (by decide) phi_35 phi_747 cond_271
  · exact from_witness (k := 139) (m := 644) (by decide) phi_139 phi_644 cond_271
  · exact from_witness (k := 302) (m := 482) (by decide) phi_302 phi_482 cond_271
  · exact from_witness (k := 62) (m := 723) (by decide) phi_62 phi_723 cond_271
  · exact from_witness (k := 33) (m := 753) (by decide) phi_33 phi_753 cond_271
  · exact from_witness (k := 76) (m := 711) (by decide) phi_76 phi_711 cond_271
  · exact from_witness (k := 422) (m := 366) (by decide) phi_422 phi_366 cond_271

private theorem rows_789 (n : ℕ) (hl : 789 ≤ n) (hh : n ≤ 820) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 405) (m := 384) (by decide) phi_405 phi_384 cond_281
  · exact from_witness (k := 302) (m := 488) (by decide) phi_302 phi_488 cond_271
  · exact from_witness (k := 103) (m := 688) (by decide) phi_103 phi_688 cond_271
  · exact from_witness (k := 45) (m := 747) (by decide) phi_45 phi_747 cond_271
  · exact from_witness (k := 154) (m := 639) (by decide) phi_154 phi_639 cond_271
  · exact from_witness (k := 422) (m := 372) (by decide) phi_422 phi_372 cond_271
  · exact from_witness (k := 97) (m := 698) (by decide) phi_97 phi_698 cond_271
  · exact from_witness (k := 338) (m := 458) (by decide) phi_338 phi_458 cond_271
  · exact from_witness (k := 44) (m := 753) (by decide) phi_44 phi_753 cond_271
  · exact from_witness (k := 302) (m := 496) (by decide) phi_302 phi_496 cond_271
  · exact from_witness (k := 52) (m := 747) (by decide) phi_52 phi_747 cond_271
  · exact from_witness (k := 292) (m := 508) (by decide) phi_292 phi_508 cond_271
  · exact from_witness (k := 151) (m := 650) (by decide) phi_151 phi_650 cond_271
  · exact from_witness (k := 19) (m := 783) (by decide) phi_19 phi_783 cond_271
  · exact from_witness (k := 50) (m := 753) (by decide) phi_50 phi_753 cond_271
  · exact from_witness (k := 15) (m := 789) (by decide) phi_15 phi_789 cond_271
  · exact from_witness (k := 16) (m := 789) (by decide) phi_16 phi_789 cond_271
  · exact from_witness (k := 446) (m := 360) (by decide) phi_446 phi_360 cond_271
  · exact from_witness (k := 187) (m := 620) (by decide) phi_187 phi_620 cond_281
  · exact from_witness (k := 7) (m := 801) (by decide) phi_7 phi_801 cond_271
  · exact from_witness (k := 20) (m := 789) (by decide) phi_20 phi_789 cond_271
  · exact from_witness (k := 3) (m := 807) (by decide) phi_3 phi_807 cond_271
  · exact from_witness (k := 4) (m := 807) (by decide) phi_4 phi_807 cond_271
  · exact from_witness (k := 7) (m := 805) (by decide) phi_7 phi_805 cond_271
  · exact from_witness (k := 6) (m := 807) (by decide) phi_6 phi_807 cond_271
  · exact from_witness (k := 9) (m := 805) (by decide) phi_9 phi_805 cond_271
  · exact from_witness (k := 14) (m := 801) (by decide) phi_14 phi_801 cond_271
  · exact from_witness (k := 470) (m := 346) (by decide) phi_470 phi_346 cond_271
  · exact from_witness (k := 70) (m := 747) (by decide) phi_70 phi_747 cond_271
  · exact from_witness (k := 406) (m := 412) (by decide) phi_406 phi_412 cond_271
  · exact from_witness (k := 14) (m := 805) (by decide) phi_14 phi_805 cond_271
  · exact from_witness (k := 326) (m := 494) (by decide) phi_326 phi_494 cond_271

private theorem rows_821 (n : ℕ) (hl : 821 ≤ n) (hh : n ≤ 852) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 38) (m := 783) (by decide) phi_38 phi_783 cond_271
  · exact from_witness (k := 81) (m := 741) (by decide) phi_81 phi_741 cond_271
  · exact from_witness (k := 18) (m := 805) (by decide) phi_18 phi_805 cond_271
  · exact from_witness (k := 262) (m := 562) (by decide) phi_262 phi_562 cond_271
  · exact from_witness (k := 78) (m := 747) (by decide) phi_78 phi_747 cond_271
  · exact from_witness (k := 412) (m := 414) (by decide) phi_412 phi_414 cond_271
  · exact from_witness (k := 159) (m := 668) (by decide) phi_159 phi_668 cond_271
  · exact from_witness (k := 358) (m := 470) (by decide) phi_358 phi_470 cond_271
  · exact from_witness (k := 163) (m := 666) (by decide) phi_163 phi_666 cond_271
  · exact from_witness (k := 262) (m := 568) (by decide) phi_262 phi_568 cond_271
  · exact from_witness (k := 84) (m := 747) (by decide) phi_84 phi_747 cond_271
  · exact from_witness (k := 804) (m := 28) (by decide) phi_804 phi_28 cond_271
  · exact from_witness (k := 215) (m := 618) (by decide) phi_215 phi_618 cond_271
  · exact from_witness (k := 328) (m := 506) (by decide) phi_328 phi_506 cond_271
  · exact from_witness (k := 231) (m := 604) (by decide) phi_231 phi_604 cond_271
  · exact from_witness (k := 352) (m := 484) (by decide) phi_352 phi_484 cond_271
  · exact from_witness (k := 54) (m := 783) (by decide) phi_54 phi_783 cond_271
  · exact from_witness (k := 103) (m := 735) (by decide) phi_103 phi_735 cond_271
  · exact from_witness (k := 254) (m := 585) (by decide) phi_254 phi_585 cond_271
  · exact from_witness (k := 804) (m := 36) (by decide) phi_804 phi_36 cond_271
  · exact from_witness (k := 131) (m := 710) (by decide) phi_131 phi_710 cond_271
  · exact from_witness (k := 398) (m := 444) (by decide) phi_398 phi_444 cond_271
  · exact from_witness (k := 222) (m := 621) (by decide) phi_222 phi_621 cond_271
  · exact from_witness (k := 79) (m := 765) (by decide) phi_79 phi_765 cond_271
  · exact from_witness (k := 816) (m := 29) (by decide) phi_816 phi_29 cond_271
  · exact from_witness (k := 254) (m := 592) (by decide) phi_254 phi_592 cond_271
  · exact from_witness (k := 163) (m := 684) (by decide) phi_163 phi_684 cond_271
  · exact from_witness (k := 244) (m := 604) (by decide) phi_244 phi_604 cond_271
  · exact from_witness (k := 180) (m := 669) (by decide) phi_180 phi_669 cond_271
  · exact from_witness (k := 774) (m := 76) (by decide) phi_774 phi_76 cond_271
  · exact from_witness (k := 79) (m := 772) (by decide) phi_79 phi_772 cond_271
  · exact from_witness (k := 248) (m := 604) (by decide) phi_248 phi_604 cond_271

private theorem rows_853 (n : ℕ) (hl : 853 ≤ n) (hh : n ≤ 884) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 600) (m := 253) (by decide) phi_600 phi_253 cond_271
  · exact from_witness (k := 398) (m := 456) (by decide) phi_398 phi_456 cond_271
  · exact from_witness (k := 79) (m := 776) (by decide) phi_79 phi_776 cond_271
  · exact from_witness (k := 532) (m := 324) (by decide) phi_532 phi_324 cond_271
  · exact from_witness (k := 103) (m := 754) (by decide) phi_103 phi_754 cond_271
  · exact from_witness (k := 81) (m := 777) (by decide) phi_81 phi_777 cond_271
  · exact from_witness (k := 201) (m := 658) (by decide) phi_201 phi_658 cond_271
  · exact from_witness (k := 226) (m := 634) (by decide) phi_226 phi_634 cond_271
  · exact from_witness (k := 624) (m := 237) (by decide) phi_624 phi_237 cond_271
  · exact from_witness (k := 254) (m := 608) (by decide) phi_254 phi_608 cond_271
  · exact from_witness (k := 245) (m := 618) (by decide) phi_245 phi_618 cond_271
  · exact from_witness (k := 334) (m := 530) (by decide) phi_334 phi_530 cond_271
  · exact from_witness (k := 163) (m := 702) (by decide) phi_163 phi_702 cond_271
  · exact from_witness (k := 232) (m := 634) (by decide) phi_232 phi_634 cond_271
  · exact from_witness (k := 73) (m := 794) (by decide) phi_73 phi_794 cond_271
  · exact from_witness (k := 434) (m := 434) (by decide) phi_434 phi_434 cond_271
  · exact from_witness (k := 73) (m := 796) (by decide) phi_73 phi_796 cond_271
  · exact from_witness (k := 218) (m := 652) (by decide) phi_218 phi_652 cond_271
  · exact from_witness (k := 570) (m := 301) (by decide) phi_570 phi_301 cond_271
  · exact from_witness (k := 364) (m := 508) (by decide) phi_364 phi_508 cond_271
  · exact from_witness (k := 71) (m := 802) (by decide) phi_71 phi_802 cond_271
  · exact from_witness (k := 302) (m := 572) (by decide) phi_302 phi_572 cond_271
  · exact from_witness (k := 129) (m := 746) (by decide) phi_129 phi_746 cond_271
  · exact from_witness (k := 278) (m := 598) (by decide) phi_278 phi_598 cond_271
  · exact from_witness (k := 720) (m := 157) (by decide) phi_720 phi_157 cond_271
  · exact from_witness (k := 214) (m := 664) (by decide) phi_214 phi_664 cond_271
  · exact from_witness (k := 71) (m := 808) (by decide) phi_71 phi_808 cond_271
  · exact from_witness (k := 206) (m := 674) (by decide) phi_206 phi_674 cond_271
  · exact from_witness (k := 122) (m := 759) (by decide) phi_122 phi_759 cond_281
  · exact from_witness (k := 774) (m := 108) (by decide) phi_774 phi_108 cond_271
  · exact from_witness (k := 151) (m := 732) (by decide) phi_151 phi_732 cond_271
  · exact from_witness (k := 400) (m := 484) (by decide) phi_400 phi_484 cond_271

private theorem rows_885 (n : ℕ) (hl : 885 ≤ n) (hh : n ≤ 916) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 67) (m := 818) (by decide) phi_67 phi_818 cond_271
  · exact from_witness (k := 618) (m := 268) (by decide) phi_618 phi_268 cond_271
  · exact from_witness (k := 91) (m := 796) (by decide) phi_91 phi_796 cond_271
  · exact from_witness (k := 380) (m := 508) (by decide) phi_380 phi_508 cond_271
  · exact from_witness (k := 95) (m := 794) (by decide) phi_95 phi_794 cond_271
  · exact from_witness (k := 286) (m := 604) (by decide) phi_286 phi_604 cond_271
  · exact from_witness (k := 67) (m := 824) (by decide) phi_67 phi_824 cond_271
  · exact from_witness (k := 31) (m := 861) (by decide) phi_31 phi_861 cond_271
  · exact from_witness (k := 147) (m := 746) (by decide) phi_147 phi_746 cond_271
  · exact from_witness (k := 206) (m := 688) (by decide) phi_206 phi_688 cond_271
  · exact from_witness (k := 151) (m := 744) (by decide) phi_151 phi_744 cond_271
  · exact from_witness (k := 71) (m := 825) (by decide) phi_71 phi_825 cond_271
  · exact from_witness (k := 243) (m := 654) (by decide) phi_243 phi_654 cond_271
  · exact from_witness (k := 242) (m := 656) (by decide) phi_242 phi_656 cond_271
  · exact from_witness (k := 145) (m := 754) (by decide) phi_145 phi_754 cond_281
  · exact from_witness (k := 81) (m := 819) (by decide) phi_81 phi_819 cond_271
  · exact from_witness (k := 160) (m := 741) (by decide) phi_160 phi_741 cond_281
  · exact from_witness (k := 398) (m := 504) (by decide) phi_398 phi_504 cond_271
  · exact from_witness (k := 61) (m := 842) (by decide) phi_61 phi_842 cond_271
  · exact from_witness (k := 7) (m := 897) (by decide) phi_7 phi_897 cond_271
  · exact from_witness (k := 61) (m := 844) (by decide) phi_61 phi_844 cond_271
  · exact from_witness (k := 9) (m := 897) (by decide) phi_9 phi_897 cond_271
  · exact from_witness (k := 111) (m := 796) (by decide) phi_111 phi_796 cond_271
  · exact from_witness (k := 448) (m := 460) (by decide) phi_448 phi_460 cond_281
  · exact from_witness (k := 243) (m := 666) (by decide) phi_243 phi_666 cond_271
  · exact from_witness (k := 382) (m := 528) (by decide) phi_382 phi_528 cond_271
  · exact from_witness (k := 14) (m := 897) (by decide) phi_14 phi_897 cond_271
  · exact from_witness (k := 302) (m := 610) (by decide) phi_302 phi_610 cond_271
  · exact from_witness (k := 117) (m := 796) (by decide) phi_117 phi_796 cond_271
  · exact from_witness (k := 310) (m := 604) (by decide) phi_310 phi_604 cond_271
  · exact from_witness (k := 18) (m := 897) (by decide) phi_18 phi_897 cond_271
  · exact from_witness (k := 410) (m := 506) (by decide) phi_410 phi_506 cond_271

private theorem rows_917 (n : ℕ) (hl : 917 ≤ n) (hh : n ≤ 948) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 315) (m := 602) (by decide) phi_315 phi_602 cond_271
  · exact from_witness (k := 172) (m := 746) (by decide) phi_172 phi_746 cond_271
  · exact from_witness (k := 77) (m := 842) (by decide) phi_77 phi_842 cond_271
  · exact from_witness (k := 362) (m := 558) (by decide) phi_362 phi_558 cond_271
  · exact from_witness (k := 77) (m := 844) (by decide) phi_77 phi_844 cond_271
  · exact from_witness (k := 19) (m := 903) (by decide) phi_19 phi_903 cond_271
  · exact from_witness (k := 62) (m := 861) (by decide) phi_62 phi_861 cond_271
  · exact from_witness (k := 290) (m := 634) (by decide) phi_290 phi_634 cond_271
  · exact from_witness (k := 113) (m := 812) (by decide) phi_113 phi_812 cond_281
  · exact from_witness (k := 244) (m := 682) (by decide) phi_244 phi_682 cond_271
  · exact from_witness (k := 243) (m := 684) (by decide) phi_243 phi_684 cond_271
  · exact from_witness (k := 164) (m := 764) (by decide) phi_164 phi_764 cond_271
  · exact from_witness (k := 135) (m := 794) (by decide) phi_135 phi_794 cond_271
  · exact from_witness (k := 27) (m := 903) (by decide) phi_27 phi_903 cond_271
  · exact from_witness (k := 135) (m := 796) (by decide) phi_135 phi_796 cond_271
  · exact from_witness (k := 474) (m := 458) (by decide) phi_474 phi_458 cond_271
  · exact from_witness (k := 546) (m := 387) (by decide) phi_546 phi_387 cond_271
  · exact from_witness (k := 158) (m := 776) (by decide) phi_158 phi_776 cond_271
  · exact from_witness (k := 93) (m := 842) (by decide) phi_93 phi_842 cond_271
  · exact from_witness (k := 81) (m := 855) (by decide) phi_81 phi_855 cond_271
  · exact from_witness (k := 93) (m := 844) (by decide) phi_93 phi_844 cond_271
  · exact from_witness (k := 398) (m := 540) (by decide) phi_398 phi_540 cond_271
  · exact from_witness (k := 162) (m := 777) (by decide) phi_162 phi_777 cond_271
  · exact from_witness (k := 146) (m := 794) (by decide) phi_146 phi_794 cond_271
  · exact from_witness (k := 38) (m := 903) (by decide) phi_38 phi_903 cond_271
  · exact from_witness (k := 146) (m := 796) (by decide) phi_146 phi_796 cond_271
  · exact from_witness (k := 99) (m := 844) (by decide) phi_99 phi_844 cond_271
  · exact from_witness (k := 142) (m := 802) (by decide) phi_142 phi_802 cond_271
  · exact from_witness (k := 47) (m := 898) (by decide) phi_47 phi_898 cond_271
  · exact from_witness (k := 31) (m := 915) (by decide) phi_31 phi_915 cond_271
  · exact from_witness (k := 73) (m := 874) (by decide) phi_73 phi_874 cond_271
  · exact from_witness (k := 152) (m := 796) (by decide) phi_152 phi_796 cond_271

private theorem rows_949 (n : ℕ) (hl : 949 ≤ n) (hh : n ≤ 980) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 780) (m := 169) (by decide) phi_780 phi_169 cond_271
  · exact from_witness (k := 142) (m := 808) (by decide) phi_142 phi_808 cond_271
  · exact from_witness (k := 47) (m := 904) (by decide) phi_47 phi_904 cond_271
  · exact from_witness (k := 134) (m := 818) (by decide) phi_134 phi_818 cond_271
  · exact from_witness (k := 81) (m := 872) (by decide) phi_81 phi_872 cond_271
  · exact from_witness (k := 350) (m := 604) (by decide) phi_350 phi_604 cond_271
  · exact from_witness (k := 101) (m := 854) (by decide) phi_101 phi_854 cond_281
  · exact from_witness (k := 362) (m := 594) (by decide) phi_362 phi_594 cond_271
  · exact from_witness (k := 43) (m := 914) (by decide) phi_43 phi_914 cond_271
  · exact from_witness (k := 134) (m := 824) (by decide) phi_134 phi_824 cond_271
  · exact from_witness (k := 43) (m := 916) (by decide) phi_43 phi_916 cond_271
  · exact from_witness (k := 206) (m := 754) (by decide) phi_206 phi_754 cond_271
  · exact from_witness (k := 163) (m := 798) (by decide) phi_163 phi_798 cond_271
  · exact from_witness (k := 344) (m := 618) (by decide) phi_344 phi_618 cond_271
  · exact from_witness (k := 41) (m := 922) (by decide) phi_41 phi_922 cond_271
  · exact from_witness (k := 122) (m := 842) (by decide) phi_122 phi_842 cond_271
  · exact from_witness (k := 49) (m := 916) (by decide) phi_49 phi_916 cond_271
  · exact from_witness (k := 122) (m := 844) (by decide) phi_122 phi_844 cond_271
  · exact from_witness (k := 139) (m := 828) (by decide) phi_139 phi_828 cond_271
  · exact from_witness (k := 124) (m := 844) (by decide) phi_124 phi_844 cond_271
  · exact from_witness (k := 95) (m := 874) (by decide) phi_95 phi_874 cond_271
  · exact from_witness (k := 334) (m := 636) (by decide) phi_334 phi_636 cond_271
  · exact from_witness (k := 121) (m := 850) (by decide) phi_121 phi_850 cond_271
  · exact from_witness (k := 262) (m := 710) (by decide) phi_262 phi_710 cond_271
  · exact from_witness (k := 71) (m := 902) (by decide) phi_71 phi_902 cond_271
  · exact from_witness (k := 118) (m := 856) (by decide) phi_118 phi_856 cond_271
  · exact from_witness (k := 47) (m := 928) (by decide) phi_47 phi_928 cond_271
  · exact from_witness (k := 182) (m := 794) (by decide) phi_182 phi_794 cond_271
  · exact from_witness (k := 55) (m := 922) (by decide) phi_55 phi_922 cond_271
  · exact from_witness (k := 182) (m := 796) (by decide) phi_182 phi_796 cond_271
  · exact from_witness (k := 153) (m := 826) (by decide) phi_153 phi_826 cond_271
  · exact from_witness (k := 322) (m := 658) (by decide) phi_322 phi_658 cond_271

private theorem rows_981 (n : ℕ) (hl : 981 ≤ n) (hh : n ≤ 1000) : 0 < a n := by
  interval_cases n
  · exact from_witness (k := 162) (m := 819) (by decide) phi_162 phi_819 cond_271
  · exact from_witness (k := 254) (m := 728) (by decide) phi_254 phi_728 cond_271
  · exact from_witness (k := 131) (m := 852) (by decide) phi_131 phi_852 cond_271
  · exact from_witness (k := 190) (m := 794) (by decide) phi_190 phi_794 cond_271
  · exact from_witness (k := 111) (m := 874) (by decide) phi_111 phi_874 cond_271
  · exact from_witness (k := 190) (m := 796) (by decide) phi_190 phi_796 cond_271
  · exact from_witness (k := 546) (m := 441) (by decide) phi_546 phi_441 cond_271
  · exact from_witness (k := 672) (m := 316) (by decide) phi_672 phi_316 cond_271
  · exact from_witness (k := 960) (m := 29) (by decide) phi_960 phi_29 cond_271
  · exact from_witness (k := 158) (m := 832) (by decide) phi_158 phi_832 cond_271
  · exact from_witness (k := 117) (m := 874) (by decide) phi_117 phi_874 cond_271
  · exact from_witness (k := 94) (m := 898) (by decide) phi_94 phi_898 cond_271
  · exact from_witness (k := 219) (m := 774) (by decide) phi_219 phi_774 cond_271
  · exact from_witness (k := 254) (m := 740) (by decide) phi_254 phi_740 cond_271
  · exact from_witness (k := 31) (m := 964) (by decide) phi_31 phi_964 cond_271
  · exact from_witness (k := 104) (m := 892) (by decide) phi_104 phi_892 cond_271
  · exact from_witness (k := 75) (m := 922) (by decide) phi_75 phi_922 cond_271
  · exact from_witness (k := 94) (m := 904) (by decide) phi_94 phi_904 cond_271
  · exact from_witness (k := 213) (m := 786) (by decide) phi_213 phi_786 cond_271
  · exact from_witness (k := 86) (m := 914) (by decide) phi_86 phi_914 cond_271

theorem finite_range_proof (n : ℕ) (hl : 84 < n) (hh : n ≤ 1000) : 0 < a n := by
  by_cases h116 : n ≤ 116
  · exact rows_85 n (by omega) h116
  by_cases h148 : n ≤ 148
  · exact rows_117 n (by omega) h148
  by_cases h180 : n ≤ 180
  · exact rows_149 n (by omega) h180
  by_cases h212 : n ≤ 212
  · exact rows_181 n (by omega) h212
  by_cases h244 : n ≤ 244
  · exact rows_213 n (by omega) h244
  by_cases h276 : n ≤ 276
  · exact rows_245 n (by omega) h276
  by_cases h308 : n ≤ 308
  · exact rows_277 n (by omega) h308
  by_cases h340 : n ≤ 340
  · exact rows_309 n (by omega) h340
  by_cases h372 : n ≤ 372
  · exact rows_341 n (by omega) h372
  by_cases h404 : n ≤ 404
  · exact rows_373 n (by omega) h404
  by_cases h436 : n ≤ 436
  · exact rows_405 n (by omega) h436
  by_cases h468 : n ≤ 468
  · exact rows_437 n (by omega) h468
  by_cases h500 : n ≤ 500
  · exact rows_469 n (by omega) h500
  by_cases h532 : n ≤ 532
  · exact rows_501 n (by omega) h532
  by_cases h564 : n ≤ 564
  · exact rows_533 n (by omega) h564
  by_cases h596 : n ≤ 596
  · exact rows_565 n (by omega) h596
  by_cases h628 : n ≤ 628
  · exact rows_597 n (by omega) h628
  by_cases h660 : n ≤ 660
  · exact rows_629 n (by omega) h660
  by_cases h692 : n ≤ 692
  · exact rows_661 n (by omega) h692
  by_cases h724 : n ≤ 724
  · exact rows_693 n (by omega) h724
  by_cases h756 : n ≤ 756
  · exact rows_725 n (by omega) h756
  by_cases h788 : n ≤ 788
  · exact rows_757 n (by omega) h788
  by_cases h820 : n ≤ 820
  · exact rows_789 n (by omega) h820
  by_cases h852 : n ≤ 852
  · exact rows_821 n (by omega) h852
  by_cases h884 : n ≤ 884
  · exact rows_853 n (by omega) h884
  by_cases h916 : n ≤ 916
  · exact rows_885 n (by omega) h916
  by_cases h948 : n ≤ 948
  · exact rows_917 n (by omega) h948
  by_cases h980 : n ≤ 980
  · exact rows_949 n (by omega) h980
  exact rows_981 n (by omega) hh

end OMA.S_oeis_a235682

theorem OMA.solution : OMA.R_oeis_a235682_R1.H1 := OMA.S_oeis_a235682.finite_range_proof
