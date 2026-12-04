import OMAReductions.R_oeis_a265652_R1

-- Step oeis-a265652.R1.H1: hypothesis H1 of reduction oeis-a265652.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a265652_R1_H1

open OMA.S_oeis_a265652

private def witnessNK : List (ℕ × ℕ) := [(0, 0), (1, 1), (0, 0), (2, 1), (3, 1), (0, 0), (3, 2), (4, 1), (5, 2), (5, 3), (4, 3), (7, 3), (5, 4), (7, 5), (7, 4), (8, 1), (6, 4), (6, 5), (8, 3), (7, 6), (8, 5), (9, 6), (8, 7), (11, 6), (8, 6), (10, 7), (11, 8), (9, 8), (12, 1), (11, 10), (10, 8), (13, 10), (15, 6), (12, 5), (16, 3), (12, 7), (12, 8), (12, 9), (15, 8), (12, 11), (16, 6), (13, 12), (16, 11), (12, 10), (16, 13), (17, 12), (16, 10), (15, 14), (15, 12), (14, 12), (18, 11), (18, 8), (16, 12), (20, 11), (16, 15), (18, 12), (18, 17), (22, 14), (19, 18), (18, 15), (18, 14), (20, 19), (21, 16), (20, 12), (22, 16), (23, 20), (20, 16), (18, 16), (27, 21), (24, 9), (26, 16), (24, 11), (22, 18), (21, 20), (32, 11), (22, 20), (24, 16), (24, 17), (20, 18), (24, 19), (24, 15), (24, 14), (32, 19), (24, 23), (30, 8), (29, 28), (28, 25), (24, 18), (24, 21), (28, 22), (25, 24), (28, 20), (28, 18), (24, 22), (32, 21), (24, 20), (27, 24), (30, 25), (32, 20), (26, 24), (30, 16), (30, 29), (32, 26), (31, 30), (33, 24), (30, 22), (36, 10), (34, 28), (30, 27), (28, 24), (33, 32), (30, 26), (32, 28), (38, 28), (34, 32), (36, 16), (33, 30), (38, 24), (36, 27), (36, 21), (30, 24), (36, 25), (36, 31), (34, 30), (36, 22), (30, 28), (36, 20), (40, 37), (37, 36), (38, 30), (36, 26), (41, 40), (32, 30), (42, 37), (43, 36), (36, 33), (42, 35), (40, 33), (36, 35), (40, 28), (36, 28), (40, 34), (36, 34), (39, 36), (40, 30), (40, 39), (49, 40), (36, 32), (38, 36), (46, 45), (50, 24)]

private def sumDivB (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter (fun d => 0 < d && n % d == 0)).sum

private lemma sumDivB_eq (n : ℕ) (hn : 0 < n) : sumDivB n = ∑ d ∈ n.divisors, d := by
  unfold sumDivB
  have h1 : ((List.range (n + 1)).filter (fun d => 0 < d && n % d == 0)).sum =
      ((List.range (n + 1)).map (fun d => if 0 < d ∧ n % d = 0 then d else 0)).sum := by
    have hgen : ∀ l : List ℕ, (l.filter (fun d => 0 < d && n % d == 0)).sum =
        (l.map (fun d => if 0 < d ∧ n % d = 0 then d else 0)).sum := fun l => by
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hc : 0 < a ∧ n % a = 0
        · have hb : (0 < a && n % a == 0) = true := by simp [hc.1, hc.2]
          simp [hb, hc, ih]
        · have hb : (0 < a && n % a == 0) = false := by
            cases h : (0 < a && n % a == 0)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact hc h
          simp [hb, hc, ih]
    exact hgen _
  rw [h1]
  have hsum : ∀ k (f : ℕ → ℕ), ((List.range k).map f).sum = ∑ d ∈ Finset.range k, f d := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hsum, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hd0, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  · rintro ⟨hdvd, _⟩
    have hdle : d ≤ n := Nat.le_of_dvd hn hdvd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
    exact ⟨by omega, hd0, Nat.mod_eq_zero_of_dvd hdvd⟩

private def checkOne (m : ℕ) : Bool :=
  m == 2 || m == 5 ||
    (let p := witnessNK.getD m (0, 0)
     1 ≤ p.2 && p.2 ≤ p.1 &&
       sumDivB p.1 + sumDivB p.2 == m + sumDivB (Nat.gcd p.1 p.2))

private lemma checkAll : (List.range 150).all (fun i => checkOne (i + 1)) = true := by
  decide +kernel

theorem h1 : OMA.R_oeis_a265652_R1.H1 := by
  intro m hm150 hm0 hm2 hm5
  have hck := List.all_eq_true.mp checkAll (m - 1) (List.mem_range.mpr (by omega))
  rw [show m - 1 + 1 = m by omega] at hck
  unfold checkOne at hck
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
  rcases hck with (rfl | rfl) | ⟨⟨hk1, hkn⟩, hsum⟩
  · exact absurd rfl hm2
  · exact absurd rfl hm5
  · set p := witnessNK.getD m (0, 0)
    refine ⟨p.1, p.2, hk1, hkn, ?_⟩
    have hT := OMA.R_oeis_a265652_R1.T_add_sum_divisors_gcd (n := p.1) (k := p.2) (by omega) (by omega)
    have hgpos : 0 < p.1.gcd p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
    rw [sumDivB_eq p.1 (by omega), sumDivB_eq p.2 (by omega), sumDivB_eq (p.1.gcd p.2) hgpos] at hsum
    omega

end OMA.P_oeis_a265652_R1_H1

theorem OMA.solution : OMA.R_oeis_a265652_R1.H1 :=
  OMA.P_oeis_a265652_R1_H1.h1
