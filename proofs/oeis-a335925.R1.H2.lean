import OMAReductions.R_oeis_a335925_R1
import Mathlib
open OMA.S_oeis_a335925

private theorem tzero : A000522 0 = 1 := by simp [A000522]
private theorem tsucc (k : ℕ) : A000522 (k+1) = (k+1)*A000522 k+1 := by
  unfold A000522
  rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos _), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]
private theorem tmono : Monotone A000522 := by
  apply monotone_nat_of_le_succ
  intro k
  rw [tsucc, Nat.add_mul]
  omega
-- Beyond cutoff k the sequence is at least k+1.
private def cutoff : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k+2 => (k+3)*cutoff (k+1)+1
private theorem cpos (k : ℕ) : 0 < cutoff k := by
  rcases k with _ | _ | k <;> simp [cutoff]
private theorem cbound (k : ℕ) : cutoff (k+1) ≤ (k+1)*A000522 (k+1) := by
  induction k with
  | zero => rw [cutoff, tsucc, tzero]
  | succ k ih =>
    rw [cutoff, tsucc (k+1)]
    have h := Nat.mul_le_mul_left (k+3) ih
    have he : (k+3)*(k+1) ≤ (k+2)*(k+2) := by nlinarith
    have hh := Nat.mul_le_mul_right (A000522 (k+1)) he
    nlinarith only [h, hh]
private theorem abound (m : ℕ) : a m ≤ m ∧ (0 < m → 0 < a m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | m
    · simp [a]
    · simp [a]
    · change a (m+2) ≤ m+2 ∧ (0 < m+2 → 0 < a (m+2))
      rw [a]
      have h := Nat.div_le_self (m+1) (a (m+1))
      have hi := (ih _ (by omega : (m+1)/a (m+1) < m+2)).1
      omega
private theorem both (m : ℕ) (hm : 0 < m) : A000522 (a m-1) ≤ m ∧ ∀ k, cutoff k ≤ m → k+1 ≤ a m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | m
    · omega
    · constructor
      · simp [a, tzero]
      · intro k hk
        rcases k with _ | _ | k
        · simp [a]
        · simp [cutoff] at hk
        · simp [cutoff] at hk
          have := cpos (k+1)
          omega
    · let x := m+1
      let j := a x
      let q := x/j
      have hx : 0 < x := by dsimp [x]; omega
      have hj : 0 < j := (abound x).2 hx
      have hq : 0 < q := Nat.div_pos (abound x).1 hj
      have hqx : q ≤ x := Nat.div_le_self _ _
      have hr : a (m+2) = a q+1 := by rw [a]
      have hiX := ih x (by dsimp [x]; omega) hx
      have hiQ := ih q (by dsimp [x] at hqx; omega) hq
      have ha := (abound q).2 hq
      constructor
      · rw [hr, Nat.add_sub_cancel]
        let l := a q-1
        have hl : l+1 = a q := by dsimp [l]; omega
        rw [← hl, tsucc]
        have ht : A000522 l ≤ q := hiQ.1
        have hmj : (l+1)*A000522 l ≤ x := by
          by_cases h : l+1 ≤ j
          · have he := Nat.mul_le_mul ht h
            have hd : q*j ≤ x := Nat.div_mul_le_self _ _
            simpa [Nat.mul_comm] using he.trans hd
          · exfalso
            have hc : cutoff j ≤ j * A000522 j := by
              obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
              rw [hp]
              exact cbound p
            have hp := Nat.mul_le_mul_left j (tmono (show j ≤ l by omega))
            have hd := (Nat.le_div_iff_mul_le hj).1 ht
            have hh : cutoff j ≤ x := hc.trans (hp.trans (by simpa [Nat.mul_comm] using hd))
            have hbad := hiX.2 j hh
            change j+1 ≤ j at hbad
            omega
        dsimp [x] at hmj
        omega
      · intro k hk
        rw [hr]
        rcases k with _ | _ | k
        · omega
        · omega
        · have hcut : (k+3)*cutoff (k+1) ≤ x := by rw [cutoff] at hk; dsimp [x]; omega
          have hprod : cutoff (k+1)*j ≤ x := by
            by_cases he : j ≤ k+3
            · exact (Nat.mul_le_mul_left _ he).trans (by simpa [Nat.mul_comm] using hcut)
            · obtain ⟨p, hp⟩ : ∃ p, j = p+2 := ⟨j-2, by omega⟩
              have hkp : k+2 ≤ p := by omega
              have hcb := cbound k
              have htm := tmono hkp
              rw [tsucc] at htm
              have hfac : (p+2)*(k+1) ≤ (p+1)*(k+2) := by nlinarith
              have h1 := Nat.mul_le_mul_left (p+2) hcb
              have h2 := Nat.mul_le_mul_right (A000522 (k+1)) hfac
              have h3 := Nat.mul_le_mul_left (p+1) htm
              have h4 : A000522 (p+1) ≤ x := by
                have h := hiX.1
                change A000522 (j-1) ≤ x at h
                rwa [show j-1 = p+1 by omega] at h
              rw [tsucc] at h4
              rw [hp, Nat.mul_comm (cutoff (k+1))]
              nlinarith only [h1, h2, h3, h4]
          have hqc : cutoff (k+1) ≤ q := (Nat.le_div_iff_mul_le hj).2 hprod
          have hh := hiQ.2 (k+1) hqc
          omega

theorem OMA.solution : OMA.R_oeis_a335925_R1.H2 := by
  intro n hn m hm
  change 1 ≤ m ∧ a m = n at hm
  simpa [hm.2] using (both m hm.1).1
