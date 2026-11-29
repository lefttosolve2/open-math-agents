import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  have hmass (X : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
      ∑ p ∈ S, (X / p) * Nat.log 2 p ≤ X * Nat.log 2 X := by
    induction X with
    | zero => simp
    | succ n ih =>
      let U := S.filter (fun p => p ∣ n + 1)
      have sub : U ⊆ (n+1).primeFactors := by
        intro p hp
        obtain ⟨hm, hd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hs p hm, hd, by omega⟩
      have dvd := (prod_dvd_prod_of_subset U (n+1).primeFactors id sub).trans
        (Nat.prod_primeFactors_dvd (n+1))
      have bits : ∑ p ∈ U, Nat.log 2 p ≤ Nat.log 2 (n+1) := by
        apply Nat.le_log_of_pow_le (by decide)
        rw [← Finset.prod_pow_eq_pow_sum]
        exact (Finset.prod_le_prod' (fun p hp => Nat.pow_log_le_self 2
          (hs p (mem_filter.mp hp).1).ne_zero)).trans (Nat.le_of_dvd (by omega) dvd)
      have mon := Nat.mul_le_mul_left n (Nat.log_mono_right (b := 2) (Nat.le_succ n))
      simp only [Nat.succ_div, add_mul, sum_add_distrib]
      simpa [U, ite_mul, ← sum_filter, Nat.succ_mul] using
        (Nat.add_le_add (ih.trans mon) bits)
  have hdepth (A : ℕ) : ∃ D : ℕ, 1 ≤ D ∧ ∀ p X : ℕ, 2 ≤ p → p ^ D ≤ X →
      A * Nat.log 2 X ≤ 2 ^ (Nat.log p X / 2) * Nat.log 2 p := by
    refine ⟨2 * (4*A+6), by omega, ?_⟩
    intro p X hp hX
    let d := Nat.log p X
    let b := Nat.log 2 p
    have hd : 2*(4*A+6) ≤ d := Nat.le_log_of_pow_le hp hX
    have hb : 1 ≤ b := Nat.le_log_of_pow_le (by decide) (by simpa using hp)
    have hlt : X < 2 ^ ((b+1)*(d+1)) := by
      rw [pow_mul]
      exact (Nat.lt_pow_succ_log_self hp X).trans_le
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le _)
    have hl := (Nat.log_lt_of_lt_pow' (by positivity : (b+1)*(d+1) ≠ 0) hlt)
    have sq (n : ℕ) (hn : 5 ≤ n) : n*n ≤ 2^n := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; nlinarith
    let n := d/2
    have hn : 4*A+6 ≤ n := by dsimp [n]; omega
    have hn' : d+1 ≤ 2*n+2 := by dsimp [n]; omega
    calc
      A * Nat.log 2 X ≤ A * ((b+1)*(d+1)) := Nat.mul_le_mul_left _ hl.le
      _ ≤ A * ((2*b)*(2*n+2)) := by gcongr <;> omega
      _ = (4*A*(n+1))*b := by ring
      _ ≤ (n*n)*b := by apply Nat.mul_le_mul_right; nlinarith [Nat.mul_le_mul_right (n+1) hn]
      _ ≤ _ := Nat.mul_le_mul_right _ (sq n (by omega))
  intro K M C hC
  obtain ⟨D, hD, hd⟩ := hdepth (2 * K * M * C)
  refine ⟨D, 4, hD, by decide, ?_⟩
  intro T hT
  by_cases hm : M = 0
  · simp [hm]
  by_cases hk : K = 0
  · simp [hk]
  let X := M * T
  have hx : 2 ≤ X := by dsimp [X]; exact (by omega : 2 ≤ T).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hlog : 0 < Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by simpa using hx)
  let S := (range (X + 1)).filter (fun p => p.Prime ∧ Nat.log 2 T < p ∧ p ^ D ≤ X)
  let f := fun p => K * X / (p * 2 ^ (Nat.log p X / 2))
  change ∑ p ∈ S, f p ≤ T / C
  apply (Nat.le_div_iff_mul_le hC).2
  apply Nat.le_of_mul_le_mul_right (c := M * Nat.log 2 X)
  · calc
      (∑ p ∈ S, f p) * C * (M * Nat.log 2 X) =
          ∑ p ∈ S, f p * (C * M * Nat.log 2 X) := by rw [← sum_mul]; ring
      _ ≤ ∑ p ∈ S, (X / p) * Nat.log 2 p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hr, hprime, _, hpD⟩ := mem_filter.mp hp
        let w := 2 ^ (Nat.log p X / 2)
        have hw : 0 < w := by dsimp [w]; positivity
        have hf : f p * (p * w) ≤ K * X := Nat.div_mul_le_self _ _
        have ha := hd p X hprime.two_le hpD
        change 2 * K * M * C * Nat.log 2 X ≤ w * Nat.log 2 p at ha
        have hpX : p ≤ X := by have := mem_range.mp hr; omega
        have hq : 1 ≤ X / p := (Nat.le_div_iff_mul_le hprime.pos).2 (by simpa using hpX)
        have hrem := Nat.mod_lt X hprime.pos
        have he := Nat.mod_add_div X p
        have hb : X ≤ 2 * (X / p) * p := by nlinarith [Nat.mul_le_mul_right p hq]
        apply Nat.le_of_mul_le_mul_right (c := 2 * K * p * w)
        · calc
            _ = (f p * (p * w)) * (2 * K * M * C * Nat.log 2 X) := by ring
            _ ≤ (K * X) * (w * Nat.log 2 p) := Nat.mul_le_mul hf ha
            _ ≤ (K * (2 * (X / p) * p)) * (w * Nat.log 2 p) := by gcongr
            _ = _ := by ring
        · have := hprime.pos; positivity
      _ ≤ X * Nat.log 2 X := hmass X S (fun p hp => (mem_filter.mp hp).2.1)
      _ = _ := by dsimp [X]; ring
  · positivity
