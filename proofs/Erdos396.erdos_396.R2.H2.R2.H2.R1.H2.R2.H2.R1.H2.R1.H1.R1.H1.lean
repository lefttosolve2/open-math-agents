import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset

private lemma digit_cover (p q B d : ℕ) (hp : 0 < p) :
    ∃ S : Finset ℕ, S.card ≤ B * q ^ d ∧
      ∀ n < B * p ^ d, (∀ a < d, n / p ^ a % p < q) → n ∈ S := by
  induction d with
  | zero =>
    exact ⟨range B, by simp, by simpa using fun n (hn : n < B) _ => hn⟩
  | succ d ih =>
    obtain ⟨S, hs, cover⟩ := ih
    refine ⟨(S ×ˢ range q).image (fun z => z.2 + p * z.1), ?_, ?_⟩
    · calc
        _ ≤ (S ×ˢ range q).card := card_image_le
        _ = S.card * q := by simp
        _ ≤ B * q ^ (d + 1) := by rw [pow_succ, ← mul_assoc]; gcongr
    · intro n hn hd
      refine mem_image.mpr ⟨(n / p, n % p), mem_product.mpr ⟨cover _ ?_ ?_, ?_⟩,
        Nat.mod_add_div n p⟩
      · apply (Nat.div_lt_iff_lt_mul hp).2
        simpa [pow_succ, mul_assoc] using hn
      · intro a ha
        simpa [Nat.div_div_eq_div_mul, pow_succ, mul_comm] using hd (a+1) (by omega)
      · exact mem_range.mpr (by simpa using hd 0 (by omega))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro M T p d hM prime hp hd
  let P := p ^ d
  let N := M * T
  let B := N / P + 1
  let q := p / 2 + 1
  have hP : 0 < P := pow_pos (by omega) _
  have hPN : P ≤ N := hd.trans (by dsimp [N]; nlinarith)
  have hblock : N < B * P := by
    dsimp [B]
    rw [Nat.add_mul, one_mul]
    have := Nat.div_add_mod N P
    have := Nat.mod_lt N hP
    rw [mul_comm (N / P) P]
    omega
  have htotal : B * P ≤ 2 * N := by
    dsimp [B]
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self N P
    omega
  have hodd := prime.eq_two_or_odd
  have hq : q * 3 ≤ p * 2 := by dsimp [q]; omega
  obtain ⟨S, hs, cover⟩ := digit_cover p q B d (by omega)
  let f := fun t : ℕ => M * (t + 1) - 1
  let A := (range T).filter (fun t => f t ∈ S)
  refine ⟨A, filter_subset _ _, ?_, ?_⟩
  · have hc : A.card ≤ S.card := by
      apply card_le_card_of_injOn f
      · intro x hx
        exact (mem_filter.mp hx).2
      · intro x hx y hy he
        change M * (x + 1) - 1 = M * (y + 1) - 1 at he
        have hxpos : 0 < M * (x+1) := by positivity
        have hypos : 0 < M * (y+1) := by positivity
        have heq : M * (x+1) = M * (y+1) := by omega
        nlinarith [Nat.eq_of_mul_eq_mul_left hM heq]
    calc
      A.card * 3 ^ d ≤ (B * q ^ d) * 3 ^ d := Nat.mul_le_mul_right _ (hc.trans hs)
      _ = B * (q * 3) ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ B * (p * 2) ^ d := by gcongr
      _ = (B * P) * 2 ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ (2 * N) * 2 ^ d := Nat.mul_le_mul_right _ htotal
      _ = _ := by dsimp [N]; ring
  · intro t ht hall
    refine mem_filter.mpr ⟨mem_range.mpr ht, cover _ (lt_of_lt_of_le ?_ hblock.le) ?_⟩
    · have hle := Nat.mul_le_mul_left M (show t+1 ≤ T by omega)
      dsimp [f, N]
      have : 0 < M * (t+1) := by positivity
      omega
    · intro a ha
      have := hall a ha
      dsimp [q, f]
      omega
