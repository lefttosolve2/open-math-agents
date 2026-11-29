import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2

open Finset

private lemma digitCover (p B d : ℕ) (hp : 0 < p) :
    ∃ A : Finset ℕ, A.card ≤ B * (p / 2 + 1) ^ d ∧
      ∀ n < B * p ^ d, (∀ a : ℕ, 2 * (n / p ^ a % p) ≤ p) → n ∈ A := by
  induction d with
  | zero => exact ⟨range B, by simp, by simpa using fun n (hn : n < B) (_ : ∀ a : ℕ, 2 * (n / p ^ a % p) ≤ p) => hn⟩
  | succ d ih =>
    obtain ⟨A, hc, ha⟩ := ih
    refine ⟨(A ×ˢ range (p / 2 + 1)).image (fun x => x.1 * p + x.2), ?_, ?_⟩
    · apply card_image_le.trans
      rw [card_product, card_range, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hc
    · intro n hn hd
      apply mem_image.mpr
      refine ⟨(n / p, n % p), mem_product.mpr ⟨ha _ ?_ ?_, mem_range.mpr ?_⟩, Nat.div_add_mod' ..⟩
      · apply (Nat.div_lt_iff_lt_mul hp).mpr
        simpa [pow_succ, mul_assoc] using hn
      · intro a
        simpa [Nat.div_div_eq_div_mul, pow_succ', mul_comm] using hd (a+1)
      · have := hd 0
        simp at this
        omega

private lemma pairEstimate (p d : ℕ) (hp : 3 ≤ p) (hodd : p % 2 = 1) :
    (p / 2 + 1) ^ d * 2 ^ ((d + 1) / 2) ≤ 2 * p ^ d := by
  have hq : 3 * (p / 2 + 1) ≤ 2 * p := by omega
  have hs := Nat.mul_le_mul hq hq
  have hpair : (p / 2 + 1)^2 * 2 ≤ p^2 := by nlinarith
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => simp; omega
  | more d ih _ =>
    have he : (d+2+1)/2 = (d+1)/2+1 := by omega
    rw [he, pow_add, pow_add p, pow_succ 2]
    calc
      _ = ((p / 2 + 1)^d * 2^((d+1)/2)) * ((p / 2 + 1)^2 * 2) := by ring
      _ ≤ _ := (Nat.mul_le_mul ih hpair).trans_eq (by ring)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro k M T p hM hp hprime hpN
  let N := M*T
  have hN : 0 < N := lt_of_lt_of_le (by omega : 0 < p) hpN
  have hl : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le (by omega) (by simpa using hpN)
  obtain ⟨d, he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.log p N ≠ 0)
  let P := p^(d+1)
  have hP : P ≤ N := by simpa only [he, P] using Nat.pow_log_le_self p hN.ne'
  let B := N / P + 1
  have hBP : N < B * P := by
    dsimp [B]
    rw [mul_comm]; exact Nat.lt_mul_div_succ _ (by positivity : 0 < P)
  have hBN : B * P ≤ 2*N := by
    dsimp [B]
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self N P
    omega
  obtain ⟨A, hc, ha⟩ := digitCover p B d (by omega)
  let S := (A ×ˢ range (k+1)).image (fun x => (x.1*p+x.2+1)/M-1)
  refine ⟨S, ?_, ?_⟩
  · have hS : S.card ≤ B * (p/2+1)^d * (k+1) := by
      apply card_image_le.trans
      rw [card_product, card_range]
      exact Nat.mul_le_mul_right _ hc
    rw [show Nat.log p (M*T) = d+1 from he]
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    obtain ⟨j, hj⟩ := hprime.odd_of_ne_two (by omega)
    have hpair := pairEstimate p d hp (by omega)
    calc
      _ ≤ (B * (p/2+1)^d * (k+1)) * (p * 2^((d+1)/2)) := Nat.mul_le_mul_right _ hS
      _ = (B*p*(k+1))*((p/2+1)^d * 2^((d+1)/2)) := by ring
      _ ≤ (B*p*(k+1))*(2*p^d) := Nat.mul_le_mul_left _ hpair
      _ = (2*(k+1))*(B*P) := by dsimp [P]; ring
      _ ≤ (2*(k+1))*(2*N) := Nat.mul_le_mul_left _ hBN
      _ ≤ _ := by dsimp [N]; nlinarith
  · intro t ht hr hd
    let n := M*(t+1)-1
    have hm : 0 < M := by omega
    have hn : n+1 = M*(t+1) := by
      dsimp [n]
      have : 0 < M*(t+1) := by positivity
      omega
    have hlt : n < B*P := by have := Nat.mul_le_mul_left M (show t+1 ≤ T by omega); dsimp [N] at hBP; omega
    apply mem_image.mpr
    refine ⟨(n/p,n%p), mem_product.mpr ⟨ha _ ?_ ?_, mem_range.mpr (Nat.lt_succ_of_le hr)⟩, ?_⟩
    · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      simpa [P,pow_succ,mul_assoc] using hlt
    · intro a
      simpa [n,Nat.div_div_eq_div_mul,pow_succ',mul_comm] using hd (a+1)
    · change (n/p*p+n%p+1)/M-1=t
      rw [Nat.div_add_mod', hn, Nat.mul_div_cancel_left _ hm]
      omega
