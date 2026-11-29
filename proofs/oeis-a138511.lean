import OMAStatements.S_oeis_a138511

open OMA.S_oeis_a138511

private lemma inf_eq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    sInf (S p q) = q + 1 ↔ p ^ 2 < q := by
  have hone : q + 1 ∈ S p q := by
    refine ⟨0, ?_, ?_⟩ <;> simp [hp.one_le]
  constructor
  · intro heq
    by_contra h
    have hne : p ^ 2 ≠ q := by
      intro e
      have hd : p ∣ q := by rw [← e]; exact dvd_pow_self p (by decide)
      have hp2 := hp.two_le
      rcases hq.eq_one_or_self_of_dvd p hd with h1 | h1 <;> omega
    have hqp : q < p ^ 2 := by omega
    have hm : p ∈ S p q := by
      refine ⟨1, by simp, ?_⟩
      simpa using hqp
    have := Nat.sInf_le hm
    omega
  · intro hsq
    have hn : (S p q).Nonempty := ⟨q + 1, hone⟩
    have hlo := Nat.sInf_le hone
    have hi := Nat.sInf_mem hn
    obtain ⟨k, hk, hqk⟩ := hi
    have hqle : q + 1 ≤ sInf (S p q) := by
      cases k with
      | zero => simpa using hqk
      | succ k =>
        have hr : sInf (S p q) ≤ p := le_trans (Nat.le_self_pow (by omega) _) hk
        have hmul : (sInf (S p q)) ^ (k + 1) * sInf (S p q) ≤ p * p := Nat.mul_le_mul hk hr
        rw [← pow_succ] at hmul
        have hmul2 : (sInf (S p q)) ^ (k + 1 + 1) ≤ p ^ 2 := by simpa [pow_two] using hmul
        omega
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a138511.main := by
  intro m
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hm, hsq⟩
    have hlt : p < q := by
      have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
      omega
    exact ⟨p, q, hp, hq, hlt, hm, (inf_eq p q hp hq hlt).2 hsq⟩
  · rintro ⟨p, q, hp, hq, hpq, hm, h⟩
    exact ⟨p, q, hp, hq, by omega, hm, (inf_eq p q hp hq hpq).1 h⟩