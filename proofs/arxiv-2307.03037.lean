import OMAStatements.S_arxiv_2307_03037
import Mathlib

-- The two Legendre computations in the proof of Lemma 1.1 of arXiv:2307.03037. The quotient
-- (p n)! / ((n!)^p p!) is the uniform Bell number, and v_p((p n)!) = v_p(n!) + n gives
-- v_p(quotient) + p v_p(n!) + 1 = v_p(n!) + n. For n = j < p this is j - 1, and for n = p^i,
-- where (p - 1) v_p((p^i)!) + 1 = p^i, it is 0.

namespace OMA.Proof_arxiv_2307_03037

theorem key (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    (Nat.factorial n) ^ p * Nat.factorial p ∣ Nat.factorial (p * n) ∧
    Nat.factorial (p * n) / ((Nat.factorial n) ^ p * Nat.factorial p) ≠ 0 ∧
    padicValNat p (Nat.factorial (p * n) / ((Nat.factorial n) ^ p * Nat.factorial p))
      + p * padicValNat p (Nat.factorial n) + 1 = padicValNat p (Nat.factorial n) + n := by
  have : Fact p.Prime := ⟨hp⟩
  have h := Nat.uniformBell_mul_eq p hn
  have hpos : 0 < (Nat.factorial n) ^ p * Nat.factorial p :=
    Nat.mul_pos (pow_pos (Nat.factorial_pos n) p) (Nat.factorial_pos p)
  have hq : Nat.factorial (p * n) / ((Nat.factorial n) ^ p * Nat.factorial p)
      = Nat.uniformBell p n := by
    apply Nat.div_eq_of_eq_mul_left hpos
    rw [← h, mul_assoc]
  have hb : Nat.uniformBell p n ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
    exact (Nat.factorial_ne_zero _) h.symm
  refine ⟨⟨Nat.uniformBell p n, by rw [← h]; ring⟩, by rw [hq]; exact hb, ?_⟩
  rw [hq]
  have h1 : padicValNat p (Nat.factorial p) = 1 := by
    have := padicValNat_factorial_mul (p := p) 1
    simpa using this
  have h2 := padicValNat_factorial_mul (p := p) n
  rw [← h, padicValNat.mul (Nat.mul_ne_zero hb (pow_ne_zero _ (Nat.factorial_ne_zero n)))
    (Nat.factorial_ne_zero p), padicValNat.mul hb (pow_ne_zero _ (Nat.factorial_ne_zero n)),
    padicValNat.pow, h1] at h2
  omega

theorem val_pow (p : ℕ) (hp : p.Prime) (i : ℕ) :
    (p - 1) * padicValNat p (Nat.factorial (p ^ i)) + 1 = p ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have h2 := padicValNat_factorial_mul (p := p) (p ^ i)
    rw [pow_succ, mul_comm (p ^ i) p, h2]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]

theorem main_proof : ∀ p : ℕ, p.Prime →
    (∀ i : ℕ,
      (Nat.factorial (p ^ i)) ^ p * Nat.factorial p ∣ Nat.factorial (p ^ (i + 1)) ∧
      ¬ p ∣ Nat.factorial (p ^ (i + 1)) / ((Nat.factorial (p ^ i)) ^ p * Nat.factorial p)) ∧
    (∀ j : ℕ, 2 ≤ j → j < p →
      (Nat.factorial j) ^ p * Nat.factorial p ∣ Nat.factorial (j * p) ∧
      padicValNat p (Nat.factorial (j * p) / ((Nat.factorial j) ^ p * Nat.factorial p)) = j - 1 ∧
      p ∣ Nat.factorial (j * p) / ((Nat.factorial j) ^ p * Nat.factorial p)) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro i
    obtain ⟨hd, hne, hv⟩ := key p (p ^ i) hp (pow_ne_zero _ hp.ne_zero)
    have hpi := val_pow p hp i
    rw [pow_succ, mul_comm (p ^ i) p]
    refine ⟨hd, ?_⟩
    have h0 : padicValNat p
        (Nat.factorial (p * p ^ i) / ((Nat.factorial (p ^ i)) ^ p * Nat.factorial p)) = 0 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      simp only [Nat.add_sub_cancel] at hpi
      nlinarith [hpi, hv]
    intro hdvd
    exact (dvd_iff_padicValNat_ne_zero hne).mp hdvd h0
  · intro j hj2 hjp
    obtain ⟨hd, hne, hv⟩ := key p j hp (by omega)
    have hj0 : padicValNat p (Nat.factorial j) = 0 :=
      padicValNat.eq_zero_of_not_dvd (fun h => by
        have := (hp.dvd_factorial).mp h
        omega)
    rw [hj0] at hv
    rw [mul_comm j p]
    refine ⟨hd, by omega, ?_⟩
    exact (dvd_iff_padicValNat_ne_zero hne).mpr (by omega)

end OMA.Proof_arxiv_2307_03037

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03037.main :=
  OMA.Proof_arxiv_2307_03037.main_proof
