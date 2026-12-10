import OMAStatements.S_arxiv_2307_03037
import Mathlib

open OMA.S_arxiv_2307_03037

theorem dvdQ (m n : ℕ) (hn : n ≠ 0) : n.factorial ^ m * m.factorial ∣ (m * n).factorial :=
  ⟨Nat.uniformBell m n, by rw [← Nat.uniformBell_mul_eq m hn]; ring⟩

theorem wfact (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (p - 1) * padicValNat p (p ^ i).factorial + 1 = p ^ i := by
  have hp := (Fact.out : p.Prime).two_le
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_comm (p ^ i) p, padicValNat_factorial_mul, mul_add]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hq] at ih ⊢
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith

theorem vp (p : ℕ) [Fact p.Prime] : padicValNat p p.factorial = 1 := by
  have := padicValNat_factorial_mul (p := p) 1
  simpa using this

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03037.main := by
  intro p hp
  have := Fact.mk hp
  have hp2 := hp.two_le
  constructor
  · intro i
    have hd : (Nat.factorial (p ^ i)) ^ p * Nat.factorial p ∣ Nat.factorial (p ^ (i + 1)) := by
      have := dvdQ p (p ^ i) (by positivity)
      rwa [← pow_succ'] at this
    refine ⟨hd, ?_⟩
    have hne : Nat.factorial (p ^ (i + 1)) / ((Nat.factorial (p ^ i)) ^ p * Nat.factorial p) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) (by positivity)).ne'
    rw [dvd_iff_padicValNat_ne_zero hne, not_not, padicValNat.div_of_dvd hd,
      padicValNat.mul (by positivity) (by positivity), padicValNat.pow, vp,
      pow_succ', padicValNat_factorial_mul]
    have := wfact p i
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hq] at this ⊢
    simp only [Nat.add_sub_cancel] at this
    generalize padicValNat (q + 1) ((q + 1) ^ i).factorial = w at this ⊢
    rw [← this, add_mul, one_mul]
    omega
  · intro j hj hjp
    have hd : (Nat.factorial j) ^ p * Nat.factorial p ∣ Nat.factorial (j * p) := by
      rw [mul_comm j p]; exact dvdQ p j (by omega)
    have hne : Nat.factorial (j * p) / ((Nat.factorial j) ^ p * Nat.factorial p) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) (by positivity)).ne'
    have hj0 : padicValNat p j.factorial = 0 := by
      have := padicValNat_factorial_mul_add (p := p) 0 hjp
      simpa using this
    have hv : padicValNat p (Nat.factorial (j * p) / ((Nat.factorial j) ^ p * Nat.factorial p)) =
        j - 1 := by
      rw [padicValNat.div_of_dvd hd, padicValNat.mul (by positivity) (by positivity),
        padicValNat.pow, vp, mul_comm j p, padicValNat_factorial_mul, hj0]
      simp
    refine ⟨hd, hv, ?_⟩
    rw [dvd_iff_padicValNat_ne_zero hne, hv]
    omega
