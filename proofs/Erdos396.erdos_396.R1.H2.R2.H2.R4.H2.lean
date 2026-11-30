import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R4

open Finset

namespace A5E396

lemma borrow_iff {m L n : ℕ} (hm : 0 < m) (h : L ≤ n) :
    m ≤ L % m + (n - L) % m ↔ n % m < L % m := by
  have hx : L % m < m := Nat.mod_lt _ hm
  have hy : (n - L) % m < m := Nat.mod_lt _ hm
  have hn : n % m = (L % m + (n - L) % m) % m := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' h]
  by_cases hs : L % m + (n - L) % m < m
  · rw [Nat.mod_eq_of_lt hs] at hn
    omega
  · rw [Nat.mod_eq_sub_mod (not_lt.1 hs),
      Nat.mod_eq_of_lt (show L % m + (n - L) % m - m < m by omega)] at hn
    omega

lemma vdesc {p n L b : ℕ} (hp : p.Prime) (hL : L ≤ n) (hb : Nat.log p n < b) :
    (n.descFactorial L).factorization p =
      L.factorial.factorization p + #{i ∈ Ico 1 b | n % p ^ i < L % p ^ i} := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hL).ne', Finsupp.add_apply,
    Nat.factorization_choose hp hL hb]
  congr 2
  apply Finset.filter_congr
  intro i _
  exact borrow_iff (pow_pos hp.pos _) hL

lemma vcb {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    n.centralBinom.factorization p = #{i ∈ Ico 1 b | p ^ i ≤ 2 * (n % p ^ i)} := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [two_mul] at hb
  rw [Nat.factorization_choose' hp hb]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [two_mul]

lemma dvd_descFactorial_aux (n : ℕ) : ∀ L i : ℕ, i < L → (n - i) ∣ n.descFactorial L := by
  intro L
  induction L with
  | zero => intro i hi; omega
  | succ L ih =>
    intro i hi
    rw [Nat.descFactorial_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact dvd_mul_of_dvd_right (ih i h) _
    · subst h; exact dvd_mul_right _ _

end A5E396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R4.H2 := by
  intro p a r L hp hr hL
  have hb : Nat.log p r < a + 1 :=
    Nat.log_lt_of_lt_pow' (by omega) (lt_of_lt_of_le hr (Nat.pow_le_pow_right hp.pos (by omega)))
  have hb2 : Nat.log p (2 * r) < a + 1 := by
    apply Nat.log_lt_of_lt_pow' (by omega)
    rw [pow_succ]
    have := hp.two_le
    nlinarith
  rw [A5E396.vdesc hp hL hb, A5E396.vcb hp hb2, Finset.Ico_add_one_right_eq_Icc]

