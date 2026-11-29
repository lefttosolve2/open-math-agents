import OMAStatements.S_arxiv_1812_02032
import Mathlib

open OMA.S_arxiv_1812_02032

namespace OMA.P_arxiv_1812_02032

theorem lucas_step (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    (n.choose k : ZMod p) = ((n % p).choose (k % p) : ZMod p) * ((n / p).choose (k / p) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  push_cast at h
  exact h

theorem lucas_pow (p : ℕ) [Fact p.Prime] (r : ℕ) : ∀ n k : ℕ,
    (n.choose k : ZMod p) =
      ((n % p ^ r).choose (k % p ^ r) : ZMod p) * ((n / p ^ r).choose (k / p ^ r) : ZMod p) := by
  induction r with
  | zero => intro n k; simp [Nat.mod_one]
  | succ r ih =>
    intro n k
    rw [lucas_step p n k, ih (n / p) (k / p), lucas_step p (n % p ^ (r + 1)) (k % p ^ (r + 1))]
    rw [pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    ring

theorem lucas_q (p : ℕ) [Fact p.Prime] (r c d x y : ℕ) (hc : c < p ^ r) (hd : d < p ^ r) :
    ((c + p ^ r * x).choose (d + p ^ r * y) : ZMod p) =
      (c.choose d : ZMod p) * (x.choose y : ZMod p) := by
  have hq : 0 < p ^ r := by omega
  rw [lucas_pow p r]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hd, Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq,
    Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hd, zero_add, zero_add]

theorem key (q s j : ℕ) (hs : s ≤ j) (hq : 1 ≤ q) : j + s * (q - 1) = (j - s) + q * s := by
  obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, j = s + c := ⟨j - s, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  ring

theorem prod_choose (p j u v : ℕ) (hu : u ≤ j) (hv : v ≤ j) :
    ((j - u).choose (j - v) : ZMod p) * (u.choose v : ZMod p) = if u = v then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h' | h'
    · rw [Nat.choose_eq_zero_of_lt h']; simp
    · rw [Nat.choose_eq_zero_of_lt (show j - u < j - v by omega)]; simp

theorem entry (p r j : ℕ) [Fact p.Prime] (hjq : j < p ^ r) (hq : 1 ≤ p ^ r) (u v : ℕ)
    (hu : u ≤ j) (hv : v ≤ j) :
    ((j + u * (p ^ r - 1)).choose (j + v * (p ^ r - 1)) : ZMod p) = if u = v then 1 else 0 := by
  rw [key _ _ _ hu hq, key _ _ _ hv hq, lucas_q p r _ _ _ _ (by omega) (by omega),
    prod_choose p j u v hu hv]

end OMA.P_arxiv_1812_02032

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_02032.main := by
  intro p r j n hp hr hj hn
  have := Fact.mk hp
  have h2 : 2 ≤ p ^ r := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hjq : j < p ^ r := by omega
  have hq : 1 ≤ p ^ r := by omega
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  simp only [M, Matrix.of_apply]
  have e1 := OMA.P_arxiv_1812_02032.entry p r j hjq hq (n - (a + 1)) a (by omega) (by omega)
  have e2 := OMA.P_arxiv_1812_02032.entry p r j hjq hq (n - (a + 1)) (n - (b + 1))
    (by omega) (by omega)
  have e3 := OMA.P_arxiv_1812_02032.entry p r j hjq hq (n - (a + 1)) b (by omega) (by omega)
  rw [e1, e2, e3]
  have hab : (a = b) ↔ ((a : ℕ) = b) := Fin.ext_iff
  split_ifs <;> first | (exfalso; omega) | (simp_all; done) | (simp_all [pow_succ])
