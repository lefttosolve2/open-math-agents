import OMAStatements.S_mo_359065

namespace MO359065
open OMA.S_mo_359065
open Filter
open scoped Topology BigOperators

def A (n k : ℕ) : ℕ := n.choose k * n.descFactorial k * n^(n-k) * 2^k

theorem scale {n k : ℕ} (hk : k ≤ n) :
    (2:ℝ)^n * weight n n k (1/2) 0 = (A n k : ℝ) := by
  have hratio : (1 - (1/2 : ℝ)) / (1/2 : ℝ) = 1 := by norm_num
  have hsplit : (2:ℝ)^n = (2:ℝ)^k * 2^(n-k) := by
    rw [← pow_add]
    congr 1 <;> omega
  have hprod : (2:ℝ)^(n-k) * ((n:ℝ)*(1/2))^(n-k) = (n:ℝ)^(n-k) := by
    rw [← mul_pow]
    have h : (2:ℝ) * ((n:ℝ)*(1/2)) = (n:ℝ) := by ring
    rw [h]
  simp only [weight, if_pos hk, hratio, one_pow, mul_one, add_zero, A,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsplit, ← hprod]
  ring

theorem obstruct (n : ℕ) (h : Odd n) :
    2 * (∑ k ∈ Finset.range (n+1), k * A n k) ≠
      n * (∑ k ∈ Finset.range (n+1), A n k) := by
  have hzero : Odd (A n 0) := by
    simpa [A] using (h.pow : Odd (n ^ n))
  have hsucc (k : ℕ) : Even (A n (k + 1)) := by
    unfold A
    rw [pow_succ (2 : ℕ) k]
    refine ⟨n.choose (k + 1) * n.descFactorial (k + 1) * n^(n - (k + 1)) * 2^k, ?_⟩
    ring
  have hpartial (r : ℕ) : Odd (∑ k ∈ Finset.range (r + 1), A n k) := by
    induction r with
    | zero => simpa using hzero
    | succ t ih =>
      rw [Finset.sum_range_succ]
      exact ih.add_even (hsucc t)
  intro heq
  apply (Nat.not_even_iff_odd.mpr (h.mul (hpartial n)))
  rw [← heq]
  exact even_two_mul _

theorem unequal (n : ℕ) (ho : Odd n) (hn : 0 < n) :
    mean n n (1/2) 0 / n ≠ 1 - 1/2 := by
  intro bad
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let w := fun k => weight n n k (1/2) 0
  let X := ∑ k ∈ Finset.range (n+1), (k:ℝ) * w k
  let Z := ∑ k ∈ Finset.range (n+1), w k
  change X / Z / n = 1 - 1 / 2 at bad
  by_cases hz : Z = 0
  · rw [hz] at bad
    norm_num at bad
  have eq : 2*X = (n:ℝ)*Z := by
    have hb := (div_eq_iff hn'.ne').mp bad
    have hc := (div_eq_iff hz).mp hb
    linarith only [hc]
  have s1 : (2:ℝ)^n * X = ((∑ k ∈ Finset.range (n+1), k * A n k : ℕ) : ℝ) := by
    dsimp only [X]
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hs := scale (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [Nat.cast_mul]
    change (2:ℝ)^n * (k * weight n n k (1/2) 0) = k * (A n k : ℝ)
    rw [mul_left_comm, hs]
  have s0 : (2:ℝ)^n * Z = ((∑ k ∈ Finset.range (n+1), A n k : ℕ) : ℝ) := by
    dsimp only [Z]
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact scale (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  apply obstruct n ho
  have e : 2 * ((∑ k ∈ Finset.range (n+1), k * A n k : ℕ) : ℝ) =
      (n:ℝ) * ((∑ k ∈ Finset.range (n+1), A n k : ℕ) : ℝ) := by
    rw [← s1, ← s0, mul_left_comm (2:ℝ), eq, mul_left_comm]
  exact_mod_cast e

end MO359065

open Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := by
  intro H
  have hlim : Tendsto (fun n : ℕ => (n:ℝ) / n) atTop (𝓝 1) := by
    apply Tendsto.congr' _ (tendsto_const_nhds (x := (1:ℝ)))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (show (n:ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega))).symm
  obtain ⟨C, _, h⟩ := H (1/2) (by norm_num) (by norm_num) (fun _ => 0) id
    (by intro n; norm_num) tendsto_const_nhds hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let n := 2*(N+1)+1
  have hp : 0 < n := by dsimp [n]; omega
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have ho : Odd n := ⟨N+1, rfl⟩
  have hh := hN n (by dsimp [n]; omega)
  simp only [id_eq, div_self hn, sub_self, abs_zero, add_zero, mul_zero, abs_nonpos_iff] at hh
  exact MO359065.unequal n ho hp (sub_eq_zero.mp hh)
