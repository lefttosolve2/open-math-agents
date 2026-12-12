import OMAReductions.R_oeis_a087707_R1_H2_R2_H3_R1

/-!
Step `oeis-a087707.R1.H2.R2.H3.R1.H1`: the 152 listed lifts modulo `3^9 = 19683`.
The map `f x = 5/3 * ceil x` commutes with translation by multiples of `3`: adding `3^m * K`
before `m` applications adds `5^m * K` after them. For each listed residue `r` a kernel check
finds `m` at most `9` with `f^[m] r` an integer above `r`. Writing `n = r + 3^m * (3^(9-m) * q)`
transfers this to `n`, since `3^m <= 5^m`.
The argument follows the merged proofs of the sibling steps `oeis-a087707.R1.H2.R2.H1.R1.H1`
and `oeis-a087707.R1.H2.R1.H2.R1.H2.R1.H1`.
-/

namespace A087707SettleR2H3
open OMA.S_oeis_a087707

theorem iterate_translate_pow (j : ℕ) (x : ℚ) (q : ℕ) :
    f^[j] (x + ((3^j*q : ℕ) : ℚ)) = f^[j] x + ((5^j*q : ℕ) : ℚ) := by
  induction j generalizing x q with
  | zero => simp
  | succ j ih =>
    have step : f (x + ((3^(j+1)*q : ℕ) : ℚ)) = f x + ((3^j*(5*q) : ℕ) : ℚ) := by
      unfold f
      rw [Int.ceil_add_natCast]
      push_cast
      ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
    push_cast
    ring

def classes : List ℕ := [404, 431, 443, 1133, 1151, 1160, 1172, 1232, 1244, 1253, 1271, 1862,
    1889, 1901, 2000, 2591, 2609, 2702, 2711, 2729, 3320, 3338, 3347, 3359,
    3419, 3431, 3440, 4067, 4160, 4169, 4187, 4778, 4796, 4817, 4877, 4898,
    5525, 5534, 5546, 5606, 5618, 5627, 5645, 6254, 6275, 6335, 6356, 6374,
    6965, 6992, 7064, 7076, 7103, 7712, 7721, 7733, 7793, 7805, 7814, 7832,
    8423, 8450, 8522, 8534, 8561, 9152, 9179, 9191, 9263, 9290, 9881, 9899,
    9908, 9920, 9980, 9992, 10001, 10610, 10637, 10649, 10721, 10748, 11339, 11357,
    11378, 11438, 11459, 12068, 12086, 12095, 12107, 12167, 12179, 12188, 12815, 12836,
    12896, 12917, 12935, 13526, 13544, 13553, 13646, 14273, 14282, 14294, 14354, 14366,
    14375, 14393, 14984, 15002, 15011, 15104, 15122, 15713, 15812, 15824, 15851, 16442,
    16460, 16469, 16481, 16541, 16553, 16562, 16580, 17270, 17282, 17309, 17900, 17918,
    17927, 17939, 17999, 18011, 18020, 18038, 18647, 18656, 18668, 18728, 18740, 18749,
    19358, 19376, 19385, 19397, 19457, 19469, 19478, 19496]

def good (r m : ℕ) : Bool := decide ((f^[m] (r : ℚ)).den = 1 ∧ (r : ℚ) < f^[m] (r : ℚ))

theorem table : classes.all (fun r => (List.range 10).any (fun m => good r m)) = true := by
  decide +kernel

theorem settle (n : ℕ) (hm : n % 19683 ∈ classes) :
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  have hr := (List.all_eq_true.mp table) (n % 19683) hm
  obtain ⟨m, hmr, hg⟩ := List.any_eq_true.mp hr
  have hm9 : m ≤ 9 := by
    have := List.mem_range.mp hmr
    omega
  have hgood := of_decide_eq_true hg
  set r := n % 19683 with hrdef
  set q := n / 19683 with hqdef
  set K := 3 ^ (9 - m) * q with hK
  have h19683 : 3 ^ m * K = 19683 * q := by
    rw [hK, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm9]
    norm_num
  have decomp : n = r + 3 ^ m * K := by
    rw [h19683, hrdef, hqdef]
    exact (Nat.mod_add_div n 19683).symm
  have shifted : f^[m] (n : ℚ) = f^[m] (r : ℚ) + ((5 ^ m * K : ℕ) : ℚ) := by
    calc
      _ = f^[m] ((r : ℚ) + ((3 ^ m * K : ℕ) : ℚ)) := congrArg (f^[m]) (by exact_mod_cast decomp)
      _ = _ := iterate_translate_pow m r K
  refine ⟨m, ?_, ?_⟩
  · rw [shifted, Rat.add_natCast_den]
    exact hgood.1
  · have hle : 3 ^ m * K ≤ 5 ^ m * K := Nat.mul_le_mul_right K (Nat.pow_le_pow_left (by norm_num) m)
    have hleQ : ((3 ^ m * K : ℕ) : ℚ) ≤ ((5 ^ m * K : ℕ) : ℚ) := by exact_mod_cast hle
    have hn : (n : ℚ) = (r : ℚ) + ((3 ^ m * K : ℕ) : ℚ) := by exact_mod_cast decomp
    rw [shifted, hn]
    linarith [hgood.2]

end A087707SettleR2H3

set_option maxRecDepth 100000 in
open A087707SettleR2H3 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H3_R1.H1 := by
  intro n _ _ member
  apply settle n
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false]
  exact member
