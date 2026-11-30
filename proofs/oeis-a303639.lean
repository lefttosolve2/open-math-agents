import OMAStatements.S_oeis_a303639

namespace OMA.P_oeis_a303639

lemma not_sum_sq {r q k : ℕ} (hq : q.Prime) (h4 : q % 4 = 3) (hk : k % 2 = 1)
    (h1 : r % q ^ k = 0) (h2 : r % q ^ (k + 1) ≠ 0) : ¬ ∃ x y : ℕ, r = x ^ 2 + y ^ 2 := by
  intro h
  have hr : r ≠ 0 := by rintro rfl; simp at h2
  have hv := Nat.eq_sq_add_sq_iff.1 h q
    (Nat.mem_primeFactors.2 ⟨hq, (dvd_pow_self q (by omega)).trans (Nat.dvd_of_mod_eq_zero h1), hr⟩) h4
  have e1 := (padicValNat_dvd_iff_le_of_ne_one hq.ne_one hr).1 (Nat.dvd_of_mod_eq_zero h1)
  have e2 := mt (padicValNat_dvd_iff_le_of_ne_one hq.ne_one hr).2
    fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
  obtain ⟨m, hm⟩ := hv
  omega

def plist : List ℕ := [3, 7, 11, 19, 23, 31, 43, 59, 67, 127, 139, 163, 199, 223, 227, 467, 563, 643, 647, 719, 887, 991, 1999, 2819, 3331, 5843, 7591, 78607, 284003, 689891, 4326031, 7923067, 12504647, 19990307, 26905651, 27594131, 79512187, 200057419, 200080511, 399984727]

set_option maxRecDepth 100000 in
lemma plist_prime : ∀ q ∈ plist, q.Prime := by
  intro q hq
  unfold plist at hq
  repeat (rcases List.mem_cons.1 hq with rfl | hq; · norm_num)
  cases hq

def bv : List ℕ := [1, 3, 10, 35, 126, 462, 1716, 6435, 24310, 92378, 352716, 1352078, 5200300, 20058300, 77558760, 300540195]

lemma bv_eq : ∀ c < 16, OMA.S_oeis_a303639.binomial c = bv.getD c 0 := by
  have h : ∀ c < 16, (2 * c + 1).descFactorial c / c.factorial = bv.getD c 0 := by decide +kernel
  intro c hc; rw [OMA.S_oeis_a303639.binomial, Nat.choose_eq_descFactorial_div_factorial]; exact h c hc

def idxs : List ℕ := [18, 11, 8, 0, 4, 15, 13, 21, 1, 0, 4, 0, 20, 34, 1, 22, 0, 17, 3, 0, 0, 0, 0, 27, 35, 0, 5, 2, 0, 0, 0, 2, 0, 38, 4, 28, 30, 3, 0, 39, 0, 36, 9, 23, 1, 1, 1, 1, 6, 25, 0, 31, 1, 1, 0, 4, 4, 4, 0, 0, 19, 0, 16, 37, 0, 1, 1, 0, 0, 0, 0, 0, 0, 32, 4, 0, 1, 1, 0, 0, 0, 0, 3, 1, 1, 0, 10, 14, 2, 0, 8, 0, 12, 5, 5, 24, 10, 0, 0, 0, 29, 0, 13, 0, 7, 2, 26, 33, 3, 20, 3, 0, 2, 3, 3, 0, 3, 1, 3, 0, 3, 1, 0, 3, 3, 3, 1, 3, 3, 3, 0, 0, 0, 0, 0, 0]

def chkPow (r q k : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => if r % q ^ k == 0 then (if r % q ^ (k + 1) != 0 then true else chkPow r q (k + 2) n) else false

lemma chkPow_spec {r q k n : ℕ} (hk : k % 2 = 1) (h : chkPow r q k n = true) :
    ∃ m, m % 2 = 1 ∧ r % q ^ m = 0 ∧ r % q ^ (m + 1) ≠ 0 := by
  induction n generalizing k with
  | zero => simp [chkPow] at h
  | succ n ih =>
    simp only [chkPow] at h
    split_ifs at h with h1 h2
    · exact ⟨k, hk, beq_iff_eq.1 h1, bne_iff_ne.1 h2⟩
    · exact ih (by omega) h

def good (c d : ℕ) : Bool :=
  let q := plist.getD (idxs.getD (c * (31 - c) / 2 + d) 0) 0
  let r := 800322180 - bv.getD c 0 - bv.getD d 0
  decide (bv.getD c 0 + bv.getD d 0 ≤ 800322180) && plist.contains q && q % 4 == 3 && chkPow r q 1 4

lemma all_good : ∀ d < 16, ∀ c ≤ d, good c d = true := by decide +kernel

lemma bv_big (d : ℕ) (hd : 16 ≤ d) : 800322180 < OMA.S_oeis_a303639.binomial d := by
  have h1 : (33 : ℕ).choose 16 ≤ (2 * d + 1).choose 16 := Nat.choose_le_choose 16 (by omega)
  have h2 : (2 * d + 1).choose 16 ≤ (2 * d + 1).choose d := by
    have := Nat.choose_le_middle 16 (2 * d + 1)
    rwa [show (2 * d + 1) / 2 = d by omega] at this
  have h3 : (33 : ℕ).choose 16 = 1166803110 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  unfold OMA.S_oeis_a303639.binomial; omega

end OMA.P_oeis_a303639

open OMA.P_oeis_a303639 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303639.main) := by
  intro h
  obtain ⟨a, b, c, d, _, hcd, hn⟩ := h 800322180 (by norm_num)
  have hdle : OMA.S_oeis_a303639.binomial d ≤ 800322180 := by rw [hn]; omega
  have hd : d ≤ 15 := by by_contra hd; have := bv_big d (by omega); omega
  rw [bv_eq c (by omega), bv_eq d (by omega)] at hn
  have hg := all_good d (by omega) c hcd
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq] at hg
  obtain ⟨⟨⟨_, hq⟩, h4⟩, hc⟩ := hg
  obtain ⟨m, hm, h1, h2⟩ := chkPow_spec (k := 1) rfl hc
  rw [show 800322180 - bv.getD c 0 - bv.getD d 0 = a ^ 2 + b ^ 2 by omega] at h1 h2
  exact not_sum_sq (plist_prime _ hq) h4 hm h1 h2 ⟨a, b, rfl⟩
